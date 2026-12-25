#!/usr/bin/env python3
"""Run the performance suite: every formula of suite.txt under each system, with a timeout per
run, a few interleaved repetitions, and a wall-clock budget for the whole suite.

  python3 run_suite.py [--systems monpoly,verimon] [--bin ../../_build/default/src/verimon.exe]
                       [--bins TAG=PATH,...]
                       [--monpoly PATH] [--reps 3] [--timeout 5] [--jobs 2] [--budget 1800]
                       [--families once,since] [--names a,b] [--out results]

Systems: verimon is this repository's program (--bin).  monpoly and monpoly-verified are an
external MonPoly (https://bitbucket.org/jshs/monpoly), which is not part of this repository:
--monpoly names its binary (default: $MONPOLY, else `monpoly` on the PATH); monpoly runs it
without flags (MonPoly's own algorithm), monpoly-verified with -verified (the VeriMon 1 that
MonPoly ships).  A system NAME:ARGS runs NAME with the extra arguments ARGS, so that one binary
can be compared under different flags: --systems 'verimon,verimon:-index none'.  A system
NAME/TAG (also NAME/TAG:ARGS) runs the binary that --bins TAG=PATH names instead, so that two
builds can be compared in one interleaved run: --systems verimon/old,verimon --bins old=PATH.
The first system is the reference of the report's ratios; --systems verimon runs VeriMon alone.

Each run records its wall time, the child's CPU time (user+sys, from wait4) and, for VeriMon, its
peak RSS (VmHWM, which VeriMon prints with -mem).
A log NAME.log is monitored with the signature NAME.sig where there is one, else perf.sig.

A run that exceeds the timeout is recorded as such and not repeated.  A non-zero exit is
classified as `refused` (outside the verified dense fragment), `unmonitorable` (the front end
rejected the formula, or MonPoly does not support an operator in it: TRIGGER, RELEASE, LETPAST)
or `error`; MonPoly is not run on a formula with LETREC, which it cannot parse (recorded as
`unmonitorable`).  MonPoly runs a formula with FRZ with `-nofilteremptytp`, since its filter of
empty time points rejects FRZ.  The verdicts of the systems are compared (a hash of the
output) and disagreements are reported.  Repetitions are interleaved across systems, and
formulas are handed to the workers in the suite's order.  When the projected wall time
exceeds the budget, the remaining formulas run with one repetition; when even that would
exceed it, the remaining formulas are skipped -- the report says so.

Floors: each formula is also charged with the floor of its log and of the predicates it uses,
the CPU time of a formula that reads the same events and outputs nothing (for the predicates
P1..Pk, `(EXISTS fv0, ..., fvn. P1(fv0, ..., fvn) AND NOT (fv0 = fv0)) OR ...`,
`(Pi() AND FALSE)` for a nullary Pi; for none, `FALSE`).  The floor is what
reading the log costs (lexing, skipping the events of other predicates, parsing and
converting the events, building each time point's tables); net = CPU time - floor is what the
formula's operators cost.  The floors run as formulas of their own (--no-floors skips them).

Writes <out>/results.json, <out>/results.csv (the CPU time and peak RSS columns, then the
floor's CPU time and the net CPU time, last) and <out>/report.md.
"""
import argparse, concurrent.futures, csv, hashlib, json, math, os, re, shlex, shutil, statistics, subprocess, sys, tempfile, threading, time

HERE = os.path.dirname(os.path.abspath(__file__))
SYSTEMS = {"verimon": [], "monpoly": [], "monpoly-verified": ["-verified"]}


def read_suite(path):
    """suite.txt: '## family: description' opens a group; 'name | log | formula | note' is an entry."""
    suite, family, seen = [], None, set()
    for ln in open(path, encoding="utf-8"):
        ln = ln.rstrip("\n")
        if ln.startswith("## "):
            family = ln[3:].split(":")[0].strip()
            continue
        if not ln.strip() or ln.lstrip().startswith("#"):
            continue
        parts = [p.strip() for p in ln.split("|")]
        if len(parts) < 3 or family is None:
            sys.exit("suite.txt: bad line: " + ln)
        name, log, formula = parts[:3]
        note = parts[3] if len(parts) > 3 else ""
        if name in seen:
            sys.exit("suite.txt: duplicate name " + name)
        seen.add(name)
        suite.append({"name": name, "family": family, "log": log, "formula": formula, "note": note})
    return suite


def run_once(binary, flags, sig, formula, log, timeout):
    """One monitor run: (status, seconds, output hash or error, CPU seconds, peak RSS in kB).
    The child is waited for with wait4, which gives its own user+sys time (also with several
    workers); VeriMon's peak RSS comes from its -mem output; a timer kills it at the timeout."""
    cmd = [binary] + flags + ["-sig", sig, "-formula", formula, "-log", log]
    with tempfile.TemporaryFile() as fo, tempfile.TemporaryFile() as fe:
        t0 = time.perf_counter()
        p = subprocess.Popen(cmd, stdout=fo, stderr=fe)
        lk, state = threading.Lock(), {"exited": False, "killed": False}

        def kill():
            with lk:
                if not state["exited"]:
                    state["killed"] = True
                    os.kill(p.pid, 9)
        if hasattr(os, "waitid"):
            timer = threading.Timer(timeout, kill)
            timer.start()
            os.waitid(os.P_PID, p.pid, os.WEXITED | os.WNOWAIT)  # exited, not yet reaped: kill is safe
            with lk:
                state["exited"] = True
            timer.cancel()
            _, status, ru = os.wait4(p.pid, 0)
            dt = time.perf_counter() - t0
            p.returncode = os.waitstatus_to_exitcode(status)
            cpu = ru.ru_utime + ru.ru_stime
        else:  # no waitid (e.g. macOS): no CPU time of the child
            try:
                p.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                p.kill()
                p.wait()
                state["killed"] = True
            dt = time.perf_counter() - t0
            cpu = None
        # wait4's ru_maxrss is not usable: the child is started by vfork, so its high-water mark
        # starts at this Python process's own.  VeriMon reports its peak RSS itself (-mem).
        rss = None
        if state["killed"]:
            return "timeout", timeout, None, cpu, rss
        fo.seek(0)
        out = fo.read()
        fe.seek(0)
        errb = fe.read()
        m = re.search(rb"VmHWM:\s*(\d+)", errb)
        if m:
            rss = int(m.group(1))
            errb = re.sub(rb"VmHWM:[^\n]*\n?", b"", errb)
    if p.returncode != 0:
        err = errb.decode("utf-8", "replace") + out.decode("utf-8", "replace")
        if "outside the verified dense fragment" in err or "outside the verified executable fragment" in err:
            return "refused", dt, None, cpu, rss
        if "monitorable" in err.lower() or "not supported" in err.lower():
            return "unmonitorable", dt, None, cpu, rss
        return "error", dt, err.strip().splitlines()[-1][:200] if err.strip() else "exit %d" % p.returncode, cpu, rss
    if b"NOT monitorable" in out[:200] or b"NOT monitorable" in errb[:2000]:
        return "unmonitorable", dt, None, cpu, rss
    return "ok", dt, hashlib.md5(out).hexdigest()[:12], cpu, rss


def read_sig(path):
    """A signature file: one predicate per line, NAME(type, ...)."""
    sig = {}
    for ln in open(path, encoding="utf-8"):
        m = re.match(r"\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)", ln)
        if m:
            sig[m.group(1)] = [t.strip() for t in m.group(2).split(",") if t.strip()]
    return sig


def sig_path(args, log):
    p = os.path.join(args.logs, log + ".sig")  # a log's own signature, else perf.sig
    return p if os.path.exists(p) else os.path.join(args.logs, "perf.sig")


def preds_of(formula, sig):
    """The predicates of the signature that a formula uses (as NAME followed by a parenthesis)."""
    return tuple(sorted({m.group(1) for m in re.finditer(r"([A-Za-z_][A-Za-z0-9_]*)\s*\(", formula)
                         if m.group(1) in sig}))


def floor_formula(preds, sig):
    """A formula that reads the events of preds (their tables are built) and outputs nothing."""
    if not preds:
        return "FALSE"
    parts = []
    for p in preds:
        n = len(sig[p])
        if n == 0:
            parts.append("(%s() AND FALSE)" % p)
        else:
            vs = ", ".join("fv%d" % i for i in range(n))
            parts.append("(EXISTS %s. %s(%s) AND NOT (fv0 = fv0))" % (vs, p, vs))
    return " OR ".join(parts)


def floor_entries(suite, args):
    """The floors the suite's formulas need: (log, predicates) -> entry, and each formula's floor."""
    floors, of = {}, {}
    sigs = {}
    for e in suite:
        if e["log"] not in sigs:
            sigs[e["log"]] = read_sig(sig_path(args, e["log"]))
        sig = sigs[e["log"]]
        for key in [(e["log"], ()), (e["log"], preds_of(e["formula"], sig))]:
            if key not in floors:
                floors[key] = {"name": "floor~%s~%s" % (key[0], "+".join(key[1]) or "none"), "family": "floor",
                               "log": key[0], "formula": floor_formula(key[1], sig),
                               "note": "reads the events of %s and outputs nothing" % (", ".join(key[1]) or "no predicate")}
        of[e["name"]] = floors[(e["log"], preds_of(e["formula"], sig))]["name"]
    return list(floors.values()), of


def base_of(system):
    """A system is NAME or NAME:ARGS, e.g. 'verimon:-index none': NAME's program with the extra
    arguments ARGS (split as by a shell); NAME may carry a tag, NAME/TAG, which runs the binary
    --bins gives for TAG."""
    return system.split(":", 1)[0].split("/", 1)[0]


def tag_of(system):
    head = system.split(":", 1)[0]
    return head.split("/", 1)[1] if "/" in head else None


def binary_for(system, args):
    t = tag_of(system)
    if t is not None:
        return args.bins[t]
    return args.bin if base_of(system) == "verimon" else args.monpoly


def flags_for(system, entry):
    """MonPoly's filter of empty time points rejects FRZ, so a formula with FRZ runs without it."""
    _, _, extra = system.partition(":")
    name = base_of(system)
    flags = list(SYSTEMS[name]) + shlex.split(extra)
    if name == "verimon":
        flags.append("-mem")
    if name.startswith("monpoly") and "FRZ" in entry["formula"]:
        flags.append("-nofilteremptytp")
    return flags


def run_formula(entry, args, systems, reps_for):
    """All systems and repetitions of one formula, interleaved."""
    sig = sig_path(args, entry["log"])
    log = os.path.join(args.logs, entry["log"] + ".log")
    formula = os.path.join(args.out, "mfotl", entry["name"] + ".mfotl")
    res = {s: {"times": [], "cpus": [], "rsss": [], "status": None, "hash": None, "detail": None} for s in systems}
    reps = reps_for()
    for r in range(reps):
        for s in systems:
            if r > 0 and res[s]["status"] != "ok":
                continue
            if base_of(s).startswith("monpoly") and "LETREC" in entry["formula"]:
                res[s]["status"] = "unmonitorable"  # not in MonPoly's grammar
                continue
            binary = binary_for(s, args)
            st, dt, h, cpu, rss = run_once(binary, flags_for(s, entry), sig, formula, log, args.timeout)
            if st == "ok":
                res[s]["times"].append(dt)
                if cpu is not None:
                    res[s]["cpus"].append(cpu)
                if rss is not None:
                    res[s]["rsss"].append(rss)
                res[s]["status"] = "ok"
                res[s]["hash"] = h
            else:
                res[s]["status"] = st
                res[s]["detail"] = h if st == "error" else None
                if st == "timeout":
                    res[s]["times"].append(dt)
    return res


def geomean(xs):
    xs = [x for x in xs if x > 0]
    return math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else float("nan")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bin", default=os.path.join(HERE, "..", "..", "_build", "default", "src", "verimon.exe"),
                    help="the verimon binary")
    ap.add_argument("--bins", default="",
                    help="TAG=PATH,...: the binary of the systems NAME/TAG (e.g. verimon/old)")
    ap.add_argument("--monpoly", default=os.environ.get("MONPOLY") or shutil.which("monpoly"),
                    help="an external MonPoly binary, for the systems monpoly and monpoly-verified")
    ap.add_argument("--logs", default=os.path.join(HERE, "logs"))
    ap.add_argument("--suite", default=os.path.join(HERE, "suite.txt"))
    ap.add_argument("--out", default=os.path.join(HERE, "results"))
    ap.add_argument("--reps", type=int, default=3)
    ap.add_argument("--timeout", type=float, default=5.0)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--budget", type=float, default=1800.0, help="wall-clock budget in seconds")
    ap.add_argument("--systems", default="monpoly,verimon")
    ap.add_argument("--families", default="", help="comma-separated subset of families")
    ap.add_argument("--names", default="", help="comma-separated subset of formula names")
    ap.add_argument("--no-floors", action="store_true", help="do not run the floors (no net times)")
    args = ap.parse_args()
    args.reps = max(1, min(3, args.reps))
    systems = args.systems.split(",")
    args.bins = dict(b.split("=", 1) for b in args.bins.split(",") if b)
    for s in systems:
        if base_of(s) not in SYSTEMS:
            sys.exit("unknown system %s (known: %s, each optionally with /TAG and :ARGS)" % (s, ", ".join(SYSTEMS)))
        t = tag_of(s)
        if t is not None and not (t in args.bins and os.path.exists(args.bins[t])):
            sys.exit("system %s: no binary for the tag %s (pass --bins %s=PATH)" % (s, t, t))
    if len(set(systems)) < len(systems):
        sys.exit("a system is listed twice")
    if not os.path.exists(args.bin):
        sys.exit("no verimon binary at %s: run `dune build` first, or pass --bin" % args.bin)
    if any(base_of(s).startswith("monpoly") and tag_of(s) is None for s in systems) and not (args.monpoly and os.path.exists(args.monpoly)):
        sys.exit("no MonPoly binary: install MonPoly (https://bitbucket.org/jshs/monpoly) and pass "
                 "--monpoly PATH or set $MONPOLY, or run --systems verimon")
    suite = read_suite(args.suite)
    if args.families:
        fams = set(args.families.split(","))
        suite = [e for e in suite if e["family"] in fams]
    if args.names:
        names = set(args.names.split(","))
        suite = [e for e in suite if e["name"] in names]
    if not os.path.exists(os.path.join(args.logs, "perf.sig")):
        sys.exit("no logs: run gen_logs.py first")
    floors, floor_of = ([], {}) if args.no_floors else floor_entries(suite, args)
    os.makedirs(os.path.join(args.out, "mfotl"), exist_ok=True)
    for e in floors + suite:
        with open(os.path.join(args.out, "mfotl", e["name"] + ".mfotl"), "w") as f:
            f.write(e["formula"] + "\n")

    t_start = time.perf_counter()
    lock = threading.Lock()
    state = {"done": 0, "spent": 0.0, "reduced": 0, "skipped": 0}
    n = len(floors) + len(suite)
    worst_per_formula = len(systems) * args.timeout  # what one repetition can cost at most

    def reps_for():
        # projected time for the rest at the average cost so far, over the workers
        with lock:
            elapsed = time.perf_counter() - t_start
            remaining = n - state["done"]
            if state["done"] < 10:  # no data yet: assume the target of about a second per run
                avg = len(systems) * 1.0
            else:
                avg = state["spent"] / state["done"]
            if elapsed + remaining * avg * args.reps / args.jobs <= args.budget:
                return args.reps
            state["reduced"] += 1
            if elapsed + remaining * avg / args.jobs <= args.budget:
                return 1
            return 0

    results = {}

    def work(entry):
        reps = reps_for()
        if reps == 0:
            with lock:
                state["skipped"] += 1
                state["done"] += 1
            return entry["name"], None
        t0 = time.perf_counter()
        r = run_formula(entry, args, systems, lambda: reps)
        with lock:
            state["done"] += 1
            state["spent"] += (time.perf_counter() - t0) / reps
            d = state["done"]
        if d % 20 == 0 or d == n:
            print("%d/%d formulas, %.0f s" % (d, n, time.perf_counter() - t_start), flush=True)
        return entry["name"], r

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as ex:
        for name, r in ex.map(work, floors + suite):
            if r is not None:
                results[name] = r
    wall = time.perf_counter() - t_start

    # ---- results.json / results.csv
    out = {"args": vars(args), "wall_seconds": wall, "systems": systems, "reduced_reps": state["reduced"],
           "skipped": state["skipped"], "results": {}, "floors": {}}
    rows = []

    def summary(r, s):
        return {"status": r[s]["status"], "min": min(r[s]["times"]) if r[s]["times"] else None,
                "times": r[s]["times"], "hash": r[s]["hash"], "detail": r[s]["detail"],
                "cpu": min(r[s]["cpus"]) if r[s]["cpus"] else None, "cpus": r[s]["cpus"],
                "rss_kb": max((x for x in r[s]["rsss"] if x is not None), default=None), "rsss_kb": r[s]["rsss"]}
    for e in floors:
        r = results.get(e["name"])
        if r is not None:
            out["floors"][e["name"]] = dict({"log": e["log"], "formula": e["formula"]},
                                            **{s: summary(r, s) for s in systems})
    for e in suite:
        r = results.get(e["name"])
        if r is None:
            continue
        rec = {"family": e["family"], "log": e["log"], "formula": e["formula"], "note": e["note"],
               "floor": floor_of.get(e["name"])}
        fl = out["floors"].get(rec["floor"])
        for s in systems:
            rec[s] = summary(r, s)
            fc = fl[s]["cpu"] if fl and fl[s]["status"] == "ok" else None
            rec[s]["floor_cpu"] = fc
            rec[s]["net_cpu"] = rec[s]["cpu"] - fc if rec[s]["cpu"] is not None and fc is not None else None
        hs = {r[s]["hash"] for s in systems if r[s]["status"] == "ok"}
        rec["agree"] = len(hs) <= 1
        out["results"][e["name"]] = rec
        row = [e["name"], e["family"], e["log"], e["formula"]]
        for s in systems:
            row += [rec[s]["status"], "%.3f" % rec[s]["min"] if rec[s]["min"] is not None else ""]
        row.append("yes" if rec["agree"] else "NO")
        for s in systems:
            row += ["%.3f" % rec[s]["cpu"] if rec[s]["cpu"] is not None else "",
                    rec[s]["rss_kb"] if rec[s]["rss_kb"] is not None else ""]
        for s in systems:
            row += ["%.3f" % rec[s]["floor_cpu"] if rec[s]["floor_cpu"] is not None else "",
                    "%.3f" % rec[s]["net_cpu"] if rec[s]["net_cpu"] is not None else ""]
        rows.append(row)
    json.dump(out, open(os.path.join(args.out, "results.json"), "w"), indent=1)
    with open(os.path.join(args.out, "results.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["name", "family", "log", "formula"] + sum([[s + "_status", s + "_min_s"] for s in systems], []) + ["agree"]
                   + sum([[s + "_cpu_s", s + "_rss_kb"] for s in systems], [])
                   + sum([[s + "_floor_cpu_s", s + "_net_cpu_s"] for s in systems], []))
        w.writerows(rows)
    write_report(out, suite, systems, args, os.path.join(args.out, "report.md"))
    print("wall %.0f s; report in %s" % (wall, os.path.join(args.out, "report.md")))


NET_MIN = 0.05  # net CPU seconds below which a net time is mostly noise


def write_floors(L, out, systems):
    """The floors, how much of each formula's CPU time they are, and the net times."""
    R, F = out["results"], out["floors"]
    ref, sysx = systems[0], systems[1:]
    L.append("## Floors and net times\n")
    L.append("A formula's floor is the CPU time of a formula that reads the same log and the events of the "
             "same predicates and outputs nothing; net = CPU time - floor is what its operators cost "
             "(net times below %.2f s are mostly noise).\n" % NET_MIN)
    L.append("| floor | formula | " + " | ".join("%s CPU s" % x for x in systems) + " | formulas |")
    L.append("|---|---|" + "---|" * len(systems) + "---|")
    uses = {}
    for r in R.values():
        uses[r.get("floor")] = uses.get(r.get("floor"), 0) + 1
    for n, f in sorted(F.items()):
        L.append("| %s | `%s` | %s | %d |" % (n, f["formula"], " | ".join(
            ("%.3f" % f[x]["cpu"]) if f[x]["status"] == "ok" and f[x]["cpu"] is not None else f[x]["status"]
            for x in systems), uses.get(n, 0)))
    L.append("")
    for x in systems:
        sh = [r[x]["floor_cpu"] / r[x]["cpu"] for r in R.values()
              if r[x]["status"] == "ok" and r[x].get("floor_cpu") is not None and r[x]["cpu"]]
        if sh:
            L.append("%s: the floor is a median %.0f%% of a formula's CPU time; more than half on %d of %d "
                     "formulas, more than 80%% on %d; the net time is at least %.2f s on %d.\n" % (
                         x, 100 * statistics.median(sh), sum(1 for v in sh if v > 0.5), len(sh),
                         sum(1 for v in sh if v > 0.8), NET_MIN,
                         sum(1 for r in R.values() if (r[x].get("net_cpu") or 0) >= NET_MIN)))
    for x in sysx:
        both = [r for r in R.values() if (r[x].get("net_cpu") or 0) >= NET_MIN and (r[ref].get("net_cpu") or 0) >= NET_MIN]
        fl = [F[n][x]["cpu"] / F[n][ref]["cpu"] for n in F
              if F[n][x]["status"] == "ok" and F[n][ref]["status"] == "ok" and F[n][x]["cpu"] and F[n][ref]["cpu"]]
        if both:
            rat = [r[x]["net_cpu"] / r[ref]["net_cpu"] for r in both]
            L.append("%s/%s: geometric mean of the net CPU times %.2f over the %d formulas with a net time of at "
                     "least %.2f s for both (median %.2f); of the floors, %s.\n" % (
                         x, ref, geomean(rat), len(rat), NET_MIN, statistics.median(rat),
                         "%.2f" % geomean(fl) if fl else "-"))


def write_report(out, suite, systems, args, path):
    R = out["results"]
    ref, sysx = systems[0], systems[1:]
    L = []
    L.append("# Performance suite: %s\n" % " vs ".join(systems))
    L.append("%d formulas, %d families; %d repetitions (best of), timeout %.0f s per run, %d workers; "
             "wall time %.0f s (budget %.0f s).%s%s\n" % (
                 len(R), len({e["family"] for e in suite}), args.reps, args.timeout, args.jobs,
                 out["wall_seconds"], args.budget,
                 " %d formulas ran with one repetition to stay within the budget." % out["reduced_reps"] if out["reduced_reps"] else "",
                 " %d formulas were skipped to stay within the budget." % out["skipped"] if out["skipped"] else ""))
    if out.get("floors"):
        write_floors(L, out, systems)
    for s in sysx:
        # overall
        both = [(n, r) for n, r in R.items() if r[ref]["status"] == "ok" and r[s]["status"] == "ok"]
        ratios = [r[s]["min"] / r[ref]["min"] for _, r in both]
        L.append("## %s against %s\n" % (s, ref))
        counts = {}
        for r in R.values():
            counts[r[s]["status"]] = counts.get(r[s]["status"], 0) + 1
        rcounts = {}
        for r in R.values():
            rcounts[r[ref]["status"]] = rcounts.get(r[ref]["status"], 0) + 1
        L.append("| | %s | %s |\n|---|---|---|" % (ref, s))
        for st in ["ok", "timeout", "refused", "unmonitorable", "error"]:
            L.append("| %s | %d | %d |" % (st, rcounts.get(st, 0), counts.get(st, 0)))
        L.append("")
        if ratios:
            L.append("Over the %d formulas both finish: geometric mean of %s/%s = **%.2f**, median %.2f, "
                     "%d where %s is faster, %d within 10%%, %d where %s is more than 2x slower, "
                     "%d more than 4x slower.\n" % (
                         len(ratios), s, ref, geomean(ratios), statistics.median(ratios),
                         sum(1 for x in ratios if x < 1), s, sum(1 for x in ratios if 0.9 <= x <= 1.1),
                         sum(1 for x in ratios if x > 2), s, sum(1 for x in ratios if x > 4)))
        cpu = [r[s]["cpu"] / r[ref]["cpu"] for _, r in both if r[s]["cpu"] and r[ref]["cpu"]]
        rss = [r[s]["rss_kb"] / r[ref]["rss_kb"] for _, r in both if r[s]["rss_kb"] and r[ref]["rss_kb"]]
        if cpu:
            L.append("CPU time (user+sys, best of): geometric mean of %s/%s = **%.2f**, median %.2f." % (
                s, ref, geomean(cpu), statistics.median(cpu)))
        if rss:
            L.append("Peak RSS: geometric mean of %s/%s = **%.2f**, median %.2f, %d formulas where %s needs "
                     "more than 2x the memory.\n" % (
                         s, ref, geomean(rss), statistics.median(rss), sum(1 for x in rss if x > 2), s))
        else:
            L.append("Peak RSS: n/a (only VeriMon reports its peak RSS, and only on Linux).\n")
        dis = [n for n, r in both if not r["agree"]]
        L.append("Verdict disagreements: %s\n" % (", ".join(dis) if dis else "none"))
        # per family
        L.append("### By family\n")
        L.append("| family | n | both ok | geomean %s/%s | min | max | CPU | RSS | %s timeouts | %s timeouts | refused |" % (s, ref, ref, s))
        L.append("|---|---|---|---|---|---|---|---|---|---|---|")
        fams = []
        for e in suite:
            if e["family"] not in fams:
                fams.append(e["family"])
        for fam in fams:
            rs = [r for n, r in R.items() if r["family"] == fam]
            if not rs:
                continue
            ok2 = [r for r in rs if r[ref]["status"] == "ok" and r[s]["status"] == "ok"]
            rat = [r[s]["min"] / r[ref]["min"] for r in ok2]
            crat = [r[s]["cpu"] / r[ref]["cpu"] for r in ok2 if r[s]["cpu"] and r[ref]["cpu"]]
            mrat = [r[s]["rss_kb"] / r[ref]["rss_kb"] for r in ok2 if r[s]["rss_kb"] and r[ref]["rss_kb"]]
            L.append("| %s | %d | %d | %s | %s | %s | %s | %s | %d | %d | %d |" % (
                fam, len(rs), len(rat), "%.2f" % geomean(rat) if rat else "-",
                "%.2f" % min(rat) if rat else "-", "%.2f" % max(rat) if rat else "-",
                "%.2f" % geomean(crat) if crat else "-", "%.2f" % geomean(mrat) if mrat else "-",
                sum(1 for r in rs if r[ref]["status"] == "timeout"),
                sum(1 for r in rs if r[s]["status"] == "timeout"),
                sum(1 for r in rs if r[s]["status"] == "refused")))
        L.append("")
        # extremes
        srt = sorted(both, key=lambda nr: nr[1][s]["min"] / nr[1][ref]["min"])
        for title, sel in [("Where %s is slowest relative to %s" % (s, ref), list(reversed(srt))[:15]),
                           ("Where %s is fastest relative to %s" % (s, ref), srt[:10])]:
            L.append("### %s\n" % title)
            L.append("| name | log | formula | %s s | %s s | ratio |\n|---|---|---|---|---|---|" % (ref, s))
            for n, r in sel:
                L.append("| %s | %s | `%s` | %.2f | %.2f | %.2f |" % (
                    n, r["log"], r["formula"], r[ref]["min"], r[s]["min"], r[s]["min"] / r[ref]["min"]))
            L.append("")
        # timeouts / refused / errors
        odd = [(n, r) for n, r in R.items() if r[s]["status"] != "ok" or r[ref]["status"] != "ok"]
        if odd:
            L.append("### Timeouts, refusals and errors\n")
            L.append("| name | log | formula | %s | %s |\n|---|---|---|---|---|" % (ref, s))
            for n, r in odd:
                def cell(x):
                    return ("%.2f s" % x["min"]) if x["status"] == "ok" else (x["status"] + (": " + x["detail"] if x["detail"] else ""))
                L.append("| %s | %s | `%s` | %s | %s |" % (n, r["log"], r["formula"], cell(r[ref]), cell(r[s])))
            L.append("")
    # full table
    L.append("## All formulas\n")
    L.append("Per system: the wall time and the CPU time (user+sys), the best of the repetitions, the net "
             "CPU time (CPU time - floor) and the peak RSS, the largest; ratio is that of the wall times.\n")
    L.append("| name | log | formula | " + " | ".join("%s s | %s CPU s | %s net s | %s MB" % (s, s, s, s) for s in systems) + " | ratio | agree | why |")
    L.append("|---|---|---|" + "---|" * (4 * len(systems)) + "---|---|---|")
    for e in suite:
        r = R.get(e["name"])
        if r is None:
            continue
        cells = []
        for s in systems:
            x = r[s]
            if x["status"] == "ok":
                cells += ["%.2f" % x["min"], "%.2f" % x["cpu"] if x.get("cpu") is not None else "-",
                          "%.2f" % x["net_cpu"] if x.get("net_cpu") is not None else "-",
                          "%.0f" % (x["rss_kb"] / 1024) if x.get("rss_kb") is not None else "-"]
            else:
                cells += [x["status"], "-", "-", "-"]
        ratio = ("%.2f" % (r[sysx[0]]["min"] / r[ref]["min"])) if sysx and r[ref]["status"] == "ok" and r[sysx[0]]["status"] == "ok" else "-"
        L.append("| %s | %s | `%s` | %s | %s | %s | %s |" % (e["name"], e["log"], e["formula"], " | ".join(cells), ratio, "yes" if r["agree"] else "NO", e["note"]))
    open(path, "w").write("\n".join(L) + "\n")


if __name__ == "__main__":
    main()
