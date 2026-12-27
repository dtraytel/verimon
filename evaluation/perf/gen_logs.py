#!/usr/bin/env python3
"""Synthetic logs for the performance suite (see README.md).

Every log but the graph logs has one signature, perf.sig:  A(int,int)  B(int,int)  C(int)
D(int,int,int).  The graph logs (GRAPHS, for LETREC and the cyclic joins) have e(int,int), in <name>.sig.
Each log is a point in a small design space: the number of time points, how many time points
share a timestamp (burstiness), how many events of each predicate a time point carries (rate)
and the range the values are drawn from (domain, which sets the selectivity of joins and the
number of groups of an aggregation).  Values are uniform, so the logs are memoryless; the
temporal operators see a stationary stream and the trends across a family are the operators'.

usage: gen_logs.py [OUTDIR]        (default: logs/)
"""
import os, random, sys

LOGS = {
    #  name       tps    tps/ts  nA  nB  nC  nD  domain
    "base":     (6000,    1,    40, 40, 10, 10,  200),
    "dom50":    (6000,    1,    40, 40, 10, 10,   50),
    "dom1000":  (6000,    1,    40, 40, 10, 10, 1000),
    "rate10":   (6000,    1,    10, 10,  3,  3,  200),
    "rate20":   (6000,    1,    20, 20,  5,  5,  200),
    "rate80":   (6000,    1,    80, 80, 20, 20,  200),
    "burst":   (12000,   60,    20, 20,  5,  5,  200),
    "long":    (30000,    1,     8,  8,  4,  4,  200),
    # short prefixes of base's shape, for the formulas whose cost grows faster than the log (FRZ)
    "tp250":     (250,    1,    40, 40, 10, 10,  200),
    "tp500":     (500,    1,    40, 40, 10, 10,  200),
    "tp1000":   (1000,    1,    40, 40, 10, 10,  200),
    # a large domain, for windows whose contents change slowly or fast (the state group)
    "slow":     (1500,    1,    10,  2,  1,  0, 10000),
    "mid":       (600,    1,   100,  5,  5,  0, 10000),
    "fast":      (400,    1,   300, 300, 30, 0, 10000),
}

# logs whose B, C and D values are shifted out of A's range (by the domain), so that a guard
# B(..) or C(..) joined with a window over A finds no partner: the cost of the join is then the
# cost of probing the window
MISS = {
    #  name       tps    tps/ts  nA  nB  nC  nD  domain
    "miss":     (1000,    1,    40, 40, 10, 10,  200),
}

# logs whose number of A tuples varies from one time point to the next (the state group): it is taken
# from the list in turn, or drawn from it where the kind is "draw"
VARY = {
    #  name       tps   kind    nA          nB  nC  domain
    "alt":      (600,  "turn", (0, 400),    2,  1, 10000),
    "altidle":  (600,  "turn", (0, 400),    0,  1, 10000),
    "jitter":  (3000,  "draw", (20, 40),    2,  1, 10000),
    # nearly all of A's 9409 possible tuples come again and again
    "satur":   (1500,  "turn", (300,),      2,  1,    97),
}

# a log with few big groups (the aggstate group): the first columns of A and B and C's value are below
# the number of groups, the second columns are drawn from the domain
FEW = {
    #  name       tps    nA  nB  nC  groups   domain
    "fewb":     (1500,   10,  2,  1,     4,  1000000),
}

SIG = "A(int,int)\nB(int,int)\nC(int)\nD(int,int,int)\n"

# graph logs over e(int,int) for the LETREC group, each with its own signature <name>.sig:
# a chain of n edges 0->1->..->n at one time point, a random graph of m distinct edges over n
# nodes at one time point, a chain of n edges with m disjoint edges beside it at one time point,
# a graph that grows by k random edges over n nodes per time point, and a chain that grows by
# the edge t->t+1 at time point t; for the cyclic joins, m distinct edges over n nodes per time
# point, whose ends are uniform or skewed (node i with weight 1/(i+1))
GRAPHS = {
    #  name          kind     n    m/k  tps
    "chain100":   ("chain",  100,   0,    1),
    "chain200":   ("chain",  200,   0,    1),
    "chain400":   ("chain",  400,   0,    1),
    "chain4000":  ("chain", 4000,   0,    1),
    "rand200":    ("random", 200, 300,    1),
    "iso100k":    ("iso",    100, 100000, 1),
    "grow":       ("grow",   600,   3,  200),
    "gchain400":  ("gchain", 400,   1,  400),
    "uni2000":    ("uniform", 400, 2000, 20),
    "skew2000":   ("skewed",  400, 2000, 20),
}
GSIG = "e(int,int)\n"


def write_log(path, tps, per_ts, nA, nB, nC, nD, dom, shift=0):
    rnd = random.Random(hash((tps, per_ts, nA, nB, nC, nD, dom)) & 0xffffffff)
    r = rnd.randrange
    with open(path, "w") as f:
        for tp in range(tps):
            ts = tp // per_ts
            parts = ["@%d" % ts]
            parts += ["A(%d,%d)" % (r(dom), r(dom)) for _ in range(nA)]
            parts += ["B(%d,%d)" % (shift + r(dom), shift + r(dom)) for _ in range(nB)]
            parts += ["C(%d)" % (shift + r(dom)) for _ in range(nC)]
            parts += ["D(%d,%d,%d)" % (shift + r(dom), shift + r(dom), shift + r(dom)) for _ in range(nD)]
            f.write(" ".join(parts) + "\n")


def write_vary(path, tps, kind, nA, nB, nC, dom):
    rnd = random.Random("%s-%s-%d-%d" % (kind, nA, nB, dom))
    r = rnd.randrange
    with open(path, "w") as f:
        for tp in range(tps):
            n = rnd.choice(nA) if kind == "draw" else nA[tp % len(nA)]
            f.write(" ".join(["@%d" % tp] + ["A(%d,%d)" % (r(dom), r(dom)) for _ in range(n)] +
                             ["B(%d,%d)" % (r(dom), r(dom)) for _ in range(nB)] +
                             ["C(%d)" % r(dom) for _ in range(nC)]) + "\n")


def write_few(path, tps, nA, nB, nC, groups, dom):
    rnd = random.Random("few-%d-%d-%d-%d-%d-%d" % (tps, nA, nB, nC, groups, dom))
    r = rnd.randrange
    with open(path, "w") as f:
        for tp in range(tps):
            f.write(" ".join(["@%d" % tp] + ["A(%d,%d)" % (r(groups), r(dom)) for _ in range(nA)] +
                             ["B(%d,%d)" % (r(groups), r(dom)) for _ in range(nB)] +
                             ["C(%d)" % r(groups) for _ in range(nC)]) + "\n")


def write_graph(path, kind, n, m, tps):
    rnd = random.Random("%s-%d-%d-%d" % (kind, n, m, tps))
    with open(path, "w") as f:
        if kind == "chain":
            f.write("@0 " + " ".join("e(%d,%d)" % (i, i + 1) for i in range(n)) + "\n")
        elif kind == "iso":
            f.write("@0 " + " ".join("e(%d,%d)" % (i, i + 1) for i in range(n)) + " " +
                    " ".join("e(%d,%d)" % (n + 1 + 2 * i, n + 2 + 2 * i) for i in range(m)) + "\n")
        elif kind == "random":
            edges = set()
            while len(edges) < m:
                edges.add((rnd.randrange(n), rnd.randrange(n)))
            f.write("@0 " + " ".join("e(%d,%d)" % ed for ed in sorted(edges)) + "\n")
        elif kind in ("uniform", "skewed"):
            weights = [1 / (i + 1) if kind == "skewed" else 1 for i in range(n)]
            for tp in range(tps):
                edges = set()
                while len(edges) < m:
                    edges.add(tuple(rnd.choices(range(n), weights, k=2)))
                f.write("@%d " % tp + " ".join("e(%d,%d)" % ed for ed in sorted(edges)) + "\n")
        elif kind == "gchain":
            for tp in range(tps):
                f.write("@%d e(%d,%d)\n" % (tp, tp, tp + 1))
        else:
            for tp in range(tps):
                f.write("@%d " % tp + " ".join("e(%d,%d)" % (rnd.randrange(n), rnd.randrange(n))
                                                for _ in range(m)) + "\n")


if __name__ == "__main__":
    out = sys.argv[1] if len(sys.argv) > 1 else "logs"
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, "perf.sig"), "w") as f:
        f.write(SIG)
    for name, params, shift in [(n, p, 0) for n, p in LOGS.items()] + \
            [(n, p, p[-1]) for n, p in MISS.items()]:
        path = os.path.join(out, name + ".log")
        if os.path.exists(path):
            continue
        write_log(path, *params, shift=shift)
        print("wrote", path, "%.1f MB" % (os.path.getsize(path) / 1e6), flush=True)
    for name, params in VARY.items():
        path = os.path.join(out, name + ".log")
        if os.path.exists(path):
            continue
        write_vary(path, *params)
        print("wrote", path, "%.1f MB" % (os.path.getsize(path) / 1e6), flush=True)
    for name, params in FEW.items():
        path = os.path.join(out, name + ".log")
        if os.path.exists(path):
            continue
        write_few(path, *params)
        print("wrote", path, "%.1f MB" % (os.path.getsize(path) / 1e6), flush=True)
    for name, params in GRAPHS.items():
        with open(os.path.join(out, name + ".sig"), "w") as f:
            f.write(GSIG)
        path = os.path.join(out, name + ".log")
        if os.path.exists(path):
            continue
        write_graph(path, *params)
        print("wrote", path, "%.1f MB" % (os.path.getsize(path) / 1e6), flush=True)
