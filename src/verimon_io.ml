(* What the driver of verimon (verimon.ml) does around the generated code: reading the log in
   chunks, locating the errors in it by line and column, and the run-time settings. *)

(* Lines and columns.  The generated log parser reports byte offsets: of the first token of an
   item (its '@' or '>') and of an error.  The offsets of errors are at least the pending offset
   of the lexer, so only the chunks from there on are kept, with the line and the beginning of the
   line at their start.  The first token of the current item may lie before that; it is the mark,
   whose line and beginning of line are recorded when its chunk is scanned.  So the memory kept
   does not grow with the size of an item.  "\n", "\r" and "\r\n" are each one line break, also in
   quoted strings. *)

type chunk = {
  c_off: int;           (* the offset of the chunk *)
  c_line: int;          (* the line at its start *)
  c_bol: int;           (* the offset of the beginning of that line *)
  c_cr: bool;           (* whether the preceding byte is '\r' *)
  c_text: string;
}

type lines = {
  fname: string;
  mutable chunks: chunk list;   (* the chunks kept, the last one first *)
  mutable mark: int;            (* the offset of the current item's first token, or -1 *)
  mutable mark_pos: (int * int) option;   (* its line and beginning of line, once known *)
}

(* The line, the beginning of the line, and whether the last byte is '\r', after bytes [i] to
   [j - 1] of a chunk, from those before byte [i]. *)
let scan_range c i j (line, bol, cr) =
  let s = c.c_text and off = c.c_off in
  let rec go k line bol cr =
    if k >= j then (line, bol, cr)
    else
      let ch = String.unsafe_get s k in
      if ch > '\r' then go (k + 1) line bol false
      else if ch = '\n' then go (k + 1) (if cr then line else line + 1) (off + k + 1) false
      else if ch = '\r' then go (k + 1) (line + 1) (off + k + 1) true
      else go (k + 1) line bol false in
  go i line bol cr

let scan c upto = scan_range c 0 upto (c.c_line, c.c_bol, c.c_cr)

let init_lines fname = { fname; chunks = []; mark = -1; mark_pos = None }

let in_chunk c off = c.c_off <= off && off < c.c_off + String.length c.c_text

(* The state after chunk [c], recording that at the mark if it lies in [c]. *)
let scan_chunk ln c =
  let len = String.length c.c_text in
  if ln.mark_pos = None && in_chunk c ln.mark then begin
    let m = ln.mark - c.c_off in
    let (line, bol, cr) = scan c m in
    ln.mark_pos <- Some (line, bol);
    scan_range c m len (line, bol, cr)
  end else scan c len

let push_chunk ln s =
  let c = match ln.chunks with
    | [] -> { c_off = 0; c_line = 1; c_bol = 0; c_cr = false; c_text = s }
    | c :: _ ->
        let (line, bol, cr) = scan_chunk ln c in
        { c_off = c.c_off + String.length c.c_text; c_line = line; c_bol = bol; c_cr = cr; c_text = s } in
  ln.chunks <- c :: ln.chunks

let chunk_position ln off =
  let rec find = function
    | c :: r when c.c_off > off && r <> [] -> find r
    | c :: _ -> let (line, bol, _) = scan c (max 0 (min (off - c.c_off) (String.length c.c_text))) in (line, bol)
    | [] -> (1, 0) in
  find ln.chunks

(* Sets the mark.  Its position is recorded when its chunk is scanned, which for the last chunk
   is when the next one is pushed, and at once for an earlier one. *)
let set_mark ln off =
  if off <> ln.mark then begin
    ln.mark <- off;
    ln.mark_pos <- None;
    match ln.chunks with
    | c :: _ when in_chunk c off -> ()
    | _ -> ln.mark_pos <- Some (chunk_position ln off)
  end

(* Forgets the chunks that end before [off], except the last one. *)
let forget ln off =
  match ln.chunks with
  | [] | [_] -> ()
  | chunks ->
      let rec keep acc = function
        | c :: (_ :: _ as r) when c.c_off > off -> keep (c :: acc) r
        | c :: _ -> List.rev_append acc [c]
        | [] -> List.rev acc in
      ln.chunks <- keep [] chunks

let position ln off =
  let (line, bol) = match ln.mark_pos with
    | Some lb when off = ln.mark -> lb
    | _ -> chunk_position ln off in
  Lexing.{ pos_fname = ln.fname; pos_lnum = line; pos_bol = bol; pos_cnum = off }

(* "file:line:column", the column counted from 1. *)
let string_of_position p = Lexing.(
  Printf.sprintf "%s:%d:%d" p.pos_fname p.pos_lnum (p.pos_cnum - p.pos_bol + 1))

let int_of_z z = if Z.fits_int z then Z.to_int z else max_int

(* A reader of the input in chunks of [size] bytes. *)
let channel_reader ~size ic =
  let buf = Bytes.create size in
  fun () ->
    let n = input ic buf 0 size in
    if n = 0 then None else Some (Bytes.sub_string buf 0 n)

(* The minor heap size in words the monitor runs with unless -gc_minor_heap says otherwise.
   Most of what the monitor allocates dies before the next time point, but with OCaml's default
   256k-word nursery some of it is promoted first and collected by the major GC.  Under OCaml 4,
   768k words is where instruction counts (fewer promotions with a larger nursery) and wall clock
   (a nursery that does not fit the cache costs more than the collections it saves; 4M words is a
   third slower) meet.  OCaml 5's runtime does not have that cost: on the performance suite, 4M
   words is the fastest of 768k, 2M, 4M and 8M words (6% faster than 768k on the runs over 1.5 s,
   the same on the short ones), and 8M words is slower again. *)
let default_minor_heap = if Sys.ocaml_release.major >= 5 then 4194304 else 786432

(* The peak resident set size of the process (VmHWM in /proc/self/status), for -mem, as
   "VmHWM: <n> kB"; the empty string where there is no such file. *)
let mem_max () =
  let prefix = "VmHWM:" in
  match open_in "/proc/self/status" with
  | exception Sys_error _ -> ""
  | ic ->
      let rec find () =
        match input_line ic with
        | exception End_of_file -> ""
        | l when String.length l > String.length prefix
                 && String.sub l 0 (String.length prefix) = prefix ->
            let digits = String.to_seq l |> Seq.filter (fun c -> c >= '0' && c <= '9') in
            "VmHWM: " ^ String.of_seq digits ^ " kB"
        | _ -> find () in
      Fun.protect ~finally:(fun () -> close_in_noerr ic) find
