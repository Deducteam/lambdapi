module S = Stdlib.String
include S

let to_list : string -> char list =
 fun s ->
  let l = ref [] in
  S.iter (fun c -> l := c :: !l) s;
  List.rev !l

let of_list : char list -> string =
 fun l ->
  let b = Buffer.create 37 in
  List.iter (Buffer.add_char b) l;
  Buffer.contents b

let is_substring : string -> string -> bool =
 fun e s ->
  let len_e = S.length e in
  let len_s = S.length s in
  let rec is_sub i =
    if len_s - i < len_e then false
    else if S.sub s i len_e = e then true
    else is_sub (i + 1)
  in
  is_sub 0

let is_prefix : string -> string -> bool =
 fun p s ->
  let len_p = S.length p in
  let len_s = S.length s in
  len_p <= len_s && S.sub s 0 len_p = p

let remove_prefix (prefix:string) (s:string): string =
  if is_prefix prefix s then
    let len_p = S.length prefix in
    S.sub s len_p (S.length s - len_p)
  else s

let _ =
  assert (remove_prefix "" "a" = "a");
  assert (remove_prefix "a" "ba" = "ba");
  assert (remove_prefix "a" "ab" = "b")

let for_all : (char -> bool) -> string -> bool =
 fun p s ->
  let len_s = S.length s in
  let rec for_all i = i >= len_s || (p (S.get s i) && for_all (i + 1)) in
  for_all 0

(* Taken from string.ml in OCaml 4.14.1. *)
module B = Bytes
let bos = B.unsafe_of_string
let get_utf_8_uchar s i = B.get_utf_8_uchar (bos s) i
let is_valid_utf_8 s = B.is_valid_utf_8 (bos s)

(* [string_of_file f] puts the contents of file [f] in a string. *)
let string_of_file f =
  let ic = open_in f in
  let n = in_channel_length ic in
  let s = B.create n in
  really_input ic s 0 n;
  close_in ic;
  B.to_string s

let is_string_literal (s:string): bool =
  let n = S.length s in n >= 2 && S.get s 0 = '"' && S.get s (n-1) = '"'

let add_quotes (n:string): string = "\""^n^"\""

let remove_quotes (n:string): string = S.sub n 1 (S.length n - 2)

let _ =
  let f s = remove_quotes (add_quotes s) = s in
  assert (f "");
  assert (f "ab")

(** [split_first c s] returns [Some(s1,s2)] such that [s=s1^c^s2] and [c] does
    not occur in [s1], and [None] otherwise. *)
let split_first c s =
  let n = S.length s in
  let i = ref 0 in
  while !i < n && S.get s !i != c do incr i done;
  let i = !i in
  if i = n then None
  else Some (S.sub s 0 i, S.sub s (i + 1) (n - i - 1))

let _ = assert (split_first ':' "ab:cd" = Some("ab","cd"))
let _ = assert (split_first ':' ":cd" = Some("","cd"))
let _ = assert (split_first ':' "ab:" = Some("ab",""))
