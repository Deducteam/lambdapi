(** Generation of fresh names. *)

open Lplib open Base open Extra
open Debug

type idmap = Z.t StrMap.t

(** If [s] ends with some digits, then [root_and_index s = (root,i)] such that
    [i] is the biggest integer such that [s=root^Z.to_string(i)]. Otherwise,
    [root_and_index s = (s,-1)].*)
let root_and_index =
  let re = Str.regexp "[^0-9][0-9]+$" in
  fun s ->
  (*print_endline("root_and_index "^s);*)
  let n = String.length s in
  try let i = 1 + Str.search_backward re s (n-1) in
      (* skip leading zeros *)
      let i =
        if s.[i] <> '0' then i
        else
          begin
            let j = ref (i+1) in
            while !j < n && s.[!j] = '0' do incr j done;
            !j - 1
          end
      in
      (*print_endline("search_backward = "^string_of_int i);*)
      String.sub s 0 i, Z.of_string(String.sub s i (n-i))
  with Not_found -> s, Z.minus_one

(* unit tests *)
let _ =
  assert (root_and_index "x" = ("x",Z.minus_one));
  assert (root_and_index "x0" = ("x",Z.zero));
  assert (root_and_index "xy0" = ("xy",Z.zero));
  assert (root_and_index "x0y" = ("x0y",Z.minus_one));
  assert (root_and_index "x00" = ("x0",Z.zero));
  assert (root_and_index "x000" = ("x00",Z.zero))

(*let strings (idmap:int StrMap.t) : StrSet.t =
  StrMap.fold (fun p i set -> if i < 0 then p else p^string_of_int i)
    idmap StrSet.empty*)

let add_name s idmap =
  let r,i = root_and_index s in
  let f = function
    | None -> Some i
    | Some j -> Some (Z.max i j)
  in StrMap.update r f idmap

(** Assume that [root_and_index p = (r,i)]. If [i<0] then [get_safe_prefix p
    idmap] returns [p,StrMap.add p (-1) idmap] and, for all non-negative
    integer [k],
    [StrSet.mem(p^Z.of_string(k))(strings(idmap'))=false]. Otherwise,
    [get_safe_prefix p idmap] returns [r^Z.to_string(k),StrMap.add r k idmap],
    where [k] is greater than or equal to [i] and 1 + the index of [r] in
    [idmap]. *)
let get_safe_prefix (s:string) (idmap: idmap): string * idmap =
  let r,i = root_and_index s in
  match StrMap.find_opt r idmap with
  | None -> s, StrMap.add r i idmap
  | Some j -> let k = Z.succ (Z.max i j) in
    r^Z.to_string k, StrMap.add r k idmap

(* unit tests *)
let _ =
  (* idmap = ["x",1;"x0",0] *)
  let idmap = StrMap.(add "x" Z.one (add "x0" Z.zero empty)) in
  let test s1 s2 = assert (fst (get_safe_prefix s1 idmap) = s2) in
  test "y" "y";
  test "x" "x2";
  test "x0" "x2";
  test "x00" "x01";
  test "xy" "xy";
  let idmap = add_name "x0" (add_name "x1" StrMap.empty) in
  let test s1 s2 = assert (fst (get_safe_prefix s1 idmap) = s2) in
  test "x" "x2"
