module Z3.Datatype.Signature

open Z3.Ast.Syntax
open FStar.List.Tot
module V = Z3.Datatype.Value
module DT = Z3.Datatype.Syntax
module L = FStar.List.Tot

let rec lemma_productive (sigma:V.signature) (sorts:list sort) (s:sort)
  : Lemma (requires productive sigma sorts /\ L.mem s sorts)
          (ensures V.datatype_sort sigma s /\
                   Some? (V.inhabit (L.length sigma + 1) sigma (fun _ -> false) s))
          (decreases sorts) =
  match sorts with
  | [] -> ()
  | t :: rest -> if s <> t then lemma_productive sigma rest s

let rec lemma_signature_range (sorts:list sort) (cs:list constructor_case)
                              (sigma:V.signature) (t:sort)
  : Lemma (requires cases_valid sigma sorts cs /\
                    V.datatype_sort (L.map (fun c -> c.constructor) cs) t)
          (ensures L.mem t sorts)
          (decreases cs) =
  match cs with
  | [] -> ()
  | c :: rest -> if c.constructor.range <> t then lemma_signature_range sorts rest sigma t

let rec lemma_case_member (sigma:V.signature) (sorts:list sort)
                         (cs:list constructor_case) (c:constructor_case)
  : Lemma (requires cases_valid sigma sorts cs /\ L.mem c cs)
          (ensures case_valid c /\ L.mem c.constructor.range sorts)
          (decreases cs) =
  match cs with
  | [] -> ()
  | d :: rest -> if c <> d then lemma_case_member sigma sorts rest c

let rec lemma_signature_member (cs:list constructor_case) (c:constructor_case)
  : Lemma (requires L.mem c cs)
          (ensures L.mem c.constructor (L.map (fun d -> d.constructor) cs))
          (decreases cs) =
  match cs with
  | [] -> ()
  | d :: rest -> if c <> d then lemma_signature_member rest c

let lemma_reconstruction (#base:sort -> Type0) (s:checked_schema) (c:registered_case s)
                         (v:V.value base (signature s) c.constructor.range)
  : Lemma (requires recognizer_value s c v)
          (ensures V.Constructor c.constructor (V.fields v) == v /\
                   V.fields_have_sorts (signature s) c.constructor.domain (V.fields v)) =
  V.lemma_reconstruct (signature s) c.constructor v

let rec lemma_case_of (cs:list constructor_case) (f:func_decl)
  : Lemma (requires L.mem f (L.map (fun c -> c.constructor) cs))
          (ensures Some? (case_of cs f) /\ L.mem (Some?.v (case_of cs f)) cs /\
                   (Some?.v (case_of cs f)).constructor == f)
          (decreases cs) =
  match cs with
  | [] -> ()
  | c :: rest -> if c.constructor <> f then lemma_case_of rest f

let lemma_exhaustiveness (#base:sort -> Type0) (s:checked_schema) (t:sort{L.mem t s.sorts})
                         (v:V.value base (signature s) t)
  : Lemma (ensures exists (c:constructor_case).
                   L.mem c s.cases /\ c.constructor.range == t /\ V.recognize c.constructor v) =
  lemma_productive (signature s) s.sorts t;
  match v with
  | V.Constructor f _ -> lemma_case_of s.cases f
  | _ -> ()

let lemma_application_agreement (#base:sort -> Type0) (s:checked_schema)
    (bc:boolean_carrier base) (left right:V.interpretation base (signature s))
    (f:func_decl) (xs:V.arguments base (signature s) f.domain)
  : Lemma (requires forall (args:V.arguments base (signature s) f.domain).
                     left.application f args == right.application f args)
          (ensures application s bc left f xs == application s bc right f xs) =
  if L.mem f (signature s) then ()
  else match find_recognizer f s.cases with
  | Some _ -> ()
  | None ->
    (match find_accessor f s.cases with
     | None -> ()
     | Some r ->
       (match xs with
        | [v] ->
          let a (value:V.value base (signature s) r.matched_case.constructor.range)
            : GTot (V.tree base) = left.application f [value] in
          let b (value:V.value base (signature s) r.matched_case.constructor.range)
            : GTot (V.tree base) = right.application f [value] in
          let at (value:V.value base (signature s) r.matched_case.constructor.range)
            : Lemma (a value == b value) = () in
          FStar.Classical.forall_intro at;
          FStar.FunctionalExtensionality.extensionality_g
            (V.value base (signature s) r.matched_case.constructor.range)
            (fun _ -> V.tree base) a b
        | _ -> ()))
