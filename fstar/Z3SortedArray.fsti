module Z3SortedArray

open Z3AstTheory
module V = Z3DatatypeValue
module S = Z3DatatypeSignature
module T = Z3SortedSemantics
module D = Z3ExprScope
module A = Z3ArraySyntax
module F = Z3ArrayTheory
module ID = FStar.IndefiniteDescription

noeq type algebra (index element array:Type0) = {
  read: array -> index -> GTot element;
  write: array -> index -> element -> GTot array;
  constant: element -> GTot array;
  difference: array -> array -> GTot index;
  extensional: a:array -> b:array ->
    Lemma (requires (forall (k:index). read a k == read b k)) (ensures a == b);
  laws: u:unit{
    (forall (a:array) (j k:index) (v:element).
      read (write a j v) k == (if ID.strong_excluded_middle (j == k) then v else read a k)) /\
    (forall (v:element) (k:index). read (constant v) k == v) /\
    (forall (a b:array).
      a == b \/ ~(read a (difference a b) == read b (difference a b)))};
}

let functional (#index #element:Type0) (fallback:index)
  : GTot (algebra index element (F.semantic_arr index element)) =
  let read = F.semantic_select #index #element in
  let write = F.semantic_store #index #element in
  let constant = fun (v:element) -> F.semantic_lambda (fun (_:index) -> v) in
  let difference (a b:F.semantic_arr index element)
    : GTot (k:index{a == b \/ ~(read a k == read b k)}) =
    if ID.strong_excluded_middle (a == b) then fallback
    else (
      F.lemma_semantic_extensionality a b;
      ID.indefinite_description_ghost index (fun k -> ~(read a k == read b k))) in
  let extensional (a b:F.semantic_arr index element)
    : Lemma (requires (forall (k:index). read a k == read b k)) (ensures a == b) =
    F.lemma_semantic_extensionality a b in
  let witness (a b:F.semantic_arr index element)
    : Lemma (a == b \/ ~(read a (difference a b) == read b (difference a b))) = () in
  FStar.Classical.forall_intro_2 witness;
  { read = read; write = write; constant = constant; difference = difference;
    extensional = extensional; laws = () }

type array_value (base:sort -> Type0) (sigma:V.signature) (index element:sort) =
  V.value base sigma (ArraySort [index] element)

let select_decl (index element:sort) : func_decl = {
  decl_name = "select"; domain = [ArraySort [index] element; index]; range = element;
  interp = Some Z3OperatorTags.op_select; int_params = [];
}

let store_decl (index element:sort) : func_decl = {
  decl_name = "store"; domain = [ArraySort [index] element; index; element];
  range = ArraySort [index] element;
  interp = Some Z3OperatorTags.op_store; int_params = [];
}

let ext_decl (index element:sort) : func_decl = {
  decl_name = "array-ext"; domain = [ArraySort [index] element; ArraySort [index] element];
  range = index;
  interp = Some Z3OperatorTags.op_array_ext; int_params = [];
}

noeq type family (base:sort -> Type0) (sigma:V.signature) = {
  supports: sort -> sort -> bool;
  arrays: index:sort -> element:sort{supports index element} ->
    GTot (algebra (V.value base sigma index) (V.value base sigma element)
      (array_value base sigma index element));
}

let rec supported (#base:sort -> Type0) (#sigma:V.signature)
                  (m:family base sigma) (e:expr) : Tot bool (decreases e) =
  (match get_sort e with ArraySort [index] element -> m.supports index element | _ -> true) &&
  (match e with
   | App _ args -> supported_args m args
   | Quantifier _ _ _ body -> supported m body
   | _ -> true)

and supported_args (#base:sort -> Type0) (#sigma:V.signature)
                   (m:family base sigma) (args:list expr) : Tot bool (decreases args) =
  match args with [] -> true | a :: rest -> supported m a && supported_args m rest

let model (#base:sort -> Type0) (s:S.checked_schema)
          (bc:S.boolean_carrier base) (core:T.scalar_model base)
          (other:V.interpretation base (S.signature s))
          (m:family base (S.signature s)) : prop =
  (forall (index:sort) (element:sort{m.supports index element})
          (a:array_value base (S.signature s) index element)
          (k:V.value base (S.signature s) index).
    T.application s bc core other (select_decl index element) [a; k] ==
    (m.arrays index element).read a k) /\
  (forall (index:sort) (element:sort{m.supports index element})
          (a:array_value base (S.signature s) index element)
          (k:V.value base (S.signature s) index) (v:V.value base (S.signature s) element).
    T.application s bc core other (store_decl index element) [a; k; v] ==
    (m.arrays index element).write a k v) /\
  (forall (index:sort) (element:sort{m.supports index element})
          (a b:array_value base (S.signature s) index element).
    T.application s bc core other (ext_decl index element) [a; b] ==
    (m.arrays index element).difference a b)

val lemma_overwrite (#index #element #array:Type0) (m:algebra index element array)
                    (a:array) (k:index) (v w:element)
  : Lemma (m.write (m.write a k v) k w == m.write a k w)

val lemma_read_other (#index #element #array:Type0) (m:algebra index element array)
                     (a:array) (j k:index) (v:element)
  : Lemma (requires ~(j == k)) (ensures m.read (m.write a j v) k == m.read a k)

val lemma_redundant (#index #element #array:Type0) (m:algebra index element array)
                    (a:array) (k:index)
  : Lemma (m.write a k (m.read a k) == a)

val lemma_scope_select (scope:list sort) (index element:sort) (a k:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope k /\
                    get_sort a == ArraySort [index] element /\ get_sort k == index)
          (ensures D.scoped scope (App (select_decl index element) [a; k]))
          [SMTPat (D.scoped scope (App (select_decl index element) [a; k]))]

val lemma_scope_store (scope:list sort) (index element:sort) (a k v:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope k /\ D.scoped scope v /\
                    get_sort a == ArraySort [index] element /\
                    get_sort k == index /\ get_sort v == element)
          (ensures D.scoped scope (App (store_decl index element) [a; k; v]))
          [SMTPat (D.scoped scope (App (store_decl index element) [a; k; v]))]

val lemma_select (#base:sort -> Type0) (s:S.checked_schema)
                 (bc:S.boolean_carrier base) (core:T.scalar_model base)
                 (other:V.interpretation base (S.signature s))
                 (m:family base (S.signature s))
                 (scope:list sort) (rho:V.environment base (S.signature s) scope)
                 (index:sort) (element:sort{m.supports index element})
                 (a:expr{D.scoped scope a /\ get_sort a == ArraySort [index] element})
                 (k:expr{D.scoped scope k /\ get_sort k == index})
  : Lemma (requires model s bc core other m)
          (ensures T.evaluate_at s bc core other scope rho
                     (App (select_decl index element) [a; k]) ==
                   (m.arrays index element).read
                     (T.evaluate_at s bc core other scope rho a)
                     (T.evaluate_at s bc core other scope rho k))

val lemma_store (#base:sort -> Type0) (s:S.checked_schema)
                (bc:S.boolean_carrier base) (core:T.scalar_model base)
                (other:V.interpretation base (S.signature s))
                (m:family base (S.signature s))
                (scope:list sort) (rho:V.environment base (S.signature s) scope)
                (index:sort) (element:sort{m.supports index element})
                (a:expr{D.scoped scope a /\ get_sort a == ArraySort [index] element})
                (k:expr{D.scoped scope k /\ get_sort k == index})
                (v:expr{D.scoped scope v /\ get_sort v == element})
  : Lemma (requires model s bc core other m)
          (ensures T.evaluate_at s bc core other scope rho
                     (App (store_decl index element) [a; k; v]) ==
                   (m.arrays index element).write
                     (T.evaluate_at s bc core other scope rho a)
                     (T.evaluate_at s bc core other scope rho k)
                     (T.evaluate_at s bc core other scope rho v))

val lemma_read_over_write_same (#base:sort -> Type0) (s:S.checked_schema)
                              (bc:S.boolean_carrier base) (core:T.scalar_model base)
                              (other:V.interpretation base (S.signature s))
                              (m:family base (S.signature s))
                              (scope:list sort) (rho:V.environment base (S.signature s) scope)
                              (a b:expr)
  : Lemma (requires model s bc core other m /\ D.scoped scope a /\ D.scoped scope b /\
                    supported m a /\ supported m b /\ A.read_over_write_same a b)
          (ensures T.evaluate_at s bc core other scope rho a ==
                   T.evaluate_at s bc core other scope rho b)

val lemma_ite_shape (#base:sort -> Type0) (#sigma:V.signature)
                    (m:family base sigma) (scope:list sort) (c t u:expr)
  : Lemma (requires D.scoped scope c /\ D.scoped scope t /\ D.scoped scope u /\
                    supported m c /\ supported m t /\ supported m u /\
                    get_sort c == bool_sort /\ get_sort t == get_sort u)
          (ensures
            (let e = App (A.term_ite_decl (get_sort t)) [c; t; u] in
             D.scoped scope e /\ supported m e /\ get_sort e == get_sort t))

val lemma_boolean_pair_shape (#base:sort -> Type0) (#sigma:V.signature)
                             (m:family base sigma) (scope:list sort)
                             (op:Z3BooleanRewriteSyntax.connective) (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\
                    supported m a /\ supported m b /\
                    get_sort a == bool_sort /\ get_sort b == bool_sort)
          (ensures
            (let e = App (Z3BooleanRewriteSyntax.connective_decl op [a; b]) [a; b] in
             D.scoped scope e /\ supported m e /\ get_sort e == bool_sort))

val lemma_read_over_write_other (#base:sort -> Type0) (s:S.checked_schema)
                               (bc:S.boolean_carrier base) (core:T.scalar_model base)
                               (other:V.interpretation base (S.signature s))
                               (m:family base (S.signature s))
                               (scope:list sort) (rho:V.environment base (S.signature s) scope)
                               (guard a b:expr)
  : Lemma (requires model s bc core other m /\
                    D.scoped scope guard /\ D.scoped scope a /\ D.scoped scope b /\
                    supported m a /\ supported m b /\ A.read_over_write_other guard a b)
          (ensures T.truth_at s bc core other scope rho guard \/
                   T.evaluate_at s bc core other scope rho a ==
                   T.evaluate_at s bc core other scope rho b)

val lemma_ext (#base:sort -> Type0) (s:S.checked_schema)
              (bc:S.boolean_carrier base) (core:T.scalar_model base)
              (other:V.interpretation base (S.signature s))
              (m:family base (S.signature s))
              (scope:list sort) (rho:V.environment base (S.signature s) scope)
              (index:sort) (element:sort{m.supports index element})
              (e:expr{D.scoped scope e})
              (a:expr{D.scoped scope a /\ get_sort a == ArraySort [index] element})
              (b:expr{D.scoped scope b /\ get_sort b == ArraySort [index] element})
  : Lemma (requires model s bc core other m /\ e == App (ext_decl index element) [a; b])
          (ensures T.evaluate_at s bc core other scope rho e ==
                   (m.arrays index element).difference
                     (T.evaluate_at s bc core other scope rho a)
                     (T.evaluate_at s bc core other scope rho b))

val lemma_extensionality (#base:sort -> Type0) (s:S.checked_schema)
                         (bc:S.boolean_carrier base) (core:T.scalar_model base)
                         (other:V.interpretation base (S.signature s))
                         (m:family base (S.signature s))
                         (scope:list sort) (rho:V.environment base (S.signature s) scope)
                         (a b x y:expr)
  : Lemma (requires model s bc core other m /\
                    D.scoped scope a /\ D.scoped scope b /\
                    D.scoped scope x /\ D.scoped scope y /\
                    supported m x /\ supported m y /\ A.extensionality a b x y)
          (ensures T.evaluate_at s bc core other scope rho a ==
                   T.evaluate_at s bc core other scope rho b \/
                   ~(T.evaluate_at s bc core other scope rho x ==
                     T.evaluate_at s bc core other scope rho y))

val lemma_array_clause (#base:sort -> Type0) (s:S.checked_schema)
                       (bc:S.boolean_carrier base) (core:T.scalar_model base)
                       (other:V.interpretation base (S.signature s))
                       (m:family base (S.signature s))
                       (scope:list sort) (rho:V.environment base (S.signature s) scope)
                       (p q:expr)
  : Lemma (requires model s bc core other m /\
                    D.scoped scope p /\ D.scoped scope q /\
                    supported m p /\ supported m q /\ A.array_clause p q)
          (ensures T.truth_at s bc core other scope rho p \/
                   T.truth_at s bc core other scope rho q)

val lemma_array_lemma (#base:sort -> Type0) (s:S.checked_schema)
                      (bc:S.boolean_carrier base) (core:T.scalar_model base)
                      (other:V.interpretation base (S.signature s))
                      (m:family base (S.signature s))
                      (scope:list sort) (rho:V.environment base (S.signature s) scope)
                      (e:expr)
  : Lemma (requires model s bc core other m /\ D.scoped scope e /\
                    supported m e /\ A.array_lemma e)
          (ensures T.truth_at s bc core other scope rho e)

val lemma_store_redundant (#base:sort -> Type0) (s:S.checked_schema)
                          (bc:S.boolean_carrier base) (core:T.scalar_model base)
                          (other:V.interpretation base (S.signature s))
                          (m:family base (S.signature s))
                          (scope:list sort) (rho:V.environment base (S.signature s) scope)
                          (f:func_decl) (a k v:expr)
  : Lemma (requires model s bc core other m /\ D.scoped scope (App f [a; k; v]) /\
                    supported m (App f [a; k; v]) /\
                    A.store_app f a k v /\ A.select_parts v == Some (a, k))
          (ensures T.evaluate_at s bc core other scope rho (App f [a; k; v]) ==
                   T.evaluate_at s bc core other scope rho a)

val lemma_store_parts_scope (scope:list sort) (e a k v:expr)
  : Lemma (requires D.scoped scope e /\ A.store_parts e == Some (a, k, v))
          (ensures D.scoped scope a /\ D.scoped scope k /\ D.scoped scope v /\
                   (match get_sort a with
                    | ArraySort [index] element ->
                      e == App (store_decl index element) [a; k; v] /\
                      get_sort k == index /\ get_sort v == element
                    | _ -> False))

val lemma_store_contract (#base:sort -> Type0) (s:S.checked_schema)
                         (bc:S.boolean_carrier base) (core:T.scalar_model base)
                         (other:V.interpretation base (S.signature s))
                         (m:family base (S.signature s))
                         (scope:list sort) (rho:V.environment base (S.signature s) scope)
                         (e t:expr)
  : Lemma (requires model s bc core other m /\ D.scoped scope e /\ D.scoped scope t /\
                    supported m e /\ A.store_contract e == Some t)
          (ensures T.evaluate_at s bc core other scope rho e ==
                   T.evaluate_at s bc core other scope rho t)

val lemma_ite_scope (scope:list sort) (e c t u:expr)
  : Lemma (requires D.scoped scope e /\ A.ite_parts e == Some (c, t, u))
          (ensures D.scoped scope c /\ D.scoped scope t /\ D.scoped scope u /\
                   get_sort c == bool_sort /\ get_sort t == get_sort u)

val lemma_ite_supported (#base:sort -> Type0) (#sigma:V.signature)
                          (m:family base sigma) (e c t u:expr)
  : Lemma (requires supported m e /\ A.ite_parts e == Some (c, t, u))
            (ensures supported m c /\ supported m t /\ supported m u)

val lemma_ite (#base:sort -> Type0) (s:S.checked_schema)
              (bc:S.boolean_carrier base) (core:T.scalar_model base)
              (other:V.interpretation base (S.signature s))
              (scope:list sort) (rho:V.environment base (S.signature s) scope)
              (e c t u:expr)
  : Lemma (requires D.scoped scope e /\ D.scoped scope t /\ D.scoped scope u /\
                    A.ite_parts e == Some (c, t, u))
          (ensures T.evaluate_at s bc core other scope rho e ==
                   (if T.truth_at s bc core other scope rho c
                    then T.evaluate_at s bc core other scope rho t
                    else T.evaluate_at s bc core other scope rho u))

val lemma_ite_contract (#base:sort -> Type0) (s:S.checked_schema)
                       (bc:S.boolean_carrier base) (core:T.scalar_model base)
                       (other:V.interpretation base (S.signature s))
                       (scope:list sort) (rho:V.environment base (S.signature s) scope)
                       (e result:expr)
  : Lemma (requires D.scoped scope e /\ D.scoped scope result /\ A.ite_contract e == Some result)
          (ensures T.evaluate_at s bc core other scope rho e ==
                   T.evaluate_at s bc core other scope rho result)

val lemma_ite_equivalent (#base:sort -> Type0) (s:S.checked_schema)
                         (bc:S.boolean_carrier base) (core:T.scalar_model base)
                         (other:V.interpretation base (S.signature s))
                         (scope:list sort) (rho:V.environment base (S.signature s) scope)
                         (e result:expr)
  : Lemma (requires D.scoped scope e /\ D.scoped scope result /\ A.ite_equivalent e result)
          (ensures T.evaluate_at s bc core other scope rho e ==
                   T.evaluate_at s bc core other scope rho result)

val lemma_ite_merge (#base:sort -> Type0) (s:S.checked_schema)
                    (bc:S.boolean_carrier base) (core:T.scalar_model base)
                    (other:V.interpretation base (S.signature s))
                    (scope:list sort) (rho:V.environment base (S.signature s) scope)
                    (e result:expr)
  : Lemma (requires D.scoped scope e /\ D.scoped scope result /\ A.ite_merge e == Some result)
          (ensures T.evaluate_at s bc core other scope rho e ==
                   T.evaluate_at s bc core other scope rho result)

val lemma_read_contract (#base:sort -> Type0) (s:S.checked_schema)
                        (bc:S.boolean_carrier base) (core:T.scalar_model base)
                        (other:V.interpretation base (S.signature s))
                        (m:family base (S.signature s))
                        (scope:list sort) (rho:V.environment base (S.signature s) scope)
                        (e result:expr)
  : Lemma (requires model s bc core other m /\ D.scoped scope e /\ D.scoped scope result /\
                    supported m e /\ supported m result /\ A.read_contract e == Some result)
          (ensures T.evaluate_at s bc core other scope rho e ==
                   T.evaluate_at s bc core other scope rho result)

val lemma_contract (#base:sort -> Type0) (s:S.checked_schema)
                   (bc:S.boolean_carrier base) (core:T.scalar_model base)
                   (other:V.interpretation base (S.signature s))
                   (m:family base (S.signature s))
                   (scope:list sort) (rho:V.environment base (S.signature s) scope)
                   (e result:expr)
  : Lemma (requires model s bc core other m /\ D.scoped scope e /\ D.scoped scope result /\
                    supported m e /\ supported m result /\ A.contract e == Some result)
          (ensures T.evaluate_at s bc core other scope rho e ==
                   T.evaluate_at s bc core other scope rho result)

val lemma_expand_read (#base:sort -> Type0) (s:S.checked_schema)
                      (bc:S.boolean_carrier base) (core:T.scalar_model base)
                      (other:V.interpretation base (S.signature s))
                      (m:family base (S.signature s))
                      (scope:list sort) (rho:V.environment base (S.signature s) scope)
                      (e result:expr)
  : Lemma (requires model s bc core other m /\ D.scoped scope e /\ D.scoped scope result /\
                    supported m e /\ A.expand_read e == Some result)
          (ensures T.evaluate_at s bc core other scope rho e ==
                   T.evaluate_at s bc core other scope rho result)

val lemma_contract_shape (#base:sort -> Type0) (#sigma:V.signature)
                         (m:family base sigma) (scope:list sort) (e result:expr)
  : Lemma (requires D.scoped scope e /\ supported m e /\ A.contract e == Some result)
          (ensures D.scoped scope result /\ supported m result /\
                   get_sort result == get_sort e)

val lemma_ite_merge_shape (#base:sort -> Type0) (#sigma:V.signature)
                          (m:family base sigma) (scope:list sort) (e result:expr)
  : Lemma (requires D.scoped scope e /\ supported m e /\ A.ite_merge e == Some result)
          (ensures D.scoped scope result /\ supported m result /\
                   get_sort result == get_sort e)

val lemma_expand_read_shape (#base:sort -> Type0) (#sigma:V.signature)
                            (m:family base sigma) (scope:list sort) (e result:expr)
  : Lemma (requires D.scoped scope e /\ supported m e /\ A.expand_read e == Some result)
          (ensures D.scoped scope result /\ supported m result /\
                   get_sort result == get_sort e)

val lemma_equality_parts_scope (scope:list sort) (e a b:expr)
  : Lemma (requires D.scoped scope e /\ A.equality_parts e == Some (a, b))
          (ensures D.scoped scope a /\ D.scoped scope b /\
                   get_sort a == get_sort b /\ get_sort e == bool_sort /\
                   e == Z3ClauseSyntax.mk_eq_expr a b)

val lemma_equivalent (#base:sort -> Type0) (schema:S.checked_schema)
                         (bc:S.boolean_carrier base) (core:T.scalar_model base)
                         (other:V.interpretation base (S.signature schema))
                         (m:family base (S.signature schema))
                         (scope:list sort) (rho:V.environment base (S.signature schema) scope)
                         (fuel:nat) (a b:expr)
  : Lemma (requires model schema bc core other m /\
                    D.scoped scope a /\ D.scoped scope b /\
                    supported m a /\ supported m b /\ A.equivalent fuel a b)
          (ensures T.evaluate_at schema bc core other scope rho a ==
                   T.evaluate_at schema bc core other scope rho b)

val lemma_equivalent_args (#base:sort -> Type0) (schema:S.checked_schema)
                          (bc:S.boolean_carrier base) (core:T.scalar_model base)
                          (other:V.interpretation base (S.signature schema))
                          (m:family base (S.signature schema))
                          (scope:list sort) (rho:V.environment base (S.signature schema) scope)
                          (fuel:nat) (xs ys:list expr) (ss:list sort)
  : Lemma (requires model schema bc core other m /\
                    D.scoped_args scope xs /\ D.scoped_args scope ys /\
                    supported_args m xs /\ supported_args m ys /\
                    sorts_match xs ss /\ sorts_match ys ss /\ A.equivalent_args fuel xs ys)
          (ensures T.evaluate_arguments_at schema bc core other scope rho xs ss ==
                   T.evaluate_arguments_at schema bc core other scope rho ys ss)
