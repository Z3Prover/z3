module Z3.Util.PredicateAlgebra

(* Semantic counterpart of the alphabet interface in the Lean artifact
   (doi:10.5281/zenodo.23383207). Predicate equality is not semantic equality. *)
let lemma_split (#p #a:Type) (alg:algebra p a) (path q:p) (x:a)
  : Lemma (requires valid alg)
          (ensures alg.holds (alg.mk_and path q) x ==
                     (alg.holds path x && alg.holds q x) /\
                   alg.holds (alg.mk_and path (alg.mk_not q)) x ==
                     (alg.holds path x && not (alg.holds q x))) =
  reveal_opaque (`%valid) (valid alg)

let lemma_top (#p #a:Type) (alg:algebra p a) (x:a)
  : Lemma (requires valid alg) (ensures alg.holds alg.top x) =
  reveal_opaque (`%valid) (valid alg)

let lemma_empty (#p #a:Type) (alg:algebra p a) (is_empty:p -> bool) (q:p) (x:a)
  : Lemma (requires empty_sound alg is_empty /\ is_empty q)
          (ensures not (alg.holds q x)) =
  reveal_opaque (`%empty_sound) (empty_sound alg is_empty)

let lemma_never_empty_sound (#p #a:Type) (alg:algebra p a)
  : Lemma (empty_sound alg never_empty) =
  reveal_opaque (`%empty_sound) (empty_sound alg never_empty)

let lemma_free_algebra_valid (#p #a:Type) (atom:p -> a -> bool)
  : Lemma (valid (free_algebra atom)) =
  reveal_opaque (`%valid) (valid (free_algebra atom))
