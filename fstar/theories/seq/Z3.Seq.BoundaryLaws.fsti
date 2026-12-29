module Z3.Seq.BoundaryLaws

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

module Q = Z3.Seq.Semantics

val lemma_length_zero (#a:eqtype) (s:list a)
  : Lemma ((Q.len s = 0) == (s = []))
val lemma_extract_representation (#a:eqtype) (s:list a) (i n:nat)
  : Lemma (Q.extract s i n == Q.take (Q.drop s i) n)
val lemma_suffix (#a:eqtype) (s:list a) (i:nat)
  : Lemma (Q.extract s i (Q.len s - i) == Q.drop s i)
val lemma_suffix_suffix (#a:eqtype) (s:list a) (p i:nat)
  : Lemma (Q.extract (Q.extract s p (Q.len s - p)) i
             (Q.len (Q.extract s p (Q.len s - p)) - i) ==
           Q.extract s (p + i) ((Q.len s - p) - i))
val lemma_prefix_prefix (#a:eqtype) (s:list a) (k j:nat)
  : Lemma (Q.extract (Q.extract s 0 (Q.len s - k)) 0
             (Q.len (Q.extract s 0 (Q.len s - k)) - j) ==
           Q.extract s 0 ((Q.len s - k) - j))
val lemma_prefix_suffix (#a:eqtype) (s:list a) (p j:nat)
  : Lemma (Q.extract (Q.extract s p (Q.len s - p)) 0
             (Q.len (Q.extract s p (Q.len s - p)) - j) ==
           Q.extract s p ((Q.len s - p) - j))
val lemma_suffix_window (#a:eqtype) (s:list a) (p m i:nat)
  : Lemma (requires i <= m)
          (ensures Q.extract (Q.extract s p m) i
             (Q.len (Q.extract s p m) - i) ==
           Q.extract s (i + p) (m - i))
val lemma_prefix_two (#a:eqtype) (x y:a) (n:int)
  : Lemma (Q.extract [x; y] 0 n ==
      (if n >= 2 then [x; y] else if n >= 1 then [x] else []))
val lemma_extract_empty (#a:eqtype) (s:list a) (i n:int)
  : Lemma ((Q.extract s i n = []) ==
      (i < 0 || s = [] || n <= 0 || Q.len s <= i))
val lemma_at_empty (#a:eqtype) (s:list a) (i:int)
  : Lemma ((Q.at s i = []) == (Q.len s <= i || i < 0))
val lemma_power_empty (#a:eqtype) (s:list a) (n:int)
  : Lemma ((Q.power s n = []) == (n <= 0 || s = []))
val lemma_power_equal (#a:eqtype) (s:list a) (n m:int)
  : Lemma ((Q.power s n = Q.power s m) ==
      (s = [] || (n <= 0 && m <= 0) || (n > 0 && m > 0 && n = m)))
