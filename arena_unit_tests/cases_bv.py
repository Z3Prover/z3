"""Guarded bit-vector matrix fixtures (global rows 287--548).

Registration is deliberately explicit: row numbers refer to ArenaCertified.md,
not to a generated list of algebraically equivalent expressions.  Internal BV
operators below are parser builtins registered by bv_decl_plugin with no logic.
"""

from fixtures import case, block, BV, CASES, UNSUPPORTED


def register():
    block(287, """
    (bvadd a) => a
    (bvsub a) => a
    (bvadd a #x00) => a
    (bvsub a #x00) => a
    (bvmul a #x01) => a
    (bvmul a #x00) => #x00
    (bvsub a a) => #x00
    (bvneg (bvneg a)) => a
    (bvsub a b) => (bvadd a (bvneg b))
    (bvsub a b d) => (bvadd a (bvneg b) (bvneg d))
    (bvneg (bvadd a b)) => (bvadd (bvneg a) (bvneg b))
    (bvadd #xff #x02) => #x01
    (bvneg a) => (bvmul #xff a)
    (bvmul #xff a) => (bvneg a)
    (bvadd (bvadd a b) d) => (bvadd a b d)
    (bvadd a (bvadd b d)) => (bvadd a b d)
    (bvadd #xfe a #x03) => (bvadd #x01 a)
    (bvmul #x81 a #x02) => (bvmul #x02 a)
    (bvmul #x03 (bvmul #x05 a)) => (bvmul #x0f a)
    (bvadd (bvmul #x03 a) (bvmul #xfd a) b) => b
    (bvadd b a) => (bvadd a b)
    (bvmul b a) => (bvmul a b)
    (bvmul #x03 (bvadd a b)) => (bvadd (bvmul #x03 a) (bvmul #x03 b))
    (bvmul (bvadd a b) (bvadd a d)) => (bvadd (bvmul a a) (bvmul a d) (bvmul b a) (bvmul b d))
    (bvadd (bvmul a b) (bvmul a d)) => (bvmul a (bvadd b d))
    (bvadd d (ite c (bvadd a b) (bvadd a d))) => (bvadd d a (ite c b d))
    (bvadd (concat h #x0) (concat #x0 l)) => (concat h l)
    (bvmul (bvshl a b) d) => (bvshl (bvmul a d) b)
    (bvmul #x08 a) => (concat ((_ extract 4 0) a) #b000)
    (bvmul #x10 (concat h l)) => (concat l #x0)
    (bvnot (bvnot a)) => a
    (bvnot #x00) => #xff
    (bvnot #xa5) => #x5a
    (bvand a a) => a
    (bvxor a a) => #x00
    (bvand a #x00) => #x00
    (bvor a #xff) => #xff
    (bvand a #xff) => a
    (bvor a #x00) => a
    (bvxor a #xff) => (bvnot a)
    (bvand a (bvnot a)) => #x00
    (bvor a (bvnot a)) => #xff
    (bvand a) => a
    (bvor a b a) => (bvor a b)
    (bvxor a b a) => b
    (bvxor a b (bvnot a)) => (bvnot b)
    (bvand a #xff b #xff) => (bvand a b)
    (bvor #x03 a #x0c) => (bvor #x0f a)
    (bvor (bvor a b) d) => (bvor a b d)
    (bvor a (bvor b d)) => (bvor a b d)
    (bvor b a) => (bvor a b)
    (bvand a b) => (bvnot (bvor (bvnot a) (bvnot b)))
    (bvnor a b) => (bvnot (bvor a b))
    (bvnor a b d) => (bvnot (bvor a b d))
    (bvxnor a b d) => (bvxnor (bvxnor a b) d)
    (bvxnor a b d) => (bvxor a b d)
    (bvxnor a) => (bvnot a)
    (bvnot (concat h l)) => (concat (bvnot h) (bvnot l))
    (bvnot (concat h l)) => (concat (bvnot h) (bvnot l))
    (bvnot (ite c #x12 a)) => (ite c #xed (bvnot a))
    (bvnot (bvmul #xff a)) => (bvadd a #xff)
    (bvnot (bvadd (bvnot a) #x03)) => (bvadd a #xfd)
    (bvor (concat #x0 h) (concat #x0 l)) => (concat #x0 (bvor h l))
    (bvor (concat #x0 h) (concat #x0 l)) => (concat #x0 (bvor h l))
    (bvor (concat h #x0) (concat #x0 l)) => (concat h l)
    (bvor (concat h #x0) (concat #x0 l)) => (concat h l)
    (bvor #xf0 a) => (concat #xf ((_ extract 3 0) a))
    (bvxor #xf0 a) => (concat (bvnot ((_ extract 7 4) a)) ((_ extract 3 0) a))
    (bvxor (concat #x0 h) (concat k #x0)) => (concat k h)
    (bvor (bvand a b) (bvand a d)) => (bvand a (bvor b d))
    (bvand (bvmul #x04 a) #x03) => #x00
    ((_ extract 7 0) a) => a
    ((_ extract 5 2) #xac) => #xb
    ((_ extract 3 1) ((_ extract 6 2) a)) => ((_ extract 5 3) a)
    ((_ extract 5 4) (concat h l)) => ((_ extract 1 0) h)
    ((_ extract 5 2) (concat h l)) => (concat ((_ extract 1 0) h) ((_ extract 3 2) l))
    (concat ((_ extract 7 4) a) ((_ extract 3 0) a)) => a
    (concat h ((_ extract 7 4) a) ((_ extract 3 0) a) l) => (concat h a l)
    (concat h #xa #xb l) => (concat h #xab l)
    (concat (concat h l) k) => (concat h l k)
    (concat h (concat l k)) => (concat h l k)
    (concat (ite c h l) (ite c h l)) => (ite c (concat h h) (concat l l))
    ((_ extract 3 0) (ite c a b)) => (ite c ((_ extract 3 0) a) ((_ extract 3 0) b))
    """, prelude=BV)

    # Both ITE branches are ITEs, and both are shared outside the extraction.
    case(370,
         "(let ((t (ite p a b)) (e (ite q b d))) "
         "(concat ((_ extract 3 0) (ite c t e)) t e))",
         "(let ((t (ite p a b)) (e (ite q b d))) "
         "(concat (ite c ((_ extract 3 0) t) ((_ extract 3 0) e)) t e))",
         prelude=BV)
    block(371, """
    ((_ extract 3 0) (bvnot a)) => (bvnot ((_ extract 3 0) a))
    ((_ extract 3 0) (bvnot a)) => (bvnot ((_ extract 3 0) a))
    ((_ extract 3 0) (bvadd a b)) => (bvadd ((_ extract 3 0) a) ((_ extract 3 0) b))
    ((_ extract 3 0) (bvneg a)) => (bvneg ((_ extract 3 0) a))
    ((_ extract 3 0) (bvadd a b)) => (bvadd ((_ extract 3 0) a) ((_ extract 3 0) b))
    ((_ extract 3 0) (bvadd (concat #x0 h) (concat #x0 l))) => (bvadd h l)
    ((_ extract 3 0) (bvxor a #xf0)) => ((_ extract 3 0) a)
    ((_ extract 3 1) (bvadd (concat h l) (concat h k))) => ((_ extract 3 1) (bvadd l k))
    ((_ extract 3 0) (bvudiv_i (concat #x0 h) (concat #x0 l))) => (bvudiv_i h l)
    ((_ extract 3 0) (bvsdiv_i ((_ sign_extend 4) h) ((_ sign_extend 4) l))) => (bvsdiv_i h l)
    ((_ extract 3 0) (bvashr a #x02)) => ((_ extract 5 2) a)
    ((_ zero_extend 0) a) => a
    ((_ sign_extend 0) a) => a
    ((_ sign_extend 2) ((_ sign_extend 2) h)) => ((_ sign_extend 4) h)
    ((_ sign_extend 2) ((_ zero_extend 2) h)) => ((_ zero_extend 4) h)
    ((_ zero_extend 4) h) => (concat #x0 h)
    ((_ sign_extend 2) h) => (concat ((_ extract 3 3) h) ((_ extract 3 3) h) h)
    ((_ sign_extend 4) #x9) => #xf9
    ((_ zero_extend 4) #x9) => #x09
    ((_ extract 2 1) ((_ zero_extend 4) h)) => ((_ extract 2 1) h)
    ((_ extract 7 5) ((_ zero_extend 4) h)) => #b000
    ((_ extract 7 5) ((_ sign_extend 4) h)) => (concat ((_ extract 3 3) h) ((_ extract 3 3) h) ((_ extract 3 3) h))
    ((_ extract 5 2) ((_ zero_extend 4) h)) => (concat #b00 ((_ extract 3 2) h))
    ((_ extract 5 2) ((_ sign_extend 4) h)) => (concat ((_ extract 3 3) h) ((_ extract 3 3) h) ((_ extract 3 2) h))
    ((_ repeat 1) h) => h
    ((_ repeat 3) h) => (concat h h h)
    (bvule a a) => true
    (bvsle a a) => true
    (bvult a a) => false
    (bvslt a a) => false
    (bvule #x00 a) => true
    (bvsle #x80 a) => true
    (bvult a #x00) => false
    (bvslt a #x80) => false
    (bvule a #x00) => (= a #x00)
    (bvsle a #x80) => (= a #x80)
    (bvult a b) => (not (bvule b a))
    (bvslt a b) => (not (bvsle b a))
    (bvuge a b) => (bvule b a)
    (bvsge a b) => (bvsle b a)
    (bvsle #xff #x01) => true
    (bvsle (concat #x0 h) (concat #x0 l)) => (bvule h l)
    (bvsle (bvadd a (bvmul #xff (bvsrem_i a #x03))) #x06) => (bvsle a #x08)
    (bvule #x05 (bvadd #x05 a)) => (bvule a #xfa)
    (bvule (concat #x1 h) (concat #x2 l)) => true
    (bvsle (concat #x2 h) (concat #x2 l)) => (bvule h l)
    (bvsle (concat k h) (concat k l)) => (bvule h l)
    (bvsle (concat h k) (concat l k)) => (bvsle h l)
    (bvule (bvadd #x02 a b) (bvadd #x05 a b)) => (bvule #x03 (bvadd #x05 a b))
    (bvule (bvadd #x05 a b) (bvadd #x02 a b)) => (and (bvule #xfb (bvadd a b)) (bvule (bvadd a b) #xfd))
    (bvule a (concat #x0 #x0)) => (= a #x00)
    (bvule (concat #x0 #x0) a) => true
    (bvule a (concat #x0 h)) => (and (= ((_ extract 7 4) a) #x0) (bvule ((_ extract 3 0) a) h))
    (bvule (concat #x0 h) a) => (or (not (= ((_ extract 7 4) a) #x0)) (bvule h ((_ extract 3 0) a)))
    (bvule #x0a a) => (or (not (= ((_ extract 7 4) a) #x0)) (bvule #xa ((_ extract 3 0) a)))
    (= a a) => true
    (= #x12 #x13) => false
    (= (bvneg a) (bvneg b)) => (= a b)
    (= ((_ extract 0 0) a) #b1) => ((_ bit2bool 0) a)
    (= (ite c ((_ extract 0 0) a) ((_ extract 0 0) b)) #b1) => (ite c ((_ bit2bool 0) a) ((_ bit2bool 0) b))
    (= (bvnot ((_ extract 0 0) a)) #b1) => (not ((_ bit2bool 0) a))
    (= (bvor ((_ extract 0 0) a) ((_ extract 0 0) b)) #b1) => (or ((_ bit2bool 0) a) ((_ bit2bool 0) b))
    (= (concat h l) a) => (and (= h ((_ extract 7 4) a)) (= l ((_ extract 3 0) a)))
    """, prelude=BV)
    # SMT-LIB binders are de Bruijn variables, unlike declared constants.
    case(434,
         "(forall ((v (_ BitVec 8))) (= (concat h l) v))",
         "(forall ((v (_ BitVec 8))) (and (= h ((_ extract 7 4) v)) "
         "(= l ((_ extract 3 0) v))))", prelude=BV,
         options="split_concat_eq:true")
    block(435, """
    (= (concat h l) (concat k #x3)) => (and (= l #x3) (= h k))
    (= (concat #xa h #xb l) #xa2b3) => (= (concat h l) #x23)
    (= (bvmul #x03 a) #x06) => (= a #x02)
    (= (bvmul #x03 a) (bvmul #x06 b)) => (= a (bvmul #x02 b))
    (= (bvmul #x03 a) (bvadd #x06 (bvmul #x09 b))) => (= a (bvadd #x02 (bvmul #x03 b)))
    (= #x06 (bvadd (bvmul #x03 a) (bvmul #x09 b))) => (= #x02 (bvadd a (bvmul #x03 b)))
    (= (bvadd a b) (bvadd a d)) => (= b d)
    (= #x07 (bvadd a b)) => (= a (bvadd #x07 (bvneg b)))
    (= (bvurem a #x05) #x05) => false
    (= (bvurem a #xc8) #x64) => (= a #x64)
    (= (bvor a b) #x00) => (and (= a #x00) (= b #x00))
    (= #x2a a) => (= a #x2a)
    (bvshl a #x00) => a
    (bvashr a #x00) => a
    (bvashr #x00 a) => #x00
    (bvshl a #x02) => (concat ((_ extract 5 0) a) #b00)
    (bvlshr a #x02) => (concat #b00 ((_ extract 7 2) a))
    (bvashr a #x02) => (concat ((_ extract 7 7) a) ((_ extract 7 7) a) ((_ extract 7 2) a))
    (bvshl a #x08) => #x00
    (bvashr a #x08) => (ite (= ((_ extract 7 7) a) #b1) #xff #x00)
    """, prelude=BV)
    wide = BV + "(declare-const wide (_ BitVec 40))"
    case(455, "(bvshl wide (_ bv4294967296 40))", "(_ bv0 40)", prelude=wide)
    case(456, "(bvashr wide (_ bv4294967296 40))",
         "(ite (= ((_ extract 39 39) wide) #b1) (_ bv1099511627775 40) (_ bv0 40))",
         prelude=wide)
    block(457, """
    (bvashr #x90 #x02) => #xe4
    (bvlshr a a) => #x00
    (bvshl (bvshl a b) d) => (ite (bvule b (bvadd b d)) (bvshl a (bvadd b d)) #x00)
    (bvashr (bvashr a #x05) #x06) => (bvashr a #x08)
    (bvashr (concat #x0 h) #x02) => (bvlshr (concat #x0 h) #x02)
    ((_ rotate_left 16) a) => a
    ((_ rotate_left 10) a) => (concat ((_ extract 5 0) a) ((_ extract 7 6) a))
    (ext_rotate_left a #x10) => a
    (ext_rotate_right a #x0a) => (concat ((_ extract 1 0) a) ((_ extract 7 2) a))
    """, prelude=BV)
    case(466, "(ext_rotate_left wide (_ bv4294967296 40))",
         "(concat ((_ extract 23 0) wide) ((_ extract 39 24) wide))", prelude=wide)
    block(467, """
    ((_ rotate_left 10) #x81) => #x06
    (ext_rotate_left (ext_rotate_right a b) b) => a
    (ext_rotate_left (ext_rotate_left a b) d) => (ext_rotate_left a (bvadd b d))
    (ext_rotate_left (ext_rotate_right a b) d) => (ext_rotate_left a (bvsub d b))
    bit0 => #b0
    ((_ bit2bool 2) #x04) => true
    ((_ bit2bool 1) (mkbv p q c)) => q
    ((_ bit2bool 1) ((_ extract 5 2) a)) => ((_ bit2bool 3) a)
    ((_ bit2bool 2) (bvnot a)) => (not ((_ bit2bool 2) a))
    ((_ bit2bool 5) (concat h l)) => ((_ bit2bool 1) h)
    ((_ bit2bool 2) (ite c a b)) => (ite c ((_ bit2bool 2) a) ((_ bit2bool 2) b))
    ((_ bit2bool 2) (bvor a b)) => (or ((_ bit2bool 2) a) ((_ bit2bool 2) b))
    (mkbv p q c) => (concat (ite c #b1 #b0) (ite q #b1 #b0) (ite p #b1 #b0))
    (mkbv true false true false) => #x5
    (bvcomp a b) => (ite (= a b) #b1 #b0)
    (bvcomp a a) => #b1
    (bvredor a) => (ite (= a #x00) #b0 #b1)
    (bvredand a) => (ite (= a #xff) #b1 #b0)
    (bvredand #xff) => #b1
    """, prelude=BV)
    # Native OP_CARRY: carry(p,q,c) = (p&q) | (p&c) | (q&c).
    # SMT strings are ignored when native_bv.h supplies the genuine plugin AST.
    case(486, "true", "true", options="fixture_native:486", engine="arena")
    # Native OP_XOR3: xor3(p,q,c) = xor(xor(p,q),c), a binary left fold.
    case(487, "true", "true", options="fixture_native:487", engine="arena")
    block(488, """
    ((_ int_to_bv 8) 258) => #x02
    ((_ int_to_bv 8) (ubv_to_int a)) => a
    ((_ int_to_bv 4) (ubv_to_int a)) => ((_ extract 3 0) a)
    ((_ int_to_bv 12) (ubv_to_int a)) => ((_ zero_extend 4) a)
    ((_ int_to_bv 4) (sbv_to_int a)) => ((_ extract 3 0) a)
    ((_ int_to_bv 12) (sbv_to_int a)) => ((_ sign_extend 4) a)
    ((_ int_to_bv 8) (+ x y)) => (bvadd ((_ int_to_bv 8) x) ((_ int_to_bv 8) y))
    ((_ int_to_bv 8) (- x y)) => (bvsub ((_ int_to_bv 8) x) ((_ int_to_bv 8) y))
    (sbv_to_int a) => (ite (= ((_ extract 7 7) a) #b1) (- (ubv_to_int a) 256) (ubv_to_int a))
    (ubv_to_int #xff) => 255
    (sbv_to_int #xff) => (- 1)
    (ubv_to_int (concat h l)) => (+ (* 16 (ubv_to_int h)) (ubv_to_int l))
    (ubv_to_int (bvmul (concat #x0 h) (concat #x0 l))) => (* (ubv_to_int (concat #x0 h)) (ubv_to_int (concat #x0 l)))
    (ubv_to_int (bvadd (concat #x0 h) (concat #x0 l))) => (+ (ubv_to_int (concat #x0 h)) (ubv_to_int (concat #x0 l)))
    (= (ubv_to_int a) 42) => (= a #x2a)
    (= (ubv_to_int a) (ubv_to_int h)) => (= a (concat #x0 h))
    (bvudiv a #x01) => a
    (bvurem a #x01) => #x00
    (bvsdiv a #x01) => a
    (bvsrem a #x01) => #x00
    (bvsdiv a #xff) => (bvneg a)
    (bvsdiv ((_ extract 0 0) a) #b1) => (bvneg ((_ extract 0 0) a))
    (bvsrem a #xff) => #x00
    (bvsmod a #xff) => #x00
    (bvudiv a #x08) => (concat #b000 ((_ extract 7 3) a))
    (bvurem a #x08) => (bvand a #x07)
    (bvudiv a #x00) => #xff
    (bvsdiv a #x00) => (ite (= ((_ extract 7 7) a) #b1) #x01 #xff)
    (bvurem a #x00) => a
    (bvudiv a #x00) => (bvudiv0 a)
    (bvudiv a b) => (bvudiv_i a b)
    (bvudiv a #x03) => (bvudiv_i a #x03)
    (bvudiv a b) => (ite (= b #x00) (bvudiv0 a) (bvudiv_i a b))
    (bvudiv #x13 #x03) => #x06
    (bvsrem (bvsrem_i a #x0c) #x03) => (bvsrem_i a #x03)
    (bvurem #x00 a) => #x00
    (bvurem #x00 a) => (ite (= a #x00) (bvurem0 #x00) #x00)
    (bvurem (bvadd #xff a) a) => (bvadd #xff a)
    (bvurem (bvadd #xff a) a) => (ite (= a #x00) (bvurem0 #xff) (bvadd #xff a))
    (bvsmod #x00 a) => (bvurem #x00 a)
    (bvnego a) => (= a #x80)
    (bvsdivo a b) => (and (= a #x80) (= b #xff))
    (bvuaddo a b) => (bvult (bvadd a b) a)
    (bvusubo a b) => (bvult a b)
    (bvsaddo a b) => (and (= ((_ bit2bool 7) a) ((_ bit2bool 7) b)) (not (= ((_ bit2bool 7) a) ((_ bit2bool 7) (bvadd a b)))))
    (bvssubo a b) => (and (not (= ((_ bit2bool 7) a) ((_ bit2bool 7) b))) (not (= ((_ bit2bool 7) a) ((_ bit2bool 7) (bvsub a b)))))
    (bvumulo a b) => (not (bvumul_noovfl a b))
    (bvsmulo a b) => (not (and (bvsmul_noovfl a b) (bvsmul_noudfl a b)))
    (bvumul_noovfl a b) => (= ((_ extract 15 8) (bvmul ((_ zero_extend 8) a) ((_ zero_extend 8) b))) #x00)
    (bvsmul_noovfl a b) => (bvsle (bvmul ((_ sign_extend 8) a) ((_ sign_extend 8) b)) #x007f)
    (bvsmul_noudfl a b) => (bvsle #xff80 (bvmul ((_ sign_extend 8) a) ((_ sign_extend 8) b)))
    (bvumul_noovfl a #x01) => true
    (bvsmul_noovfl a #x00) => true
    (bvsmul_noudfl a #x01) => true
    (bvsmul_noudfl #x80 #x02) => false
    (ite c (concat #x0 h) (concat #x0 l)) => (concat #x0 (ite c h l))
    (ite c ((_ sign_extend 4) h) ((_ sign_extend 4) l)) => ((_ sign_extend 4) (ite c h l))
    (ite (= ((_ extract 0 0) a) #b1) #b1 #b0) => ((_ extract 0 0) a)
    (ite (= a b) a b) => b
    (ite (= ((_ extract 0 0) a) #b1) #x01 #x00) => ((_ zero_extend 7) ((_ extract 0 0) a))
    (distinct #b00 #b01 #b10 #b11 ((_ extract 1 0) a)) => false
    """, prelude=BV)

    # Parameters are part of the guard, not global harness defaults.
    for row, options in {
        301: "flat:true", 302: "flat:true", 305: "flat:false",
        307: "bv_sort_ac:true", 308: "bv_sort_ac:true",
        309: "som:false", 310: "som:true flat:true som_blowup:16",
        311: "hoist_mul:true som:false", 312: "hoist_ite:true",
        315: "mul2concat:true", 316: "mul2concat:false arena_lookahead:true",
        335: "flat:true", 336: "flat:true", 337: "bv_sort_ac:true",
        344: "bv_not_simpl:true", 345: "bv_not_simpl:false",
        347: "bv_not_simpl:true", 348: "bv_not_simpl:true",
        350: "arena_lookahead:true", 352: "arena_lookahead:true",
        355: "arena_lookahead:true", 356: "arena_lookahead:true",
        371: "bv_extract_prop:true", 372: "bv_extract_prop:false",
        373: "bv_extract_prop:true", 374: "bv_extract_prop:true",
        375: "bv_extract_prop:false", 376: "bv_extract_prop:false",
        377: "bv_extract_prop:false arena_lookahead:true", 378: "bv_extract_prop:true",
        380: "elim_sign_ext:false", 384: "elim_sign_ext:false",
        385: "elim_sign_ext:false", 387: "elim_sign_ext:true",
        392: "elim_sign_ext:false", 394: "elim_sign_ext:false",
        413: "bv_sort_ac:false", 415: "bv_le_extra:true",
        416: "bv_le_extra:true", 417: "bv_le_extra:true",
        418: "bv_le_extra:true", 419: "bv_le_extra:true bv_sort_ac:true",
        420: "bv_le_extra:true bv_sort_ac:true",
        423: "bv_le2extract:true", 424: "bv_le2extract:true",
        425: "bv_le2extract:true", 429: "bit2bool:true",
        430: "bit2bool:true", 431: "bit2bool:true", 432: "bit2bool:true",
        433: "split_concat_eq:true", 435: "split_concat_eq:false",
        445: "blast_eq_value:true", 480: "mkbv2num:true",
        514: "hi_div0:true", 515: "hi_div0:true", 516: "hi_div0:true",
        517: "hi_div0:false", 518: "hi_div0:true", 519: "hi_div0:true",
        520: "hi_div0:false", 522: "hi_div0:true", 523: "hi_div0:true",
        524: "hi_div0:false", 525: "hi_div0:true", 526: "hi_div0:false",
        527: "hi_div0:false", 544: "elim_sign_ext:false",
        546: "bv_ite2id:true", 547: "bv_ite2id:true",
    }.items():
        CASES[row]["options"] = options
    for row in (384, 385, 446):
        CASES[row]["exact"] = True

    # The historical arena-only row has no tick after its incorrect NOT-XOR
    # description was retired; do not fall back to the legacy normal form.
    CASES[342]["engine"] = "arena"

    # These certified producers must see their original child constructors.
    # A full bottom-up driver expands positive zero extensions and SBV2INT
    # before the parent can match, and may revisit a retained extension result.
    # Single-node reduction tests the emitted AST itself, without either loss.
    for row in (384, 385, 492, 493):
        CASES[row]["engine"] = "certified"
        CASES[row]["exact"] = True

    # Blast exactly the eight bit equalities, rather than relying on a second
    # distributivity law to identify two different Boolean normal forms.
    CASES[445]["expected"] = "(and " + " ".join(
        f"(not (or (= ((_ extract {i} {i}) a) #b1) "
        f"(= ((_ extract {i} {i}) b) #b1)))" for i in range(8)) + ")"

    for row, reason in {
        288: "Unary OP_BSUB cannot be a well-sorted AST with the genuine fixed-binary, non-associative BV declaration. bv_decl_plugin::mk_func_decl and ast_manager::mk_app reject its arity; rewrite_arena::mk_app independently rejects it. A local reducer can consume an argument vector, but extracting an equality proof for a genuine unary SUB source requires a declaration/AST representation change, not a fixture-only constructor.",
        296: "N-ary OP_BSUB cannot be a well-sorted AST with the genuine fixed-binary, non-associative BV declaration. Plugin and AST constructors reject its arity, and the arena independently checks it. legacy-bv-local can test the reducer's argument-vector branch but cannot supply a well-sorted n-ary SUB source for the required extracted equality proof without a declaration/AST representation change.",
        340: "N-ary OP_BNAND/OP_BNOR cannot be well-sorted ASTs with their genuine fixed-binary, non-associative BV declarations. Plugin and AST constructors reject these arities, and the arena independently checks them. Testing mk_app_core on argument vectors alone does not provide the well-sorted n-ary source required for extracted equality proofs; fake family-tagged declarations would bypass the declaration contract.",
    }.items():
        del CASES[row]
        UNSUPPORTED[row] = reason
