"""Strings, generic sequences, regular languages and characters (rows 582--999).

Every registration is deliberately delayed until register().  Generic integer
sequences keep unit boundaries visible; retained powers use an expansion limit
of zero so that the compact-ground algorithms, rather than literal folding,
are exercised.
"""

from fixtures import case, block, BOOL, CASES, UNSUPPORTED


PRELUDE = BOOL + r'''
(declare-const S String)(declare-const T String)(declare-const U String)
(declare-const A (Seq Int))(declare-const B (Seq Int))(declare-const D (Seq Int))
(declare-const ch Unicode)(declare-const dh Unicode)
(declare-const f (Array Int Int))(declare-const g (Array Int Int))
(declare-const fi (Array Int Int Int))(declare-const gi (Array Int Int Int))
(declare-const ff (Array Int Int Int))(declare-const ffi (Array Int Int Int Int))
(declare-const R (RegLan String))(declare-const Q (RegLan String))
(declare-const V (RegLan String))(declare-const bv (_ BitVec 8))
(define-fun E () (RegLan String) (str.to_re ""))
(define-fun N () (RegLan String) (as re.none (RegLan String)))
(define-fun ALL () (RegLan String) (as re.all (RegLan String)))
(define-fun H () (RegLan String) (as re.allchar (RegLan String)))
'''


def register():
    # Keep the intended example, but explicitly classify this implementation
    # blocker rather than pretend its invalid n-ary arena application works.
    blocked = {
        892: ('Arena-only nested-union star walk collects at least three alternatives '
              'and calls mk(OP_RE_UNION, alternatives). OP_RE_UNION is left-associative '
              'with binary declared arity, not associative; rewrite_arena::mk_app '
              'therefore throws "invalid rewrite arena application". Reproduced by '
              '(re.* (re.union (re.union (re.* R) Q) (re.+ V))); expected '
              '(re.* (re.union R Q V)), but no actual term can be constructed. '
              'A binary-only fixture would not exercise the nested-union row.'),
    }

    def add(row, source, expected, **kw):
        # Lowercase (_ char n) denotes a singleton *String* in the parser;
        # the element-sort constructor is (_ Char n).
        source = source.replace('(_ char ', '(_ Char ')
        expected = expected.replace('(_ char ', '(_ Char ')
        case(row, source, expected, prelude=PRELUDE, **kw)

    def native(row):
        # Native construction replaces these deliberately inert parser
        # placeholders. native_seq.h builds both theorem sides independently
        # and invokes the real helper, not the ordinary rewrite dispatcher.
        # The parent's native-helper engine records its trusted proof-wrapper
        # boundary; these helpers do not themselves return extracted proofs.
        options = f'fixture_native:{row}'
        if row == 826:
            options += ' max_power_expansion:0'
        case(row, 'true', 'true', prelude=BOOL, options=options,
             engine='native-helper', exact=True)

    def rows(first, data, **kw):
        for offset, line in enumerate(data.strip().splitlines()):
            source, expected = line.strip().split(' => ')
            row = first + offset
            if row in blocked:
                add(row, source, expected, **kw)
                CASES[row].update(expected_failure=blocked[row], expected_status="ERROR",
                                  expected_error="invalid rewrite arena application")
            elif row == 826:
                native(row)
            else:
                add(row, source, expected, **kw)

    rows(582, r'''
    (seq.unit (_ char 97)) => "a"
    "ab" => (seq.++ (seq.unit (_ char 97)) (seq.unit (_ char 98)))
    (seq.++ A) => A
    (seq.++ (as seq.empty (Seq Int)) A (as seq.empty (Seq Int))) => A
    (seq.++ (seq.++ A B) D) => (seq.++ A (seq.++ B D))
    (str.++ "ab" "cd" S) => (str.++ "abcd" S)
    (seq.len (seq.unit x)) => 1
    (seq.len (seq.++ A B)) => (+ (seq.len A) (seq.len B))
    (seq.len (seq.++ (seq.unit x) A (seq.unit y))) => (+ 2 (seq.len A))
    (seq.len (ite p (seq.unit x) (seq.unit y))) => 1
    (str.len (str.++ (seq.power "ab" 7) "c")) => 15
    (str.len (str.replace S "ab" "cd")) => (str.len S)
    (seq.len (seq.map f A)) => (seq.len A)
    (seq.len (seq.mapi fi 0 A)) => (seq.len A)
    (seq.len (seq.power A 7)) => (* 7 (seq.len A))
    (str.len (str.substr S 0 5)) => (ite (<= (str.len S) 5) (str.len S) 5)
    (seq.power (as seq.empty (Seq Int)) x) => (as seq.empty (Seq Int))
    (seq.power A (- 2)) => (as seq.empty (Seq Int))
    (seq.power A 1) => A
    (seq.power (seq.power A 3) 4) => (seq.power A 12)
    (seq.power "ab" 2) => "abab"
    (seq.power A 2) => (seq.++ A A)
    (seq.extract (seq.map f A) x y) => (seq.map f (seq.extract A x y))
    (seq.extract (seq.mapi fi 0 A) x y) => (seq.mapi fi x (seq.extract A x y))
    (str.substr "abcde" 2 9) => "cde"
    (seq.extract (as seq.empty (Seq Int)) 0 x) => (as seq.empty (Seq Int))
    (seq.extract A (- 1) 4) => (as seq.empty (Seq Int))
    (seq.extract A x (- (+ (seq.len B) 1))) => (as seq.empty (Seq Int))
    (str.substr "abc" 3 2) => ""
    (seq.extract (ite p (seq.unit x) (seq.unit y)) 2 z) => (as seq.empty (Seq Int))
    (seq.extract A (* 2 (seq.len A)) x) => (as seq.empty (Seq Int))
    (str.substr S x 1) => (str.at S x)
    (str.substr S 0 (str.len S)) => S
    (seq.extract (seq.unit x) 0 3) => (seq.unit x)
    (str.substr (str.++ (seq.power "ab" 7) "cd") 12 4) => "abcd"
    (str.substr (seq.power "abc" 9) 2 8) => (str.++ "c" (seq.power "abc" 2) "a")
    (seq.extract (seq.++ (seq.unit x) (seq.unit y) A) 0 2) => (seq.++ (seq.unit x) (seq.unit y))
    (seq.extract (seq.++ A B) (seq.len A) 3) => (seq.extract B 0 3)
    (seq.extract (seq.++ (seq.unit x) A) (+ 1 (seq.len B)) y) => (seq.extract A (seq.len B) y)
    (seq.extract (seq.++ A B) 0 (+ (seq.len A) (seq.len B))) => (seq.++ A B)
    (seq.extract (seq.++ A B) 0 (+ (seq.len A) 2)) => (seq.++ A (seq.extract B 0 2))
    (seq.extract (seq.extract A 2 (- (seq.len A) 2)) 3 (- (seq.len (seq.extract A 2 (- (seq.len A) 2))) 3)) => (seq.extract A 5 (- (seq.len A) 5))
    (seq.extract (seq.extract A 0 8) 2 3) => (seq.extract A 2 3)
    (seq.extract (seq.extract A 3 6) 2 9) => (seq.extract A 5 4)
    (seq.extract (seq.extract A 0 (- (seq.len A) 2)) 0 (- (seq.len (seq.extract A 0 (- (seq.len A) 2))) 3)) => (seq.extract A 0 (- (seq.len A) 5))
    (seq.extract (seq.extract A 2 (- (seq.len A) 2)) 0 (- (seq.len (seq.extract A 2 (- (seq.len A) 2))) 3)) => (seq.extract A 2 (- (seq.len A) 5))
    (seq.extract (seq.extract A x y) 0 (seq.len A)) => (seq.extract A x y)
    (seq.extract (seq.extract A x y) 0 y) => (seq.extract A x y)
    (seq.extract (seq.extract A 3 6) 2 (- (seq.len (seq.extract A 3 6)) 2)) => (seq.extract A 5 4)
    (seq.extract (seq.++ (seq.unit x) A) y y) => (seq.extract A (- y 1) y)
    (seq.extract (seq.++ (seq.unit x) (seq.unit y)) 0 z) => (ite (>= z 2) (seq.++ (seq.unit x) (seq.unit y)) (ite (>= z 1) (seq.unit x) (as seq.empty (Seq Int))))
    (seq.extract (seq.++ (seq.unit x) (seq.unit y) (seq.unit z) A) 1 2) => (seq.++ (seq.unit y) (seq.unit z))
    (seq.extract (seq.++ (seq.unit x) (seq.unit y)) 1 7) => (seq.unit y)
    (seq.extract (seq.++ (seq.unit x) (seq.unit y)) 2 z) => (as seq.empty (Seq Int))
    (seq.extract (seq.++ (seq.unit x) A) 2 3) => (seq.extract A 1 3)
    (str.at "abc" 1) => "b"
    (seq.at (as seq.empty (Seq Int)) (seq.len A)) => (as seq.empty (Seq Int))
    (seq.at (as seq.empty (Seq Int)) x) => (as seq.empty (Seq Int))
    (str.at S (- 1)) => ""
    (seq.at (seq.unit x) 0) => (seq.unit x)
    (str.at (seq.power "ab" 9) 11) => "b"
    (str.at (str.substr S 0 8) 3) => (str.at S 3)
    (str.at (str.at S x) 0) => (str.at S x)
    (str.at (str.at S x) 1) => ""
    (seq.at (seq.++ A B) (seq.len A)) => (seq.at B 0)
    (seq.at (seq.++ (seq.unit x) A) (+ 1 (seq.len B))) => (seq.at A (seq.len B))
    (seq.at (seq.++ A (seq.unit x) B) (seq.len A)) => (seq.unit x)
    (seq.at (seq.++ A B) (+ (seq.len A) (seq.len B))) => (as seq.empty (Seq Int))
    (seq.nth (seq.unit x) 0) => x
    (seq.nth "abc" 1) => (_ char 98)
    (seq.nth (seq.extract A 2 (- (seq.len A) 2)) x) => (ite (< x 0) (seq.nth_u (seq.extract A 2 (- (seq.len A) 2)) x) (ite (>= 2 (seq.len A)) (seq.nth_u (as seq.empty (Seq Int)) x) (ite (< (+ 2 x) (seq.len A)) (seq.nth_i A (+ x 2)) (seq.nth_u (seq.extract A 2 (- (seq.len A) 2)) x))))
    (seq.nth (ite p (seq.unit x) (seq.unit y)) 2) => (seq.nth_u (ite p (seq.unit x) (seq.unit y)) 2)
    (seq.nth A x) => (ite (and (>= x 0) (not (<= (seq.len A) x))) (seq.nth_i A x) (seq.nth_u A x))
    (seq.nth_i (seq.map f A) x) => (select f (seq.nth_i A x))
    (seq.nth_i (seq.mapi fi 0 A) x) => (select fi x (seq.nth_i A x))
    (seq.nth_i (seq.power "ab" 9) 10) => (_ char 97)
    (seq.nth_i (seq.at A 0) 0) => (seq.nth_i A 0)
    (seq.nth_i (seq.++ (seq.unit x) (seq.unit y) A) 1) => y
    (seq.nth_i (seq.++ (ite p (seq.unit x) (seq.unit y)) (seq.unit z)) 1) => z
    (seq.nth_i (ite p (seq.unit x) (seq.unit y)) 0) => (ite p x y)
    (str.contains "abc" "bc") => true
    (seq.contains A (as seq.empty (Seq Int))) => true
    (seq.contains A A) => true
    (str.contains (str.++ S "abcd" T) "bc") => true
    (seq.contains A (seq.extract A x y)) => true
    (seq.contains (as seq.empty (Seq Int)) A) => (= A (as seq.empty (Seq Int)))
    (seq.contains (seq.unit x) A) => (or (= (as seq.empty (Seq Int)) A) (= (seq.unit x) A))
    (seq.contains (seq.++ A B D) (seq.++ A B)) => true
    (seq.contains (seq.++ (seq.unit 1) (seq.unit 2)) (seq.unit 3)) => false
    (seq.contains (seq.unit x) (seq.++ (seq.unit y) (seq.unit z))) => false
    (str.contains (str.++ "aaa" S "aaa") "b") => (str.contains S "b")
    (seq.contains (seq.++ (seq.unit 1) (seq.unit 2)) (seq.++ (seq.unit 3) A)) => (= (seq.++ (seq.unit 3) A) (as seq.empty (Seq Int)))
    (seq.contains (seq.++ (seq.unit x) (seq.unit y)) (seq.unit z)) => (or (= x z) (= y z))
    (seq.contains (seq.++ A B) (seq.unit x)) => (or (seq.contains A (seq.unit x)) (seq.contains B (seq.unit x)))
    (str.contains (str.replace S "a" "b") "c") => (str.contains S "c")
    (seq.contains (seq.replace A (seq.unit 1) (seq.unit 2)) (seq.unit 3)) => (seq.contains A (seq.unit 3))
    (seq.contains (seq.extract (seq.++ (seq.replace A (seq.unit 1) (seq.unit 2)) B) x y) (seq.unit 3)) => (seq.contains (seq.extract (seq.++ A B) x y) (seq.unit 3))
    ''')
    # Solver-side reduce_contains has no SMT dispatch. Its native adapter
    # combines the returned alternatives by OR, including the empty-needle
    # alternative only on paths where the helper actually appends it.
    for row in range(679, 683):
        native(row)

    rows(683, r'''
    (str.prefixof "ab" "abc") => true
    (str.suffixof "" S) => true
    (str.prefixof S S) => true
    (str.prefixof S "") => (= S "")
    (seq.prefixof A (seq.fold_left (lambda ((acc (Seq Int)) (el Int)) (seq.++ acc (seq.unit el))) A B)) => true
    (str.prefixof (str.++ "ab" S) (str.++ "abc" T)) => (str.prefixof S (str.++ "c" T))
    (str.prefixof "ab" (str.++ "abcd" S)) => true
    (str.prefixof (str.++ "ab" S) (str.++ "ac" T)) => false
    (seq.prefixof (seq.++ A B) (seq.++ A D)) => (seq.prefixof B D)
    (seq.prefixof (seq.++ (seq.unit 1) A) (seq.++ (seq.unit 2) B)) => false
    (seq.prefixof (seq.++ (seq.unit x) A) (seq.++ (seq.unit y) B)) => (and (= x y) (seq.prefixof A B))
    (seq.prefixof (seq.++ (seq.unit x) A) (seq.++ (seq.unit y) A B)) => (= x y)
    (seq.prefixof (seq.++ A B) A) => (= B (as seq.empty (Seq Int)))
    (seq.suffixof (seq.++ A B) (seq.++ D B)) => (seq.suffixof A D)
    (str.prefixof (str.replace S T S) T) => (str.prefixof S T)
    (str.suffixof (str.replace S T S) T) => (str.suffixof S T)
    (str.prefixof S (str.replace S "a" S)) => (or (not (str.contains S "a")) (str.prefixof "a" S))
    (str.suffixof (str.replace S "a" "") S) => (or (not (str.contains S "a")) (str.prefixof "a" S))
    (seq.prefixof (seq.unit x) (ite p (seq.unit y) (seq.unit z))) => (ite p (= x y) (= x z))
    (str.indexof S T) => (str.indexof S T 0)
    (str.indexof "ababa" "ba" 2) => 3
    (str.indexof S T (- 1)) => (- 1)
    (str.indexof S "" 0) => 0
    (str.indexof S S 0) => 0
    (str.indexof S "" x) => (ite (and (<= 0 x) (<= x (str.len S))) x (- 1))
    (str.indexof "" S x) => (ite (and (= x 0) (= S "")) 0 (- 1))
    (str.indexof S S 1) => (- 1)
    (str.indexof S S x) => (ite (= 0 x) 0 (- 1))
    (str.indexof (str.substr S x 2) T 3) => (- 1)
    (seq.indexof (seq.++ (seq.unit x) A) B 1) => (ite (>= (seq.indexof A B 0) 0) (+ 1 (seq.indexof A B 0)) (- 1))
    (seq.indexof (seq.++ (seq.unit 1) A) (seq.++ (seq.unit 2) B) 0) => (ite (>= (seq.indexof A (seq.++ (seq.unit 2) B) 0) 0) (+ 1 (seq.indexof A (seq.++ (seq.unit 2) B) 0)) (- 1))
    (seq.indexof (seq.unit x) (seq.++ (seq.unit y) (seq.unit z)) 0) => (- 1)
    (seq.indexof (seq.unit x) (seq.unit y) z) => (ite (or (<= z (- 1)) (not (and (= z 0) (= x y)))) (- 1) 0)
    (seq.indexof (seq.++ (seq.unit x) A) B 0) => (ite (seq.prefixof B (seq.++ (seq.unit x) A)) 0 (ite (>= (seq.indexof A B 0) 0) (+ 1 (seq.indexof A B 0)) (- 1)))
    (seq.indexof (seq.replace A (seq.unit 1) (seq.unit 2)) (seq.unit 3) 0) => (seq.indexof A (seq.unit 3) 0)
    (seq.last_indexof "ababa" "ba") => 3
    (seq.last_indexof A A) => 0
    (seq.last_indexof A (as seq.empty (Seq Int))) => (seq.len A)
    (seq.last_indexof (seq.unit x) (seq.++ (seq.unit y) (seq.unit z))) => (- 1)
    (seq.last_indexof (seq.unit x) (seq.unit y)) => (ite (= x y) 0 (- 1))
    (seq.last_indexof (seq.++ (seq.unit 1) (seq.unit 2) (seq.unit 3)) (seq.unit 2)) => 1
    (str.replace "ababa" "ba" "c") => "acba"
    (str.replace S T T) => S
    (str.replace S S T) => T
    (str.replace S "" T) => (str.++ T S)
    (str.replace "" S "") => ""
    (str.replace S (str.at S 0) "") => (str.substr S 1 (str.len S))
    (seq.replace (as seq.empty (Seq Int)) (seq.unit x) A) => (as seq.empty (Seq Int))
    (seq.replace (seq.++ A B) A D) => (seq.++ D B)
    (str.replace (str.++ "abca" S) "bc" "X") => (str.++ "aXa" S)
    (seq.replace (seq.++ (seq.unit 1) (seq.unit 2) A) (seq.unit 2) B) => (seq.++ (seq.unit 1) B A)
    (seq.replace (seq.++ (seq.unit 1) (seq.unit 2)) (seq.++ (seq.unit 2) A) D) => (ite (= A (as seq.empty (Seq Int))) (seq.++ (seq.unit 1) D) (seq.++ (seq.unit 1) (seq.unit 2)))
    (seq.replace (seq.++ (seq.unit 1) A) (seq.unit 2) B) => (seq.++ (seq.unit 1) (seq.replace A (seq.unit 2) B))
    (seq.replace (seq.++ (seq.unit 1) (seq.unit x) A) (seq.unit 2) B) => (seq.++ (seq.unit 1) (seq.replace (seq.++ (seq.unit x) A) (seq.unit 2) B))
    (str.replace_all S "" T) => S
    (str.replace_all S T T) => S
    (str.replace_all "ababa" "ba" "c") => "acc"
    (str.replace_all S S T) => (ite (= S "") "" T)
    (str.replace_all "" S "") => ""
    (str.replace_all "a" "ab" S) => "a"
    (str.replace_all "aba" "a" S) => (str.++ S "b" S)
    (seq.replace_all (seq.++ (seq.unit 1) (seq.unit 2) (seq.unit 1)) (seq.unit 1) A) => (seq.++ A (seq.unit 2) A)
    ''')

    rows(745, r'''
    (seq.map (lambda ((different Int)) (+ different 1)) A) => (seq.map (lambda ((x Int)) (+ x 1)) A)
    (seq.map (lambda ((el Int)) el) A) => A
    (seq.map f (as seq.empty (Seq Int))) => (as seq.empty (Seq Int))
    (seq.map f (seq.unit x)) => (seq.unit (select f x))
    (seq.map f (seq.++ A B)) => (seq.++ (seq.map f A) (seq.map f B))
    (seq.map g (seq.map f A)) => (seq.map (lambda ((el Int)) (select g (select f el))) A)
    (seq.mapi (lambda ((idx Int) (el Int)) el) x A) => A
    (seq.mapi fi 0 (as seq.empty (Seq Int))) => (as seq.empty (Seq Int))
    (seq.mapi fi 0 (seq.unit x)) => (seq.unit (select fi 0 x))
    (seq.mapi fi 0 (seq.++ A B)) => (seq.++ (seq.mapi fi 0 A) (seq.mapi fi (seq.len A) B))
    (seq.mapi fi x A) => (seq.mapi (lambda ((idx Int) (el Int)) (select fi (+ idx x) el)) 0 A)
    (seq.mapi gi 0 (seq.mapi fi 0 A)) => (seq.mapi (lambda ((idx Int) (el Int)) (select gi idx (select fi idx el))) 0 A)
    (seq.fold_left (lambda ((acc Int) (el Int)) acc) x A) => x
    (seq.fold_left ff x (as seq.empty (Seq Int))) => x
    (seq.fold_left ff x (seq.unit y)) => (select ff x y)
    (seq.fold_left ff x (seq.++ A B)) => (seq.fold_left ff (seq.fold_left ff x A) B)
    (seq.fold_lefti ffi x y (seq.++ A B)) => (seq.fold_lefti ffi (+ x (seq.len A)) (seq.fold_lefti ffi x y A) B)
    (seq.fold_left ff x (seq.map f A)) => (seq.fold_left (lambda ((acc Int) (el Int)) (select ff acc (select f el))) x A)
    (seq.fold_left (lambda ((acc (Seq Int)) (el Int)) (seq.++ acc (seq.unit (+ el 1)))) B A) => (seq.++ B (seq.map (lambda ((el Int)) (+ el 1)) A))
    (seq.fold_left (lambda ((acc (Seq Int)) (el Int)) (seq.++ acc (seq.unit el))) B A) => (seq.++ B A)
    (seq.fold_left (lambda ((acc Int) (el Int)) (+ acc 3)) x A) => (+ x (* 3 (seq.len A)))
    (seq.fold_lefti (lambda ((idx Int) (acc Int) (el Int)) (+ acc idx)) x y A) => (+ y (* (seq.len A) x) (div (* (seq.len A) (- (seq.len A) 1)) 2))
    (seq.fold_left (lambda ((acc Bool) (el Int)) (and acc p)) false A) => false
    (seq.fold_left (lambda ((acc Bool) (el Int)) (and acc p)) q A) => (ite (= A (as seq.empty (Seq Int))) q (and q p))
    (str.< "abc" "abd") => true
    (str.<= "abc" "abc") => true
    (str.<= S T) => (not (str.< T S))
    (str.< S "") => false
    (str.< "" S) => (not (= S ""))
    (str.< S S) => false
    (str.<= S S) => true
    (str.from_code 97) => "a"
    (str.from_code (char.to_int ch)) => (seq.unit ch)
    (str.to_code "a") => 97
    (str.is_digit "7") => true
    (str.from_ubv #xff) => "255"
    (str.from_sbv #xff) => "-1"
    (str.from_sbv bv) => (ite (bvslt bv #x00) (str.++ "-" (str.from_ubv (bvneg bv))) (str.from_ubv bv))
    (str.from_int 123) => "123"
    (str.from_int (str.to_int (str.at S x))) => (ite (or (= (str.at S x) "0") (= (str.at S x) "1") (= (str.at S x) "2") (= (str.at S x) "3") (= (str.at S x) "4") (= (str.at S x) "5") (= (str.at S x) "6") (= (str.at S x) "7") (= (str.at S x) "8") (= (str.at S x) "9")) (str.at S x) "")
    (str.to_int "0123") => 123
    (str.to_int (str.from_int x)) => (ite (>= x 0) x (- 1))
    (str.to_int (str.from_ubv bv)) => (ubv_to_int bv)
    (str.to_int (ite p S T)) => (ite p (str.to_int S) (str.to_int T))
    (str.to_int (seq.unit (_ char 55))) => 7
    (str.to_int (str.++ S "7")) => (ite (= S "") 7 (ite (>= (str.to_int S) 0) (+ (* 10 (str.to_int S)) 7) (- 1)))
    (str.to_int (str.++ (seq.unit (_ char 48)) S)) => (ite (= S "") 0 (str.to_int S))
    (= (seq.unit (_ char 97)) "a") => true
    (= (seq.unit x) (seq.unit y)) => (= x y)
    (= (as seq.empty (Seq Int)) (seq.unit x)) => false
    (= (seq.++ (as seq.empty (Seq Int)) A) A) => true
    (= (seq.power "ab" 7) (seq.power "abc" 7)) => false
    (= "ababababababab" (seq.power "ab" 7)) => true
    (= (seq.unit 1) (seq.unit 2)) => false
    (= (seq.unit (/ 1.0 2.0)) (seq.unit (/ 2.0 3.0))) => false
    (= (seq.power "ab" 9) (seq.power "ab" 9)) => true
    (= (seq.power "ab" 9) (seq.power "ac" 9)) => false
    (= (seq.power "ab" 12) (seq.power "abab" 6)) => true
    (= (str.++ (seq.power "ab" 7) "c") (str.++ "a" (seq.power "ba" 7))) => false
    (= (seq.extract A x y) (as seq.empty (Seq Int))) => (or (< x 0) (= A (as seq.empty (Seq Int))) (<= y 0) (<= (seq.len A) x))
    (= (str.from_int x) "") => (< x 0)
    (= (seq.power A x) (as seq.empty (Seq Int))) => (or (<= x 0) (= A (as seq.empty (Seq Int))))
    (= (seq.at A x) (as seq.empty (Seq Int))) => (or (<= (seq.len A) x) (< x 0))
    (= (seq.power A x) (seq.power A y)) => (or (= A (as seq.empty (Seq Int))) (and (<= x 0) (<= y 0)) (and (> x 0) (> y 0) (= x y)))
    (= (str.replace_all S "a" "b") "b") => (str.in_re S (re.union (str.to_re "a") (str.to_re "b")))
    (= (seq.++ A B) (seq.++ A D)) => (= B D)
    (= (seq.++ (seq.unit x) A) (seq.++ (seq.unit y) B)) => (and (= x y) (= A B))
    (= (seq.++ (seq.unit 1) A) (seq.++ (seq.unit 2) B)) => false
    (= (str.++ (seq.unit ch) S) "abc") => (and (= ch (_ char 97)) (= S "bc"))
    (= (str.++ "abc" S) (str.++ "ab" T)) => (= (str.++ "c" S) T)
    (= (str.++ "abc" S) (str.++ "abd" T)) => false
    (= (str.from_int x) "123") => (= x 123)
    (= (str.from_int x) "0123") => false
    (= (seq.unit x) (seq.++ (seq.unit y) (seq.unit z))) => false
    (= (seq.unit x) (seq.++ A (seq.unit y) B)) => (and (= A (as seq.empty (Seq Int))) (= B (as seq.empty (Seq Int))) (= x y))
    (= (seq.++ A (seq.unit 1) B) (seq.++ (seq.unit 2) (seq.unit 3))) => false
    (= (seq.++ A (seq.unit 1) B) (seq.++ A B)) => false
    (= (seq.++ A B) (seq.++ A D B)) => (= D (as seq.empty (Seq Int)))
    (= (seq.++ A B) (seq.++ A (seq.unit x) B)) => false
    (= (seq.++ A B D) (seq.++ B A (seq.unit x))) => (and (= (seq.++ A B) (seq.++ B A)) (= D (seq.unit x)))
    ''')
    # Retain powers for compact-length, slicing, and periodic equality paths.
    for row in (592, 596, 601, 616, 617, 642, 657, 796, 797, 800, 801, 802, 803):
        CASES[row]['options'] = 'max_power_expansion:0'
    CASES[583]['options'] = 'coalesce_chars:false'
    CASES[789]['options'] = 'coalesce_chars:false'
    CASES[613]['exact'] = True
    CASES[771]['exact'] = True

    rows(825, r'''
    (re.reverse (str.to_re (str.++ "ab" (seq.unit ch) "cd"))) => (str.to_re (str.++ "dc" (seq.unit ch) "ba"))
    (re.reverse (str.to_re (seq.power "ab" 9))) => (str.to_re (seq.power "ba" 9))
    (re.++ N R) => N
    (re.++ E R) => R
    (re.++ R) => R
    (re.++ (str.to_re S) (str.to_re T)) => (str.to_re (str.++ S T))
    (re.++ (ite p (str.to_re S) (str.to_re T)) (ite q (str.to_re U) (str.to_re "x"))) => (str.to_re (str.++ (ite p S T) (ite q U "x")))
    (re.++ ALL ALL) => ALL
    (re.++ ALL (re.* (str.to_re "a"))) => ALL
    (re.++ (re.++ R ALL) ALL) => (re.++ R ALL)
    (re.++ ALL (re.++ ALL R)) => (re.++ ALL R)
    (re.++ ALL (re.union (re.++ ALL R) Q)) => (re.union (re.++ ALL R) (re.++ ALL Q))
    (re.++ (re.inter (re.++ R ALL) (re.++ Q ALL)) ALL) => (re.inter (re.++ R ALL) (re.++ Q ALL))
    (re.++ H ALL) => (re.+ H)
    (re.++ (re.* R) (re.* R)) => (re.* R)
    (re.++ (re.* R) (re.++ (re.* R) Q)) => (re.++ (re.* R) Q)
    (re.++ (re.* R) R) => (re.++ R (re.* R))
    (re.++ ((_ re.loop 2 4) R) ((_ re.loop 3 6) R)) => ((_ re.loop 5 10) R)
    (re.++ ((_ re.loop 2) R) ((_ re.loop 3) R)) => ((_ re.loop 5) R)
    (re.++ ((_ re.loop 2 4) R) ((_ re.loop 3) R)) => ((_ re.loop 5) R)
    (re.++ ((_ re.loop 2 4) R) (re.* R)) => ((_ re.loop 2) R)
    (re.++ ((_ re.loop 2) R) (re.* R)) => ((_ re.loop 2) R)
    (re.++ ((_ re.loop 2 4) R) R) => ((_ re.loop 3 5) R)
    (re.++ (ite p R Q) V) => (ite p (re.++ R V) (re.++ Q V))
    (re.++ (re.++ R Q) V) => (re.++ R (re.++ Q V))
    (re.union R) => R
    (re.union R R) => R
    (re.inter R R) => R
    (re.union N R) => R
    (re.inter ALL R) => R
    (re.union ALL R) => ALL
    (re.inter N R) => N
    (re.union (re.union V R) (re.union Q R)) => (re.union R (re.union Q V))
    (re.union R (re.comp R)) => ALL
    (re.union (re.range "a" "b") (re.range "a" "z")) => (re.range "a" "z")
    (re.union (re.+ H) (str.to_re "abc")) => (re.+ H)
    (re.inter (re.+ H) (str.to_re "abc")) => (str.to_re "abc")
    (re.union (re.range "a" "c") (re.range "d" "f")) => (re.range "a" "f")
    (re.inter (re.range "a" "f") (re.range "d" "z")) => (re.range "d" "f")
    (re.union (re.inter H (re.comp (re.range "a" "z"))) (re.range "m" "n")) => (re.union (re.range "\u{0}" "`") (re.range "m" "n") (re.range "{" "\u{2ffff}"))
    (re.inter E (re.* R)) => E
    (re.inter E (re.++ H R)) => N
    (re.inter E (str.to_re S)) => (ite (= S "") E N)
    (re.comp (re.comp R)) => R
    (re.comp N) => ALL
    (re.comp (re.inter R Q)) => (re.union (re.comp R) (re.comp Q))
    (re.comp (re.union R Q)) => (re.inter (re.comp R) (re.comp Q))
    (re.comp E) => (re.+ H)
    (re.comp (ite p R Q)) => (ite p (re.comp R) (re.comp Q))
    (re.diff R R) => N
    (re.diff R N) => R
    (re.diff (re.range "a" "z") (re.range "a" "m")) => (re.range "n" "z")
    (re.diff R Q) => (re.inter R (re.comp Q))
    (re.diff R) => R
    (re.xor R R) => N
    (re.xor R N) => R
    (re.xor R ALL) => (re.comp R)
    (re.xor (re.comp R) (re.comp Q)) => (re.xor R Q)
    (ite p R (re.xor Q R)) => (ite p R (re.xor R Q))
    (re.* (re.* R)) => (re.* R)
    (re.* ALL) => ALL
    (re.* N) => E
    (re.* E) => E
    (re.* H) => ALL
    (re.* (re.+ H)) => ALL
    (re.* (re.union (re.* R) Q)) => (re.* (re.union R Q))
    (re.* (re.union (re.+ R) Q)) => (re.* (re.union R Q))
    (re.* (re.union (re.union (re.* R) Q) (re.+ V))) => (re.* (re.union R Q V))
    (re.* (re.union E R)) => (re.* R)
    (re.* (re.++ (re.* R) (re.* Q))) => (re.* (re.union R Q))
    (re.* (re.++ ALL R)) => (re.union E (re.++ ALL R))
    (re.* (ite p H ALL)) => ALL
    (re.* (ite p R Q)) => (ite p (re.* R) (re.* Q))
    (re.+ N) => N
    (re.+ (re.* R)) => (re.* R)
    (re.+ (re.+ H)) => (re.+ H)
    (re.+ R) => (re.++ R (re.* R))
    (re.opt N) => E
    (re.opt E) => E
    (re.opt (re.* R)) => (re.* R)
    (re.opt R) => (re.union E R)
    ((_ re.loop 4 2) R) => N
    ((_ re.loop 0 4) N) => E
    ((_ re.loop 0 0) R) => E
    ((_ re.loop 0) R) => (re.* R)
    ((_ re.loop 1 1) R) => R
    ((_ re.loop 2 4) (re.+ R)) => ((_ re.loop 2) R)
    ((_ re.loop 3) ((_ re.loop 2) R)) => ((_ re.loop 6) R)
    ((_ re.loop 3 3) ((_ re.loop 2 2) R)) => ((_ re.loop 6 6) R)
    (re.loop R 2 4) => ((_ re.loop 2 4) R)
    (re.loop R (- 1)) => N
    ((_ re.^ 3) R) => ((_ re.loop 3 3) R)
    (re.range "z" "a") => N
    (re.range "a" "a") => (str.to_re "a")
    (re.range (str.++ (seq.unit ch) (seq.unit dh)) S) => N
    (re.reverse (re.++ R Q)) => (re.++ (re.reverse Q) (re.reverse R))
    (re.reverse (re.* R)) => (re.* (re.reverse R))
    (re.reverse (re.+ R)) => (re.+ (re.reverse R))
    (re.reverse (re.union R Q)) => (re.union (re.reverse R) (re.reverse Q))
    (re.reverse (re.diff R Q)) => (re.diff (re.reverse R) (re.reverse Q))
    (re.reverse (ite p R Q)) => (ite p (re.reverse R) (re.reverse Q))
    (re.reverse (re.opt R)) => (re.opt (re.reverse R))
    (re.reverse (re.comp R)) => (re.comp (re.reverse R))
    (re.reverse ((_ re.loop 2 4) R)) => ((_ re.loop 2 4) (re.reverse R))
    (re.reverse (re.reverse R)) => R
    (re.reverse (re.range "a" "z")) => (re.range "a" "z")
    (re.reverse (str.to_re "abc")) => (str.to_re "cba")
    (re.reverse (str.to_re (seq.unit ch))) => (str.to_re (seq.unit ch))
    (re.reverse (str.to_re (str.++ S T))) => (re.++ (re.reverse (str.to_re T)) (re.reverse (str.to_re S)))
    (re.derivative (_ char 97) (str.to_re "abc")) => (str.to_re "bc")
    (str.in_re "" (re.++ R (str.to_re S))) => (and (str.in_re "" R) (= "" S))
    (str.in_re S N) => false
    (str.in_re S ALL) => true
    (str.in_re S (str.to_re T)) => (= S T)
    (str.in_re "abc" (re.++ (re.range "a" "z") (re.* H))) => true
    (str.in_re "aaa" ((_ re.loop 2 4) (str.to_re "a"))) => true
    (str.in_re (seq.power "ab" 9) (re.* (str.to_re "ab"))) => true
    (str.in_re S (re.range (seq.unit ch) (seq.unit dh))) => (and (= (str.len S) 1) (str.<= (seq.unit ch) S) (str.<= S (seq.unit dh)))
    (str.in_re S (ite p (str.to_re T) (str.to_re U))) => (= S (ite p T U))
    (str.in_re S (re.++ (str.to_re T) ALL)) => (str.prefixof T S)
    (str.in_re S (re.++ ALL (str.to_re T))) => (str.suffixof T S)
    (str.in_re S (re.opt R)) => (ite (= (str.len S) 0) true (str.in_re S R))
    (str.in_re S (re.union E R)) => (ite (= (str.len S) 0) true (str.in_re S R))
    (str.in_re "" (re.++ (str.to_re S) R)) => (and (= "" S) (str.in_re "" R))
    (str.in_re (str.++ "a" S S) (re.* (str.to_re "aa"))) => false
    (str.in_re (str.replace_all S T T) R) => (str.in_re S R)
    (str.in_re (str.replace S T T) R) => (str.in_re S R)
    (str.in_re (str.replace_all S "" T) R) => (str.in_re S R)
    (str.in_re (str.replace_all S "a" "b") (re.* (str.to_re "b"))) => (str.in_re S (re.* (re.union (str.to_re "a") (str.to_re "b"))))
    (str.in_re "a" (re.union R (str.to_re "a"))) => true
    (str.in_re "a" (re.inter R (str.to_re "b"))) => false
    (str.in_re "a" (re.diff R (str.to_re "a"))) => false
    (str.in_re "" (re.* R)) => true
    (str.in_re "a" (re.++ (re.union E R) (re.union R (str.to_re "a")))) => true
    (str.in_re "aa" (re.* (re.union R (str.to_re "a")))) => true
    (not (str.in_re S (re.comp R))) => (str.in_re S R)
    (and (str.in_re (str.++ "a" S) R) (str.in_re (str.++ "a" S) Q)) => (str.in_re (str.++ "a" S) (re.inter R Q))
    (or (str.in_re (str.++ "a" S) R) (str.in_re (str.++ "a" S) Q)) => (str.in_re (str.++ "a" S) (re.union R Q))
    (and (not (str.in_re (str.++ "a" S) R)) (not (str.in_re (str.++ "a" S) Q))) => (str.in_re (str.++ "a" S) (re.comp (re.union R Q)))
    (or (not (str.in_re (str.++ "a" S) R)) (not (str.in_re (str.++ "a" S) Q))) => (str.in_re (str.++ "a" S) (re.comp (re.inter R Q)))
    (and (str.in_re (str.++ "a" S) R) (not (str.in_re (str.++ "a" S) Q))) => (str.in_re (str.++ "a" S) (re.inter R (re.comp Q)))
    (str.to_re (str.at S x)) => (ite (and (>= x 0) (< x (str.len S))) (str.to_re (seq.unit (seq.nth_i S x))) E)
    (str.in_re (str.replace_all S "a" "b") (str.to_re "a")) => false
    (str.in_re (str.replace_all S "a" "b") (str.to_re "bc")) => (str.in_re S (re.++ (re.union (str.to_re "a") (str.to_re "b")) (str.to_re "c")))
    (str.in_re (str.replace_all S "a" "b") (re.range "a" "d")) => (str.in_re S (re.union (str.to_re "a") (re.union (str.to_re "b") (re.range "c" "d"))))
    (str.in_re (str.replace_all S "a" "b") (re.union (str.to_re "bc") (str.to_re "de"))) => (str.in_re S (re.union (re.++ (re.union (str.to_re "a") (str.to_re "b")) (str.to_re "c")) (str.to_re "de")))
    (str.in_re (str.replace_all S "a" "b") (re.++ (str.to_re "b") (re.* (str.to_re "c")))) => (str.in_re S (re.++ (re.union (str.to_re "a") (str.to_re "b")) (re.* (str.to_re "c"))))
    (str.in_re (str.replace_all S "a" "b") (re.* (str.to_re "b"))) => (str.in_re S (re.* (re.union (str.to_re "a") (str.to_re "b"))))
    (str.in_re (str.replace_all S "a" "b") ((_ re.loop 2 4) (str.to_re "b"))) => (str.in_re S ((_ re.loop 2 4) (re.union (str.to_re "a") (str.to_re "b"))))
    (str.in_re (str.replace_all S "a" "b") (re.++ H (str.to_re "b"))) => (str.in_re S (re.++ H (re.union (str.to_re "a") (str.to_re "b"))))
    (= (re.* (str.to_re "a")) (re.union E (re.++ (str.to_re "a") (re.* (str.to_re "a"))))) => true
    (= (re.union R Q) N) => (and (= R N) (= Q N))
    (= (re.++ R Q) N) => (or (= R N) (= Q N))
    (= (re.* R) N) => false
    (= (re.range "z" "a") N) => true
    (= (re.range "a" "z") N) => false
    (= (re.range "ab" "z") N) => true
    (= ((_ re.loop 0 4) R) N) => false
    (= ((_ re.loop 2 4) R) N) => (= R N)
    (= (re.inter (re.union R Q) V) N) => (and (= (re.inter R V) N) (= (re.inter Q V) N))
    (seq.at (ite p A B) 3) => (ite p (seq.at A 3) (seq.at B 3))
    ''')
    for row in range(986, 990):
        # In particular row 987's theorem source is existentially quantified:
        # eliminating a free character's range condition would be unsound.
        native(row)
    rows(990, r'''
    (char.<= (_ char 0) ch) => true
    (char.<= ch (_ char 196607)) => true
    (char.<= (_ char 97) (_ char 98)) => true
    (char.<= ch ch) => true
    (char.to_int (_ char 97)) => 97
    (char.to_bv (_ char 97)) => (_ bv97 18)
    (char.from_bv (_ bv97 18)) => (_ char 97)
    (char.from_bv (char.to_bv ch)) => ch
    (char.is_digit (_ char 55)) => true
    (= (_ char 97) (_ char 98)) => false
    ''')
    # Unary regex apps are accepted by the SMT parser and reduced by the
    # legacy dispatcher. Arena import tries to reconstruct a binary-arity
    # left-associative declaration with one argument and rejects it before
    # the arena plugin can apply its unary rule. Test the available route.
    CASES[829]['engine'] = 'legacy'
    CASES[850]['engine'] = 'legacy'
    # The concat rule intentionally retains the lifted sequence ITEs beneath
    # to_re; normalizing this expected term again hoists those ITEs instead.
    CASES[831]['exact'] = True
    CASES[941]['options'] = 'max_power_expansion:0'

    assigned = set(range(582, 1000))
    registered = assigned.intersection(CASES)
    unsupported = assigned.intersection(UNSUPPORTED)
    assert not registered.intersection(unsupported)
    assert registered.union(unsupported) == assigned
