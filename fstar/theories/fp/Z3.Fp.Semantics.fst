module Z3.Fp.Semantics

(* ----------------------------------------------------------------- *)
(* Values                                                              *)
(* ----------------------------------------------------------------- *)

(* sign: `false` = positive, `true` = negative (matches the FPA sign
   bit convention: 0 = positive, 1 = negative, used throughout
   fpa_rewriter.cpp / fpa2bv_converter.cpp). *)
