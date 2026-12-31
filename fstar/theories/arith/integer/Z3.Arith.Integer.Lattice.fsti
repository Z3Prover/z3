module Z3.Arith.Integer.Lattice

module C = Z3.Arith.Linear.Certificate
module G = Z3.Arith.Linear.GomorySyntax

val candidate (context:C.certificate) (index:nat) : option G.certificate
