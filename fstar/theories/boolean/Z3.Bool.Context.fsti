module Z3.Bool.Context

module N = Z3.Bool.NormalForm

val contextual_equivalent (s t:N.formula)
  : result:bool{result == N.contextual_equivalent s t}
