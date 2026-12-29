module Z3.Native.Checker

open FStar.All
module N = Z3.Native.Api
module Root = Z3.Document.Soundness

val check (assertions:list N.ast) (proof:N.ast) : ML Root.root_verdict
