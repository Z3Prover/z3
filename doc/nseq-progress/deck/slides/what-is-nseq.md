### Where strings go inside Z3 {#what-is-nseq}

#### Summary

What nseq is and who sends strings to it.

#### Keywords

SMT core, string solver, front ends, default solver

#### Captions

- Start simple: what is nseq, and where does it sit inside Z3?
- SMT-LIB files and API calls reach Z3's SMT core, which hands string, sequence and regex literals to nseq, the default string solver since release 5.5.0, which removed the classic one.
