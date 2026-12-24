### nseq: Z3's sequence solver {#title}

#### Summary

The thesis with a live opening.

#### Keywords

nseq, sequence solver, search tree, overview

#### Captions

- Can one search tree carry everything a string solver must answer for?
- nseq solves strings as one search over facets whose facts carry their dependencies: refutations become conflict clauses, the cache reuses refuted cores, proof steps become checkable obligations, and a Lean model proves the walk sound under stated assumptions.
