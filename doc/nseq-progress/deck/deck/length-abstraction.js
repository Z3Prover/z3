window.CracktroDeck.slide({
  id: "length-abstraction",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("regex-engine", {
      cls: "ck-stub",
      kick: "Regex engine · Peak · Code ↔ consequence split",
      heading: "Refuting without reading a letter",
      status: "Measured",
      quiet: "code beside its consequence; both neighbours are live",
      thesis: "Length abstractions refute memberships without reading a letter, by bounds, length sets and letter counts; two defects shipped in 5.5.0, and after the fix the hard case answers unknown.",
      beats: [
        {
          text: "For each plain membership, propagation adds the regex's length set to arithmetic, a counter per star, union and loop, so a union such as (aa)*|(aaa)* keeps both progressions; extended regexes are not encoded.",
          visual: "code-listing of the length-set encoding; the ruler under the tape marks both progressions",
        },
        {
          text: "A letter-count check counts up to six frequent letters modulo 2 to 5 and refutes when no assignment of residues meets every membership and equation; a pass with more than 1,000,000 assignments is skipped.",
          visual: "code-listing of the letter-count check; residue dials turn under each letter cell",
        },
        {
          text: "On three tiny unsat formulas the release decides within one search node: l1 after 4 length-set lemmas, and l2, a union with a length above 100 that is 1 mod 6, after 11.",
          visual: "notes: l1, l2 and m6 on the 5.5.0 release; lemma counters tick on the ruler",
        },
        {
          text: "Two defects shipped in 5.5.0: one could loop forever, and length-set counters keyed without the regex's id merged across equated regexes and answered unsat on satisfiable formulas; after the fix of 2026-12-09 that formula answers unknown.",
          visual: "code-listing of the counter key; notes: l3 is unsat on the 5.5.0 wheel and unknown after the fix, and l3b, the same formula with witness values added, is sat",
        },
        {
          text: "Why it matters: the Lean model now proves all three abstractions sound, with the counters keyed by the regex's id as the fix requires; its five modules came after the 5.5.0 tag.",
          visual: "panel “lean/README.md: module table rows for the length abstractions”; notes: 223 declarations in five modules",
        },
      ],
      intro: [
        ["Layout", "Code ↔ consequence split: an abstraction's code beside the ruler and dials it sets"],
        ["World", "token tape"],
        [
          "Rendering",
          "code-listing for the C++ engines; Markdown excerpts inside .lean files are not panels; the only panel is the lean/README.md module table.",
        ],
      ],
      limits: [
        "After the fix l3 answers unknown, not sat; the slide never says it is solved.",
        "The modulus range, the letter count and the assignment cap are fixed in code, not parameters.",
        "The length-set encoding covers classical regexes only; intersection and complement are not encoded.",
      ],
      chips: [
        {
          label: "seq_parikh.h: encode_length_set",
          badge: "C++",
          tip: "For every active plain membership s ∈ R, mem_propagation adds the visit-count encoding of seq::parikh::encode_length_set to the arithmetic backend, each lemma with the membership's dependency under the tag seq-mem-length-set.",
          lit: "1",
          ev: "ev-length-set",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_parikh.h?plain=1#L161-L169",
        },
        {
          label: "seq_mem_facet.cpp: the letter-count refutation",
          badge: "C++",
          tip: "check_letter_conflict counts letters modulo m.",
          lit: "2",
          ev: "ev-letter",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_mem_facet.cpp?plain=1#L120-L129",
        },
        {
          label: "Three length refutations",
          badge: "Measured",
          tip: "On three tiny unsat formulas the 5.5.0 release decides within one search node. l1 is the len_abs header's example, z ∈ (aaaa)*, w ∈ (bbbbbb)* and |z| + 1 = |w|: one node, closed after 4 length-set lemmas. l2 asks for x ∈ (aa)*|(aaa)* with a length above 100 that is 1 mod 6, the union case a single…",
          lit: "3",
          ev: "ev-outcome",
        },
        {
          label: "seq_parikh.h: the counter key after the fix",
          badge: "C++",
          tip: "Two defects of these engines shipped in 5.5.0 and were fixed on 2026-12-09. len_abs::gcd() could loop forever on an unbounded length set whose minimum lies near UINT_MAX, a hang reachable at assertion time whatever the string solver (PR #12053; the code dates from PR #10472).",
          lit: "4",
          ev: "ev-fixes",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/src/ast/seq/seq_parikh.h?plain=1#L176-L180",
        },
        {
          label: "lean/README.md: module table rows for the length abstractions",
          badge: "Markdown",
          tip: "The Lean model proves the steps of all three abstractions sound for its own definitions: ProfileAbs.lean and LetterCount.lean the letter-count refutation, LenAbs.lean and LengthAbs.lean len_abs, rex::info and its three uses, and LengthSet.lean the visit-count encoding, whose counters it keys by (s…",
          lit: "5",
          ev: "ev-lean",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L324-L329",
        },
      ],
      more: 1,
      panels: [
        {
          lit: "5",
          title: "lean/README.md: module table rows for the length abstractions",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "lean/README.md: module table rows for the length abstractions",
            file: "lean/README.md",
            first: 324,
            lines: [
              "| `ProfileAbs.lean` | `seq::profile_abs`, the residues of `#σ(w) mod m` over the words of a regex | `run_sound`, `residuesIn_sound`, `memoOK_init` |",
              "| `LetterCount.lean` | `check_letter_conflict`, the letter-count refutation of the mem facet | `search_iff`, `check_sound`, `WalkInv.letter_conflict` |",
              "| `LenAbs.lean` | `len_abs`, the length abstraction of a regex: bounds, period and residues | `residuesMod_sound`, `gcdA_dvd`, `concat_sound`, `meet_sound`, `star_sound`, `loop_sound`, `wf_loop` |",
              "| `LengthAbs.lean` | `rex::info` (nullability and `len_abs`), the min- and max-length lemmas, `can_be_member`, `mem_parikh_split` | `nl_sound`, `infoLen_sound`, `canBeMember_sound`, `WalkInv.mem_min_length`, `WalkInv.mem_max_length`, `WalkInv.parikh_conflict` |",
              "| `LengthRules.lean` | `seq-eq-position`, `seq-mem-disjoint-letter-length`, `mem_var_bounds_propagation` (`mk_loop_proper`), assumption literals | `WalkInv.eq_position`, `disjoint_letter_iff`, `WalkInv.disjoint_letter`, `L_varBoundsRE`, `WalkInv.mem_length_bounds`, `WalkInv.assume` |",
              "| `LengthSet.lean` | `encode_length_set`, the visit-count length encoding of a membership (`seq-mem-length-set`) | `enc_sound`, `encodeLengthSet_sound`, `wit_good`, `counters_wellOrdered`, `counterSkolems_append`, `WalkInv.mem_length_set` |",
            ],
            mark: [324, 325, 326, 329],
            note: "The module table maps profile_abs and check_letter_conflict to ProfileAbs.lean and LetterCount.lean, len_abs and rex::info to LenAbs.lean and LengthAbs.lean, and encode_length_set to LengthSet.lean.",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/lean/README.md?plain=1#L324-L329",
          }),
        },
      ],
      dense: true,
    });
    return { group: "regex-engine", notes: "What: Storyboard stub for Refuting without reading a letter: Code ↔ consequence split: an abstraction's code beside the ruler and dials it sets.\nWhy: Length abstractions refute memberships without reading a letter, by bounds, length sets and letter counts; two defects shipped in 5.5.0, and after the fix the hard case answers unknown.\nWhen: Quiet: code beside its consequence; both neighbours are live", el: sb.el, ...sb.hooks };
  },
});
