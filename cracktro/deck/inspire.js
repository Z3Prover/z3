// Interlude: who checks the checker?
window.CracktroDeck.slide({
  id: "inspire",
  build: () => {
    const { aw } = window.CracktroDeck;
    return aw.concept({
      id: "inspire",
      group: "inspire",
      notes: "What: The turning point of the talk: Z3 checks other people's reasoning, and the agents are a way to keep checking Z3 itself, continuously, with a person deciding what lands.\nWhy: It frames every workflow that follows as a checker for the checker rather than a code generator.\nWhen: Pause here; the flipping tiles are a metaphor (code turning into checked work), not data.",
      kicker: "Interlude",
      problem: "Z3 checks everyone's reasoning.",
      answer: ["Who checks Z3?"],
      visual: aw.tiles({ glyphs: ["check", "shieldCheck", "issue", "pr", "sat", "unsat", "∀", "∃"], rand: aw.rand(3) }),
    });
  },
});
