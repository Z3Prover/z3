// Community: changes since the last release become a draft for RELEASE_NOTES.md, as a discussion.
window.CracktroDeck.slide({
  id: "release-notes-updater",
  build: ({ h, head, em, card, at, steps, stepped }) => {
    const el = h("section", { class: "slide ct community" },
      head("release-notes-updater", ["A first draft, ", em("every week")], "Changes since the last release, written in the style of RELEASE_NOTES.md."),
      h("div", { class: "ct-cols" },
        card("Reads", "Three sources", h("ul", { class: "ct-list" }, h("li", {}, "scripts/VERSION.txt for the next version"), h("li", {}, "RELEASE_NOTES.md for the last release and the style"), h("li", {}, "commits and PRs since then"))),
        at(1, h("pre", { class: "ct-code", innerHTML: "<i>[Release Notes] discussion · illustrative</i>\n\n<b>Version 4.x.y</b>\n- New features\n  - …\n- Bug fixes\n  - …\n- Performance\n  - …" })))
    );
    const st = steps(el, 1);
    return {
      id: "release-notes-updater", group: "community", el,
      notes: "What: Weekly, the agent reads scripts/VERSION.txt for the next version, finds the last completed release in RELEASE_NOTES.md, gathers changes since then and posts a [Release Notes] discussion matching the file's style. The draft shown is illustrative, not a real post.\nWhy: Release notes are written under deadline; a running weekly draft spreads that work out.\nWhen: Press → for the shape of the draft.",
      ...stepped(st),
    };
  },
});
