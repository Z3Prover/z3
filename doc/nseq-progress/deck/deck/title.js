window.CracktroDeck.slide({
  id: "title",
  scope: true,
  build: ({ h, TITLE }) => ({
    group: "intro",
    notes: "What: The title of this talk.\nWhy: Give the audience a clear starting point.\nWhen: Open your presentation here.",
    el: h("section", { class: "slide minimal" }, h("h1", {}, TITLE), h("p", {}, "Your audience. Your story.")),
  }),
});
