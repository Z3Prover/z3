window.CracktroDeck.slide({
  id: "first-idea",
  scope: true,
  build: ({ h }) => ({
    group: "story",
    notes: "What: Your first idea.\nWhy: Every slide should make one useful point.\nWhen: Replace this placeholder with your own content.",
    el: h("section", { class: "slide minimal" }, h("h2", {}, "One clear idea"), h("p", {}, "Replace this with the first point you want your audience to remember.")),
  }),
});
