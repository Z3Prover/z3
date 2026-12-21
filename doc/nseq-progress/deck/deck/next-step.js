window.CracktroDeck.slide({
  id: "next-step",
  scope: true,
  build: ({ h }) => ({
    group: "finale",
    notes: "What: The audience's next step.\nWhy: End with a concrete action.\nWhen: Close the talk with your invitation.",
    el: h("section", { class: "slide minimal" }, h("h2", {}, "What happens next?"), h("p", {}, "Give your audience one action to take.")),
  }),
});
