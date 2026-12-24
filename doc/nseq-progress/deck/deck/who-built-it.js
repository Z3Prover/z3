window.CracktroDeck.slide({
  id: "who-built-it",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("setting", {
      cls: "ck-stub",
      kick: "The setting · Column · Drillable unit chart by question",
      heading: "Builders by role and era",
      status: "Measured",
      quiet: "a drillable aggregate of people's work by role and era; people are mascots, nothing is simulated",
      thesis: "Roles, not names: the core author, regex, soundness, proofs and Lean contributors, the ZIPT lineage, a maintainer, a coding agent and external contributors built nseq, each era with its own mix.",
      beats: [
        {
          text: "Every merged item is counted under its author's role, in a fixed order that is not a ranking: core author; regex, soundness, proofs and Lean; word equations, powers and Parikh, the ZIPT lineage; maintainer; coding agent; automation; external contributors.",
          visual: "unit chart, one square per merged item, coloured by role in the role map's order; notes, if the gate keeps the slide measured: core author 90, regex/soundness/proofs/Lean 63, ZIPT lineage 11, maintainer 5, coding agent 64, automation 0, external contributors 3",
        },
        {
          text: "Each era has its own mix of roles: the c3 branch's pull requests all come from the coding agent, while the components on master, the c3mv branch and the fixes after the integration combine several roles.",
          visual: "drill by era: the squares regroup under the five eras; notes, if the gate keeps the slide measured: c3 57 (agent 57); components 95 (core 54, regex/proofs 22, ZIPT lineage 8, maintainer 2, agent 7, external 2); c3mv 52 (core 30, regex/proofs 19, ZIPT lineage 3); integration 1 (core); after 31 (core 5, regex/proofs 22, maintainer 3, external 1)",
        },
        {
          text: "Branch commits show work that pull requests hide: on c3, commits of the ZIPT lineage and the core author stand beside the agent's pull requests, and on c3mv, commits of the core author and of regex, soundness, proofs and Lean work stand behind 52 pull requests.",
          visual: "drill by branch: switch from pull requests to branch commits; notes, if the gate keeps the slide measured: c3 602 commits (core 177, regex/proofs 11, ZIPT lineage 287, agent 127); c3mv 399 (core 281, regex/proofs 94, ZIPT lineage 21, agent 1, automation 1, external 1)",
        },
        {
          text: "Why it matters: the agent's work was assigned to people: each coding-agent pull request has a person as assignee, which shows assignment, not review.",
          visual: "notes, if the gate keeps the slide measured: 64 coding-agent pull requests, 63 assigned to the core author and 1 to the ZIPT-lineage role; the agent also authored 127 commits on c3 and 1 on c3mv",
        },
      ],
      intro: [
        ["Layout", "Drillable unit chart by question: merged items by role, then by era, then by branch"],
        ["Rendering", "no panel; the unit chart is drawn from the ledger values."],
      ],
      limits: [
        "Roles only, in the role map's fixed order: no names, handles, ranking words or per-person counts.",
        "Counts appear only in visuals and notes; if the role map cannot be used by refresh runs, the slide becomes illustrative and keeps its structure without counts.",
        "Assignment is not review: the data does not show who reviewed or merged the agent's pull requests.",
        "Two consistent agent populations exist, all merged c3 pull requests and the counted ones; the slide uses the counted ones.",
      ],
      chips: [
        {
          label: "Items by author role",
          badge: "Measured",
          tip: "Every counted item under its author's role, in the role map's fixed order (not a ranking).",
          lit: "1",
          ev: "wb-roles",
        },
        {
          label: "Roles in each era",
          badge: "Measured",
          tip: "The same items regrouped by era: each era has its own mix of roles.",
          lit: "2",
          ev: "wb-eras",
        },
        {
          label: "Branch commits by role",
          badge: "Measured",
          tip: "Branch commits that are not on master, by author role: work that pull requests hide.",
          lit: "3",
          ev: "wb-branch",
        },
        {
          label: "Agent pull requests and assignees",
          badge: "Measured",
          tip: "Every coding-agent pull request has a person as assignee: assignment, not review.",
          lit: "4",
          ev: "wb-agent",
        },
      ],
      panels: [],
    });
    return { group: "setting", under: "three-eras", notes: "What: Storyboard stub for Builders by role and era: Drillable unit chart by question: merged items by role, then by era, then by branch.\nWhy: Roles, not names: the core author, regex, soundness, proofs and Lean contributors, the ZIPT lineage, a maintainer, a coding agent and external contributors built nseq, each era with its own mix.\nWhen: Quiet: a drillable aggregate of people's work by role and era; people are mascots, nothing is simulated", el: sb.el, ...sb.hooks };
  },
});
