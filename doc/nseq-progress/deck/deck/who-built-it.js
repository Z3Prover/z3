window.CracktroDeck.slide({
  id: "who-built-it",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("setting", {
      cls: "ck-stub",
      kick: "The setting · Column · Drillable unit chart by question",
      heading: "Builders by group and era",
      status: "Measured",
      quiet: "a drillable aggregate of people's work by group and era; each group is one mascot, nothing is simulated",
      thesis: "Groups, not names: the Z3 team, a coding agent, automation and external contributors built nseq, each era with its own mix.",
      beats: [
        {
          text: "Every merged item is counted under its author's group, in a fixed order that is not a ranking: Z3 team; coding agent; automation; external contributors.",
          visual: "unit chart, one square per merged item, coloured by group in a fixed order; notes, if the gate keeps the slide measured: Z3 team 169, coding agent 64, automation 0, external contributors 3",
        },
        {
          text: "Each era has its own mix: the c3 branch's pull requests all come from the coding agent and the c3mv branch's all from the Z3 team, while the components on master and the fixes after the integration combine groups.",
          visual: "drill by era: the squares regroup under the five eras; notes, if the gate keeps the slide measured: c3 57 (agent 57); components 95 (team 86, agent 7, external 2); c3mv 52 (team 52); integration 1 (team); after 31 (team 30, external 1)",
        },
        {
          text: "Branch commits show work that pull requests hide: on c3, the Z3 team's commits stand beside the agent's pull requests, and on c3mv, the team's commits stand behind 52 pull requests.",
          visual: "drill by branch: switch from pull requests to branch commits; notes, if the gate keeps the slide measured: c3 602 commits (team 475, agent 127); c3mv 399 (team 396, agent 1, automation 1, external 1)",
        },
        {
          text: "Why it matters: the agent's work was assigned to people: each coding-agent pull request has a person as assignee, which shows assignment, not review.",
          visual: "notes, if the gate keeps the slide measured: 64 coding-agent pull requests, each assigned to a member of the Z3 team; the agent also authored 127 commits on c3 and 1 on c3mv",
        },
      ],
      intro: [
        ["Layout", "Drillable unit chart by question: merged items by group, then by era, then by branch"],
        ["Rendering", "no panel; the unit chart is drawn from the ledger values."],
      ],
      limits: [
        "Four groups only, in a fixed order (Z3 team, coding agent, automation, external contributors): no names, handles, single-person roles, ranking words or per-person counts.",
        "Counts appear only in visuals and notes; if the map from authors to groups cannot be used by refresh runs, the slide becomes illustrative and keeps its structure without counts.",
        "Assignment is not review: the data does not show who reviewed or merged the agent's pull requests.",
        "Two consistent agent populations exist, all merged c3 pull requests and the counted ones; the slide uses the counted ones.",
      ],
      chips: [
        {
          label: "Items by author group",
          badge: "Measured",
          tip: "Every counted item under its author's group, in a fixed order (not a ranking).",
          lit: "1",
          ev: "wb-roles",
        },
        {
          label: "Groups in each era",
          badge: "Measured",
          tip: "The same items regrouped by era: each era has its own mix of groups.",
          lit: "2",
          ev: "wb-eras",
        },
        {
          label: "Branch commits by group",
          badge: "Measured",
          tip: "Branch commits that are not on master, by author group: work that pull requests hide.",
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
    return { group: "setting", under: "three-eras", notes: "What: Storyboard stub for Builders by group and era: Drillable unit chart by question: merged items by group, then by era, then by branch.\nWhy: Groups, not names: the Z3 team, a coding agent, automation and external contributors built nseq, each era with its own mix.\nWhen: Quiet: a drillable aggregate of people's work by group and era; each group is one mascot, nothing is simulated", el: sb.el, ...sb.hooks };
  },
});
