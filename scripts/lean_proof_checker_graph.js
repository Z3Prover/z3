// The graphs of whole benchmarks in lean-proof-checker.html; lean_proof_checker_page.py inlines this file. The data
// is lean/proof_checker/benchmarks.json, with the test directory of each rule that has unit tests.
const graphData = JSON.parse(document.getElementById('graph-data').textContent);
const text = (t) => String(t).replace(/[&<>"]/g, (c) => `&#${c.charCodeAt(0)};`);
const shortName = (rule) => (graphData.labels[rule] || [rule.replace(/^log /, '')])[0];  // the heading names the format
graphData.formats.forEach(({key, families, layout}) => {
  const svg = document.getElementById(`graph-${key}`), details = document.getElementById(`details-${key}`);
  const isolated = Object.keys(families).filter((f) => !layout.nodes[f]);
  const uses = (a, b) => a === b || (families[a] || {rules: {}}).rules[b] || (families[b] || {rules: {}}).rules[a];
  let selected = null;

  function draw() {
    const xs = [], ys = [], out = [];
    const dim = (visible) => selected && !visible ? ' dim' : '';
    const node = (name, label, x, y, width, height, kind, attributes, note) => {
      xs.push(x - width / 2, x + width / 2);
      ys.push(y - height / 2, y + height / 2);
      out.push(`<g class="node ${kind}${dim(uses(name, selected))}" data-name="${text(name)}" tabindex="0" role="button" aria-pressed="${name === selected}">`
        + `<rect x="${x - width / 2}" y="${y - height / 2}" width="${width}" height="${height}" ${attributes}/>`
        + `<text x="${x}" y="${note ? y - 2 : y + 4}">${text(label)}</text>`
        + (note ? `<text class="note" x="${x}" y="${y + 14}">${note}</text>` : '') + '</g>');
    };
    const box = (name, x, y, border) => {
      const {verified, total} = families[name];
      node(name, name, x, y, 86, 46, 'family', `rx="5" fill="hsl(${130 * verified / total} 65% 62%)"${border}`, `${verified} of ${total}`);
    };
    for (const [family, rule, path] of layout.edges) {
      const share = families[family].rules[rule] / families[family].verified;
      const chosen = selected === family || selected === rule;
      out.push(`<path class="${dim(chosen)}" d="${path}" fill="none" stroke="${chosen ? '#e2e8f0' : '#94a3b8'}" `
        + `stroke-width="${.5 + 2 * share}" stroke-opacity="${chosen ? .4 + .6 * share : .2 + .5 * share}"/>`);
    }
    for (const [name, [x, y]] of Object.entries(layout.nodes)) {
      if (families[name]) box(name, x, y, '');
      else node(name, shortName(name), x, y, shortName(name).length * 7.8 + 16, 24, 'rule-node', 'rx="12" fill="#1f2937" stroke="#94a3b8"');
    }
    // The families without a verified proof, in centered rows below the others.
    const left = xs.length ? Math.min(...xs) : 0, width = Math.max(1000, xs.length ? Math.max(...xs) - left : 0);
    const top = ys.length ? Math.max(...ys) + 55 : 0, perRow = Math.floor(width / 104);
    isolated.forEach((name, i) => {
      const row = Math.floor(i / perRow), count = Math.min(perRow, isolated.length - row * perRow);
      box(name, left + width / 2 + (i % perRow - (count - 1) / 2) * 104, top + row * 62, ' stroke="#e5e7eb" stroke-dasharray="4 3"');
    });
    const x = Math.min(...xs) - 15, y = Math.min(...ys) - 15;
    svg.setAttribute('viewBox', `${x} ${y} ${Math.max(...xs) - x + 15} ${Math.max(...ys) - y + 15}`);
    svg.innerHTML = out.join('');
    details.innerHTML = selected ? describe(selected) : '';
  }

  function describe(name) {
    if (families[name]) {
      const rows = families[name].benchmarks.map(([benchmark, status, rules, note]) => {
        const used = Object.entries(rules || {}).map(([rule, steps]) => `${shortName(rule)} ${steps}`).join(', ');
        return `<tr><td>${text(benchmark)}</td><td>${text(status)}</td><td>${text([used, note].filter(Boolean).join('; '))}</td></tr>`;
      });
      return `<h4>${text(name)}</h4><div class="results"><table><thead><tr><th scope="col">Benchmark</th><th scope="col">Lean</th>`
        + `<th scope="col">Rules and their steps, or why it is not verified</th></tr></thead><tbody>${rows.join('')}</tbody></table></div>`;
    }
    const tests = graphData.tests[name];
    const users = Object.entries(families).filter(([, family]) => family.rules[name])
      .map(([family, {rules, verified}]) => `<li>${text(family)}: ${rules[name]} of ${verified} verified proofs</li>`);
    const note = graphData.labels[name];
    return `<h4>${text(shortName(name))}</h4>` + (note ? `<p>${text(note[1])}</p>` : '') + (tests ? `<p><a href="${text(tests)}">Unit tests of this rule</a></p>` : '')
      + `<ul>${users.join('')}</ul>`;
  }

  const select = (event) => {
    const chosen = event.target.closest('.node');
    if (!chosen && event.type === 'keydown') return;
    const name = chosen && chosen.dataset.name;
    selected = name === selected ? null : name;
    draw();
    if (name) [...svg.querySelectorAll('.node')].find((n) => n.dataset.name === name).focus({preventScroll: true});
  };
  svg.addEventListener('click', select);
  svg.addEventListener('keydown', (event) => {
    if (event.key === 'Enter' || event.key === ' ') {
      event.preventDefault();
      select(event);
    }
  });
  draw();
});
