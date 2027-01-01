// The panel that a dot of the rule graphic in lean-proof-checker.html opens: whether its unit test got
// through a checker and, if not, the first step that stopped it. lean_proof_checker_page.py inlines this
// file with the data (test_details).
(() => {
  const cases = JSON.parse(document.getElementById('case-data').textContent);
  const dialog = document.getElementById('case-details');
  const element = (tag, text, name) => {
    const node = document.createElement(tag);
    if (text) node.textContent = text;
    if (name) node.className = name;
    return node;
  };
  const line = (label, ...rest) => {
    const node = element('p');
    node.append(element('strong', `${label}: `), ...rest);
    return node;
  };
  const checkers = {
    scripts: 'the Lean scripts, which write a Lean proof that Lean checks',
    verified: 'the verified checker, a program proven correct in Lean',
  };

  const results = {ACCEPT: 'accepted', UNSUPPORTED: 'unsupported', FAIL: 'rejected', UNSOUND: 'unsound, a wrong step was accepted too'};

  const show = (test, route, status, url) => {
    const close = element('button', 'Close');
    close.addEventListener('click', () => dialog.close());
    const title = element('h2', `${test.rule} / ${test.name}`);
    title.id = 'case-title';
    const stuck = test.stuck[route];
    const parts = [close, title, element('p', test.description), line('Result', element('span', results[status], status === 'ACCEPT' ? 'good' : 'bad'))];
    if (test.routes > 1) parts.push(line('Checked by', `${checkers[route]}.`));
    if (test.meaning) parts.push(line(`The rule ${test.rule}`, `${test.meaning}.`));
    if (test.input) parts.push(element('h3', 'The problem given to Z3'), element('pre', test.input));
    if (stuck) {
      parts.push(element('h3', `The ${test.rule} step where it got stuck`));
      if (stuck.given.length) parts.push(element('p', 'From'), ...stuck.given.map((g) => element('pre', g)), element('p', 'Z3 concludes'));
      parts.push(element('pre', stuck.claim), element('p', `Obstacle: ${stuck.reason}`, 'obstacle'));
    }
    const link = element('a', 'The test on GitHub');
    link.href = url;
    const last = element('p');
    last.append(link);
    dialog.replaceChildren(...parts, last);
    dialog.showModal();
    dialog.scrollTop = 0;
  };

  document.querySelector('.coverage').addEventListener('click', (event) => {
    const link = event.target.closest('a'), dot = link && link.querySelector('[data-case]');
    const test = dot && cases[dot.dataset.case];
    if (!test || event.ctrlKey || event.metaKey || event.shiftKey) return;  // the link still leads to GitHub
    event.preventDefault();
    show(test, dot.dataset.route, dot.dataset.status, link.href);
  });
  dialog.addEventListener('click', (event) => {  // on the backdrop
    if (event.target === dialog) dialog.close();
  });
})();
