// Filtering is optional. Every statement and link is in the HTML.
(() => {
  const papers = [...document.querySelectorAll('.paper')];
  const form = document.querySelector('.filters');
  const query = document.querySelector('#query');
  const evidence = document.querySelector('#evidence');
  const output = form.querySelector('output');
  const empty = document.querySelector('#none');
  const text = papers.map(p => (p.id + ' ' + p.textContent).toLowerCase().replace(/\s+/g, ' '));
  const filters = {
    reused: p => p.dataset.reuse === 'yes',
    replay: p => /^(lean-replay|second-)/.test(p.dataset.kernel),
    replayed: p => p.dataset.replayed === 'yes',
    observed: p => p.dataset.tests === 'observed',
    unknown: p => p.dataset.tests === 'unknown',
    'external-ai': p => p.dataset.review.includes('external-ai'),
    human: p => /human|peer/.test(p.dataset.review)
  };
  function apply() {
    const key = query.value.toLowerCase().trim();
    const number = /^\d{1,3}$/.test(key) ? 'paper-' + key.padStart(3, '0') : null;
    const words = key.split(/\s+/);
    const option = filters[evidence.value];
    let count = 0;
    papers.forEach((p, i) => {
      const match = number ? p.id === number : words.every(w => text[i].includes(w));
      p.hidden = !match || (option ? !option(p) : false);
      if (!p.hidden) ++count;
    });
    empty.hidden = count !== 0;
    output.value = key || option ? count + (count === 1 ? ' paper' : ' papers') : '';
  }
  function reset() {
    query.value = evidence.value = '';
    apply();
  }
  function show(target) {
    const statement = target.matches('.paper .theorems li');
    const paper = statement ? target.closest('.paper') : target;
    if (!papers.includes(paper)) return;
    if (paper.hidden) reset();
    paper.open = true;
    if (statement) {
      target.closest('.theorems').open = true;
      target.tabIndex = -1;
      target.focus({preventScroll: true});
    }
    target.scrollIntoView({block: 'start'});
  }
  function reveal() {
    let id;
    try { id = decodeURIComponent(location.hash.slice(1)); } catch { return; }
    const target = document.getElementById(id);
    if (target && (papers.includes(target) || id.startsWith('stmt-'))) show(target);
  }
  query.addEventListener('keydown', event => {
    if (event.key !== 'Enter' || event.isComposing || event.ctrlKey || event.altKey || event.metaKey) return;
    const key = query.value.trim();
    if (!key) return;
    const hits = [...document.querySelectorAll('.paper:not([hidden]) .theorems li')].filter(row =>
      row.querySelector('code').textContent === key || row.querySelector('small').textContent === key);
    if (hits.length === 1) {
      event.preventDefault();
      show(hits[0]);
    }
  });
  // Only a user opening a disclosure should shift the page to expose its contents.
  document.addEventListener('click', event => {
    const summary = event.target.closest('summary');
    if (!summary || summary.parentElement.open) return;
    requestAnimationFrame(() => {
      if (!summary.parentElement.open) return;
      const bottom = summary.getBoundingClientRect().bottom;
      if (bottom > innerHeight * .75) window.scrollBy(0, bottom - innerHeight / 2);
    });
  });
  document.querySelector('#reset').addEventListener('click', () => { reset(); query.focus(); });
  evidence.addEventListener('change', apply);
  query.addEventListener('input', apply);
  window.addEventListener('hashchange', reveal);
  form.hidden = false;
  apply();
  reveal();
})();
