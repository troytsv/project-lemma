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
    output.value = count + (count === 1 ? ' paper' : ' papers');
  }
  function reset() {
    query.value = evidence.value = '';
    apply();
  }
  function reveal() {
    const target = document.getElementById(location.hash.slice(1));
    if (target && papers.includes(target)) {
      if (target.hidden) reset();
      target.open = true;
      target.scrollIntoView({block: 'start'});
    }
  }
  document.querySelector('#reset').addEventListener('click', () => { reset(); query.focus(); });
  evidence.addEventListener('change', apply);
  query.addEventListener('input', apply);
  window.addEventListener('hashchange', reveal);
  form.hidden = false;
  apply();
  reveal();
})();
