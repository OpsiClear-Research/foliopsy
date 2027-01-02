/* Interactive controller for views/examples-{ehr,rail,shop,studio}.html. */
(() => {
  // Double presses are guarded by demos.js. The reader works without it, if it doesn't arrive.
  // On a slow connection someone may have been reading for seconds before this runs. Keep their place.
  const nobody = element => element === document.body || element.matches(':target');
  const arrived = { y: scrollY, focus: nobody(document.activeElement) ? null : document.activeElement };
  function keepPlace() {
    window.scrollTo(0, arrived.y);
    arrived.focus?.focus({ preventScroll: true });
  }
  const pageDomain = document.documentElement.dataset.pageDomain;
  const searchData = window.FoliopsySearchData;
  const basisData = window.FoliopsyRuleBasis;
  const { indexed, includesAll, ruleFields, caseEntry, searchDialog } = window.FoliopsySearch;

  const siteHeader = document.querySelector('.site-header');
  const rulesTab = siteHeader.querySelector('a[href="rules.html"]');
  const casesTab = siteHeader.querySelector('a[href="cases.html"]');
  const masthead = document.querySelector('.masthead');
  const skip = document.querySelector('.site-skip');
  // Put related views after the article, beside it on wide screens.
  const contextBar = document.querySelector('.context-bar');
  document.getElementById('content').after(contextBar);
  const subject = document.querySelector('.subject');
  const subjectTitle = subject.querySelector('h1');
  const copyIdButton = subject.querySelector('.copy-id');
  copyIdButton?.addEventListener('click', () => {
    const id = copyIdButton.dataset.copyId;
    if (!id) return;
    const done = () => {
      copyIdButton.textContent = 'Copied';
      setTimeout(() => { copyIdButton.textContent = 'Copy ID'; }, 1400);
    };
    if (navigator.clipboard?.writeText) navigator.clipboard.writeText(id).then(done, done);
    else {
      const sel = getSelection();
      const range = document.createRange();
      range.selectNodeContents(subject.querySelector('.subject-id'));
      sel.removeAllRanges();
      sel.addRange(range);
      done();
    }
  });
  const tabs = subject.querySelector('.domains');
  const ruleLink = document.getElementById('rule-link');
  const casesLink = document.getElementById('cases-link');
  const exampleLink = document.getElementById('example-link');
  const screenLink = document.getElementById('screen-link');
  const steps = document.querySelector('.steps');
  const previous = document.getElementById('previous');
  const next = document.getElementById('next');
  const missing = document.getElementById('missing');
  const referenceBack = document.getElementById('reference-back');
  let goingBack = false;
  referenceBack.addEventListener('click', () => {
    if (!goingBack) history.back();
    goingBack = true;
  });

  const domainList = searchData.domains.map(([key, name]) => ({ key, name }));
  const domains = new Map();
  for (const link of tabs.children) {
    const key = link.dataset.domain;
    domains.set(key, {
      key, name: link.textContent, link, prefix: key === 'rail' ? '#' : `#${key}-`,
      lessons: [], cases: new Map(), screens: [], journeys: []
    });
  }
  const hasRail = domains.has('rail');
  const nonRailKeys = domainList.map(d => d.key).filter(k => k !== 'rail');
  const anchorDomain = anchor => {
    for (const key of nonRailKeys) if (anchor.startsWith(`${key}-`)) return key;
    return hasRail ? 'rail' : domainList[0].key;
  };
  const hrefFor = (domKey, anchor) => domKey === pageDomain ? `#${anchor}` : `examples-${domKey}.html#${anchor}`;
  const currentDomain = domains.get(pageDomain);

  // Consume optional cross-page navigation handoff (variant preference, saved example, open basis).
  const handoffKey = 'foliopsy:reader-handoff:v1';
  const indexKey = 'foliopsy:index:v8:examples';
  let handoff = null;
  try {
    const raw = sessionStorage.getItem(handoffKey);
    if (raw) {
      sessionStorage.removeItem(handoffKey);
      handoff = JSON.parse(raw);
    }
  } catch { /* Storage may be blocked. */ }

  const lastVariantByRule = new Map(Object.entries(handoff?.variants || {}));
  let initialBasisOpen = Boolean(handoff?.basisOpen);

  // Map local sections on this product page.
  const positions = new Map();
  function register(position) {
    const { section } = position;
    position.heading = section.querySelector('h2');
    positions.set('#' + section.id, position);
    positions.set('#' + position.heading.id, position);
    section.hidden = true;
  }
  for (const section of document.querySelectorAll('main > section')) {
    const domain = domains.get(section.dataset.domain);
    const { element: chapter, rule, screen } = section.dataset;
    const level = chapter ? 'lessons' : screen ? 'screens' : 'journeys';
    const topic = rule ?? section.querySelector('.kicker .topic').textContent;
    const items = domain[level];
    const position = { domain, chapter, level, section, topic, items };
    register(position);
    if (chapter) {
      if (!domain.cases.has(rule)) domain.cases.set(rule, []);
      domain.cases.get(rule).push(position);
      for (const origin of section.querySelectorAll(':scope > .example-origin')) {
        positions.set('#' + origin.id, position);
        positions.set('#' + origin.id + '-title', position);
      }
    } else {
      position.i = items.push(position) - 1;
    }
  }

  // Hydrate search dialog UI from rules-search.js (single source of truth).
  const index = document.getElementById('rule-index');
  const openButton = document.getElementById('open-index');
  const closeIndex = document.getElementById('close-index');
  const goalSelect = document.getElementById('goal');
  for (const [groupLabel, items] of searchData.goals) {
    const optgroup = document.createElement('optgroup');
    optgroup.label = groupLabel;
    for (const [id, symptom, intent] of items) {
      const option = new Option(intent, id);
      option.dataset.symptom = symptom;
      optgroup.append(option);
    }
    goalSelect.append(optgroup);
  }

  const principles = new Map(Object.entries(searchData.principles));
  const rules = new Map();
  const chapterAnchors = new Map();
  const allAnchors = [];
  const listFragment = document.createDocumentFragment();
  for (const raw of searchData.rules) {
    const local = currentDomain.cases.get(raw.id);
    if (local) {
      const chapter = currentDomain.prefix + local[0].chapter;
      if (!positions.has(chapter)) positions.set(chapter, local[0]);
      for (const item of local) item.i = currentDomain.lessons.push(item) - 1;
    }
    for (const [prodIdx, anchor, title] of raw.ex) {
      const dk = domainList[prodIdx].key;
      allAnchors.push({ domainKey: dk, domainName: domainList[prodIdx].name, anchor, label: title });
      const chKey = `${dk}:${raw.e}`;
      if (!chapterAnchors.has(chKey)) chapterAnchors.set(chKey, { domainKey: dk, anchor });
    }
    const primaryEx = raw.ex[0];
    const primaryDom = domainList[primaryEx[0]].key;
    if (primaryDom === pageDomain && !positions.has(`#basis-${raw.id}`)) {
      const localFirst = positions.get('#' + primaryEx[1]);
      if (localFirst) positions.set(`#basis-${raw.id}`, localFirst);
    }
    if (local && !positions.has(`#rule-${raw.id}`)) {
      positions.set(`#rule-${raw.id}`, local[0]);
    }

    const row = document.createElement('li');
    const titleEl = document.createElement('p');
    titleEl.textContent = raw.t;
    const codeEl = document.createElement('code');
    codeEl.textContent = raw.id;
    const obligationEl = document.createElement('span');
    obligationEl.className = 'obligation site-note';
    const levelStrong = document.createElement('strong');
    levelStrong.textContent = raw.l;
    obligationEl.append(levelStrong, document.createTextNode(` · ${raw.sc}`));
    const sourceKindEl = document.createElement('span');
    sourceKindEl.className = 'source-kind site-kicker';
    sourceKindEl.textContent = raw.b;

    const link = document.createElement('a');
    link.append('', document.createElement('span'));
    row.append(titleEl, codeEl, obligationEl, sourceKindEl, link);
    listFragment.append(row);

    const pageDomainIdx = domainList.findIndex(d => d.key === pageDomain);
    const initialTarget = (local ? raw.ex.find(e => e[0] === pageDomainIdx) : null) ?? primaryEx;
    const rule = {
      raw, row, link, target: initialTarget, id: raw.id,
      goalID: raw.g, principleIDs: raw.p, tier: raw.ti, axiom: raw.ax || 'none'
    };
    pointTo(rule, initialTarget);
    rules.set(raw.id, rule);
  }
  document.getElementById('rule-list').append(listFragment);

  const allCases = searchData.cases.map(([anchor, prodIdx, kicker, topic, title, lead, text]) => {
    const dk = domainList[prodIdx].key;
    allAnchors.push({ domainKey: dk, domainName: domainList[prodIdx].name, anchor, label: title });
    return { anchor, prodIdx, dk, kicker, topic, title, lead, text };
  });
  const caseByAnchor = new Map(allCases.map(c => [c.anchor, c]));
  const verifyIds = new Set(basisData?.verify_ids || []);

  // Offline rule-details DOM builder (mirrors tools/build.py:_example_basis).
  const UNIT_SPACE = /(?<=\d) (?=(?:CSS )?(?:px|ms|s|em|cm|m|km|mg|kg|mL|dB|LUFS|Hz|kHz|MB|am|pm)\b)|(?<=\d CSS) (?=px\b)/g;
  const CODE_RE = /\b(?:[A-Z]{1,3}-)+\d+\b/g;
  function appendUnsplit(parent, value) {
    const text = String(value).replace(UNIT_SPACE, '\u00a0');
    let last = 0;
    CODE_RE.lastIndex = 0;
    for (const match of text.matchAll(CODE_RE)) {
      if (match.index > last) parent.append(text.slice(last, match.index));
      const span = document.createElement('span');
      span.className = 'code';
      span.textContent = match[0];
      parent.append(span);
      last = match.index + match[0].length;
    }
    if (last < text.length) parent.append(text.slice(last));
  }
  function makeLink(href, label) {
    const a = document.createElement('a');
    a.href = href;
    a.textContent = label;
    return a;
  }
  function attachRuleButton(button) {
    button.setAttribute('aria-haspopup', 'dialog');
    button.setAttribute('aria-controls', index.id);
    if (button.dataset.rule) button.setAttribute('aria-label', `${button.dataset.rule} — find in all rules`);
    button.addEventListener('click', () => openIndex(button));
  }
  const basisNodes = new Map();
  for (const el of document.querySelectorAll('.rule-details[id^="basis-"]')) {
    basisNodes.set(el.id.slice('basis-'.length), el);
  }
  function buildBasis(rid) {
    const rule = rules.get(rid);
    const b = basisData?.rules?.[rid];
    if (!rule || !b) return null;
    const raw = rule.raw;
    const wrap = document.createElement('div');
    wrap.className = 'rule-details';
    wrap.id = `basis-${rid}`;

    const stmt = document.createElement('p');
    stmt.className = 'rule-statement';
    appendUnsplit(stmt, raw.r);
    wrap.append(stmt);

    const goalP = document.createElement('p');
    goalP.className = 'rule-goal';
    const goalStrong = document.createElement('strong');
    goalStrong.textContent = 'Goal:';
    goalP.append(goalStrong, ' ');
    appendUnsplit(goalP, b.g);
    wrap.append(goalP);

    const verP = document.createElement('p');
    verP.className = 'verification';
    const verStrong = document.createElement('strong');
    verStrong.textContent = 'How to test:';
    verP.append(verStrong, ' ', makeLink(`references.html#check-${encodeURIComponent(b.ck)}`, basisData.checks[b.ck]));
    appendUnsplit(verP, b.vt);
    wrap.append(verP);

    if (b.tm?.length) {
      const termsP = document.createElement('p');
      termsP.className = 'terms site-note';
      b.tm.forEach((term, idx) => {
        if (idx) termsP.append('; ');
        const strong = document.createElement('strong');
        strong.textContent = term;
        termsP.append(strong, `: ${basisData.terms[term]}`);
      });
      termsP.append('.');
      wrap.append(termsP);
    }

    const intentP = document.createElement('p');
    intentP.className = 'intent-check';
    const intentStrong = document.createElement('strong');
    intentStrong.textContent = 'Intent check:';
    intentP.append(intentStrong, ' ');
    appendUnsplit(intentP, b.ig);
    wrap.append(intentP);

    const details = document.createElement('details');
    details.className = 'basis';
    const summary = document.createElement('summary');
    summary.textContent = 'Fix, reasons and sources';
    details.append(summary);

    const fixP = document.createElement('p');
    const fixStrong = document.createElement('strong');
    fixStrong.textContent = 'One way to fix it:';
    fixP.append(fixStrong, ' ');
    appendUnsplit(fixP, b.rm);
    details.append(fixP);

    const prinP = document.createElement('p');
    prinP.className = 'rule-principles';
    const prinStrong = document.createElement('strong');
    prinStrong.textContent = 'Principles:';
    prinP.append(prinStrong, ' ');
    raw.p.forEach((pid, idx) => {
      if (idx) prinP.append(', ');
      prinP.append(makeLink(`references.html#principle-${encodeURIComponent(pid)}`, searchData.principles[pid]));
    });
    details.append(prinP);

    const idP = document.createElement('p');
    const btn = document.createElement('button');
    btn.className = 'rule';
    btn.type = 'button';
    btn.dataset.rule = rid;
    btn.textContent = rid;
    attachRuleButton(btn);
    const kindSpan = document.createElement('span');
    kindSpan.className = 'source-kind site-kicker';
    kindSpan.textContent = raw.b;
    idP.append(btn, ' ', kindSpan);
    details.append(idP);

    if (raw.ti && basisData.tiers[raw.ti]) {
      const tierP = document.createElement('p');
      tierP.className = 'rule-tier';
      const s = document.createElement('strong');
      s.textContent = 'Tier:';
      tierP.append(s, ` ${basisData.tiers[raw.ti]}`);
      details.append(tierP);
    }
    if (raw.ax && basisData.axioms[raw.ax]) {
      const axP = document.createElement('p');
      axP.className = 'rule-axiom';
      const s = document.createElement('strong');
      s.textContent = 'Axiom:';
      axP.append(s, ` ${basisData.axioms[raw.ax]}`);
      details.append(axP);
    }

    const notes = [];
    for (const kind of raw.b.split(' + ')) {
      if (basisData.basis_meanings[kind]) notes.push(`${kind}: ${basisData.basis_meanings[kind]}.`);
    }
    if (b.nt) notes.push(b.nt);
    if (notes.length) {
      const notesP = document.createElement('p');
      notesP.textContent = notes.join(' ');
      details.append(notesP);
    }

    if (raw.s.length) {
      const srcHead = document.createElement('p');
      const s = document.createElement('strong');
      s.textContent = 'Rule sources:';
      srcHead.append(s);
      const ul = document.createElement('ul');
      for (const eid of raw.s) {
        const li = document.createElement('li');
        li.append(makeLink(`references.html#evidence-${encodeURIComponent(eid)}`, searchData.sources[eid][0]));
        if (verifyIds.has(eid)) li.append(' (verify)');
        ul.append(li);
      }
      details.append(srcHead, ul);
    }

    if (b.m) {
      const [via, claim, assumes, open, computed, proofs] = b.m;
      const modelDiv = document.createElement('div');
      modelDiv.className = 'model';
      const fields = [
        ['Model conclusion', claim],
        ['Input', basisData.model_inputs[via] || `${via} trace: plan and observations`],
        ['Assumptions', assumes],
      ];
      if (computed) fields.push(['Computed by Python', computed]);
      fields.push(['Still to observe', open]);
      for (const [label, value] of fields) {
        const p = document.createElement('p');
        const s = document.createElement('strong');
        s.textContent = `${label}:`;
        p.append(s, ' ');
        appendUnsplit(p, value);
        modelDiv.append(p);
      }
      const headP = document.createElement('p');
      const hs = document.createElement('strong');
      hs.textContent = basisData.lean_checked
        ? 'Proved in Lean, a program that checks proofs:'
        : 'Lean, a program that checks proofs, didn’t run in this build.';
      headP.append(hs);
      modelDiv.append(headP);

      const leanRef = name => {
        const frag = document.createDocumentFragment();
        const span = document.createElement('span');
        span.textContent = `Foliopsy.lean:${basisData.proof_lines[name]}`;
        frag.append(makeLink(`lean.html#lean-${encodeURIComponent(name)}`, name), ' ', span);
        return frag;
      };
      for (const [thm, deps] of proofs) {
        const tp = document.createElement('p');
        tp.className = 'theorem';
        tp.append(leanRef(thm));
        if (basisData.lean_checked && deps.length) {
          const sup = document.createElement('span');
          sup.className = 'support';
          sup.append('Supporting lemmas: ');
          deps.forEach((dep, idx) => {
            if (idx) sup.append(', ');
            sup.append(leanRef(dep));
          });
          tp.append(' ', sup);
        }
        modelDiv.append(tp);
      }
      const limP = document.createElement('p');
      limP.textContent = basisData.model_limit;
      modelDiv.append(limP);
      details.append(modelDiv);
    }

    wrap.append(details);

    if (raw.ex.length > 1 || b.ap?.length) {
      const appNav = document.createElement('nav');
      appNav.className = 'applications';
      appNav.setAttribute('aria-label', 'See this rule in context');
      if (raw.ex.length > 1) {
        const block = document.createElement('div');
        block.className = 'other-products';
        const h3 = document.createElement('h3');
        h3.textContent = 'Examples for this rule';
        block.append(h3);
        for (const [prodIdx, anchor, title] of raw.ex) {
          const dk = domainList[prodIdx].key;
          const a = makeLink(hrefFor(dk, anchor), `${domainList[prodIdx].name} · ${title}`);
          a.dataset.domain = dk;
          block.append(a);
        }
        appNav.append(block);
      }
      if (b.ap?.length) {
        for (const [group, items] of b.ap) {
          const block = document.createElement('div');
          block.className = 'wider';
          const h3 = document.createElement('h3');
          h3.textContent = group;
          block.append(h3);
          for (const [targetIdx, anchor, prodIdx, title] of items) {
            const a = makeLink(hrefFor(anchorDomain(anchor), anchor), `${domainList[prodIdx].name} · ${title}`);
            a.dataset.for = domainList[targetIdx].key;
            block.append(a);
          }
          appNav.append(block);
        }
      }
      wrap.append(appNav);
    }
    return wrap;
  }

  function bringBasis(section) {
    if (section.querySelector('.rule-details')) return;
    const link = section.querySelector('.basis-link');
    if (!link) return;
    const rid = section.dataset.rule;
    let basis = basisNodes.get(rid);
    if (!basis) {
      basis = buildBasis(rid);
      if (!basis) return;
      basisNodes.set(rid, basis);
    }
    if (basis.parentElement) {
      const mark = new Comment();
      link.replaceWith(mark);
      const stub = document.createElement('a');
      stub.className = 'basis-link';
      const primaryDom = domainList[rules.get(rid).raw.ex[0][0]].key;
      stub.href = primaryDom === pageDomain ? `#basis-${rid}` : `examples-${primaryDom}.html#basis-${rid}`;
      stub.textContent = 'The rule, its test and its sources';
      basis.replaceWith(stub);
      mark.replaceWith(basis);
    } else {
      link.replaceWith(basis);
    }
  }

  function lookup(hash) {
    const decoded = decodeHash(hash);
    const direct = positions.get(decoded);
    if (direct) return direct;
    if (decoded.startsWith('#rule-')) {
      const rid = decoded.slice('#rule-'.length);
      const local = currentDomain.cases.get(rid);
      if (local) return local[0];
    }
    return undefined;
  }

  function findAnywhere(rawId) {
    if (!rawId) return null;
    if (basisData?.fallbacks && Object.hasOwn(basisData.fallbacks, rawId)) {
      return { domainKey: basisData.fallbacks[rawId], anchor: rawId };
    }
    const mb = /^basis-(.+)$/.exec(rawId);
    if (mb && rules.has(mb[1])) {
      const dk = domainList[rules.get(mb[1]).raw.ex[0][0]].key;
      return { domainKey: dk, anchor: rawId };
    }
    const mr = /^rule-(.+)$/.exec(rawId);
    if (mr && rules.has(mr[1])) {
      const ex = rules.get(mr[1]).raw.ex[0];
      return { domainKey: domainList[ex[0]].key, anchor: ex[1] };
    }
    const exHit = allAnchors.find(item => item.anchor === rawId);
    if (exHit) return { domainKey: exHit.domainKey, anchor: exHit.anchor };
    const dom = anchorDomain(rawId);
    const prefix = dom === 'rail' ? '' : `${dom}-`;
    if (rawId.startsWith(prefix)) {
      const ch = chapterAnchors.get(`${dom}:${rawId.slice(prefix.length)}`);
      if (ch) return ch;
    }
    return null;
  }

  function redirectIfElsewhere(hash) {
    const rawId = decodeHash(hash).slice(1);
    if (/^(check|principle|evidence)-/.test(rawId)) {
      location.replace('references.html#' + encodeURIComponent(rawId));
      return true;
    }
    if (/^lean-/.test(rawId)) {
      location.replace('lean.html#' + encodeURIComponent(rawId));
      return true;
    }
    if (!rawId || lookup(hash)) return false;
    const hit = findAnywhere(rawId);
    if (hit && hit.domainKey !== pageDomain) {
      location.replace(`examples-${hit.domainKey}.html#${encodeURIComponent(hit.anchor)}`);
      return true;
    }
    if (rawId.startsWith('rule-') && !rules.has(rawId.slice('rule-'.length))) {
      location.replace('rules.html#' + encodeURIComponent(rawId));
      return true;
    }
    return false;
  }

  function address(position) {
    return '#' + position.section.id;
  }

  function counterpartAnywhere(position, targetKey) {
    if (position.chapter) {
      const { rule: rid, variant } = position.section.dataset;
      const rule = rules.get(rid);
      if (!rule) return null;
      const prodIdx = domainList.findIndex(d => d.key === targetKey);
      const candidates = rule.raw.ex.filter(e => e[0] === prodIdx);
      if (!candidates.length) return null;
      const preferred = variant ?? lastVariantByRule.get(rid);
      const match = (preferred ? candidates.find(e => e[3] === preferred) : null)
        ?? candidates.find(e => e[3] === (variant || ''))
        ?? candidates[0];
      return { domainKey: targetKey, anchor: match[1] };
    }
    const base = position.section.id.slice(position.domain.prefix.length - 1);
    const anchor = targetKey === 'rail' ? base : `${targetKey}-${base}`;
    return caseByAnchor.has(anchor) ? { domainKey: targetKey, anchor } : null;
  }

  function showContents(position) {
    const { domain, level, chapter, section } = position;
    if (level === 'missing') return;
    if (chapter) {
      bringBasis(section);
      if (initialBasisOpen) {
        const det = section.querySelector('.basis');
        if (det) det.open = true;
        initialBasisOpen = false;
      }
    }
    showSubject(section);
    for (const target of domains.values()) {
      const item = target === domain ? { domainKey: domain.key, anchor: section.id } : counterpartAnywhere(position, target.key);
      if (!item) continue;
      target.link.href = hrefFor(target.key, item.anchor);
    }
    const firstScreen = address(domain.screens[0]);
    screenLink.hidden = level === 'screens' || !!section.querySelector(`a[href="${firstScreen}"]`);
    if (!screenLink.hidden) {
      screenLink.href = firstScreen;
      screenLink.textContent = `Browse ${domain.name} screens`;
    }
    ruleLink.hidden = !chapter;
    casesLink.hidden = !!chapter;
    exampleLink.hidden = !!chapter;
    if (chapter) {
      ruleLink.href = section.querySelector('.rule-id').getAttribute('href');
      // Hide links already offered by the product switcher or belonging to another product's context.
      for (const link of section.querySelectorAll('.applications a')) {
        const { domain: product, for: user } = link.dataset;
        link.classList.toggle('compared', user ? user !== domain.key
          : product === domain.key || link.hash === domains.get(product).link.hash);
      }
    } else {
      casesLink.href = 'cases.html#case-' + domain.key;
      const savedEx = history.state?.example ?? handoff?.example;
      if (savedEx?.rule && rules.has(savedEx.rule)) {
        const localCases = domain.cases.get(savedEx.rule);
        if (localCases?.length) {
          const pref = lastVariantByRule.get(savedEx.rule);
          const item = (savedEx.domain === domain.key ? localCases.find(c => c.section.id === savedEx.anchor) : null)
            ?? (pref ? localCases.find(c => c.section.dataset.variant === pref) : null)
            ?? localCases[0];
          const same = savedEx.domain === domain.key && savedEx.anchor === item.section.id;
          exampleLink.hidden = false;
          exampleLink.href = address(item);
          exampleLink.querySelector('span').textContent = same ? 'Back to example'
            : savedEx.domain !== domain.key ? `Same rule in ${domain.name}` : 'Back to example';
          exampleLink.querySelector('small').textContent = `${domain.name} · ${item.heading.textContent}`;
        } else {
          exampleLink.hidden = false;
          exampleLink.href = hrefFor(savedEx.domain, savedEx.anchor);
          exampleLink.querySelector('span').textContent = 'Back to example';
          exampleLink.querySelector('small').textContent = `${domains.get(savedEx.domain)?.name || savedEx.domain} · ${savedEx.title}`;
        }
      } else {
        const firstRuleLink = section.querySelector('.journey-rule');
        if (firstRuleLink) {
          const localItem = firstRuleLink.getAttribute('href').startsWith('#') ? lookup(firstRuleLink.hash) : null;
          if (localItem) {
            exampleLink.hidden = false;
            exampleLink.href = address(localItem);
            exampleLink.querySelector('span').textContent = 'Related example';
            exampleLink.querySelector('small').textContent = `${localItem.domain.name} · ${localItem.heading.textContent}`;
          } else {
            const targetAnchor = firstRuleLink.hash.slice(1);
            const targetHit = allAnchors.find(a => a.anchor === targetAnchor);
            exampleLink.hidden = !targetHit;
            if (targetHit) {
              exampleLink.href = hrefFor(targetHit.domainKey, targetHit.anchor);
              exampleLink.querySelector('span').textContent = 'Related example';
              exampleLink.querySelector('small').textContent = `${targetHit.domainName} · ${targetHit.label}`;
            }
          }
        }
      }
    }
  }

  function opening(position) {
    return position === nowhere ? position.heading : subjectTitle;
  }
  function landing(position, lastTopic) {
    return position.topic === lastTopic && position.level !== 'journeys' ? position.heading : opening(position);
  }

  function editDistance(a, b) {
    let row = Array.from({ length: b.length + 1 }, (_, i) => i);
    for (let i = 1; i <= a.length; i++) {
      const next = [i];
      for (let j = 1; j <= b.length; j++) {
        next.push(Math.min(next[j - 1] + 1, row[j] + 1, row[j - 1] + (a[i - 1] !== b[j - 1])));
      }
      row = next;
    }
    return row[b.length];
  }
  function explainMissing(hash) {
    const [, name, guess] = missing.children;
    const wanted = (decodeHash(hash) || hash).slice(1);
    name.querySelector('strong').textContent = `“${wanted.length > 80 ? wanted.slice(0, 80) + '…' : wanted}”`;
    let nearest, distance = 1 + Math.min(4, wanted.length / 5);
    if (wanted.length <= 80) for (const item of allAnchors) {
      const away = editDistance(wanted.toLowerCase(), item.anchor.toLowerCase());
      if (away < distance) [nearest, distance] = [item, away];
    }
    guess.hidden = !nearest;
    if (!nearest) return;
    const link = guess.querySelector('a');
    link.href = hrefFor(nearest.domainKey, nearest.anchor);
    link.textContent = `${nearest.label} · ${nearest.domainName}`;
  }

  let followed = null;
  let lastKeyNav = false;
  document.addEventListener('pointerdown', () => { lastKeyNav = false; }, true);
  document.addEventListener('keydown', event => {
    if (['Tab', 'Enter', ' ', 'ArrowUp', 'ArrowDown', 'ArrowLeft', 'ArrowRight', 'Home', 'End'].includes(event.key)) {
      lastKeyNav = true;
    }
  }, true);
  document.addEventListener('click', event => { followed = event.target.closest('a'); }, true);

  history.scrollRestoration = 'manual';
  const placesKey = `foliopsy:places:v1:${location.pathname}`;
  let places = new Map();
  try { places = new Map(JSON.parse(sessionStorage.getItem(placesKey))); } catch { /* Storage may be blocked. */ }
  let visit;
  function newVisit() {
    return Date.now().toString(36) + Math.random().toString(36).slice(2, 8);
  }
  function enterVisit() {
    visit = history.state?.visit;
    if (visit) return places.get(visit);
    visit = newVisit();
    const state = { ...history.state, visit };
    if (!state.example && handoff?.example) state.example = handoff.example;
    history.replaceState(state, '');
  }
  function focusTargets(section) {
    return [
      ...masthead.querySelectorAll('a, button'),
      ...subject.querySelectorAll('button'),
      ...section.querySelectorAll('a, button, summary'),
      ...contextBar.querySelectorAll('a, button'),
    ];
  }
  function leaveVisit() {
    if (!current) {
      followed = null;
      return;
    }
    const { section } = current;
    const candidate = followed ?? document.activeElement;
    places.delete(visit);
    places.set(visit, {
      y: Math.round(scrollY),
      open: Array.from(section.querySelectorAll('details'), details => details.open),
      focus: focusTargets(section).indexOf(candidate),
      search: index.open && !search.exactID
    });
    followed = null;
  }

  function focusTarget(target) {
    if (!lastKeyNav) {
      target.classList.add('opened');
      target.addEventListener('blur', () => target.classList.remove('opened'), { once: true });
    }
    target.focus({ preventScroll: true });
  }

  let current;
  function showPosition(position, focusHeading = false, place = undefined) {
    opener = null;
    if (index.open) index.close();
    position ??= location.hash ? nowhere : firstLesson;
    if (position === nowhere) explainMissing(location.hash);
    const lastDomain = current?.domain;
    const lastTopic = current?.topic;
    const steppable = position !== nowhere;
    if (!steppable) position.domain = domains.get(history.state?.domain) ?? lastDomain ?? firstLesson.domain;
    const { domain, chapter, level, section, heading, topic, items, i } = position;
    const switched = lastDomain !== domain;
    const [tab, other] = chapter || !steppable ? [rulesTab, casesTab] : [casesTab, rulesTab];
    tab.setAttribute('aria-current', 'location');
    other.removeAttribute('aria-current');
    if (switched) document.documentElement.dataset.domain = domain.key;
    if (level !== current?.level) document.documentElement.dataset.level = level;
    if (steppable && (switched || level !== current?.level)) {
      const unit = chapter ? 'example' : level === 'screens' ? 'screen' : 'journey';
      steps.setAttribute('aria-label', `Browse ${unit}s in ${domain.name}`);
      previous.setAttribute('aria-label', `Previous ${unit}`);
      next.setAttribute('aria-label', `Next ${unit}`);
    }
    if (current && current !== position) current.section.hidden = true;
    current = position;
    if (chapter && section.dataset.variant) lastVariantByRule.set(section.dataset.rule, section.dataset.variant);
    else if (chapter && !lastVariantByRule.has(section.dataset.rule)) lastVariantByRule.set(section.dataset.rule, '');
    section.hidden = false;
    showContents(position);
    const title = !steppable ? heading.textContent : `${subjectTitle.textContent} — ${domain.name}`;
    document.title = `${title} · Example reader · Foliopsy`;
    referenceBack.hidden = true;
    goingBack = false;
    steps.hidden = !steppable;
    previous.disabled = !steppable || i === 0;
    next.disabled = !steppable || i === items.length - 1;
    sizeMasthead();
    if (place) {
      section.querySelectorAll('details').forEach((details, n) => { details.open = place.open[n]; });
      const savedTarget = focusTargets(section)[place.focus];
      const usable = savedTarget && !savedTarget.disabled && !savedTarget.hidden && !savedTarget.closest('[hidden]');
      if (usable) savedTarget.focus({ preventScroll: true });
      else if (focusHeading) focusTarget(landing(position, lastTopic));
      window.scrollTo(0, place.y);
      return;
    }
    if (!focusHeading) return;
    const target = landing(position, lastTopic);
    focusTarget(target);
    window.scrollTo(0, Math.min(window.scrollY, siteHeader.offsetHeight));
    target.scrollIntoView({ block: 'nearest' });
  }

  function currentExampleMeta() {
    if (current?.chapter) {
      return {
        rule: current.section.dataset.rule,
        domain: current.domain.key,
        anchor: current.section.id,
        title: current.heading.textContent
      };
    }
    return history.state?.example ?? handoff?.example ?? null;
  }

  function navigate(position, link) {
    const hash = address(position);
    if (location.hash !== hash) {
      leaveVisit();
      visit = newVisit();
      const state = { visit };
      if (!position.chapter) state.example = currentExampleMeta();
      history.pushState(state, '', hash);
    }
    showPosition(position, true);
  }

  previous.addEventListener('click', () => navigate(current.items[current.i - 1]));
  next.addEventListener('click', () => navigate(current.items[current.i + 1]));
  window.addEventListener('hashchange', () => {
    if (redirectIfElsewhere(location.hash)) return;
    leaveVisit();
    const place = enterVisit();
    showPosition(lookup(location.hash), true, place);
    if (place?.search) openIndex(openButton);
    window.pressGuard?.answered();
  });

  const firstLesson = lookup('#' + document.querySelector('[data-first]').id);

  function fieldsFor({ raw, axiom }, goal, names) {
    return ruleFields(raw.t, raw.id, goal, raw.r, raw.e, raw.g, names, ...raw.p, raw.ti, axiom, raw.au, raw.l, raw.sc, raw.b);
  }

  const sourcesCache = new Map();
  function sourcesFor({ raw }) {
    return raw.s.map(id => {
      if (!sourcesCache.has(id)) {
        const [name, cite] = searchData.sources[id];
        sourcesCache.set(id, { text: indexed(name, id, cite), hint: `Rule source: ${name}` });
      }
      return sourcesCache.get(id);
    });
  }

  function pointTo(rule, [product, anchor, title]) {
    const domKey = domainList[product].key;
    rule.link.href = hrefFor(domKey, anchor);
    rule.link.firstChild.data = `View ${domainList[product].name} example`;
    rule.link.lastElementChild.textContent = title;
  }

  function exampleFor(rule, terms) {
    const { id, ex } = rule.raw;
    const localIdx = domainList.findIndex(d => d.key === current.domain.key);
    if (!terms.length) return ex.find(e => e[0] === localIdx) ?? ex[0];
    const texts = rule.texts ??= [];
    const checkIdx = i => {
      if (!texts[i]) {
        const [product, anchor, title, variant, rawText] = ex[i];
        texts[i] = indexed(domainList[product].name, anchor, variant ? `${id}--${variant}` : '', title, rawText);
      }
      return includesAll(texts[i], terms);
    };
    for (let i = 0; i < ex.length; i++) if (ex[i][0] === localIdx && checkIdx(i)) return ex[i];
    for (let i = 0; i < ex.length; i++) if (ex[i][0] !== localIdx && checkIdx(i)) return ex[i];
  }

  function casesFor() {
    return allCases.map(({ anchor, prodIdx, dk, kicker, topic, title, lead, text }) =>
      caseEntry(domainList[prodIdx], anchor, kicker, topic, title, lead, text, hrefFor(dk, anchor)));
  }

  const search = searchDialog(index, { rules, principles, fieldsFor, sourcesFor, exampleFor, pointTo, casesFor });
  const { query, matches, saved, rememberScroll } = search;
  // In the script-free page the key introduces all examples.
  const help = document.querySelector('main > .help');
  matches.append(help);
  let opener;

  function openIndex(button) {
    opener = button;
    const rid = button.dataset.rule;
    const exactTarget = rid
      ? (rules.get(rid).raw.ex.find(e => e[1] === current.section.id) ?? rules.get(rid).raw.ex[0])
      : undefined;
    search.open(domainList.find(d => d.key === current.domain.key), rid, exactTarget);
    if (index.scrollTop > 0) {
      const { top, bottom } = index.getBoundingClientRect();
      if (query.getBoundingClientRect().top < top) {
        for (const link of matches.querySelectorAll('li:not([hidden]) a')) {
          const rect = link.getBoundingClientRect();
          if (rect.top >= top && rect.bottom <= bottom) {
            link.focus({ preventScroll: true });
            return;
          }
        }
        matches.focus({ preventScroll: true });
      }
    }
  }
  for (const button of document.querySelectorAll('#open-index, #missing > button, .rule')) {
    attachRuleButton(button);
  }
  document.addEventListener('keydown', event => {
    if (event.key !== '/' || event.isComposing || event.metaKey || event.ctrlKey || event.altKey || event.shiftKey) return;
    if (index.open || openButton.disabled) return;
    const tag = event.target?.tagName;
    if (tag === 'INPUT' || tag === 'TEXTAREA' || tag === 'SELECT' || event.target?.isContentEditable) return;
    event.preventDefault();
    openIndex(openButton);
  });
  index.addEventListener('keydown', event => {
    if (event.key !== 'Tab' || event.isComposing || event.metaKey || event.ctrlKey || event.altKey) return;
    const last = help.querySelector('summary');
    if (event.target === (event.shiftKey ? closeIndex : last)) {
      event.preventDefault();
      (event.shiftKey ? last : closeIndex).focus();
    }
  });
  function restoreOpener() {
    if (index.open || !opener) return;
    const button = opener;
    opener = null;
    button.focus({ preventScroll: true });
    window.pressGuard?.answered();
    const { top, bottom } = button.getBoundingClientRect();
    if (top < 0 || bottom > innerHeight || (button.dataset.rule && top < masthead.getBoundingClientRect().bottom)) {
      button.scrollIntoView({ block: 'nearest' });
    }
  }
  index.addEventListener('close', restoreOpener);

  function saveSharedSearch() {
    rememberScroll();
    const state = search.cleanState(saved);
    if (!search.publicQuery(saved)) {
      state.query = '';
      state.scroll = 0;
    }
    try {
      if (state.goal || state.principle || state.tier || state.axiom || state.query || state.scroll) {
        sessionStorage.setItem(indexKey, JSON.stringify(state));
      } else {
        sessionStorage.removeItem(indexKey);
      }
    } catch { /* Storage may be blocked or full. */ }
  }

  document.addEventListener('click', event => {
    const crossLink = event.target.closest('a[href^="examples-"]');
    if (crossLink && !event.defaultPrevented && event.button === 0 && !event.metaKey && !event.ctrlKey && !event.shiftKey && !event.altKey) {
      saveSharedSearch();
      try {
        sessionStorage.setItem(handoffKey, JSON.stringify({
          fromReader: true,
          example: currentExampleMeta(),
          variants: Object.fromEntries(lastVariantByRule),
          basisOpen: Boolean(crossLink.closest('.domains') && current?.section?.querySelector('.basis')?.open)
        }));
      } catch { /* Storage may be blocked. */ }
      return;
    }
    const link = event.target.closest('a[href^="#"]');
    if (!link || event.defaultPrevented || event.button !== 0 || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
    if (link === skip) {
      event.preventDefault();
      const start = opening(current);
      start.focus({ preventScroll: true });
      start.scrollIntoView({ block: 'start' });
      return;
    }
    const position = lookup(link.hash);
    if (!position) return;
    event.preventDefault();
    navigate(position, link);
  });

  const allowCueMotion = matchMedia('screen and (prefers-reduced-motion: no-preference) and (forced-colors: none)');
  for (const pair of document.querySelectorAll('[data-screen="restraint"] .pair')) {
    const demo = document.createElement('div');
    demo.className = 'cue-demo';
    const button = document.createElement('button');
    button.type = 'button';
    button.className = 'site-action quiet replay';
    button.textContent = 'Replay cues';
    pair.before(demo);
    demo.append(button, pair);
    button.addEventListener('click', () => {
      pair.classList.add('replaying');
      for (const cue of pair.getAnimations({ subtree: true })) cue.currentTime = 0;
    });
    const reset = () => pair.classList.remove('replaying');
    pair.addEventListener('animationend', reset);
    pair.addEventListener('animationcancel', reset);
    allowCueMotion.addEventListener('change', reset);
    window.addEventListener('beforeprint', reset);
  }

  function enhanceSample(lesson, demo) {
    lesson.querySelector('.do .sample').append(demo);
  }

  const toolbarLesson = document.getElementById('ehr-shape-icons--compact-toolbar');
  const toolbarTpl = document.getElementById('toolbar-demo');
  if (toolbarLesson && toolbarTpl) {
    const demo = toolbarTpl.content.firstElementChild;
    const button = demo.querySelector('button');
    const hint = demo.querySelector('[role="tooltip"]');
    button.addEventListener('click', () => {
      button.setAttribute('aria-pressed', button.getAttribute('aria-pressed') === 'false');
    });
    const reset = () => button.removeAttribute('data-dismissed');
    button.addEventListener('pointerenter', reset);
    button.addEventListener('focus', reset);
    document.addEventListener('keydown', event => {
      if (event.key === 'Escape' && !event.isComposing && !index.open &&
          (button.matches(':hover, :focus') || hint.matches(':hover'))) {
        button.setAttribute('data-dismissed', '');
      }
    });
    enhanceSample(toolbarLesson, demo);
  }

  const demos = document.getElementById('motion-demos')?.content;
  const motionMode = document.getElementById('motion-mode')?.content;
  if (demos && motionMode) {
    for (const lesson of document.querySelectorAll('.lesson[data-rule="time-motion"]:not([data-variant])')) {
      const demo = demos.querySelector(`[data-domain="${lesson.dataset.domain}"]`);
      if (!demo) continue;
      const button = demo.querySelector('button');
      const state = demo.querySelector('.motion-state');
      const off = state.textContent;
      const drawer = demo.querySelector('.bag-stage .motion-cue');
      const notice = demo.querySelector('.bag-notice');
      const attribute = drawer ? 'aria-expanded' : 'aria-pressed';
      button.addEventListener('click', () => {
        const on = button.getAttribute(attribute) === 'false';
        button.setAttribute(attribute, on);
        state.textContent = on ? state.dataset.on : off;
        if (drawer) {
          drawer.inert = !on;
          notice.inert = on;
        }
      });
      demo.append(motionMode.cloneNode(true));
      if (drawer) enhanceSample(lesson, demo);
      else lesson.querySelector('.do .scene').append(demo);
    }
  }

  const nowhere = { level: 'missing', section: missing, heading: missing.querySelector('h1'), items: [] };
  if (redirectIfElsewhere(location.hash)) return;

  const initial = lookup(location.hash);
  const launch = new URL(location.href);
  const findRules = launch.searchParams.get('find') === 'rules';
  if (findRules) {
    launch.searchParams.delete('find');
    history.replaceState({ ...history.state, find: true }, '', launch);
  }
  index.addEventListener('close', () => {
    if (!index.open && history.state?.find && !location.hash && history.length > 1) history.back();
  });
  entry.disconnect();
  entryStyle.remove();
  const reading = arrived.y > 0 || arrived.focus;
  const resumed = enterVisit();
  showPosition(initial, false, resumed);
  if (reading) keepPlace();
  for (const heading of document.querySelectorAll('.journey :is(h3, h4)')) heading.setAttribute('aria-level', heading.localName[1] - 1);
  openButton.disabled = false;
  document.documentElement.classList.remove('loading');
  function sizeMasthead() {
    document.documentElement.style.setProperty('--bar-height', `${masthead.offsetHeight}px`);
  }
  sizeMasthead();
  new ResizeObserver(sizeMasthead).observe(masthead);
  new IntersectionObserver(([header]) => {
    document.documentElement.classList.toggle('at-entry', header.isIntersecting);
  }).observe(siteHeader);

  const indexFont = new Promise(chosen => {
    const root = document.documentElement;
    if (root.dataset.font) return chosen();
    new MutationObserver(chosen).observe(root, { attributeFilter: ['data-font'] });
    setTimeout(chosen, 1000);
  });

  window.addEventListener('pagehide', () => {
    leaveVisit();
    try { sessionStorage.setItem(placesKey, JSON.stringify(Array.from(places).slice(-100))); } catch { /* As above. */ }
    saveSharedSearch();
  });

  window.addEventListener('pageshow', () => {
    function settle() {
      if (reading) keepPlace();
      else if (location.hash && !index.open && nobody(document.activeElement)) {
        const start = opening(current);
        focusTarget(start);
      }
      if (resumed && !reading) window.scrollTo(0, resumed.y);
    }
    if (findRules) openIndex(openButton);
    settle();
    requestAnimationFrame(() => setTimeout(settle));
    let state;
    try {
      const raw = (resumed || handoff?.fromReader) && !findRules && sessionStorage.getItem(indexKey);
      if (raw && raw.length <= 1024) state = JSON.parse(raw);
    } catch { /* As above. */ }
    if (state && Object.keys(state).length === 6) {
      const clean = search.cleanState(state);
      if (Object.keys(clean).every(key => clean[key] === state[key]) && search.publicQuery(clean)) Object.assign(saved, clean);
    }
    if (resumed?.search && !findRules) indexFont.finally(() => openIndex(openButton));
  }, { once: true });
})();
