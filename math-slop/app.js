// Math Slop page behaviour: start-page search, copy buttons, previews of referenced results,
// the "On this page" list. The sidebar has its own script (sidebar.js).
(function () {
  var doc = document, root = doc.documentElement;

  // Transitions only after the first paint, so restoring the sidebar state never animates.
  requestAnimationFrame(function () { requestAnimationFrame(function () { root.classList.add('ready'); }); });

  function fold(s) {
    return s.normalize('NFD').replace(/[̀-ͯ]/g, '').replace(/ł/g, 'l').replace(/Ł/g, 'L')
      .replace(/[–—]/g, '-').toLowerCase();
  }
  function words(s) { return fold(s).split(/[\s,;:.!?"'()\[\]{}“”‘’]+/).filter(Boolean); }

  // Typeset math in new content, after MathJax's own first pass.
  function typeset(el) {
    var MJ = window.MathJax;
    if (!MJ || !MJ.typesetPromise) return Promise.resolve();
    var p = (MJ.startup && MJ.startup.promise) || Promise.resolve();
    p = p.then(function () { return MJ.typesetPromise([el]); });
    if (MJ.startup) MJ.startup.promise = p.catch(function () {});
    return p;
  }

  function highlight(name, ts, elements) {
    if (!window.CSS || !CSS.highlights || typeof Highlight === 'undefined') return;
    var ranges = [];
    if (ts.length) elements.forEach(function (el) {
      var walk = doc.createTreeWalker(el, NodeFilter.SHOW_TEXT, null), node;
      while ((node = walk.nextNode())) {
        var p = node.parentNode;
        if (p.closest('mjx-container') || p.closest('[hidden]')) continue;
        var text = fold(node.data);
        ts.forEach(function (w) {
          for (var i = text.indexOf(w); i !== -1; i = text.indexOf(w, i + w.length)) {
            var r = new Range();
            r.setStart(node, i);
            r.setEnd(node, i + w.length);
            ranges.push(r);
          }
        });
      }
    });
    CSS.highlights.set(name, new Highlight(...ranges));
  }

  // ---- start page: search over every statement
  var hq = doc.getElementById('home-q');
  if (hq) {
    var cards = [].slice.call(doc.querySelectorAll('.card'));
    var results = doc.getElementById('home-results'), browse = doc.getElementById('home-browse');
    var count = doc.getElementById('home-count'), none = results.querySelector('.hr-empty');
    var run = function () {
      var ts = words(hq.value), n = 0;
      cards.forEach(function (c) {
        var hay = c.dataset.text;
        var ok = ts.length > 0 && ts.every(function (w) { return hay.indexOf(w) !== -1; });
        c.hidden = !ok;
        if (ok) n++;
      });
      results.hidden = !ts.length;
      browse.hidden = ts.length > 0;
      count.textContent = n === 1 ? '1 result' : n + ' results';
      none.hidden = n > 0;
      var url = new URL(location.href);
      if (ts.length) url.searchParams.set('q', hq.value); else url.searchParams.delete('q');
      history.replaceState(history.state, '', url);
      var shown = cards.filter(function (c) { return !c.hidden; });
      highlight('home-hit', ts, shown);
      // fade the bottom of a statement only where it is actually cut off
      shown.forEach(function (c) {
        var s = c.querySelector('.card-stmt');
        if (s) s.classList.toggle('clip', s.scrollHeight > s.clientHeight + 2);
      });
    };
    var initial = new URL(location.href).searchParams.get('q');
    if (initial) { hq.value = initial; run(); }
    hq.addEventListener('input', run);
    hq.addEventListener('keydown', function (e) {
      if (e.key === 'Enter') {
        var first = cards.filter(function (c) { return !c.hidden; })[0];
        if (first) location.href = first.querySelector('h3 a').href;
      } else if (e.key === 'Escape' && hq.value) {
        e.preventDefault(); hq.value = ''; run();
      }
    });
    // MathJax replaces the TeX in the cards after this runs; highlight again once it is done.
    if (window.MathJax && MathJax.startup && MathJax.startup.promise) MathJax.startup.promise.then(run);
  }

  // ---- copy buttons
  function copyText(text) {
    if (navigator.clipboard && window.isSecureContext) return navigator.clipboard.writeText(text);
    return new Promise(function (resolve, reject) {
      var ta = doc.createElement('textarea');
      ta.value = text;
      ta.setAttribute('readonly', '');
      ta.style.cssText = 'position:fixed;top:0;left:0;opacity:0';
      doc.body.appendChild(ta);
      ta.select();
      var ok = false;
      try { ok = doc.execCommand('copy'); } catch (e) {}
      doc.body.removeChild(ta);
      if (ok) resolve(); else reject();
    });
  }
  doc.addEventListener('click', function (e) {
    var b = e.target.closest('[data-copy]');
    if (!b) return;
    var src = doc.getElementById('tex-src');
    var text = b.dataset.copy === 'tex' ? (src ? src.textContent : '') : location.href.split('#')[0];
    var label = b.querySelector('span'), old = b.dataset.label || label.textContent;
    b.dataset.label = old;
    copyText(text).then(function () { label.textContent = 'Copied'; b.classList.add('done'); },
                        function () { label.textContent = 'Copy failed'; })
      .then(function () {
        clearTimeout(b._t);
        b._t = setTimeout(function () { label.textContent = old; b.classList.remove('done'); }, 1600);
      });
  });

  // ---- a link target inside a closed <details> (a folded proof, the folded "Results used in
  // the proof") is opened before the browser scrolls to it
  function target(hash) {
    if (!hash || hash.length < 2) return null;
    try { return doc.getElementById(decodeURIComponent(hash.slice(1))); } catch (e) { return null; }
  }
  function unfold(el) {
    var changed = false;
    for (var d = el.closest('details'); d; d = d.parentElement && d.parentElement.closest('details')) {
      if (!d.open && !d.closest('.sidebar')) { d.open = true; changed = true; }
    }
    return changed;
  }
  doc.addEventListener('click', function (e) {
    var a = e.target.closest && e.target.closest('a[href*="#"]');
    if (!a || e.button !== 0 || e.metaKey || e.ctrlKey || e.shiftKey || e.altKey) return;
    var u = new URL(a.href, location.href);
    if (u.pathname !== location.pathname || u.search !== location.search) return;
    var el = target(u.hash);
    if (el) unfold(el);
  }, true);
  addEventListener('hashchange', function () {
    var el = target(location.hash);
    if (el && unfold(el)) el.scrollIntoView();
  });
  // Arriving with #target: open it, and keep it in place while MathJax and the fonts change the
  // height of everything above it, unless the reader has started moving around.
  var arrival = target(location.hash);
  if (arrival) {
    if (unfold(arrival)) arrival.scrollIntoView();
    var moved = false, mark = function () { moved = true; };
    ['wheel', 'touchstart', 'keydown', 'mousedown'].forEach(function (t) {
      addEventListener(t, mark, { passive: true, once: true });
    });
    var MJ = window.MathJax;
    Promise.all([MJ && MJ.startup && MJ.startup.promise, doc.fonts && doc.fonts.ready]).then(function () {
      if (!moved && target(location.hash) === arrival) arrival.scrollIntoView();
    });
  }

  // ---- printing shows what is folded on screen
  var unfolded = [];
  addEventListener('beforeprint', function () {
    doc.querySelectorAll('.content details:not([open]):not(.toc-inline)').forEach(function (d) {
      d.open = true;
      unfolded.push(d);
    });
  });
  addEventListener('afterprint', function () {
    unfolded.forEach(function (d) { d.open = false; });
    unfolded = [];
  });

  // ---- "On this page": mark the section being read
  var toc = doc.querySelector('.toc');
  if (toc) {
    var links = [].slice.call(toc.querySelectorAll('a'));
    var heads = links.map(function (a) { return doc.getElementById(decodeURIComponent(a.hash.slice(1))); });
    var ticking = false;
    var spy = function () {
      ticking = false;
      var cur = 0;
      for (var i = 0; i < heads.length; i++) if (heads[i] && heads[i].getBoundingClientRect().top < 150) cur = i;
      if (innerHeight + scrollY >= doc.documentElement.scrollHeight - 4) cur = heads.length - 1;
      links.forEach(function (a, i) { a.classList.toggle('active', i === cur); });
    };
    addEventListener('scroll', function () { if (!ticking) { ticking = true; requestAnimationFrame(spy); } }, { passive: true });
    spy();
  }

  // ---- previews: hovering a reference shows what it points to
  var fine = matchMedia('(hover: hover) and (pointer: fine)');
  var pop = null, showTimer = 0, hideTimer = 0, current = null, pages = {};
  var base = location.pathname.replace(/[^\/]*$/, '');

  function getPage(path) {
    if (!pages[path]) {
      pages[path] = fetch(path, { credentials: 'same-origin' })
        .then(function (r) { if (!r.ok) throw new Error(r.status); return r.text(); })
        .then(function (t) { return new DOMParser().parseFromString(t, 'text/html'); });
      pages[path].catch(function () { delete pages[path]; });
    }
    return pages[path];
  }
  function previewable(a) {
    if (!fine.matches || a.closest('.preview, .sidebar, .pager, .crumbs, .actions, .toc, .results-box, .area-card, .card h3, .note'))
      return false;
    var u = new URL(a.href, location.href);
    return u.origin === location.origin && !!u.hash && u.pathname.indexOf(base) === 0;
  }
  function isHeading(n) { return n && n.nodeType === 1 && /^H[23]$/.test(n.tagName); }
  function extract(d, id) {
    var el = d.getElementById(id);
    if (!el) return null;
    if (el.classList.contains('anchor')) {
      var n = el.nextElementSibling;
      while (n && n.classList.contains('anchor')) n = n.nextElementSibling;
      if (n && n.classList.contains('disp')) return [n];
      var box = el.closest('.thm, figure, .table-wrap, li');
      if (box) return [box];
      return n ? [n] : null;
    }
    if (isHeading(el)) {
      // the heading and the start of its section
      var out = [el], len = 0;
      for (var s = el.nextSibling; s && len < 700 && !isHeading(s); s = s.nextSibling) {
        out.push(s);
        len += (s.textContent || '').length;
      }
      return out;
    }
    return [el];
  }
  function stripIds(n) {
    if (n.nodeType !== 1) return;
    n.removeAttribute('id');
    n.querySelectorAll('[id]').forEach(function (x) { x.removeAttribute('id'); });
  }
  function ensurePop() {
    if (pop) return pop;
    pop = doc.createElement('div');
    pop.className = 'preview';
    pop.setAttribute('role', 'tooltip');
    pop.hidden = true;
    pop.innerHTML = '<div class="preview-body"></div><a class="preview-open"></a>';
    pop.addEventListener('mouseenter', function () { clearTimeout(hideTimer); });
    pop.addEventListener('mouseleave', scheduleHide);
    doc.body.appendChild(pop);
    return pop;
  }
  function hide() {
    clearTimeout(showTimer);
    if (pop && !pop.hidden) {
      if (window.MathJax && MathJax.typesetClear) MathJax.typesetClear([pop]);
      pop.hidden = true;
    }
    current = null;
  }
  function scheduleHide() { clearTimeout(showTimer); clearTimeout(hideTimer); hideTimer = setTimeout(hide, 220); }
  function place(a) {
    var r = a.getBoundingClientRect(), w = pop.offsetWidth, h = pop.offsetHeight;
    var left = Math.max(12, Math.min(r.left - 16, innerWidth - w - 12));
    var top = r.bottom + 8;
    if (top + h > innerHeight - 12 && r.top - h - 8 >= 12) top = r.top - h - 8;
    pop.style.left = left + 'px';
    pop.style.top = Math.max(12, Math.min(top, innerHeight - h - 12)) + 'px';
    pop.style.visibility = '';
  }
  function show(a) {
    var u = new URL(a.href, location.href), id = decodeURIComponent(u.hash.slice(1));
    var same = u.pathname === location.pathname;
    (same ? Promise.resolve(doc) : getPage(u.pathname)).then(function (d) {
      if (current !== a) return;
      var nodes = extract(d, id);
      if (!nodes) return;
      ensurePop();
      var body = pop.querySelector('.preview-body');
      if (window.MathJax && MathJax.typesetClear) MathJax.typesetClear([pop]);
      body.textContent = '';
      nodes.forEach(function (n) { var c = doc.importNode(n, true); stripIds(c); body.appendChild(c); });
      var open = pop.querySelector('.preview-open');
      open.href = a.href;
      open.textContent = same ? 'Go to it ↓' : 'Open →';
      pop.style.visibility = 'hidden';
      pop.hidden = false;
      pop.scrollTop = 0;
      return typeset(body).then(function () { if (current === a) place(a); });
    }).catch(function () {});
  }
  doc.addEventListener('mouseover', function (e) {
    var a = e.target.closest && e.target.closest('a[href]');
    if (!a) return;
    if (a === current) { clearTimeout(hideTimer); return; }
    if (!previewable(a)) return;
    clearTimeout(showTimer);
    clearTimeout(hideTimer);
    if (pop && !pop.hidden) hide();
    current = a;
    showTimer = setTimeout(function () { show(a); }, 260);
  });
  doc.addEventListener('mouseout', function (e) {
    var a = e.target.closest && e.target.closest('a[href]');
    var to = e.relatedTarget;
    if (a && a === current && !(to && (a.contains(to) || (pop && pop.contains(to))))) scheduleHide();
  });
  addEventListener('scroll', function () { if (pop && !pop.hidden) hide(); }, { passive: true });
  doc.addEventListener('keydown', function (e) { if (e.key === 'Escape') hide(); });
  doc.addEventListener('click', function (e) { if (pop && !pop.hidden && !pop.contains(e.target)) hide(); });
})();
