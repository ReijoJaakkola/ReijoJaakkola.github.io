// Math Slop sidebar. Loaded right after the sidebar markup (not deferred), so the open/closed
// state, scroll position and search filter are restored before the page is first painted.
(function () {
  var doc = document, root = doc.documentElement;
  var sb = doc.getElementById('sidebar');
  if (!sb) return;
  var tree = sb.querySelector('.sb-tree');
  var q = doc.getElementById('sb-q');
  var countEl = sb.querySelector('.sb-count');
  var empty = sb.querySelector('.sb-empty');
  var areas = [].slice.call(sb.querySelectorAll('.sb-area'));
  var topics = [].slice.call(sb.querySelectorAll('.sb-topic'));
  var all = areas.concat(topics);
  var narrow = window.matchMedia('(max-width: 900px)');

  function load(k, d) {
    try { var v = sessionStorage.getItem(k); return v === null ? d : JSON.parse(v); } catch (e) { return d; }
  }
  function save(k, v) { try { sessionStorage.setItem(k, JSON.stringify(v)); } catch (e) {} }

  // Same folding as search_norm() in the build: accents and case do not matter.
  function fold(s) {
    return s.normalize('NFD').replace(/[̀-ͯ]/g, '').replace(/ł/g, 'l').replace(/Ł/g, 'L')
      .replace(/[–—]/g, '-').toLowerCase();
  }
  function words(s) { return fold(s).split(/[\s,;:.!?"'()\[\]{}“”‘’]+/).filter(Boolean); }

  // ---- everything starts folded; what the reader opens stays open for the session
  // (new key: state saved while groups started open does not carry over)
  var KEY = 'ms-open2';
  var state = load(KEY, {});
  all.forEach(function (d) {
    if (Object.prototype.hasOwnProperty.call(state, d.dataset.key)) d.open = state[d.dataset.key];
  });
  var chosen = all.map(function (d) { return d.open; });   // what a cleared search returns to

  sb.addEventListener('click', function (e) {
    var s = e.target.closest('summary');
    if (!s || searching()) return;
    var d = s.parentNode;
    setTimeout(function () {
      state[d.dataset.key] = d.open;
      chosen[all.indexOf(d)] = d.open;
      save(KEY, state);
    }, 0);
  });

  // ---- scroll position of the list, kept across page loads; the current page stays in view
  function reveal(el, center) {
    if (!el) return;
    var t = tree.getBoundingClientRect(), c = el.getBoundingClientRect();
    if (c.top >= t.top + 6 && c.bottom <= t.bottom - 6) return;
    tree.scrollTop += center ? (c.top - t.top) - (t.height - c.height) / 2
                             : (c.top < t.top ? c.top - t.top - 8 : c.bottom - t.bottom + 8);
  }
  var y = load('ms-scroll', null);
  if (y !== null) tree.scrollTop = y;
  function shown(el) { return !!el && el.getClientRects().length > 0; }
  // scroll to the most precise visible marker of the current page: its entry, or the folded
  // topic or area that contains it
  function revealCurrent() {
    var item = tree.querySelector('.sb-item.current');
    if (!item) return;
    var topic = item.closest('.sb-topic'), area = item.closest('.sb-area');
    var marks = [item, topic && topic.querySelector('summary'), area && area.querySelector('summary')];
    reveal(marks.filter(shown)[0], true);
  }
  addEventListener('pagehide', function () { save('ms-scroll', tree.scrollTop); });

  // ---- open and close: a drawer on narrow screens, a collapsible column on wide ones
  function isOpen() {
    return narrow.matches ? doc.body.classList.contains('sb-shown') : !root.classList.contains('sb-closed');
  }
  function setOpen(open) {
    if (narrow.matches) {
      doc.body.classList.toggle('sb-shown', open);
    } else {
      root.classList.toggle('sb-closed', !open);
      try { localStorage.setItem('ms-sidebar', open ? 'open' : 'closed'); } catch (e) {}
    }
    if (open) revealCurrent();
  }
  doc.addEventListener('click', function (e) {
    if (e.target.closest('[data-sidebar-toggle]')) setOpen(!isOpen());
  });

  // ---- search
  var visible = [], active = -1;
  function searching() { return q.value.trim() !== ''; }
  function setActive(i) {
    var old = sb.querySelector('.sb-item.active');
    if (old) old.classList.remove('active');
    active = i;
    if (i >= 0 && visible[i]) {
      visible[i].classList.add('active');
      reveal(visible[i], false);
    }
  }
  function highlight(ts) {
    if (!window.CSS || !CSS.highlights || typeof Highlight === 'undefined') return;
    var ranges = [];
    if (ts.length) {
      sb.querySelectorAll('.sb-item:not([hidden]) .sb-name, .sb-topic:not([hidden]) > summary .sb-tt').forEach(function (el) {
        var walk = doc.createTreeWalker(el, NodeFilter.SHOW_TEXT, null), node;
        while ((node = walk.nextNode())) {
          if (node.parentNode.closest('mjx-container')) continue;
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
    }
    CSS.highlights.set('sb-hit', new Highlight(...ranges));
  }
  function apply(remember) {
    var ts = words(q.value), n = 0;
    visible = [];
    topics.forEach(function (t) {
      var tt = t.dataset.text, hits = 0;
      t.querySelectorAll('.sb-item').forEach(function (li) {
        if (li.classList.contains('sb-writeup')) { li.hidden = ts.length > 0; return; }
        var hay = tt + ' ' + li.dataset.text;
        var ok = ts.every(function (w) { return hay.indexOf(w) !== -1; });
        li.hidden = !ok;
        if (ok) { hits++; if (ts.length) visible.push(li); }
      });
      t.hidden = ts.length > 0 && hits === 0;
      n += hits;
    });
    areas.forEach(function (a) { a.hidden = !a.querySelector('.sb-topic:not([hidden])'); });
    all.forEach(function (d, i) { d.open = ts.length ? !d.hidden : chosen[i]; });
    root.classList.toggle('sb-searching', ts.length > 0);
    countEl.textContent = ts.length ? (n === 1 ? '1 result' : n + ' results') : '';
    empty.hidden = !(ts.length && n === 0);
    setActive(ts.length && visible.length ? 0 : -1);
    highlight(ts);
    if (remember) save('ms-q', q.value);
  }
  q.addEventListener('input', function () {
    apply(true);
    if (searching()) tree.scrollTop = 0; else revealCurrent();
  });
  q.addEventListener('keydown', function (e) {
    if (e.key === 'ArrowDown' && visible.length) {
      e.preventDefault(); setActive(Math.min(active + 1, visible.length - 1));
    } else if (e.key === 'ArrowUp' && visible.length) {
      e.preventDefault(); setActive(Math.max(active - 1, 0));
    } else if (e.key === 'Enter') {
      var li = visible[active >= 0 ? active : 0];
      if (li) { e.preventDefault(); location.href = li.querySelector('a').href; }
    } else if (e.key === 'Escape') {
      e.preventDefault();
      if (q.value) { q.value = ''; apply(true); revealCurrent(); }
      else { q.blur(); if (narrow.matches) setOpen(false); }
    }
  });

  // "/" or Ctrl+K: search (on the start page, its own search box)
  doc.addEventListener('keydown', function (e) {
    var t = e.target, typing = t && (t.isContentEditable || /^(input|textarea|select)$/i.test(t.tagName));
    var slash = e.key === '/' && !typing && !e.ctrlKey && !e.metaKey && !e.altKey;
    var ctrlK = (e.ctrlKey || e.metaKey) && !e.altKey && (e.key === 'k' || e.key === 'K');
    if (slash || ctrlK) {
      e.preventDefault();
      var home = doc.getElementById('home-q');
      if (home && !(ctrlK && t === home)) { home.focus(); home.select(); return; }
      if (!isOpen()) setOpen(true);
      q.focus(); q.select();
    } else if (e.key === 'Escape' && narrow.matches && doc.body.classList.contains('sb-shown') && t !== q) {
      setOpen(false);
    }
  });

  var saved = load('ms-q', '');
  if (saved) { q.value = saved; apply(false); }
  revealCurrent();

  window.MathSlopSidebar = { open: setOpen, isOpen: isOpen };
})();
