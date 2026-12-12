"""Build the "Math Slop" archive from the LaTeX sources in math-slop/_src/.

Usage (from the repository root):
    python _tools/build_math_slop.py

Sources (math-slop/_src/; Jekyll does not publish folders starting with "_"):
  preamble.tex    shared packages, colours, TikZ styles and \\newcommand{\\bk...} macros
  references.tex  one thebibliography environment; \\cite{key} anywhere resolves here
  NN-name.tex     one topic per file, in file-name order. First lines:
                      % title: Title of the write-up
                      % topic: Group heading on the index page
                      \\label{ch:something}        (optional; lets other files \\ref it)
                      \\summary{One-paragraph summary.}
                  then ordinary LaTeX: \\section, theorem/lemma/... environments,
                  proof, equations, figures with tikzpicture, \\cite, \\ref.

Every theorem, proposition and corollary becomes an archive entry with its own page.
If a proof environment follows the statement directly, the page shows that proof
plus every result it refers to (transitively); otherwise the whole write-up.

Writes math-slop/index.html, one page per topic and per result, and references.html.
Math is left as LaTeX for MathJax; text-mode LaTeX is converted to HTML.
TikZ figures are compiled with Tectonic (one standalone page per figure) and
converted to SVG with PyMuPDF; results are cached in math-slop/figures/ by a
hash of the figure source, so unchanged figures are not recompiled.
Tectonic is looked up on PATH and in %LOCALAPPDATA%/Programs/tectonic.
"""
import glob
import html
import os
import re
import sys
import unicodedata

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "math-slop")
SRC_DIR = os.path.join(OUT, "_src")

THM_ENVS = {"theorem": "Theorem", "lemma": "Lemma", "proposition": "Proposition",
            "corollary": "Corollary", "definition": "Definition", "example": "Example",
            "remark": "Remark"}
INDEX_KINDS = {"theorem", "proposition", "corollary"}
MATH_ENVS = {"equation", "equation*", "align", "align*", "multline", "multline*",
             "gather", "gather*", "alignat", "alignat*", "flalign", "flalign*",
             "displaymath"}
TABLE_ENVS = {"tabular", "tabularx", "longtable", "tabular*"}

warnings = {}


def warn(kind, item):
    warnings.setdefault(kind, {})
    warnings[kind][item] = warnings[kind].get(item, 0) + 1


# ---------------------------------------------------------------- low-level parsing

def read_group(s, i):
    """s[i] == '{'. Return (content, index after closing brace)."""
    depth = 0
    j = i
    n = len(s)
    while j < n:
        c = s[j]
        if c == "\\":
            j += 2
            continue
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0:
                return s[i + 1:j], j + 1
        j += 1
    raise ValueError("unbalanced group at %d: %r" % (i, s[i:i + 80]))


def skip_space(s, i, newlines=True):
    while i < len(s) and (s[i] in " \t" or (newlines and s[i] == "\n")):
        i += 1
    return i


def read_opt(s, i):
    """Optional [..] argument. Return (content or None, new index)."""
    j = skip_space(s, i)
    if j < len(s) and s[j] == "[":
        depth = 0
        k = j + 1
        while k < len(s):
            c = s[k]
            if c == "\\":
                k += 2
                continue
            if c == "{":
                depth += 1
            elif c == "}":
                depth -= 1
            elif c == "]" and depth == 0:
                return s[j + 1:k], k + 1
            k += 1
    return None, i


def read_arg(s, i):
    j = skip_space(s, i)
    if j >= len(s):
        return "", j
    if s[j] == "{":
        return read_group(s, j)
    if s[j] == "\\":
        m = re.match(r"\\([A-Za-z]+|.)", s[j:])
        return m.group(0), j + len(m.group(0))
    return s[j], j + 1


def find_env_end(s, i, name):
    """i is just after \\begin{name}. Return (content_end, index after \\end{name})."""
    depth = 1
    pat = re.compile(r"\\(begin|end)\{" + re.escape(name) + r"\}")
    for m in pat.finditer(s, i):
        if m.group(1) == "begin":
            depth += 1
        else:
            depth -= 1
            if depth == 0:
                return m.start(), m.end()
    raise ValueError("unclosed environment " + name)


def split_top(s, sep_re, track_math=True):
    """Split s at matches of sep_re occurring at brace depth 0, outside nested
    environments and (optionally) outside $..$ math."""
    parts = []
    depth = 0
    env = 0
    inmath = False
    last = 0
    i = 0
    n = len(s)
    sep = re.compile(sep_re)
    while i < n:
        c = s[i]
        if depth == 0 and env == 0 and not inmath:
            m = sep.match(s, i)
            if m:
                parts.append((s[last:i], m))
                last = i = m.end()
                continue
        if c == "\\":
            if s.startswith("\\begin{", i):
                env += 1
            elif s.startswith("\\end{", i):
                env -= 1
            i += 2
            continue
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
        elif c == "$" and track_math:
            inmath = not inmath
        i += 1
    parts.append((s[last:], None))
    return parts


def roman(n, upper=False):
    vals = [(1000, "m"), (900, "cm"), (500, "d"), (400, "cd"), (100, "c"), (90, "xc"),
            (50, "l"), (40, "xl"), (10, "x"), (9, "ix"), (5, "v"), (4, "iv"), (1, "i")]
    out = ""
    for v, r in vals:
        while n >= v:
            out += r
            n -= v
    return out.upper() if upper else out


def slugify(t):
    t = re.sub(r"\\[A-Za-z]+", "", t)
    t = re.sub(r"[^A-Za-z0-9]+", "-", t).strip("-").lower()
    return t or "page"


# ---------------------------------------------------------------- macros

def parse_macros(preamble):
    macros = {}
    i = 0
    for m in re.finditer(r"\\newcommand\{\\(bk[A-Za-z]+)\}", preamble):
        j = m.end()
        nargs = 0
        mm = re.match(r"\[(\d)\]", preamble[j:])
        if mm:
            nargs = int(mm.group(1))
            j += len(mm.group(0))
        body, _ = read_group(preamble, j)
        macros[m.group(1)] = (nargs, body)
    return macros


def expand_macros(s, macros):
    pat = re.compile(r"\\(bk[A-Za-z]+)(?![A-Za-z])")
    for _ in range(10):
        out = []
        last = 0
        changed = False
        for m in pat.finditer(s):
            if m.start() < last:
                continue
            name = m.group(1)
            if name not in macros:
                warn("unknown macro", name)
                continue
            nargs, body = macros[name]
            j = m.end()
            args = []
            for _k in range(nargs):
                a, j = read_arg(s, j)
                args.append(a)
            rep = body
            for k, a in enumerate(args):
                rep = rep.replace("#%d" % (k + 1), a)
            # keep a following letter from gluing onto a control word
            if re.search(r"\\[A-Za-z]+$", rep) and j < len(s) and s[j].isalpha():
                rep += " "
            out.append(s[last:m.start()])
            out.append("{" + rep + "}" if nargs == 0 and not rep.startswith("\\par") else rep)
            last = j
            changed = True
        out.append(s[last:])
        s = "".join(out)
        if not changed:
            break
    return s


def strip_comments(s):
    out = []
    for line in s.split("\n"):
        m = re.search(r"(?<!\\)%", line)
        if m:
            line = line[:m.start()]
            out.append(line + "\x01")  # marker: comment ate the newline
        else:
            out.append(line + "\n")
    s = "".join(out)
    s = re.sub(r"\x01[ \t]*", "", s)
    return s


# ---------------------------------------------------------------- numbering pass

class Labels:
    def __init__(self):
        self.map = {}  # label -> dict(num, page, anchor, kind)


NUMBERED_MATH = {"equation", "align", "gather", "multline", "alignat", "flalign"}


def manual_tags(src):
    """Equation numbers a write-up sets by hand with \\tag{N}; automatic numbering skips them."""
    return {int(x) for x in re.findall(r"\\tag\*?\{\s*(\d+)\s*\}", src)}


def next_eq(n, reserved):
    n += 1
    while n in reserved:
        n += 1
    return n


def eq_rows(env, content):
    """Split a display-math environment into rows and decide which rows get a number."""
    if env in ("equation", "multline"):
        parts = [(content, None)]
    else:
        parts = split_top(content, r"\\\\(\[[^\]]*\])?", track_math=False)
    rows = []
    for row, sep in parts:
        notag = re.search(r"\\(nonumber|notag)(?![A-Za-z])", row) is not None
        mt = re.search(r"\\tag\*?\{([^}]*)\}", row)
        blank = not re.sub(r"\\label\{[^}]*\}|\\(nonumber|notag)(?![A-Za-z])|\s", "", row)
        rows.append(dict(row=row, sep=sep.group(0) if sep else "",
                         labels=re.findall(r"\\label\{([^}]*)\}", row),
                         numbered=(env in NUMBERED_MATH and not notag and not mt and not blank),
                         tag=mt.group(1) if mt else None))
    return rows


def numbering_pass(body, labels, topic_pages):
    """body is the concatenation of all topics, each introduced by \\chapter{title}."""
    ev = re.compile(r"\\(bookpart|chapter|section|subsection|caption|label|begin|end|bibitem)(?![A-Za-z])(\*?)")
    chap = 0
    page = None
    sec = sub = thm = fig = tab = eq = 0
    reserved = set()
    current = None  # (num, anchor, kind)
    mathdepth = 0
    mainmatter_started = False
    env_stack = []
    biblio = []
    i = 0
    for m in ev.finditer(body):
        if m.start() < i:
            continue
        cmd, star = m.group(1), m.group(2)
        j = m.end()
        if cmd == "bookpart":
            continue
        if cmd == "chapter":
            short, j = read_opt(body, j)
            title, j = read_arg(body, j)
            chap += 1
            page = topic_pages[chap - 1]
            current = (re.sub(r"\\[A-Za-z]+|[{}$]", "", title), None, "chapter")
            sec = sub = thm = fig = tab = eq = 0
            nxt = body.find("\\chapter{", j)
            reserved = manual_tags(body[j:nxt if nxt != -1 else len(body)])
            i = j
            continue
        if cmd == "section":
            short, j = read_opt(body, j)
            title, j = read_arg(body, j)
            if not star:
                sec += 1
                sub = 0
                num = "%d" % sec
                current = (num, "sec-" + num, "section")
            else:
                current = (None, "sec-" + slugify(title), "section")
            i = j
            continue
        if cmd == "subsection":
            short, j = read_opt(body, j)
            title, j = read_arg(body, j)
            if not star:
                sub += 1
                num = "%d.%d" % (sec, sub)
                current = (num, "sec-" + num, "subsection")
            i = j
            continue
        if cmd in ("begin", "end"):
            name, j = read_arg(body, j)
            if cmd == "begin":
                if name in MATH_ENVS:
                    cend, after = find_env_end(body, j, name)
                    for r in eq_rows(name, body[j:cend]):
                        n = None
                        if r["numbered"]:
                            eq = next_eq(eq, reserved)
                            n = str(eq)
                        elif r["tag"]:
                            n = r["tag"]
                        for lab in r["labels"]:
                            labels.map[lab] = dict(num=n, page=page, anchor=lab, kind="eq")
                    i = after
                    continue
                env_stack.append(name)
                if name in THM_ENVS:
                    thm += 1
                    num = "%d" % thm
                    current = (num, "thm-" + num, name)
            else:
                if env_stack:
                    env_stack.pop()
            i = j
            continue
        if cmd == "caption":
            env = next((e for e in reversed(env_stack) if e in ("figure", "table")), None)
            if env == "figure":
                fig += 1
                num = "%d" % fig
                current = (num, "fig-" + num, "figure")
            elif env == "table":
                tab += 1
                num = "%d" % tab
                current = (num, "tab-" + num, "table")
            continue
        if cmd == "bibitem":
            key, j = read_arg(body, j)
            biblio.append(key)
            i = j
            continue
        if cmd == "label":
            lab, j = read_arg(body, j)
            if mathdepth > 0:
                labels.map[lab] = dict(num=None, page=page, anchor=None, kind="eq")
            else:
                num, anchor, kind = current if current else (None, None, None)
                labels.map[lab] = dict(num=num, page=page, anchor=anchor or lab, kind=kind)
            i = j
            continue
    return biblio


# ---------------------------------------------------------------- converter

ACCENTS = {"'": "\u0301", "`": "\u0300", '"': "\u0308", "^": "\u0302", "~": "\u0303",
           "c": "\u0327", "v": "\u030c", "u": "\u0306", "H": "\u030b", "=": "\u0304", ".": "\u0307"}
SIMPLE = {"%": "%", "&": "&amp;", "_": "_", "#": "#", "$": "$", "{": "{", "}": "}",
          ",": "\u2009", " ": " ", "-": "", "@": "", "/": "", ";": " ", "!": "",
          "ldots": "\u2026", "dots": "\u2026", "S": "\u00a7", "L": "\u0141", "l": "\u0142",
          "o": "\u00f8", "O": "\u00d8", "ss": "\u00df", "ae": "\u00e6", "aa": "\u00e5",
          "enspace": "\u2002", "quad": "\u2003", "qquad": "\u2003\u2003", "textendash": "\u2013",
          "textemdash": "\u2014", "copyright": "\u00a9", "LaTeX": "LaTeX", "TeX": "TeX",
          "slash": "/", "textbackslash": "\\", "nobreakspace": "\u00a0", "dag": "\u2020",
          "textbullet": "\u2022", "ss": "\u00df"}
IGNORE0 = {"noindent", "smallskip", "medskip", "bigskip", "centering", "small", "footnotesize",
           "scriptsize", "normalsize", "large", "Large", "LARGE", "huge", "Huge", "raggedright",
           "raggedleft", "phantomsection", "clearpage", "newpage", "cleardoublepage", "hfill",
           "vfill", "itshape", "bfseries", "sffamily", "rmfamily", "ttfamily", "normalfont",
           "upshape", "mdseries", "em", "toprule", "midrule", "bottomrule", "hline", "endhead",
           "endfirsthead", "endfoot", "endlastfoot", "begingroup", "endgroup", "tableofcontents",
           "listoffigures", "listoftables", "mainmatter", "frontmatter", "backmatter", "appendix",
           "nopagecolor", "protect", "relax", "nolinebreak", "allowbreak", "nobreak", "sloppy",
           "frenchspacing", "selectfont", "leavevmode", "strut", "linebreak", "pagebreak",
           "nopagebreak", "arraybackslash", "maketitle", "noalign", "hyphenation"}
IGNORE1 = {"vspace", "hspace", "color", "rowcolor", "addcontentsline", "markboth", "Needspace",
           "needspace", "cline", "pagecolor", "thispagestyle", "pagestyle", "setlength",
           "renewcommand", "bibliographystyle", "fontsize", "cmidrule", "addlinespace",
           "enlargethispage", "titlerule"}
STYLE = {"emph": "em", "textit": "em", "textsl": "em", "textbf": "strong", "texttt": "code",
         "textsc": "span class=\"sc\"", "textsf": "span class=\"sf\"", "underline": "u",
         "textup": "span", "textrm": "span", "textnormal": "span", "text": "span",
         "mbox": "span", "makebox": "span", "fbox": "span", "textmd": "span", "hbox": "span"}


class Ctx:
    def __init__(self, labels, bibnum, chapnum):
        self.labels = labels
        self.bibnum = bibnum
        self.chap = chapnum or 0
        self.sec = self.sub = self.thm = self.fig = self.tab = self.eq = 0
        self.reserved_eq = set()  # numbers set by hand with \tag{N} on this page
        self.results = []
        self.page = None
        self.slug = ""
        self.topic_titles = {}
        self.last_struct = None   # anchor of the last theorem-like env, until a proof/section intervenes
        self.blocks = {}          # anchor -> dict(html, refs, proof, proof_refs)
        self.order = []


def refs_in(src):
    return [a or b for a, b in
            re.findall(r"\\(?:eq)?ref\*?\{([^}]*)\}|\\hyperref\[([^\]]*)\]", src)]


def esc(s):
    return html.escape(s, quote=False)


def ref_html(ctx, lab, kind="ref"):
    info = ctx.labels.map.get(lab)
    if info is None:
        warn("unresolved ref", lab)
        return "??"
    if info["kind"] == "eq" and not info["num"]:
        warn("unnumbered equation ref", lab)
    num = info["num"] or "\u2192"
    href = info["page"] + ("#" + info["anchor"] if info["kind"] != "chapter" else "")
    txt = "(%s)" % num if kind == "eqref" else num
    if info["kind"] == "chapter":
        txt = "\u201c%s\u201d" % num
    elif info["page"] != ctx.page:
        # a numbered item in another topic: name the topic too
        other = ctx.topic_titles.get(info["page"], "")
        txt = "%s of \u201c%s\u201d" % (txt, other)
    return '<a href="%s">%s</a>' % (esc(href), esc(txt))


def link_label(ctx, lab):
    info = ctx.labels.map.get(lab)
    if info is None:
        warn("unresolved ref", lab)
        return "#"
    if info["kind"] == "chapter" or not info["anchor"]:
        return info["page"]
    return info["page"] + "#" + info["anchor"]


def replace_cmd(s, name, fn):
    """Replace \\name{arg} occurrences in s using fn(arg)."""
    pat = re.compile(r"\\" + name + r"(?![A-Za-z])")
    out = []
    last = 0
    for m in pat.finditer(s):
        if m.start() < last:
            continue
        arg, j = read_arg(s, m.end())
        out.append(s[last:m.start()])
        out.append(fn(arg))
        last = j
    out.append(s[last:])
    return "".join(out)


def fix_math(ctx, m):
    m = replace_cmd(m, "ensuremath", lambda a: a)
    m = replace_cmd(m, "textsc", lambda a: "\\textsf{" + a + "}")
    m = replace_cmd(m, "textnormal", lambda a: a if a.strip().startswith("\\text") else "\\text{" + a + "}")
    m = replace_cmd(m, "texorpdfstring", lambda a: a)

    def r(a, paren=False):
        info = ctx.labels.map.get(a)
        if info is None:
            warn("unresolved ref", a)
            return "\\text{??}"
        n = info["num"] or "?"
        return "\\text{" + ("(%s)" % n if paren else n) + "}"
    m = replace_cmd(m, "eqref", lambda a: r(a, True))
    m = replace_cmd(m, "ref", r)
    m = re.sub(r"\\(nobreak|allowbreak|relax|protect)(?![A-Za-z])", "", m)
    return esc(m)


def find_math_end(s, i, closer):
    """Find closer ('$', '\\)', '\\]') starting at i, at brace depth 0."""
    depth = 0
    j = i
    n = len(s)
    while j < n:
        if depth == 0 and s.startswith(closer, j):
            return j
        c = s[j]
        if c == "\\":
            j += 2
            continue
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
        j += 1
    raise ValueError("unclosed math: %r" % s[i - 20:i + 60])


def glue_suffix(s, i, math_html, out):
    """Browsers may break a line right before or after an inline formula, which leaves
    "-sentence" or a lone "." at the start of a line. Keep the formula together with a directly
    preceding opening bracket and a directly following hyphenated word or punctuation."""
    prefix = out.pop() if out and out[-1] in ("(", "[", "“", "‘") else ""
    m = None
    if i < len(s) and not s.startswith("--", i):
        m = re.match(r"-[A-Za-z]*|[.,;:!?)\]]+", s[i:])
    if not (m or prefix):
        return math_html, i
    suffix = m.group(0) if m else ""
    return '<span class="nobr">%s%s%s</span>' % (prefix, math_html, suffix), i + len(suffix)


def cc_only(m):
    """A formula that is nothing but a complexity class (\\textsc{...}) is set as text in small
    capitals, like the classes in running text; MathJax has no small capitals."""
    core = re.sub(r"[{}\s]|\\textnormal(?![A-Za-z])", "", m)
    mm = re.fullmatch(r"\\textsc([A-Za-z0-9/]+)", core)
    return '<span class="sc">%s</span>' % esc(mm.group(1)) if mm else None


def conv(ctx, s):
    out = []
    i = 0
    n = len(s)
    while i < n:
        c = s[i]
        if c == "\\":
            m = re.match(r"\\([A-Za-z]+|.)", s[i:])
            name = m.group(1)
            i += len(m.group(0))
            r, i = command(ctx, name, s, i)
            if name == "(":
                r, i = glue_suffix(s, i, r, out)
            out.append(r)
            continue
        if c == "$":
            if s.startswith("$$", i):
                e = find_math_end(s, i + 2, "$$")
                out.append('<div class="disp">\\[' + fix_math(ctx, s[i + 2:e]) + "\\]</div>")
                i = e + 2
            else:
                e = find_math_end(s, i + 1, "$")
                r, i = glue_suffix(s, e + 1, cc_only(s[i + 1:e]) or "\\(" + fix_math(ctx, s[i + 1:e]) + "\\)", out)
                out.append(r)
            continue
        if c == "{":
            g, i = read_group(s, i)
            out.append(conv(ctx, g))
            continue
        if c == "}":
            i += 1
            continue
        if c == "~":
            out.append("\u00a0")
            i += 1
            continue
        if c == "\n":
            j = i + 1
            while j < n and s[j] in " \t":
                j += 1
            if j < n and s[j] == "\n":
                while j < n and s[j] in " \t\n":
                    j += 1
                out.append('<span class="pb"></span>')
                i = j
            else:
                out.append(" ")
                i += 1
            continue
        if c == "-":
            if s.startswith("---", i):
                out.append("\u2014"); i += 3; continue
            if s.startswith("--", i):
                out.append("\u2013"); i += 2; continue
        if c == "`":
            if s.startswith("``", i):
                out.append("\u201c"); i += 2; continue
            out.append("\u2018"); i += 1; continue
        if c == "'":
            if s.startswith("''", i):
                out.append("\u201d"); i += 2; continue
            out.append("\u2019"); i += 1; continue
        out.append(esc(c))
        i += 1
    return tidy_breaks("".join(out))


def mark_end_display(h):
    """Mark displayed math that ends a block, so the block's bottom padding can match its top."""
    s = h.rstrip()
    k = s.rfind('<div class="disp">')
    if k >= 0 and s.endswith("</div>") and "</div>" not in s[k:-len("</div>")]:
        return s[:k] + '<div class="disp end">' + s[k + len('<div class="disp">'):]
    return h


_PB = '<span class="pb"></span>'
_PBX = r'<span class="pb(?: pb-head)?"></span>'
_ANCH = r'(?:<span class="anchor" id="[^"]*"></span>)*'


def tidy_breaks(h):
    """Paragraph breaks are spans with a fixed height. Next to a heading or a block they only add
    to its own margin, which made the gap around blocks depend on blank lines in the source; a
    blank line before \\paragraph doubled the gap. Keep one break, and only between text."""
    if "pb" not in h:
        return h
    # a run-in paragraph head gets one slightly larger break; any other run becomes one break
    h = re.sub(r"(?:%s)+(?=%s<strong class=\"para\">)" % (re.escape(_PB), _ANCH), '<span class="pb pb-head"></span>', h)
    h = re.sub(r"(?:%s){2,}" % re.escape(_PB), _PB, h)
    # none right after a heading, right before a block or a heading, or at the end of a block
    h = re.sub(r"(</h[23]>%s)%s" % (_ANCH, _PBX), r"\1", h)
    h = re.sub(r"%s(?=%s<(?:div|figure|h2|h3|ul|ol|pre)\b)" % (_PBX, _ANCH), "", h)
    h = re.sub(r"%s(?=</(?:div|figure|li)>)" % _PBX, "", h)
    # none after a block, except after displayed math and lists (small margins of their own),
    # where the break is what marks the new paragraph
    h = re.sub(r'(<div class="disp">.*?)</div>', lambda m: m.group(1) + "</div><!--disp-->", h, flags=re.S)
    h = re.sub(r"(</(?:div|figure)>)(%s)%s" % (_ANCH, _PBX), r"\1\2", h)
    return h.replace("<!--disp-->", "")


def command(ctx, name, s, i):
    if name == "\\":
        _, i = read_opt(s, i)
        return "<br>", i
    if name == "par":
        return '<span class="pb"></span>', i
    if name in SIMPLE:
        if name.isalpha():
            # swallow a following {} and, for control words, following spaces
            if s.startswith("{}", i):
                i += 2
        return SIMPLE[name], i
    if name in ACCENTS:
        a, i = read_arg(s, i)
        a = a.strip("{}")
        if a == "\\i":
            a = "i"
        return unicodedata.normalize("NFC", a + ACCENTS[name]), i
    if name in ("(", "["):
        closer = "\\)" if name == "(" else "\\]"
        e = find_math_end(s, i, closer)
        m = fix_math(ctx, s[i:e])
        sc = cc_only(s[i:e]) if name == "(" else None
        i = e + 2
        if name == "(":
            return sc or "\\(" + m + "\\)", i
        return '<div class="disp">\\[' + m + "\\]</div>", i
    if name in IGNORE0:
        return "", i
    if name in IGNORE1:
        if name == "addcontentsline":
            for _ in range(3):
                _, i = read_arg(s, i)
            return "", i
        if name == "markboth":
            for _ in range(2):
                _, i = read_arg(s, i)
            return "", i
        if name in ("vspace", "hspace"):
            if s.startswith("*", i):
                i += 1
        if name == "setlength" or name == "renewcommand":
            _, i = read_arg(s, i)
            _, i = read_arg(s, i)
            return "", i
        if name == "fontsize":
            _, i = read_arg(s, i)
            _, i = read_arg(s, i)
            return "", i
        _, i = read_opt(s, i)
        _, i = read_arg(s, i)
        return "", i
    if name in STYLE:
        if name == "makebox":
            _, i = read_opt(s, i)
            _, i = read_opt(s, i)
        a, i = read_arg(s, i)
        tag = STYLE[name]
        return "<%s>%s</%s>" % (tag, conv(ctx, a), tag.split()[0]), i
    if name == "rule":
        _, i = read_opt(s, i)
        _, i = read_arg(s, i)
        _, i = read_arg(s, i)
        return "", i
    if name == "texorpdfstring":
        a, i = read_arg(s, i)
        _, i = read_arg(s, i)
        return conv(ctx, a), i
    if name == "ensuremath":
        a, i = read_arg(s, i)
        return "\\(" + fix_math(ctx, a) + "\\)", i
    if name == "label":
        a, i = read_arg(s, i)
        return '<span class="anchor" id="%s"></span>' % esc(a), i
    if name in ("ref", "ref*"):
        if s.startswith("*", i):
            i += 1
        a, i = read_arg(s, i)
        return ref_html(ctx, a), i
    if name == "eqref":
        a, i = read_arg(s, i)
        return ref_html(ctx, a, "eqref"), i
    if name == "pageref":
        if s.startswith("*", i):
            i += 1
        _, i = read_arg(s, i)
        return "", i
    if name == "hyperref":
        lab, i = read_opt(s, i)
        a, i = read_arg(s, i)
        return '<a href="%s">%s</a>' % (esc(link_label(ctx, lab)), conv(ctx, a)), i
    if name == "href":
        url, i = read_arg(s, i)
        url = url.strip().strip("{}")
        a, i = read_arg(s, i)
        return '<a href="%s">%s</a>' % (esc(url.replace("\\%", "%").replace("\\#", "#")), conv(ctx, a)), i
    if name == "url":
        url, i = read_arg(s, i)
        return '<a href="%s">%s</a>' % (esc(url), esc(url)), i
    if name == "cite":
        opt, i = read_opt(s, i)
        keys, i = read_arg(s, i)
        parts = []
        for k in keys.split(","):
            k = k.strip()
            if k in ctx.bibnum:
                parts.append('<a href="references.html#bib-%s">%d</a>' % (esc(k), ctx.bibnum[k]))
            else:
                warn("unknown cite", k)
                parts.append(esc(k))
        inner = ", ".join(parts)
        if opt:
            inner += ", " + conv(ctx, opt)
        return '<span class="cite">[%s]</span>' % inner, i
    if name == "footnote":
        a, i = read_arg(s, i)
        return '<span class="footnote">(%s)</span>' % conv(ctx, a), i
    if name == "paragraph":
        if s.startswith("*", i):
            i += 1
        a, i = read_arg(s, i)
        return '<span class="pb"></span><strong class="para">%s</strong> ' % conv(ctx, a), i
    if name in ("section", "subsection", "subsubsection"):
        star = s.startswith("*", i)
        if star:
            i += 1
        _, i = read_opt(s, i)
        t, i = read_arg(s, i)
        title = conv(ctx, t)
        if name == "section":
            if star:
                return '<h2 id="sec-%s">%s</h2>' % (slugify(t), title), i
            ctx.sec += 1
            ctx.sub = 0
            ctx.last_struct = None
            num = "%d" % ctx.sec
            return '<h2 id="sec-%s"><span class="num">%s</span> %s</h2>' % (num, num, title), i
        if star or name == "subsubsection":
            return "<h3>%s</h3>" % title, i
        ctx.sub += 1
        num = "%d.%d" % (ctx.sec, ctx.sub)
        return '<h3 id="sec-%s"><span class="num">%s</span> %s</h3>' % (num, num, title), i
    if name in ("chapterlead", "summary"):
        a, i = read_arg(s, i)
        return "", i  # shown in the page header instead
    if name == "readeridea":
        a, i = read_arg(s, i)
        return "", i  # informal proof sketch ("Proof idea."); the archive shows only the proofs themselves
    if name == "workedexample":
        t, i = read_arg(s, i)
        a, i = read_arg(s, i)
        return '<div class="worked"><em>%s.</em> %s</div>' % (conv(ctx, t), conv(ctx, a)), i
    if name == "readersbridge":
        a, i = read_arg(s, i)
        return "", i  # transitional prose between write-ups; not used in the archive
    if name == "caption":
        _, i = read_opt(s, i)
        _, i = read_arg(s, i)
        return "", i
    if name == "item":
        _, i = read_opt(s, i)
        return "", i
    if name == "multicolumn":
        _, i = read_arg(s, i)
        _, i = read_arg(s, i)
        a, i = read_arg(s, i)
        return conv(ctx, a), i
    if name == "begin":
        env, i = read_arg(s, i)
        return environment(ctx, env, s, i)
    if name == "end":
        env, i = read_arg(s, i)
        warn("stray end", env)
        return "", i
    if name == "noarchive":
        return "", i  # marks a theorem that is not a separate archive entry
    if name in ("qed", "qedhere"):
        return "", i
    if name == "newblock":
        return " ", i
    if name == "shortstack":
        _, i = read_opt(s, i)
        a, i = read_arg(s, i)
        return conv(ctx, a), i
    if name in ("bkalgHead", "bkmodsect"):
        a, i = read_arg(s, i)
        return "<strong>%s</strong> " % conv(ctx, a), i
    warn("unknown command (text mode)", name)
    return "", i


def enum_label(spec, k, kind):
    if kind == "itemize":
        return "\u2022"
    if spec is None:
        return "%d." % k
    m = re.search(r"label\s*=\s*", spec)
    if m:
        j = m.end()
        if spec[j:j + 1] == "{":
            lab, _ = read_group(spec, j)
        else:
            lab = split_top(spec[j:], ",")[0][0]
    else:
        lab = spec
    for _ in range(3):
        lab = re.sub(r"\\(textup|textnormal|textbf|emph|textit)\{((?:[^{}]|\{[^{}]*\})*)\}", r"\2", lab)
    lab = lab.replace("\\roman*", roman(k)).replace("\\Roman*", roman(k, True))
    lab = lab.replace("\\alph*", chr(96 + k)).replace("\\Alph*", chr(64 + k))
    lab = lab.replace("\\arabic*", str(k))
    lab = re.sub(r"\\textup\{([^}]*)\}|\\textnormal\{([^}]*)\}",
                 lambda mm: mm.group(1) or mm.group(2), lab)
    lab = re.sub(r"\\(textbf|emph|textit)\{([^}]*)\}", r"\2", lab)
    return lab


def environment(ctx, env, s, i):
    cend, after = find_env_end(s, i, env)
    content = s[i:cend]
    if env in MATH_ENVS:
        anchors = []
        out = []
        for r in eq_rows(env, content):
            row = re.sub(r"\\label\{[^}]*\}", "", r["row"])
            row = re.sub(r"\\(nonumber|notag)(?![A-Za-z])", "", row)
            if r["numbered"]:
                ctx.eq = next_eq(ctx.eq, ctx.reserved_eq)
                row = row.rstrip() + " \\tag{%d}" % ctx.eq
            anchors += r["labels"]
            out.append(row + r["sep"])
        star_env = env if env.endswith("*") or env == "displaymath" else env + "*"
        a = "".join('<span class="anchor" id="%s"></span>' % esc(l) for l in anchors)
        return ('%s<div class="disp">\\begin{%s}%s\\end{%s}</div>' %
                (a, star_env, fix_math(ctx, "".join(out)), star_env)), after
    if env in ("array", "cases", "aligned", "split", "gathered", "matrix", "pmatrix"):
        return ('<div class="disp">\\[\\begin{%s}%s\\end{%s}\\]</div>' %
                (env, fix_math(ctx, content), env)), after
    if env in THM_ENVS:
        title, j = read_opt(content, 0)
        body = content[j:] if title is not None else content
        ctx.thm += 1
        num = "%d" % ctx.thm
        anchor = "thm-" + num
        style = "remark" if env == "remark" else ("definition" if env in ("definition", "example") else "result")
        body_html = mark_end_display(conv(ctx, body.strip()))
        name_html = conv(ctx, title) if title else ""
        title_html = ' <span class="thm-title">(%s)</span>' % name_html if title else ""
        h = ('<div class="thm thm-%s %s" id="%s"><span class="thm-head">%s %s</span>%s. %s</div>'
             % (env, style, anchor, THM_ENVS[env], num, title_html, body_html))
        ctx.blocks[anchor] = dict(html=h, refs=refs_in(body), proof=None, proof_refs=[], env=env)
        ctx.order.append(anchor)
        ctx.last_struct = anchor
        if env in INDEX_KINDS and "\\noarchive" not in body:
            ctx.results.append(dict(kind=THM_ENVS[env], num=num, title=title_html,
                                    title_src=title, name_html=name_html, env=env,
                                    body=body_html, body_src=body.strip(),
                                    anchor=anchor,
                                    label=(re.findall(r"\\label\{([^}]*)\}", body) or [None])[0]))
        return h, after
    if env == "proof":
        title, j = read_opt(content, 0)
        body = content[j:] if title is not None else content
        head = conv(ctx, title) if title else "Proof"
        h = ('<div class="proof"><span class="proof-head">%s.</span> %s<span class="qed">\u220e</span></div>'
             % (head, conv(ctx, body.strip())))
        if ctx.last_struct and ctx.blocks[ctx.last_struct]["proof"] is None:
            ctx.blocks[ctx.last_struct]["proof"] = h
            ctx.blocks[ctx.last_struct]["proof_refs"] = refs_in(body)
        ctx.last_struct = None
        return h, after
    if env in ("enumerate", "itemize", "description"):
        spec, j = read_opt(content, 0)
        body = content[j:] if spec is not None else content
        parts = split_top(body, r"\\item(?![A-Za-z])", track_math=True)
        items = []
        k = 0
        for idx, (chunk, _m) in enumerate(parts):
            if idx == 0:
                continue  # text before the first \item
            k += 1
            lab, jj = read_opt(chunk, 0)
            text = chunk[jj:] if lab is not None else chunk
            lab_html = conv(ctx, lab) if lab is not None else esc(enum_label(spec, k, env))
            if env == "description":
                lab_html = "<strong>%s</strong>" % lab_html
            items.append('<li><span class="lbl">%s</span><div>%s</div></li>'
                         % (lab_html, conv(ctx, text.strip())))
        return '<ul class="list list-%s">%s</ul>' % (env, "".join(items)), after
    if env == "figure" or env == "figure*":
        cap = ""
        m = re.search(r"\\caption", content)
        if m:
            _, j = read_opt(content, m.end())
            capsrc, _ = read_arg(content, j)
            cap = conv(ctx, capsrc)
        ctx.fig += 1
        num = "%d" % ctx.fig
        labs = "".join('<span class="anchor" id="%s"></span>' % esc(l)
                       for l in re.findall(r"\\label\{([^}]*)\}", content))
        has_tikz = "tikzpicture" in content
        if has_tikz:
            tex = content
            if m:
                _, j = read_opt(tex, m.end())
                _, k = read_arg(tex, j)
                tex = tex[:m.start()] + tex[k:]
            tex = re.sub(r"\\label\{[^}]*\}|\\centering(?![A-Za-z])", "", tex)
            _, j = read_opt(tex, 0)  # figure placement [htbp]
            tex = tex[j:] if tex.lstrip().startswith("[") else tex
            inner = register_figure(ctx, ctx.slug + "-fig-" + num, tex,
                                    re.sub(r"<[^>]+>", "", cap))
        else:
            inner = conv(ctx, re.sub(r"\\caption(\[[^\]]*\])?", "\\\\caption", content))
        return ('<figure id="fig-%s">%s%s<figcaption><strong>Figure %s.</strong> %s</figcaption></figure>'
                % (num, labs, inner, num, cap)), after
    if env == "table" or env == "table*":
        _, j = read_opt(content, 0)
        cap = ""
        m = re.search(r"\\caption", content)
        rest = content
        if m:
            _, jj = read_opt(content, m.end())
            capsrc, kk = read_arg(content, jj)
            cap = conv(ctx, capsrc)
            rest = content[:m.start()] + content[kk:]
            ctx.tab += 1
        num = "%d" % ctx.tab
        capt = '<div class="tabcap"><strong>Table %s.</strong> %s</div>' % (num, cap) if cap else ""
        return '<div class="table-wrap" id="tab-%s">%s%s</div>' % (num, capt, conv(ctx, rest[j:])), after
    if env in TABLE_ENVS:
        return table(ctx, env, content), after
    if env in ("center", "flushleft", "samepage", "minipage", "small", "quote", "quotation"):
        if env == "minipage":
            _, j = read_opt(content, 0)
            _, j = read_arg(content, j)
            content = content[j:]
        cls = "center" if env == "center" else env
        return '<div class="%s">%s</div>' % (cls, conv(ctx, content)), after
    if env == "verbatim":
        return "<pre>%s</pre>" % esc(content.strip("\n")), after
    if env == "tikzpicture":
        FIG_COUNTER[0] += 1
        name = "%s-tikz-%d" % (ctx.slug, FIG_COUNTER[0])
        return register_figure(ctx, name, s[i - len("\\begin{tikzpicture}"):after], "Diagram"), after
    if env == "thebibliography":
        return "", after
    warn("unknown env", env)
    return conv(ctx, content), after


def table(ctx, env, content):
    j = 0
    if env == "tabularx" or env == "tabular*":
        _, j = read_arg(content, j)
    _, j = read_opt(content, j)
    _, j = read_arg(content, j)  # column spec
    body = content[j:]
    if env == "longtable":
        # header (first page) is before \endfirsthead; drop the repeated header and footer
        if "\\endfirsthead" in body:
            head, rest = body.split("\\endfirsthead", 1)
            if "\\endhead" in rest:
                rest = rest.split("\\endhead", 1)[1]
            if "\\endfoot" in rest:
                rest = rest.split("\\endfoot", 1)[1]
            body = head + rest
    rows = split_top(body, r"\\\\(\[[^\]]*\])?")
    html_rows = []
    seen_mid = False
    for idx, (row, _m) in enumerate(rows):
        r = row
        header = False
        # rule after first row marks it as a header
        if not seen_mid and idx + 1 < len(rows) and re.match(r"\s*\\midrule", rows[idx + 1][0]) and idx == 0:
            header = True
        if re.match(r"\s*\\midrule", r):
            seen_mid = True
        r = re.sub(r"\\(toprule|midrule|bottomrule|hline|endhead|endfirsthead|endfoot|endlastfoot)(?![A-Za-z])", "", r)
        r = re.sub(r"\\rowcolor\{[^}]*\}", "", r)
        r = re.sub(r"\\cline\{[^}]*\}", "", r)
        if not r.strip():
            continue
        cells = split_top(r, r"&")
        tag = "th" if header else "td"
        tds = []
        for cell, _mm in cells:
            cell = cell.strip()
            colspan = ""
            mc = re.match(r"\\multicolumn\{(\d+)\}", cell)
            if mc:
                colspan = ' colspan="%s"' % mc.group(1)
            tds.append("<%s%s>%s</%s>" % (tag, colspan, conv(ctx, cell), tag))
        html_rows.append("<tr>%s</tr>" % "".join(tds))
    return '<div class="table-scroll"><table>%s</table></div>' % "".join(html_rows)


# ---------------------------------------------------------------- page assembly

MATHJAX = """<script>
window.MathJax = {
  loader: {load: ['[tex]/mathtools', '[tex]/textmacros']},
  tex: {
    inlineMath: [['\\\\(', '\\\\)']], displayMath: [['\\\\[', '\\\\]']],
    processEscapes: false, processEnvironments: true, tags: 'none',
    packages: {'[+]': ['mathtools', 'textmacros']}
  },
  options: {skipHtmlTags: ['script', 'noscript', 'style', 'textarea', 'pre', 'code']}
};
</script>
<script defer src="https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-chtml.js"></script>"""


def page(title, body, desc="", page_class=""):
    return """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>%s</title>
<meta name="description" content="%s">
<meta name="theme-color" content="#11302A">
<link rel="icon" href="favicon.svg" type="image/svg+xml">
<link rel="stylesheet" href="/fonts.css">
<link rel="stylesheet" href="style.css">
<script>try{if(localStorage.getItem('ms-sidebar')==='closed')document.documentElement.classList.add('sb-closed')}catch(e){}</script>
%s
</head>
<body class="%s">
%s
</body>
</html>
""" % (esc(title), esc(desc), MATHJAX, page_class, body)


def svg_icon(paths):
    return ('<svg class="i" viewBox="0 0 24 24" aria-hidden="true" focusable="false">%s</svg>' % paths)


LOGO = ('<svg class="logo" viewBox="0 0 64 64" aria-hidden="true" focusable="false"><rect width="64" height="64" rx="16"/>'
        '<path d="M19 15.5 32 48.5 45 15.5M24.6 30h14.8"/></svg>')

ICON = {
    "search": svg_icon('<circle cx="11" cy="11" r="6.5"/><path d="m20 20-4.2-4.2"/>'),
    "panel": svg_icon('<rect x="3.5" y="4.5" width="17" height="15" rx="3"/><path d="M9.5 4.5v15"/>'),
    "doc": svg_icon('<path d="M7 3.5h6.5l4.5 4.5v12.5H7z"/><path d="M13.5 3.5V8H18M9.5 12.5h6M9.5 16h6"/>'),
    "copy": svg_icon('<rect x="9" y="9" width="11" height="11" rx="2.5"/><path d="M15 9V6.5A2.5 2.5 0 0 0 12.5 4h-6A2.5 2.5 0 0 0 4 6.5v6A2.5 2.5 0 0 0 6.5 15H9"/>'),
    "link": svg_icon('<path d="M10 14a4.2 4.2 0 0 0 6 0l3-3a4.2 4.2 0 0 0-6-6l-1 1"/><path d="M14 10a4.2 4.2 0 0 0-6 0l-3 3a4.2 4.2 0 0 0 6 6l1-1"/>'),
    "open": svg_icon('<path d="M14 4h6v6M20 4l-8.5 8.5"/><path d="M18 14v4.5a1.5 1.5 0 0 1-1.5 1.5h-11A1.5 1.5 0 0 1 4 18.5v-11A1.5 1.5 0 0 1 5.5 6H10"/>'),
    "book": svg_icon('<path d="M5 4.5h10.5a2 2 0 0 1 2 2V20H7a2 2 0 0 1-2-2z"/><path d="M5 18a2 2 0 0 1 2-2h10.5M9 8.5h5"/>'),
    "home": svg_icon('<path d="M4 11 12 4.5l8 6.5"/><path d="M6.5 9.5V19.5h11V9.5"/>'),
    "left": svg_icon('<path d="M19 12H5M11 6l-6 6 6 6"/>'),
    "right": svg_icon('<path d="M5 12h14M13 6l6 6-6 6"/>'),
    "down": svg_icon('<path d="M12 5v14M6 13l6 6 6-6"/>'),
    "x": svg_icon('<path d="M6 6l12 12M18 6 6 18"/>'),
}


FIGS = []          # (name, latex body)
FIG_COUNTER = [0]
FIG_DIR = os.path.join(OUT, "figures")


def register_figure(ctx, name, tex, alt):
    def num_of(a):
        info = ctx.labels.map.get(a)
        if info is None or not info["num"]:
            warn("figure ref without number", a)
            return "?"
        return info["num"]
    tex = replace_cmd(tex, "eqref", lambda a: "(" + num_of(a) + ")")
    tex = replace_cmd(tex, "ref", lambda a: num_of(a))
    FIGS.append((name, tex.strip()))
    return ('<img class="tikz" src="figures/%s.svg" alt="%s" loading="lazy">'
            % (name, esc(alt or "Diagram").replace('"', "&quot;")))


def figure_preamble(pre):
    keep = []
    for line in pre.split("\n"):
        if re.match(r"\\usepackage", line) and not re.search(r"geometry|titlesec|fancyhdr|hyperref", line):
            keep.append(line)
        elif re.match(r"\\(usetikzlibrary|definecolor)", line):
            keep.append(line)
    m = re.search(r"^\\tikzset", pre, re.M)
    if m:
        g, _ = read_group(pre, m.end())
        keep.append("\\tikzset{" + g + "}")
    return "\n".join(keep)


def find_tectonic():
    import shutil
    exe = shutil.which("tectonic")
    if exe:
        return exe
    cand = os.path.join(os.environ.get("LOCALAPPDATA", ""), "Programs", "tectonic", "tectonic.exe")
    return cand if os.path.exists(cand) else None


def render_figures(pre):
    import hashlib
    import json
    import subprocess
    import tempfile
    os.makedirs(FIG_DIR, exist_ok=True)
    fpre = figure_preamble(pre)
    manifest_path = os.path.join(FIG_DIR, "manifest.json")
    try:
        manifest = json.load(open(manifest_path, encoding="utf-8"))
    except (OSError, ValueError):
        manifest = {}
    want = {}
    todo = []
    for name, tex in FIGS:
        h = hashlib.sha1((fpre + "\n" + tex).encode("utf-8")).hexdigest()
        want[name] = h
        if manifest.get(name) != h or not os.path.exists(os.path.join(FIG_DIR, name + ".svg")):
            todo.append((name, tex))
    # remove figures that no longer exist
    for f in os.listdir(FIG_DIR):
        if f.endswith(".svg") and f[:-4] not in want:
            os.remove(os.path.join(FIG_DIR, f))
    if todo:
        tectonic = find_tectonic()
        if not tectonic:
            sys.exit("Tectonic not found: needed to compile %d TikZ figures." % len(todo))
        import pymupdf
        doc = ["\\PassOptionsToPackage{dvipsnames}{xcolor}",
               "\\documentclass[varwidth=160mm,multi=figpage,border=4pt]{standalone}", fpre,
               "\\begin{document}"]
        for name, tex in todo:
            doc.append("\\begin{figpage}\n%s\n\\end{figpage}" % tex)
        doc.append("\\end{document}")
        tmp = tempfile.mkdtemp(prefix="mathslop-figs-")
        src = os.path.join(tmp, "figs.tex")
        open(src, "w", encoding="utf-8").write("\n".join(doc))
        r = subprocess.run([tectonic, "--keep-logs", "--outdir", tmp, src],
                           capture_output=True, text=True)
        if r.returncode != 0:
            sys.stderr.write(r.stdout[-4000:] + r.stderr[-4000:])
            sys.exit("Tectonic failed; sources kept in " + tmp)
        pdf = pymupdf.open(os.path.join(tmp, "figs.pdf"))
        if pdf.page_count != len(todo):
            sys.exit("expected %d figure pages, got %d (see %s)" % (len(todo), pdf.page_count, tmp))
        for (name, _tex), page in zip(todo, pdf):
            svg = page.get_svg_image(text_as_path=True)
            open(os.path.join(FIG_DIR, name + ".svg"), "w", encoding="utf-8").write(svg)
            manifest[name] = want[name]
        print("compiled figures:", len(todo))
    manifest = {k: v for k, v in manifest.items() if k in want}
    json.dump(manifest, open(manifest_path, "w", encoding="utf-8"), indent=1, sort_keys=True)


# ---------------------------------------------------------------- sources and pages

def read_topic(path):
    raw = open(path, encoding="utf-8").read()
    meta = {}
    for line in raw.split("\n"):
        m = re.match(r"%\s*(\w+)\s*:\s*(.*\S)", line)
        if m:
            meta[m.group(1).lower()] = m.group(2)
        elif line.strip() and not line.startswith("%"):
            break
    base = os.path.splitext(os.path.basename(path))[0]
    slug = re.sub(r"^\d+-", "", base)
    title = meta.get("title", base)
    return dict(path=path, slug=slug, file=slug + ".html", title_src=title,
                group=meta.get("topic", "Other"), raw=raw)


def prepare(text, macros):
    verb = []

    def keep_verb(m):
        verb.append(m.group(0))
        return "\x02VERB%d\x02" % (len(verb) - 1)
    text = re.sub(r"\\begin\{verbatim\}.*?\\end\{verbatim\}", keep_verb, text, flags=re.S)
    text = strip_comments(text)
    text = re.sub(r"\x02VERB(\d+)\x02", lambda m: verb[int(m.group(1))], text)
    text = expand_macros(text, macros)
    return re.sub(r"\s+on\s+p\.~\\pageref\*?\{[^}]*\}", "", text)


def first_sentence(src):
    acc = ""
    for chunk, m in split_top(src, r"\.(?=\s|$)"):
        acc += chunk
        if m is None:
            break
        if acc.count("\\[") == acc.count("\\]") and acc.count("\\(") == acc.count("\\)"):
            return acc.strip() + "."
        acc += m.group(0)
    return src.strip()


def result_file(topic, r):
    """Result pages are named after the LaTeX label, so links survive renumbering."""
    if r.get("label"):
        return "r-%s.html" % re.sub(r"[^a-z0-9]+", "-", r["label"].lower()).strip("-")
    warn("archived result without \\label (unstable URL)", "%s %s %s" % (topic["slug"], r["kind"], r["num"]))
    return "%s-%s-%s.html" % (topic["slug"], r["kind"].lower(), r["num"])


def search_norm(*parts):
    """Text a search is matched against (app/sidebar.js fold the query the same way):
    tags and TeX commands removed, accents folded, lower case."""
    s = " ".join(p for p in parts if p)
    s = re.sub(r"<[^>]+>", " ", s)
    s = html.unescape(s)
    s = re.sub(r"\\[A-Za-z]+", " ", s)
    s = unicodedata.normalize("NFD", s)
    s = "".join(ch for ch in s if unicodedata.category(ch) != "Mn")
    s = s.replace("\u0141", "L").replace("\u0142", "l").replace("\u2013", "-").replace("\u2014", "-")
    s = re.sub(r"[{}$^_\\&~\[\]()|=<>,;:.!?\"'\u201c\u201d\u2018\u2019\u00a0\u2009]", " ", s)
    return re.sub(r"\s+", " ", s).strip().lower()


def strip_ids(h):
    """For copies of HTML shown away from its own page: drop ids so they never duplicate a real target."""
    h = re.sub(r'<span class="anchor" id="[^"]*"></span>', "", h)
    return re.sub(r'\sid="[^"]*"', "", h)


SUPER = str.maketrans("0123456789nri+-()", "\u2070\u00b9\u00b2\u00b3\u2074\u2075\u2076\u2077\u2078\u2079"
                                            "\u207f\u02b3\u2071\u207a\u207b\u207d\u207e")
SUBSC = str.maketrans("0123456789", "\u2080\u2081\u2082\u2083\u2084\u2085\u2086\u2087\u2088\u2089")
TEXSYM = {"Sigma": "\u03a3", "Theta": "\u0398", "Omega": "\u03a9", "langle": "\u27e8", "rangle": "\u27e9",
          "log": "log\u2009", "neg": "\u00ac", "cap": "\u2229", "exists": "\u2203", "le": "\u2264",
          "ge": "\u2265", "varphi": "\u03c6", "sigma": "\u03c3"}


def plain_title(h):
    """Plain-text rendering of a short HTML/TeX title, for <title> and meta descriptions."""
    s = html.unescape(re.sub(r"<[^>]+>", "", h))

    def math(m):
        x = m.group(1)
        x = re.sub(r"\\(mathrm|textsf|text|operatorname|mathsf|mathit)\{([^{}]*)\}", r"\2", x)
        x = re.sub(r"\\([A-Za-z]+)", lambda mm: TEXSYM.get(mm.group(1), mm.group(1)), x)
        x = re.sub(r"\^\{([^{}]*)\}|\^(.)", lambda mm: (mm.group(1) or mm.group(2)).translate(SUPER), x)
        x = re.sub(r"_\{([^{}]*)\}|_(.)", lambda mm: (mm.group(1) or mm.group(2)).translate(SUBSC), x)
        return re.sub(r"[ {}]", "", x)
    s = re.sub(r"\\\((.*?)\\\)", math, s)
    s = re.sub(r"\\\[(.*?)\\\]", math, s, flags=re.S)
    return re.sub(r"\s+", " ", s).strip()


def clip_desc(s, limit=200):
    """Meta description: whole sentences where possible, otherwise cut at a word, with an ellipsis."""
    if len(s) <= limit:
        return s
    cut = s[:limit]
    k = cut.rfind(". ")
    if k >= 80:
        return cut[:k + 1]
    return cut[:cut.rfind(" ")].rstrip(",;:(") + "…"


def _hero_art():
    nodes = [(40, 70), (118, 28), (196, 86), (292, 38), (366, 112), (86, 160), (172, 196),
             (262, 168), (346, 222), (228, 118), (130, 104), (318, 96)]
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (0, 5), (5, 6), (6, 7), (7, 8), (4, 8), (2, 9), (9, 7),
             (1, 10), (10, 5), (10, 2), (9, 11), (11, 3), (11, 4), (6, 9), (7, 4)]
    lines = "".join('<line x1="%d" y1="%d" x2="%d" y2="%d"/>' % (nodes[a] + nodes[b]) for a, b in edges)
    dots = "".join('<circle cx="%d" cy="%d" r="%s"%s/>' % (x, y, "6" if k in (2, 7, 11) else "4.5",
                                                          ' class="on"' if k in (2, 7, 11) else "")
                   for k, (x, y) in enumerate(nodes))
    return ('<svg class="hero-art" viewBox="0 0 400 250" aria-hidden="true" focusable="false">'
            '<g class="e">%s</g><g class="v">%s</g></svg>' % (lines, dots))


HERO_ART = _hero_art()


def main():
    pre = open(os.path.join(SRC_DIR, "preamble.tex"), encoding="utf-8").read()
    macros = parse_macros(pre)
    topics = [read_topic(p) for p in sorted(glob.glob(os.path.join(SRC_DIR, "*.tex")))
              if os.path.basename(p) not in ("preamble.tex", "references.tex")]
    for t in topics:
        t["src"] = prepare(t["raw"], macros)
    bib_src = prepare(open(os.path.join(SRC_DIR, "references.tex"), encoding="utf-8").read(), macros)

    # one numbering pass over all topics (each introduced by a synthetic \chapter)
    labels = Labels()
    body = "".join("\\chapter{%s}\n%s\n" % (t["title_src"], t["src"]) for t in topics)
    numbering_pass(body, labels, [t["file"] for t in topics])
    # only cited entries are listed (as with BibTeX), numbered in the order of references.tex
    cited = {k.strip() for t in topics
             for ks in re.findall(r"\\cite(?![A-Za-z])\s*(?:\[[^\]]*\])?\s*\{([^}]*)\}", t["src"])
             for k in ks.split(",")}
    biblio = [k for k in re.findall(r"\\bibitem\{([^}]*)\}", bib_src) if k in cited]
    bibnum = {k: n + 1 for n, k in enumerate(biblio)}
    titles = {}
    for t in topics:
        t["title"] = conv(Ctx(labels, bibnum, 0), t["title_src"])
        titles[t["file"]] = re.sub(r"<[^>]+>", "", t["title"])

    os.makedirs(OUT, exist_ok=True)
    for t in topics:
        ctx = Ctx(labels, bibnum, 0)
        ctx.page, ctx.slug, ctx.topic_titles = t["file"], t["slug"], titles
        ctx.reserved_eq = manual_tags(t["src"])
        ms = re.search(r"\\(summary|chapterlead)(?![A-Za-z])", t["src"])
        t["lead"] = ""
        if ms:
            ls, _ = read_arg(t["src"], ms.end())
            t["lead"] = conv(Ctx(labels, bibnum, 0), ls)
        t["body"] = conv(ctx, t["src"])
        t["ctx"] = ctx

    render_figures(pre)

    # ---- references (entries)
    rctx = Ctx(labels, bibnum, 0)
    rctx.page = "references.html"
    lis = []
    for idx, (chunk, _m) in enumerate(split_top(
            bib_src.split("\\begin{thebibliography}", 1)[1].split("\\end{thebibliography}")[0],
            r"\\bibitem(?![A-Za-z])")):
        if idx == 0:
            continue
        key, j = read_arg(chunk, 0)
        if key not in bibnum:
            continue
        lis.append('<li id="bib-%s"><span class="lbl">[%d]</span><div>%s</div></li>'
                   % (esc(key), bibnum[key], conv(rctx, chunk[j:].strip())))

    attr = lambda s: html.escape(s, quote=True)
    produced = set()

    def write(fname, title, body, desc="", page_class=""):
        with open(os.path.join(OUT, fname), "w", encoding="utf-8", newline="\n") as f:
            f.write(page(title, body, desc=desc, page_class=page_class))
        produced.add(fname)

    # ---- shared data
    allres = []
    for t in topics:
        t["n"] = len(t["ctx"].results)
        t["text"] = search_norm(t["title"], t["group"])
        for r in t["ctx"].results:
            r["file"] = result_file(t, r)
            r["name"] = "%s %s" % (r["kind"], r["num"])
            r["label_html"] = r["name_html"] or esc(r["name"])
            r["text"] = search_norm(r["name_html"], r["name"], r["body"])
            r["topic"] = t
            allres.append(r)
    groups = []
    for t in topics:
        if not groups or groups[-1][0] != t["group"]:
            groups.append((t["group"], []))
        groups[-1][1].append(t)
    area_id = lambda g: "area-" + slugify(g)

    def sidebar(cur_file, cur_topic):
        out = []
        for g, ts in groups:
            tops = []
            for t in ts:
                wcur = cur_file == t["file"]
                rows = ['<li class="sb-item sb-writeup%s"><a href="%s"%s>%s<span>Full write-up</span></a></li>'
                        % (" current" if wcur else "", t["file"], ' aria-current="page"' if wcur else "", ICON["doc"])]
                for r in t["ctx"].results:
                    cur = cur_file == r["file"]
                    rows.append('<li class="sb-item%s" data-text="%s"><a href="%s"%s><span class="sb-name">%s</span>'
                                '<span class="sb-kind">%s</span></a></li>'
                                % (" current" if cur else "", attr(r["text"]), r["file"],
                                   ' aria-current="page"' if cur else "", r["label_html"], esc(r["name"])))
                # everything starts folded; sidebar.js restores what the reader opened
                tops.append('<details class="sb-topic%s" data-key="t:%s" data-text="%s"><summary>'
                            '<span class="sb-tt">%s</span><span class="sb-n">%d</span></summary><ul>%s</ul></details>'
                            % (" current" if t is cur_topic else "", t["slug"], attr(t["text"]),
                               t["title"], t["n"], "".join(rows)))
            cur_area = cur_topic is not None and cur_topic in ts
            out.append('<details class="sb-area%s" data-key="a:%s"><summary class="sb-group"><span>%s</span>'
                       '</summary><div class="sb-area-body">%s</div></details>'
                       % (" current" if cur_area else "", slugify(g), esc(g), "".join(tops)))
        refcur = ' class="current" aria-current="page"' if cur_file == "references.html" else ""
        return (('<aside class="sidebar" id="sidebar" aria-label="Math Slop">'
                 '<div class="sb-top"><a class="sb-brand" href="index.html">' + LOGO + 'Math Slop</a>'
                 '<button class="icon-btn" type="button" data-sidebar-toggle '
                 'aria-label="Close sidebar" title="Close sidebar">%s</button></div>'
                 '<div class="sb-search"><label class="search-field">%s<input id="sb-q" type="search" '
                 'placeholder="Search the archive" autocomplete="off" spellcheck="false" aria-label="Search the archive">'
                 '<kbd>/</kbd></label><div class="sb-count" aria-live="polite"></div></div>'
                 '<nav class="sb-tree" id="sb-tree" aria-label="Results">%s'
                 '<p class="sb-empty" hidden>No results match your search.</p></nav>'
                 '<div class="sb-foot"><a href="references.html"%s>%sReferences</a><a href="/">%sHomepage</a></div>'
                 '</aside><script src="sidebar.js"></script>')
                % (ICON["panel"], ICON["search"], "".join(out), refcur, ICON["book"], ICON["home"]))

    def layout(fname, title, content, cur_topic=None, desc="", page_class="", wide=False):
        body = (('%s<div class="sb-backdrop" data-sidebar-toggle></div>'
                 '<div class="main"><header class="topbar"><button type="button" class="icon-btn" '
                 'data-sidebar-toggle aria-label="Open sidebar" title="Open sidebar">%s</button>'
                 '<a class="topbar-brand" href="index.html">' + LOGO + 'Math Slop</a></header>'
                 '<main class="content%s" id="content">%s</main></div>'
                 '<script src="app.js" defer></script>')
                % (sidebar(fname, cur_topic), ICON["panel"], " wide" if wide else "", content))
        write(fname, title, body, desc=desc, page_class=page_class)

    def crumbs(first, *rest):
        # each separator travels with the item after it, so a wrapped trail never ends in "/"
        return ('<nav class="crumbs" aria-label="Breadcrumb">%s%s</nav>'
                % (first, "".join('<span class="crumb"><span class="sep" aria-hidden="true">/</span>%s</span>' % l
                                  for l in rest)))

    def area_link(t):
        return '<a href="index.html#%s">%s</a>' % (area_id(t["group"]), esc(t["group"]))

    # ---- result pages
    for k, r in enumerate(allres):
        t = r["topic"]
        ctx = t["ctx"]
        blk = ctx.blocks[r["anchor"]]
        # a result page shows the statement only; the proof stays in the write-up, exactly as the tex has it
        if blk["proof"]:
            where = ('The proof is in the write-up <a href="%s#%s">%s</a>, right after the statement.'
                     % (t["file"], r["anchor"], t["title"]))
        else:
            where = ('The proof spans several sections of the write-up <a href="%s#%s">%s</a>, '
                     'starting right after the statement.' % (t["file"], r["anchor"], t["title"]))
        parts = ['<div class="note">%s<p>%s</p></div>' % (ICON["doc"], where)]
        main_html = '<div class="thm statement" id="%s">%s</div>' % (r["anchor"], r["body"])
        # links to blocks that are shown on this page stay on this page
        ids = set(re.findall(r'\sid="([^"]+)"', main_html))
        main_html = re.sub(r'href="%s#([^"]+)"' % re.escape(t["file"]),
                           lambda m: 'href="#%s"' % m.group(1) if m.group(1) in ids else m.group(0), main_html)
        # the proof note is added afterwards: its link must lead to the write-up, not back to this statement
        main_html += "".join(parts)
        tex = "\\begin{%s}%s\n%s\n\\end{%s}" % (
            r["env"], "[%s]" % r["title_src"] if r["title_src"] else "",
            re.sub(r"\\label\{[^}]*\}\s*|\\rowcolor\{[^}]*\}\s*", "", r["body_src"]).strip(), r["env"])

        def pg(x, cls):
            if not x:
                return '<span class="%s"></span>' % cls
            other = ('<span class="pg-topic">%s</span>' % x["topic"]["title"]) if x["topic"] is not t else ""
            small = ICON["left"] + "Previous" if cls == "prev" else "Next" + ICON["right"]
            return ('<a class="%s" href="%s" rel="%s"><small>%s</small><span class="pg-name">%s</span>%s</a>'
                    % (cls, x["file"], cls, small, x["label_html"], other))
        pager = '<nav class="pager" aria-label="Previous and next result">%s%s</nav>' % (
            pg(allres[k - 1] if k > 0 else None, "prev"), pg(allres[k + 1] if k + 1 < len(allres) else None, "next"))
        head = ('<header class="doc-head">%s<h1>%s</h1><div class="actions">'
                '<button type="button" class="btn" data-copy="tex">%s<span>Copy LaTeX</span></button>'
                '<button type="button" class="btn" data-copy="link">%s<span>Copy link</span></button>'
                '<a class="btn" href="%s#%s">%s<span>View in write-up</span></a></div></header>'
                % ('<div class="kicker"><span class="pill">%s</span></div>' % esc(r["name"]) if r["name_html"] else "",
                   r["label_html"], ICON["copy"], ICON["link"], t["file"], r["anchor"], ICON["doc"]))
        content = (crumbs(area_link(t), '<a href="%s">%s</a>' % (t["file"], t["title"])) + head + main_html
                   + '<pre hidden id="tex-src">%s</pre>' % esc(tex) + pager)
        layout(r["file"], "%s \u2013 Math Slop" % plain_title(r["label_html"]), content, t,
               desc=clip_desc(plain_title(r["body"])), page_class="page-result")

    # ---- topic write-ups
    for t in topics:
        body = t["body"]
        for r in t["ctx"].results:
            key = 'id="%s"><span class="thm-head">' % r["anchor"]
            if body.count(key) != 1:
                warn("result block not found", "%s#%s" % (t["file"], r["anchor"]))
                continue
            body = body.replace(key, 'id="%s"><a class="thm-open" href="%s" title="Open as a separate page" '
                                'aria-label="Open %s as a separate page">%s</a><span class="thm-head">'
                                % (r["anchor"], r["file"], attr(r["name"]), ICON["open"]))
        # the title opens the result's own page; its number jumps to it in the write-up below
        rows = "".join(
            '<li><a class="rb-main" href="%s"><span class="rb-name">%s</span></a>'
            '<a class="rb-kind" href="#%s" title="Show %s in the write-up">%s</a></li>'
            % (r["file"], r["label_html"], r["anchor"], attr(r["name"]), esc(r["name"]))
            for r in t["ctx"].results)
        toc = re.findall(r'<h2 id="(sec-[^"]+)">(.*?)</h2>', body)
        # the number gets a fixed width in CSS (hanging indent), so no space after it
        toc_items = "".join('<li><a href="#%s">%s</a></li>'
                            % (i, re.sub(r'^(<span class="num">[^<]*</span>)\s+', r"\1", strip_ids(h))) for i, h in toc)
        toc_html = ('<nav class="toc" aria-label="On this page"><div class="toc-title">On this page</div>'
                    '<ol>%s</ol></nav>' % toc_items) if toc else ""
        # the same list, folded, for screens too narrow for the side column
        toc_inline = ('<details class="toc-inline"><summary>On this page <span>%d sections</span></summary>'
                      '<ol>%s</ol></details>' % (len(toc), toc_items)) if toc else ""
        content = ('<div class="with-toc"><div class="doc">%s<header class="doc-head"><h1>%s</h1>%s</header>'
                   '<section class="results-box" aria-label="Results"><h2>Results</h2><ul>%s</ul></section>'
                   '%s<div class="writeup">%s</div></div>%s</div>'
                   % (crumbs(area_link(t)), t["title"],
                      '<p class="lede">%s</p>' % t["lead"] if t["lead"] else "", rows, toc_inline, body, toc_html))
        layout(t["file"], "%s \u2013 Math Slop" % plain_title(t["title"]), content, t,
               desc=clip_desc(plain_title(t["lead"])), page_class="page-topic", wide=True)

    # ---- references
    layout("references.html", "References \u2013 Math Slop",
           '<header class="doc-head"><h1>References</h1></header><ul class="list bib">%s</ul>' % "".join(lis),
           page_class="page-refs")

    # ---- start page: search over all statements, and browsing by area
    nres = len(allres)
    cards = "".join(
        '<li class="card" data-text="%s"><div class="card-meta"><span class="pill">%s</span><span>%s</span></div>'
        '<h3><a href="%s">%s</a></h3><div class="card-stmt">%s</div></li>'
        % (attr(r["topic"]["text"] + " " + r["text"]), esc(r["name"]), r["topic"]["title"], r["file"],
           r["label_html"], strip_ids(r["body"]))
        for r in allres)
    blocks = []
    for g, ts in groups:
        rows = "".join('<li><a href="%s"><span>%s</span><span class="count">%d</span></a></li>'
                       % (t["file"], t["title"], t["n"]) for t in ts)
        blocks.append('<section class="area-card" id="%s"><header><h3>%s</h3><span class="area-n">%d results</span>'
                      '</header><ul>%s</ul></section>' % (area_id(g), esc(g), sum(t["n"] for t in ts), rows))
    content = (
        '<section class="home-hero">%s<h1>Math Slop</h1>'
        '<p class="home-sub">Theorems and proofs in logic and complexity.</p>'
        '<label class="home-search">%s<input id="home-q" type="search" placeholder="Search names and statements" '
        'autocomplete="off" spellcheck="false" aria-label="Search the archive"></label>'
        '<div class="hero-foot"><p class="stats"><b>%d</b> results<i aria-hidden="true">·</i><b>%d</b> topics'
        '<i aria-hidden="true">·</i><b>%d</b> areas</p>'
        '<p class="disclaimer">Proofs are AI-assisted and have not been independently verified.</p></div></section>'
        '<section class="home-results" id="home-results" hidden><h2 class="section-title" id="home-count"></h2>'
        '<ol class="cards">%s</ol><p class="hr-empty" hidden>Nothing matches. Try fewer or different words.</p></section>'
        '<section class="home-browse" id="home-browse"><h2 class="section-title">Browse by area</h2>'
        '<div class="area-grid">%s</div></section>'
        % (HERO_ART, ICON["search"], nres, len(topics), len(groups), cards, "".join(blocks)))
    layout("index.html", "Math Slop \u2013 Reijo Jaakkola", content, None,
           desc="Math Slop: theorems and proofs in logic and complexity.", page_class="page-home")

    for f in os.listdir(OUT):
        if f.endswith(".html") and f not in produced:
            os.remove(os.path.join(OUT, f))
    print("topics:", len(topics), "results:", nres)
    for kind, d in warnings.items():
        print("WARN", kind, ":", ", ".join("%s(%d)" % kv for kv in sorted(d.items())))


if __name__ == "__main__":
    main()


