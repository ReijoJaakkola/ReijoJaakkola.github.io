"""Build the open-problems collection: PDFs, manuscript READMEs and CONTENTS.md.

Usage (from the repository root):
    python _tools/build_open_problems.py              # everything
    python _tools/build_open_problems.py --no-pdf     # Markdown only
    python _tools/build_open_problems.py --only Graph-Description-Complexity-December-14-2026

Data: open-problems/catalog.toml lists the families (one open problem each, with where it
was stated) and their manuscripts. Each manuscript lives in open-problems/preprints/<folder>/:
    paper.pdf    built here from build/
    README.md    written here
    build/       paper.tex (title page) and preamble.tex are written here; the text itself
                 is in abstract.tex, body.tex and references.tex, which are edited by hand.
A manuscript whose build/ has no body.tex is used as is: its paper.pdf is not rebuilt.

The optional fields lean_short and lean of a family say how much of its answer is proved in
Lean, in open-problems/lean. They appear in CONTENTS.md and in the manuscript READMEs, not in
the PDFs. This script does not build the Lean code.

The PDFs are compiled with Tectonic, looked up on PATH and in %LOCALAPPDATA%/Programs/tectonic.
A manuscript fails the build if its log reports an undefined reference or citation, or a
missing character.
"""
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
COLLECTION = os.path.join(ROOT, "open-problems")
PREPRINTS = os.path.join(COLLECTION, "preprints")
PREAMBLE = os.path.join(ROOT, "_tools", "open_problems_preamble.tex")

PAPER_TEX = r"""% Written by _tools/build_open_problems.py from open-problems/catalog.toml. Do not edit:
% change the catalog entry, abstract.tex, body.tex or references.tex and rebuild.
\documentclass[11pt,a4paper]{article}
\newcommand{\mstitle}{@TITLE@}
\input{preamble}
\hypersetup{pdftitle={@TITLE@},pdfauthor={@AUTHOR@}}
\begin{document}
\msheader{@TITLE@}{@BYLINE@}{@DATE@}
\msproblem{@SOURCE@}{@STATEMENT@}{@STATUS@}
\msabstract{\input{abstract}}
\input{body}
\input{references}
\end{document}
"""

LOG_PROBLEMS = [
    re.compile(r"LaTeX Warning: (?:Reference|Citation) `[^']*' on page \d+ undefined"),
    re.compile(r"LaTeX Warning: There were undefined references"),
    re.compile(r"Missing character: There is no .*"),
]


def load_catalog():
    with open(os.path.join(COLLECTION, "catalog.toml"), "rb") as f:
        cat = tomllib.load(f)
    folders = set()
    for fam in cat["family"]:
        for key in ("id", "title", "short", "source_short", "source", "source_tex", "answer", "status"):
            if key not in fam:
                sys.exit("family %s: missing %s" % (fam.get("id", "?"), key))
        if not (("quote" in fam and "quote_tex" in fam) or ("statement" in fam and "statement_tex" in fam)):
            sys.exit("family %s: needs quote/quote_tex or statement/statement_tex" % fam["id"])
        if fam["status"] not in cat["status"]:
            sys.exit("family %s: unknown status %s" % (fam["id"], fam["status"]))
        for ms in fam["manuscript"]:
            if ms["folder"] in folders:
                sys.exit("manuscript %s is listed twice" % ms["folder"])
            folders.add(ms["folder"])
            if not os.path.isdir(os.path.join(PREPRINTS, ms["folder"])):
                sys.exit("missing folder preprints/%s" % ms["folder"])
    for fam in cat["family"]:
        for folder in fam.get("also", []):
            if folder not in folders:
                sys.exit("family %s: 'also' names unknown manuscript %s" % (fam["id"], folder))
    on_disk = {d for d in os.listdir(PREPRINTS) if os.path.isdir(os.path.join(PREPRINTS, d))}
    if on_disk - folders:
        sys.exit("folders not in the catalog: %s" % ", ".join(sorted(on_disk - folders)))
    return cat


def tectonic():
    exe = shutil.which("tectonic")
    if not exe:
        cand = os.path.join(os.environ.get("LOCALAPPDATA", ""), "Programs", "tectonic", "tectonic.exe")
        exe = cand if os.path.exists(cand) else None
    if not exe:
        sys.exit("Tectonic not found (https://tectonic-typesetting.github.io/)")
    return exe


def year(cat):
    return re.search(r"\d{4}", cat["collection"]["date"]).group(0)


def manuscript_url(cat, folder, name="paper.pdf"):
    c = cat["collection"]
    return "%s/blob/main/%s/preprints/%s/%s" % (c["repo"], c["path"], folder, name)


def lean_url(cat):
    c = cat["collection"]
    return "%s/tree/main/%s/lean" % (c["repo"], c["path"])


def escape_pipes(text):
    # The site's Markdown (kramdown) reads a paragraph line containing "|" as a table row.
    # "\|" renders as "|" there and on GitHub. Code spans, between backticks, are left alone.
    parts = text.split("`")
    return "`".join(p if i % 2 else p.replace("|", "\\|") for i, p in enumerate(parts))


def lean_lines(cat, fam, standalone=False):
    if not fam.get("lean"):
        return []
    # A formalized family's status line already says this.
    caveat = (" The Lean code, definitions included, is also written by AI."
              if standalone and fam["status"] != "formalized" else "")
    return ["**Lean formalization.** %s%s See the [Lean folder](%s)." % (escape_pipes(fam["lean"]), caveat, lean_url(cat)), ""]


# ---------------------------------------------------------------- PDFs

def write_paper_tex(cat, fam, ms, build):
    c = cat["collection"]
    if "quote_tex" in fam:
        statement = "``%s''" % fam["quote_tex"]
        source = fam["source_tex"]
    else:
        statement = fam["statement_tex"]
        source = fam["source_tex"] + " (in paraphrase)"
    status = cat["status"][fam["status"]] + (" Collection: \\url{%s/tree/main/%s}." % (c["repo"], c["path"]))
    tex = PAPER_TEX
    for key, value in (("@TITLE@", ms.get("title_tex", ms["title"])), ("@AUTHOR@", "AI-written manuscript. " + c["byline"]),
                       ("@BYLINE@", c["byline"]), ("@DATE@", c["date"]), ("@SOURCE@", source),
                       ("@STATEMENT@", statement), ("@STATUS@", status)):
        tex = tex.replace(key, value)
    with open(os.path.join(build, "paper.tex"), "w", encoding="utf-8", newline="\n") as f:
        f.write(tex)
    shutil.copyfile(PREAMBLE, os.path.join(build, "preamble.tex"))


def build_pdf(exe, folder, build):
    with tempfile.TemporaryDirectory(prefix="openproblems-") as out:
        r = subprocess.run([exe, "--untrusted", "--keep-logs", "--chatter", "minimal",
                            "--outdir", out, "paper.tex"],
                           cwd=build, capture_output=True, text=True, encoding="utf-8", errors="replace")
        log_path = os.path.join(out, "paper.log")
        log = open(log_path, encoding="utf-8", errors="replace").read() if os.path.exists(log_path) else ""
        if r.returncode != 0 or not os.path.exists(os.path.join(out, "paper.pdf")):
            sys.stderr.write(r.stdout[-4000:] + r.stderr[-4000:])
            return "Tectonic failed"
        problems = sorted({m.group(0) for p in LOG_PROBLEMS for m in p.finditer(log)})
        if problems:
            return "; ".join(problems[:8])
        shutil.copyfile(os.path.join(out, "paper.pdf"), os.path.join(PREPRINTS, folder, "paper.pdf"))
        overfull = len(re.findall(r"Overfull \\hbox", log))
        return None if not overfull else "ok (%d overfull boxes)" % overfull


# ---------------------------------------------------------------- Markdown

def source_line(fam):
    if "quote" in fam:
        return "**Stated in** %s:\n\n> %s\n" % (fam["source"], fam["quote"])
    return ("**Stated in** %s. In paraphrase: %s\n" % (fam["source"], fam["statement"]))


def write_manuscript_readme(cat, fam, ms):
    c = cat["collection"]
    title = ms["title"]
    bib = "\n".join([
        "@misc{RJ-AI:%s," % ms["folder"],
        '  title        = "{%s}",' % title,
        '  author       = "%s",' % c["bib_author"],
        '  note         = "{%s}",' % c["bib_note"],
        '  howpublished = "\\url{%s}",' % manuscript_url(cat, ms["folder"]),
        "  year         = %s" % year(cat),
        "}",
    ])
    text = "\n".join([
        "# [%s](paper.pdf)" % title,
        "",
        "AI-written manuscript · %s · %s" % (c["byline"], c["date"]),
        "",
        "**Problem %s.** %s See [CONTENTS.md](../../CONTENTS.md#f%s)." % (fam["id"], fam["title"], fam["id"]),
        "",
        source_line(fam),
        "**Status.** %s" % cat["status"][fam["status"]],
        "",
        *lean_lines(cat, fam, standalone=True),
        "**Abstract.** %s" % ms["abstract"],
        "",
        "**Source.** The text is in [build/body.tex](build/body.tex), with [abstract.tex](build/abstract.tex) "
        "and [references.tex](build/references.tex). The title page `build/paper.tex` is generated from "
        "[catalog.toml](../../catalog.toml). To rebuild the PDF, run `python _tools/build_open_problems.py` "
        "from the repository root; it needs [Tectonic](https://tectonic-typesetting.github.io/).",
        "",
        "## Citation",
        "",
        "```bibtex",
        bib,
        "```",
        "",
    ])
    with open(os.path.join(PREPRINTS, ms["folder"], "README.md"), "w", encoding="utf-8", newline="\n") as f:
        f.write(text)


def write_contents(cat):
    fams = cat["family"]
    n_ms = sum(len(f["manuscript"]) for f in fams)
    titles = {ms["folder"]: ms for f in fams for ms in f["manuscript"]}
    where = ("my papers and doctoral dissertation" if any(f["source_short"] == "Dissertation" for f in fams)
             else "my papers")
    has_lean = any(f.get("lean") for f in fams)
    lean_note = (" The column *Lean* says how much of an answer is proved in the proof assistant Lean "
                 "([Lean folder](%s)). The Lean code, definitions included, is also written by AI."
                 % lean_url(cat)) if has_lean else ""
    if any(f.get("lean_short") == "All but classes" for f in fams):
        lean_note += (" *All but classes* means that the mathematical content of the answer is proved, but not "
                      "the complexity classes it names (membership, hardness and running times).")
    formalized = ("; *formalized* means that the answer is also proved in Lean"
                  if any(f["status"] == "formalized" for f in fams) else "")
    out = [
        "# Contents",
        "",
        "**%d AI-written manuscripts on %d problems** stated in %s. "
        "*Candidate* means that the manuscripts claim a full answer; *partial* means that they answer "
        "part of the problem or a restricted case%s. %s been independently verified."
        % (n_ms, len(fams), where, formalized,
           "Apart from the Lean proofs, none of the answers has" if has_lean else "None of the answers has")
        + lean_note,
        "",
        "| No. | Problem | Stated in | Status | Lean | Manuscripts |",
        "| --- | --- | --- | --- | --- | --- |",
    ]
    for f in fams:
        out.append("| [%s](#f%s) | %s | %s | %s | %s | %d |" % (f["id"], f["id"], f["short"], f["source_short"],
                                                            f["status"].capitalize(), f.get("lean_short", "—"),
                                                            len(f["manuscript"])))
    for f in fams:
        out += ["", '<a name="f%s"></a>' % f["id"], "", "## %s. %s" % (f["id"], f["title"]), "", source_line(f),
                "**Proposed answer.** %s" % f["answer"], "",
                "**Status.** %s." % f["status"].capitalize() + (" %s" % f["note"] if f.get("note") else ""), ""]
        out += lean_lines(cat, f)
        for ms in f["manuscript"]:
            out += ["- [**%s**](preprints/%s/paper.pdf) · [details and citation](preprints/%s/)  " %
                    (ms["title"], ms["folder"], ms["folder"]), "  %s" % ms["abstract"]]
        for folder in f.get("also", []):
            out += ["- Also relevant: [**%s**](preprints/%s/paper.pdf), listed under another problem." %
                    (titles[folder]["title"], folder)]
    out.append("")
    with open(os.path.join(COLLECTION, "CONTENTS.md"), "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(out))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--no-pdf", action="store_true", help="only write the Markdown files")
    ap.add_argument("--only", metavar="FOLDER", help="build only this manuscript's PDF")
    args = ap.parse_args()
    cat = load_catalog()
    exe = None if args.no_pdf else tectonic()
    failures = []
    for fam in cat["family"]:
        for ms in fam["manuscript"]:
            build = os.path.join(PREPRINTS, ms["folder"], "build")
            if os.path.exists(os.path.join(build, "body.tex")):
                write_paper_tex(cat, fam, ms, build)
                if exe and (not args.only or args.only == ms["folder"]):
                    problem = build_pdf(exe, ms["folder"], build)
                    print("%-60s %s" % (ms["folder"], problem or "ok"))
                    if problem and not problem.startswith("ok"):
                        failures.append(ms["folder"])
            write_manuscript_readme(cat, fam, ms)
    write_contents(cat)
    if failures:
        sys.exit("failed: " + ", ".join(failures))


if __name__ == "__main__":
    main()
