# Open problems: AI-written manuscripts

This folder collects mathematical manuscripts, written by AI, on open problems that are stated explicitly in my papers or in my doctoral dissertation. Each manuscript proposes an answer to one of these problems, or to part of one.

The manuscripts have not been peer reviewed, and their proofs have not been independently verified. Read them as candidate proofs: research material, not established results. Novelty has not been checked exhaustively against the literature; where later work by others overlaps, the manuscript and [CONTENTS.md](CONTENTS.md) say so. Corrections are welcome, as a GitHub issue or by email (see [my homepage](https://reijojaakkola.github.io/)).

## Navigating the collection

- [CONTENTS.md](CONTENTS.md) lists the problems. For each one it gives the paper and page where the problem is stated, quotes the statement, summarizes the proposed answer and links to the manuscripts.
- [preprints/](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/preprints) has one folder per manuscript: `paper.pdf`, a `README.md` with a BibTeX entry, and the LaTeX source in `build/`.
- [history.md](history.md) records versions and corrections.

## Which problems are included

A problem is included only if one of my papers or my dissertation states it explicitly: as an open question, a conjecture, or a specific problem left for future work. Topics named only as directions for future research do not count. Write-ups that only extend those papers are not included, and neither is material written by my human coauthors.

## How the manuscripts were produced

The proofs and the text were written by AI. The write-ups were first published on this site in December 2026, as chapters of an HTML archive called Math Slop. This release turns each of them into a standalone paper, with its own LaTeX source, bibliography and citation; [history.md](history.md) lists the changes made along the way.

## Versions and citations

Each manuscript is dated. Corrections are released as new versions and recorded in [history.md](history.md); earlier versions remain in the git history. To cite a manuscript, use the BibTeX entry in its folder.

To rebuild the PDFs, run `python _tools/build_open_problems.py` from the repository root. It needs Python 3.11 or later and [Tectonic](https://tectonic-typesetting.github.io/), and it reads the problem data from [catalog.toml](catalog.toml).
