# Open problems: AI-written manuscripts

This folder collects mathematical manuscripts, written by AI, on open problems that are stated explicitly in my papers or in my doctoral dissertation. Each manuscript proposes an answer to one of these problems, or to part of one.

The manuscripts have not been peer reviewed, and their proofs have not been independently verified. Read them as candidate proofs: research material, not established results. Novelty has not been checked exhaustively against the literature; where later work by others overlaps, the manuscript and [CONTENTS.md](CONTENTS.md) say so. Corrections are welcome, as a GitHub issue or by email (see [my homepage](https://reijojaakkola.github.io/)).

## Navigating the collection

- [CONTENTS.md](CONTENTS.md) lists the problems. For each one it gives the paper and page where the problem is stated, quotes the statement, summarizes the proposed answer and links to the manuscripts.
- [preprints/](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/preprints) has one folder per manuscript: `paper.pdf`, a `README.md` with a BibTeX entry, and the LaTeX source in `build/`.
- [lean/](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean) formalizes in Lean, in part, the answers to the five questions of my dissertation and to other problems of the collection (see [below](#lean-formalizations)).
- [history.md](history.md) records versions and corrections.

## Which problems are included

A problem is included only if one of my papers or my dissertation states it explicitly: as an open question, a conjecture, or a specific problem left for future work. Topics named only as directions for future research do not count. Write-ups that only extend those papers are not included, and neither is material written by my human coauthors.

## How the manuscripts were produced

The proofs and the text were written by AI. The write-ups were first published on this site in December 2026, as chapters of an HTML archive called Math Slop. This release turns each of them into a standalone paper, with its own LaTeX source, bibliography and citation; [history.md](history.md) lists the changes made along the way.

## Lean formalizations

The folder [lean/](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean) formalizes, in the proof assistant Lean, the answers proposed to the five questions in Chapter 5 of my dissertation (p. 149), three of them only in part, and the answers to other problems of the collection, that of problem 015 in full and the others in part. Lean has checked all of its proofs: none assumes a cited result or leaves a step unproved. The Lean code, definitions included, was also written by AI, and none of it has been peer reviewed.

- Questions 1 and 4 (problems 004 and 010): the proposed answers are proved, and these two problems have the status *Formalized*.
- Questions 2 and 3 (problems 003 and 011): the mathematical core is proved. For Question 2 this is a reduction and a type elimination with explicit bounds, and for Question 3 models of exponential size. Membership and hardness for ExpTime and NExpTime are not formalized. The other results of manuscript 003 are proved as well, as bounds on witnesses and as reductions.
- Question 5 (problem 012): Part I is proved. It characterizes the separating ordinal by the definability of well-orders. The identification with the least lightface Σ¹₁-reflecting ordinal is not formalized, and it depends on Lemma 23 of Aguilera and Pakhomov (2023).
- Problem 005, which is not one of the five questions: the mathematical content of the manuscript is proved. The exception is the translation of nondeterministic machines into tableau constraints, which the manuscript takes from the usual tableau construction. Running times and complexity classes are not formalized.
- Problems 001, 002, 013 and 014: the mathematical content is proved, but not the complexity classes. For 001, a satisfiable term has a certificate of fourfold exponential size, whatever the arities, and the reductions behind the lower bound, from a tiling problem, and behind the undecidability of finite satisfiability are proved. For 002, the exponential model bound and the reduction behind the lower bound. For 013, the witness bounds and the reductions behind the classification. For 014, the description-complexity bounds, with explicit constants, also when every connective, ↔ included, has unit cost. The proof for 002 includes Theorem 6.13 of my Master's thesis, the small-model theorem that the manuscript cites. The proof of that theorem in the thesis has a gap; the Lean proof uses another construction.
- Problem 015: the results of the manuscript are proved, with explicit constants. They are the bounds 3m − 3 ≤ C ≤ 3m + O(√(m + 1)) on description complexity, its expected and almost-sure value for random unary structures, and the failure of the additive-tightness conjecture. The upper bound of the source paper, which the manuscript cites for comparison, is proved as well, with an explicit constant. The problem has the status *Formalized*.

The table in [CONTENTS.md](CONTENTS.md) has a column *Lean*, and the entry of each of these problems says what is proved. The README of the Lean folder lists the theorems and says how to build them.

## Versions and citations

Each manuscript is dated. Corrections are released as new versions and recorded in [history.md](history.md); earlier versions remain in the git history. To cite a manuscript, use the BibTeX entry in its folder.

To rebuild the PDFs, run `python _tools/build_open_problems.py` from the repository root. It needs Python 3.11 or later and [Tectonic](https://tectonic-typesetting.github.io/), and it reads the problem data from [catalog.toml](catalog.toml).
