# History

## December 22, 2026: Lean formalizations of other problems

The [Lean folder](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean) has a second library, `OpenProblems`, for the problems of the collection beyond the five questions of my dissertation. Without the complexity classes, it formalizes the mathematical content of problems 001, 002, 013, 014 and 015, and the results on problems 003 and 005 that the first library did not cover:
- for 001, the certificate bound behind the upper bound for satisfiability, and the reductions behind the lower bound and behind the undecidability of finite satisfiability;
- for 003, the results beyond Question 2: certificates for bounded signatures, models of exponential size for unbounded arities, certificates for tuple counting, the type elimination for the difference modality, and the reductions behind the lower bounds;
- for 005, the corollary for a bounded number of variables per guard, the reduction to propositional interpolation and its corollary, and the link to circuit separators, with tableau constraints in place of machines;
- for 002, the exponential model bound and the reduction behind the lower bound;
- for 013, the witness bounds and the reductions of the classification;
- for 014, the description-complexity bounds, with explicit constants;
- for 015, the description-complexity bounds for unary structures, fixed and random, the upper bound of the source paper that the manuscript cites, and the failure of the additive-tightness conjecture.

The proof for 002 includes Theorem 6.13 of my Master's thesis, the small-model theorem that the manuscript cites. The proof of that theorem in the thesis has a gap; the Lean proof uses another construction. For these seven problems, CONTENTS.md and the READMEs of the manuscripts say what is proved. Problem 015, whose answer is proved in full, has the status *Formalized*; the title page of its PDF says so. Where everything but the complexity classes of an answer is proved, the column *Lean* of CONTENTS.md says *All but classes*. The text of the manuscripts is unchanged.

## December 21, 2026: Lean formalizations

New folder [lean/](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/tree/main/open-problems/lean): a Lean formalization of the answers proposed to the five questions in Chapter 5 of my dissertation (problems 003, 004, 010, 011 and 012), in part, and of parts of problem 005. [CONTENTS.md](CONTENTS.md) has a new column *Lean*. For these six problems, CONTENTS.md and the README of the manuscript say what is proved. Problems 004 and 010, whose answers are proved in full, have the new status *Formalized*; the title pages of their PDFs say so. The text of the manuscripts is unchanged.

## December 14, 2026: first release

18 manuscripts on 15 problems. They were previously chapters of the Math Slop archive on this site (December 12, 2026). Changes made when splitting them into standalone papers:

- References between chapters now cite the companion manuscripts.
- Transitional paragraphs between chapters were removed.
- *Description complexity beyond graphs*: the open problem in the STACS 2023 paper is stated in Remark 15; the text said Remark 5.3.
- *Craig interpolation in the uniform one-dimensional guarded fragment*: the citation of my dissertation now points to Section 1.1.2, where the problem is stated, instead of Section 1.1.

Not included in this release:

- *Model checking for ordered logics*, adapted from a manuscript written by Bartosz Bednarczyk and me.
- *Sparse relational evaluation and counting*, an extension that does not answer a stated question.
- *Equational axiomatization of general relation algebra* and *Minimum equivalent first-order sentences*: the papers name these topics only as directions for future research.
