# Beyond Q1–Q5: the rest of the collection

**Scope decision (author, 2026-12-22).** The formalization extends to the other problems of the
open-problems collection, except the four MFCS 2022 problems (006–009), which are left for later.
Everything mathematical is formalized; complexity classes and running times are not. For example,
instead of "4-NExpTime-complete" the formalization states that every satisfiable term has a
witness of fourfold exponential size, together with the reduction behind the hardness proof.

- **Witness bounds.** Every satisfiable input has a witness of the stated size: a finite model, or,
  where no finite-model bound exists, a finite certificate. Witnesses are sound, so the bound is a
  characterization of satisfiability.
- **Reductions.** The map, its correctness, and an explicit polynomial bound on the size of its
  output.
- **Description complexity (014, 015).** The defining sentences, with their size bounds, and the
  lower bounds.
- **Cited results of the author.** The small-model theorem for the ordered algebra
  `G(s, I, ¬, C, ∩, ∃)` (Master's thesis, Tampere University, 2021, Theorem 6.13), which 002's upper
  bound uses, is proved as well.

Not formalized: complexity classes and running times, and the hardness of the *source* problems of
the reductions, which are well known (Lewis's monadic class, FO², Tobies's ALCQI, Lutz–Sattler–
Wolter, Hilbert's tenth problem with the reduction of BOPT21, tiling problems, ∃∀-SAT, and the
minimum-DNF results of Allender et al.). Source hardness is not stated, not even as a hypothesis.

## Statement shapes

- **Model bound:** `Sat t ↔ ∃ n ≤ B(|t|)` with a model on `Fin n`, with an explicit `B` (as in
  `SCL.ExLoop.sat_iff_fin`).
- **Certificate bound** (001; there finite satisfiability is undecidable, so no finite-model
  bound exists): `Sat t ↔ ∃ c, Valid t c ∧ size c ≤ B(|t|)`, where `Valid` is a finitary
  condition on `c` that does not quantify over structures.
- **Reduction:** an explicit function `r`, `Sat (r φ) ↔ Sat φ` (and the same for finite
  satisfiability where the manuscript claims it), and `size (r φ) ≤ p(size φ)` for an explicit
  polynomial `p`.

## Order

1. GRA core: terms of general relation algebra and their semantics (`OpenProblems/GRA/Basic.lean`),
   with the conventions of the manuscripts for degenerate arities. Done.
2. 002 (GRA without cyclic permutation): the reduction from equality-free monadic first-order
   logic (lower bound, done); chain definitions (Lemma `rot:lem:prod`), the translation into the
   ordered algebra (Lemma `rot:lem:eq`), the small-model theorem for the ordered algebra (thesis,
   Theorem 6.13), and binary arity declarations (upper bound).
3. 001 (GRA(s, E, ¬, C, ∩, ∃)): the certificate bound (normal systems, Lemma `alg:lem:glue`, Lemma
   `alg:quant:pump`, the certificate of Section `alg:quant:cert`); the reduction of the lower bound
   (Lemmas `alg:lem:large` and `alg:lem:grid`); Corollary `alg:cor:profiles`; the translation for
   finite satisfiability (Lemma `alg:lem:bijections`).
4. 013 (counterfactual explanations): witness bounds and the reductions, including Lemma
   `exp:lem:marker` and Proposition `exp:prop:dnf`.
5. 014 (average-case description complexity): Theorem `new:polycomp` (Θ(nʳ/log n), worst case and
   on average) and Theorem `graph:thm:circuit` (small circuits give short descriptions).
6. 015 (unary structures): Theorems `una:thm:det` and `una:thm:weighted`, Lemma `una:lem:share`.
7. 003 beyond Q2: Theorems `mod:th:eq`, `mod:th:arity`, `mod:th:count` (witness bounds and the
   reductions from binary ML(¬,∩) and from ALCQI). A new syntax; `PML.Fml` stays as it is.
8. 005: Theorem `int:thm:reduction`, Corollaries `int:cor:width` and `int:cor:conditional`.

Status on 2026-12-22: all items are done, except the paragraph on the difference modality in 003
(item 7), which is not formalized yet. STATUS.md lists what is proved.

The code is a second library, `OpenProblems`, in this Lake project.
