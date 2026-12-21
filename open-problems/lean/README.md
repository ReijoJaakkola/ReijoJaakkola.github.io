# Lean formalization: the questions of my dissertation

Snapshot of 21 December 2026 · Lean 4.36.0 · Mathlib `fc4f59e`

**Lean has checked every proof in this folder. I have not yet checked the definitions, and not
every part of every answer is formalized.**

The Lean code was written by AI. A wrong definition makes a correct-looking theorem
meaningless, so these results count only once the definitions have been checked. The files to
check are listed below.

Chapter 5 of my [doctoral dissertation](https://urn.fi/URN:ISBN:978-952-03-4675-1) asks five
questions (p. 149). The
[open-problems collection](https://github.com/ReijoJaakkola/ReijoJaakkola.github.io/blob/main/open-problems/CONTENTS.md)
has AI-written manuscripts that propose answers. This development formalizes those answers in
Lean, within these limits:

- **The mathematical core only.** Membership and hardness for complexity classes (ExpTime,
  NExpTime) and running times are not formalized. Explicit bounds on the size of the
  constructed objects are.
- **Question 5: Part I only.** The manuscript identifies the separating ordinal with `σ_lf`,
  the least lightface Σ¹₁-reflecting ordinal. That step depends on Lemma 23 of J. P. Aguilera
  and F. Pakhomov, *The Π¹₂ consequences of a theory*, J. London Math. Soc. 107(3):1045–1073,
  2023 ([doi:10.1112/jlms.12707](https://doi.org/10.1112/jlms.12707),
  [arXiv:2109.11652](https://arxiv.org/abs/2109.11652)), and it is **not formalized**.
  **The `σ_lf` form of the answer is correct only if that lemma is.**
- **No hidden assumptions.** No theorem below takes a cited result as a hypothesis, and there
  is no `sorry`. [Check.lean](Check.lean) prints the axioms of the main theorems: only Lean's
  standard `propext`, `Classical.choice` and `Quot.sound`.

## Status of the formalization

All names are in the namespace `Dissertation`.

| Question | Claim | Lean declaration | Status |
|---|---|---|---|
| Q1 | Every satisfiable sentence φ of the uniform guarded fragment, with relation symbols of positive arity, has a finite model with at most 2^(2^21·(\|φ\|+1)^6) elements | [`UGF.ugf_exponential_model_property`](Dissertation/UGF/Main.lean) | Proved |
| Q1 | The normal form of my FoSSaCS 2022 paper (Lemma 6), which the manuscript cites | [`UGF.fossacs_lemma6`](Dissertation/UGF/Main.lean) | Proved |
| Q2 | Satisfiability of PML(p, s, ¬) reduces, with length at most 6(\|φ\|+1)^4, to PML(p, s) + ⟨E⟩, where a type elimination over at most 2^(6(\|φ\|+1)^4) candidate types decides it | [`PML.q2_decision`](Dissertation/PML/Main.lean), [`PML.q2_counts`](Dissertation/PML/Main.lean) | Proved. ExpTime-completeness is not formalized |
| Q3 | A satisfiable existentially looping SCL² sentence φ has a model with at most 2^(24\|φ\|+4) elements | [`SCL.ExLoop.sat_iff_fin`](Dissertation/SCL/ExLoop/Main.lean) | Proved. NExpTime-completeness is not formalized |
| Q4 | Every SCL sentence over a finite vocabulary is equivalent, on finite non-empty structures, to an SCL sentence that is determined on all of them | [`SCL.Determined.determined_equivalent`](Dissertation/SCL/Complement/Main.lean) | Proved |
| Q5, Part I | The least α with α-bounded SCL ⊄ SCL is the least α such that no SCL sentence defines, among well-orders, those of type below α. It is also the least such α for ∀SO, and it is a countable limit ordinal greater than ω | [`Bounded.part1`](Dissertation/SCL/Bounded/Part1.lean) | Proved |
| Q5, Part II | This ordinal is `σ_lf` | — | **Not formalized**: depends on Aguilera–Pakhomov, Lemma 23 |
| Theorem 4.21 (used in Q5) | SCL ≡ LFP₁, with polynomial translations in both directions, for each fixed finite vocabulary | [`scl_equiv_lfp1`](Dissertation/LFP1/FromSCL.lean) | Proved |

[STATUS.md](STATUS.md) gives, for each question, the exact statement, how the proof compares
with the manuscript (reorganizations and located issues) and which definitions to check.

### Also formalized: interpolants in UGF₁

Section 1.1.2 of my dissertation (p. 19) leaves open how to construct Craig interpolants for
UGF₁. It is not one of the five questions. Parts of the manuscript on it are formalized in
[Dissertation/UGF1](Dissertation/UGF1): the construction and the decision test (`UGF.cip`,
`UGF.entails_iff`), the upper bounds on size and quantifier rank (`UGF.ordinaryupper`,
`UGF.rank`) and on DAG-size for bounded arity (`UGF.common`, `UGF.bounded`), and the lower
bounds (`UGF.lower`). Not formalized: the corollary for a bounded number of variables per
guard, the reduction to propositional interpolation and its corollary, and the running times.

## Definitions to check

| Question | Files in [Dissertation/](Dissertation) |
|---|---|
| Q1 | `Logic/Vocab.lean`, `UGF/Syntax.lean`, `UGF/NormalForm/Defs.lean` |
| Q2 | `PML/Syntax.lean`, `PML/Elim.lean` |
| Q3, Q4 | `Logic/Vocab.lean`, `SCL/Basic.lean`, `Games/Reachability.lean` |
| Q5 and Theorem 4.21 | Those of Q3 and Q4, and `Games/StrategyRank.lean`, `SCL/Bounded/Defs.lean`, `LFP1/Defs.lean` |

## Building

Needs [elan](https://github.com/leanprover/elan) and git. In this folder:

```
lake exe cache get        # download Mathlib's build cache
lake build                # build the library
lake env lean Check.lean  # print the axioms of the main theorems
```
