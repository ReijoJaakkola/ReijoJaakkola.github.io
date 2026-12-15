# *Fermat's Last Theorem in Peano arithmetic* (proposed proof, 15 December 2026)

**This is a manuscript, not a verified result.** The note in this folder is an AI-generated
research draft, offered for mathematical review. It has not been independently verified, it
supplies no formal derivation in PA, and no proof assistant has checked any part of it. The
Lean formalization is **not written yet** — it will be added to this folder beside the note.

So nothing here establishes that Peano arithmetic proves Fermat's Last Theorem. The note argues
that such a proof exists; that argument is what is up for review.

The note is [`note.pdf`](note.pdf), 94 pages. Section, theorem and equation numbers below refer
to it.

## What the note claims

> **Theorem 1.1** (Decision of Fermat's Last Theorem). Peano arithmetic decides FLT. In the
> metatheory, (PA ⊢ FLT) or (PA ⊢ ¬FLT).
>
> **Corollary 1.2** (using Wiles's theorem [W]). There is a proof of FLT in PA.

FLT is `∀x, y, z, r ((xyz > 0 ∧ r ≥ 3) → xʳ + yʳ ≠ zʳ)`, with exponentiation abbreviating its
usual primitive recursive definition. Theorem 1.1 is argued without using Wiles's theorem;
Wiles's theorem enters only in the metatheory, in Corollary 1.2, to say which of the two
disjuncts holds. No formalization of Wiles's proof in PA is assumed.

The load-bearing claim is a statement about nonstandard models. For `c ≥ 2` let `h(c)` be least
with `c ≤ 2ʰ`, and let `P(t)` say that `xʳ + yʳ = zʳ` has a solution with `x, y, z > 0`,
`r ≥ 4`, `gcd(x, y, z) = 1` and `h(zʳ) = t`.

> **Theorem 1.3** (Uniform height bound). There is a standard integer `b` such that
> PA ⊢ ∀t (P(t) → t ≤ b̄).

Equivalently: in every countable model of PA, every `t` satisfying `P` is standard. The argument
gives no explicit value of `b`.

## How the argument is meant to fit together

| Step | Where | What it does |
|---|---|---|
| Compactness | §1.1 | A standard bound in Theorem 1.3 leaves a fixed standard box for `r ≥ 4`, which PA can settle either way by evaluating numerals. Without a standard bound, adding `P(d)` and `d > n̄` for all standard `n` to PA is finitely consistent, and compactness gives a model where the bound fails. |
| Exponent three | §1.2 | An internal descent in `Z[ω]` on a signed primitive `x³ + y³ = z³` of least `\|xyz\|`, using only number induction, so it covers nonstandard inputs too. |
| **Theorem 1.3** | §2–§18 | The arithmetic argument, below. |
| **Theorem 6.1** | Appendices A–G | The finite obstruction that §6 relies on, proved separately. |

Theorem 1.3 and §1.2 give Theorem 1.1; Theorem 1.1 and Wiles give Corollary 1.2.

### The arithmetic argument (§2–§18)

Fix a countable `M ⊨ PA` carrying a primitive solution of nonstandard height `h`, and derive a
contradiction. §1.3 of the note splits this into three constructions:

1. **A value on tensors** (§3–§9). Working in `(M, Def(M))` — the definable-set expansion, where
   arithmetical comprehension and induction hold, the usual model proof of the arithmetical
   conservativity of ACA₀ over PA — put a nonnegative value `H` on nonzero rational tensors whose
   legs sit at points of a plane. On an identity matrix it is distance times log rank. The
   property that matters is the power height estimate of §8.1. Existence of the plane
   (Proposition 6.2) rests on Theorem 6.1.
2. **Localizing** (§10–§12). Define local values by first-order formulas and pass through two
   successive elementary extensions `M ≺ N ≺ L`, choosing a large penalty and then a much larger
   prime. In an ordered quotient every original rational tensor keeps its old value, while new
   tensors may have dimensions growing as powers of the prime. §12 specifies matrix and rank
   conditions inconsistent with this (Theorem 12.1, the matrix obstruction).
3. **Feeding in the Fermat solution** (§13–§17). The putative solution supplies exactly the data
   §12 forbids: integer matrices built in `M`, with only the polynomial test, its decoder and the
   final rank comparisons needing the new prime. §18 fixes the order in which the constants are
   chosen and closes the argument.

### The finite obstruction (Appendices A–G)

Theorem 6.1 says there is a standard finite list `R` of requests and a standard `m₀` with
PA ⊢ ∀m ≥ m₀ ¬P_R(m) — stronger than failure at every large *standard* `m`, which would not rule
out templates inside the model. The proof passes to an elementary extension whose size parameter
dominates the supplied tables (§A.1), then compresses a computation with many binary equality
wires into one with fewer, keeping errors in two classes (one very small in absolute value, one
divisible by a large power of two) plus a third of small rank. Appendix G runs a computation that
yields the identity plus the result of shortening that same computation; cancelling leaves a
dyadic matrix `C` with `I − C = G + L`, `rank C ≤ 2^((1−δ)E)`, and expanding `det(I − L) =
det(C + G)` gives incompatible bounds — the determinant is forced strictly between 1/2 and 3/2
and also to be an integer multiple of at least two.

This half uses no Fermat solution and no result about standard Fermat solutions.

## Status of the formalization

Nothing is formalized yet. For orientation, the note's parts are not equally close to Lean:

| Part | Remark |
|---|---|
| §1.1 compactness/completeness reduction | Self-contained model theory, short, and the step that converts Theorem 1.3 into Theorem 1.1. |
| §1.2 exponent-three descent | Classical Euler-style descent in `Z[ω]`; the one piece with existing mathlib support nearby. |
| §2 arithmetic coding, ACA₀ conservativity | Standard, but needs a model-theoretic development that mathlib does not have. |
| §3–§18, Appendices A–G | The substance. Long analytic, geometric and combinatorial arguments over internal (possibly nonstandard) data, adapted from the sources below. |

Note that the object of Theorem 1.1 is a claim *about provability in PA*, so formalizing it means
formalizing PA, its models and its proof relation — a different kind of target from a theorem
proved directly in Lean.

## Sources

The note adapts five preprints from OpenAI's `openai/math` repository and cites two standard
references. Its closing section, *Sources and scope of the adaptations*, records what is taken
from each and what had to be redone, on the grounds that existence of a result in the ordinary
universe would not justify applying it to internal data:

* **[G]** *Euclidean geometry in the asymptotic spectrum of tensors*, 24 November 2026 — spectral
  comparison, shifted crossing and curvature; finite layouts for compression, subdivision, sorting.
* **[T]** *Arithmetic tensor geometry*, 11 December 2026, Part III — the compression proof,
  specialized in Appendices A–G to tree tests and to two matrix ranks for the discarded terms.
* **[C]** *Adelic comparison for tensors and Hodge filtrations*, 11 December 2026, Appendix A —
  the height estimate.
* **[A]** *The abc conjecture*, 11 December 2026 — Witt polynomial methods, polarization, the
  unitriangular action, geometric estimates.
* **[V]** *Vojta's conjecture and strong Bombieri–Lang*, 11 December 2026, §3–7 and Appendix A —
  probe, transport and marked-position constructions.
* **[S]** Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Remark I.3.3.
* **[W]** Wiles, *Modular elliptic curves and Fermat's Last Theorem*, and Taylor–Wiles,
  *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math. **141** (1995), no. 3.

The dates are those of the linked repository directories.
