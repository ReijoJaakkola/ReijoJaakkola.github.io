# *Fermat's Last Theorem in Peano arithmetic* (proposed proof, 15 December 2026)

**This is a manuscript, not a verified result.** The note in this folder is an AI-generated
research draft, offered for mathematical review. It has not been independently verified and it
supplies no formal derivation in PA. There is now a Lean development in `FLTPA/`, but it
formalizes only the bookkeeping of §1.1–§1.2 and *assumes* the note's substance rather than
checking it — see [Status of the formalization](#status-of-the-formalization). It does not
verify the note's claim, and should not be cited as doing so.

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

`FLTPA/` is a Lean 4 project. It compiles, contains no `sorry`, and its theorems depend only on
Lean's three standard axioms. **It does not verify the note's claim, and it does not check any
part of §2–§18 or the appendices.** What it checks is the *reduction*: that given three stated
hypotheses, `(PA ⊢ FLT) ∨ (PA ⊢ ¬FLT)` follows. The whole substance of the note — Theorem 1.3 —
is one of those three hypotheses.

Put plainly: the Lean files confirm that the note's final assembly step is valid. They say
nothing about whether its inputs are true.

### The three assumptions

Each is a named `Prop`, carried explicitly in the statement of every theorem that uses it. None
is proved.

| Lean name | What it stands for | Weight |
|---|---|---|
| `UniformHeightBound` | **Theorem 1.3**, proved in the note by §2–§18 and Appendices A–G | The entire content of the note |
| `ExponentThree` | §1.2, the descent in `Z[ω]`, in *every* model of PA | A real theorem; Mathlib's FLT3 is about `N` and does not transfer |
| `Normalization` | §1.1 ¶3 — divide by the gcd, cancel the `r`-th power, read off `r ≤ h(zʳ)` and bases `≤ 2^h(zʳ)` | Routine for PA, but needs gcd and cancellation inside nonstandard models |

`ExponentThree` and `Normalization` are kept apart from `UniformHeightBound` because they are of
quite different weight; bundling them would hide which one is load-bearing.

### What is proved outright

These hold with no hypotheses, and they are what make the conditional results meaningful:

| Theorem | Statement |
|---|---|
| `nat_models_flt_iff` | `N ⊧ flt ↔ FermatLastTheorem` — the sentence really does say FLT |
| `fermatLastTheorem_of_provable` | `PA ⊢ flt` implies FLT is true |
| `not_fermatLastTheorem_of_provable_not` | `PA ⊢ ¬flt` implies FLT is false |
| `Height.unique` | the height is functional: `Height c t` pins `t` down |
| `pow_zero`, `pow_succ`, `eval_powDef` | exponentiation is pinned by its recursion equations in *every* model |
| `standard_of_provable_bound` | a PA-proved standard bound forces bounded elements to be standard |

The last two rows matter for soundness. Exponentiation is defined by an explicit primitive
recursion (`PR.Blueprint`), not merely asserted to be *some* formula agreeing with `xʳ` on `N` —
a formula of the latter kind could deviate in models of PA + ¬Con(PA) and would make the
hypotheses unsatisfiable and the theorem vacuous. `Height.unique` rules out the parallel trap on
the other side: if `Height` were an upper-bound condition rather than a minimum, a uniform
standard bound on heights would be equivalent to there being no solution at all, i.e. the
hypothesis would silently be the conclusion.

### Files

| File | Contents |
|---|---|
| `FLTPA/Pow.lean` | `powDef`, exponentiation as a defined function of `L_OR` |
| `FLTPA/Statement.lean` | the sentence `flt`, and adequacy on the standard model |
| `FLTPA/Bound.lean` | soundness bridge from a PA-proved bound to standardness |
| `FLTPA/Decision.lean` | heights, the three hypotheses, `decides_of_uniformBound` |
| `FLTPA/Main.lean` | Theorem 1.1 and Corollary 1.2, conditionally; the soundness corollaries |
| `FLTPA/Check.lean` | `#print axioms`; not part of the library |

### Two caveats

* `UniformHeightBound` is stated **semantically** (every model of PA, every height `t`, `t ≤ b`),
  while the note states Theorem 1.3 **syntactically** (`∃ b, PA ⊢ ∀t (P(t) → t ≤ b̄)`). By
  soundness the note's form implies the one assumed here, so this is the weaker assumption and
  the theorems are correspondingly stronger. That soundness step is `standard_of_provable_bound`,
  but it is proved for an *arbitrary* `P` and is **not instantiated** at `HeightOfSolution` — that
  would require writing `P(t)` out as an explicit formula of `L_OR`, which is not done here.
* The models quantified over live in `Type`, not an arbitrary universe.

### Building

```
cd flt-pa
lake exe cache get      # Mathlib oleans
lake build              # the library
lake env lean FLTPA/Check.lean   # axiom report
```

Lean `4.36.0`; Mathlib `fc4f59e`; [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation)
`14119ba`, which supplies PA, provability and the completeness theorem. Foundation is built from
source and takes roughly half an hour the first time.

Verified by running `lake build` (succeeds, 3101 jobs) and `lake env lean FLTPA/Check.lean`,
which reports `[propext, Classical.choice, Quot.sound]` for every theorem listed — no `sorryAx`.
Nothing beyond those two commands was run.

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
