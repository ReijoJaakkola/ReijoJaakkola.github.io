# Fermat’s Last Theorem in Peano arithmetic

[Read the 78-page manuscript](note.pdf) · 16 December 2026 · *The four-party crossing argument*

**The manuscript proposes a proof. The full result remains unverified.** The accompanying
Lean development proves the exponent-three case in Peano arithmetic (PA). It also proves
that PA decides Fermat’s Last Theorem (FLT) **if** the uniform height bound in Theorem 1.3
holds. The main open obligation in this project is to prove that bound.

The manuscript is an AI-generated research draft for mathematical review. Its claim about
PA and FLT should not be cited as an established result.

## Status of the formalization

The current entry point is [Conditional.lean](FLTPA/Conditional.lean). Earlier versions of
the reduction took three hypotheses. Normalization and exponent three are now theorems
about arbitrary models of PA, including nonstandard models. The height theorem remains a
hypothesis.

| Claim | Lean declaration in `FLTPA` | Status |
|---|---|---|
| The encoded sentence says exactly Mathlib’s FLT on the natural numbers | [`nat_models_flt_iff`](FLTPA/Statement.lean) | Proved |
| A solution with exponent at least four yields a primitive one with bounds on all coordinates | [`normalization`](FLTPA/Normalize.lean) | Proved |
| Every model of PA satisfies the exponent-three case | [`exponent_three_in`](FLTPA/Cube/Descent.lean) | Proved |
| PA proves the exponent-three sentence | [`provable_fltThree`](FLTPA/Conditional.lean) | Proved |
| The height formula has the intended meaning in every PA model | [`eval_heightOfSolutionDef`](FLTPA/HeightFormula.lean) | Proved |
| A PA-provable uniform bound is equivalent to excluding a nonstandard solution height in countable models | [`provableHeightBound_iff_obstruction`](FLTPA/Reduction.lean) | Proved |
| Theorem 1.3, the uniform height bound itself | [`ProvableHeightBound`](FLTPA/HeightFormula.lean) or [`HeightObstruction`](FLTPA/Reduction.lean) | **Open here** |
| Theorem 1.1, PA decides FLT | [`decides_of_height_obstruction`](FLTPA/Conditional.lean) | Conditional on `HeightObstruction` |
| Corollary 1.2, PA proves FLT | [`provable_of_height_obstruction`](FLTPA/Conditional.lean) | Conditional on `HeightObstruction` and the external truth of FLT |

The decision theorem concludes `(𝗣𝗔 ⊢ flt) ∨ (𝗣𝗔 ⊢ ∼flt)`. It concerns the existence of
one of two PA derivations. It does not use Wiles’s theorem. The corollary takes
`FermatLastTheorem` as a separate argument in the metatheory. Soundness on the standard
model then rules out a PA proof of the negation.

## The remaining mathematical statement

For a positive integer `c`, let `h(c)` be the least `t` with `c ≤ 2^t`. Let `P(t)` say that
there are positive `x,y,z` and an exponent `r ≥ 4` such that

- `x^r + y^r = z^r`,
- the only common divisor of `x,y,z` is one, and
- `h(z^r) = t`.

Theorem 1.3 asserts that there exists a **standard** natural number `b` such that
`PA ⊢ ∀t (P(t) → t ≤ b̄)`. The note proposes no numerical value for `b`.

To complete the formalization at the level of the manuscript, prove the following
statement, already defined in [Reduction.lean](FLTPA/Reduction.lean).

```lean
def HeightObstruction : Prop :=
  ∀ (V : Type) [Countable V] [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔], LargeSolution V → False
```

A `LargeSolution V` gives the five elements `x,y,z,r,t`, the equation, positivity,
primitivity, the exact height, and `high : ∀ n : ℕ, (n : V) < t`. The latter quantifies
externally over standard naturals. It cannot be used as an induction predicate in `V`.
The exponent and all the dimensions of internal constructions can themselves be
nonstandard. A theorem restricted to ordinary natural numbers does not discharge this goal.

## How the checked reduction works

1. **Arithmetic with parameters.** [Pow.lean](FLTPA/Pow.lean) defines exponentiation by its
   primitive recursive graph. [Induction.lean](FLTPA/Induction.lean) requires an arithmetic
   formula for every induction or least search. [PowerLemmas.lean](FLTPA/PowerLemmas.lean)
   treats exponents ranging over the model.
2. **Normalization.** At a fixed exponent choose a solution with the least positive output
   base. A nontrivial common divisor would give a smaller one. The resulting solution
   satisfies `r ≤ t` and `x,y,z ≤ 2^t`.
3. **Compactness.** [Pointed.lean](FLTPA/Pointed.lean) realizes a sequence of one-variable
   formulas at a single point by an ultraproduct, an equality quotient and a countable
   Skolem hull containing that point. [HeightCompactness.lean](FLTPA/HeightCompactness.lean)
   applies this to the exact height formula and all standard lower bounds.
4. **Exponent three.** [Signed.lean](FLTPA/Signed.lean) constructs the ordered ring of
   differences. [SignedFormula.lean](FLTPA/SignedFormula.lean) translates signed polynomial
   searches back to PA. The [descent](FLTPA/Cube/Descent.lean) minimizes the positive
   squared product of a signed solution. A [Bézout identity](FLTPA/Cube/Bezout.lean)
   extracts cube factors in both the [signed ring](FLTPA/Cube/Division.lean) and the
   [Eisenstein ring](FLTPA/Cube/Eisenstein.lean). The [congruences](FLTPA/Cube/Three.lean),
   [minimality argument](FLTPA/Cube/Minimal.lean) and [unit calculation](FLTPA/Cube/Extraction.lean)
   yield a smaller triple.
5. **Decision.** Once the height is standard, all four coordinates are standard.
   [Decision.lean](FLTPA/Decision.lean) uses completeness to obtain the disjunction.
   [Main.lean](FLTPA/Main.lean) records soundness in each direction. These files retain
   the general three-input statements for reuse.

## Where the manuscript goes beyond the checked proof

The checked reduction covers the logic of §1. The proof proposed for Theorem 1.3
occupies most of the manuscript. **The following arguments have not been verified in this
Lean development.**

| Manuscript | Proposed argument |
|---|---|
| §§2–6 and Appendices A–E | Work in a countable model with definable sets. Deduce a spectral plane from one four-party comparison. Theorem 6.3 is the finite obstruction used here. It must apply to internal tables at possibly nonstandard sizes. |
| §§7–9 | Choose a minimal plane, control its width and derive the power height estimate by a finite smoothing argument and an integral contradiction. |
| §§10–12 | Obtain local inequalities and specialize at sufficiently large primes in the same model. Prove the matrix obstruction of Theorem 12.1. |
| §§13–17 | Construct the integer matrices, rational transports and residue-field tests from the putative solution. |
| §18 | Choose the parameters in order and apply the matrix obstruction to rule out the solution. |

The paper gives the sources and the scope of each adaptation on its last page. In
particular, the [source of the four-party argument](https://github.com/openai/math/tree/main/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal)
concerns ordinary mathematical objects. The required uniform assertion for internal
objects is a separate proof obligation.

## Building and checking

The project pins Lean 4.36.0, Mathlib `fc4f59e` and
[FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation)
`14119ba`. Foundation supplies PA, formal provability, model theory and completeness.

```sh
cd flt-pa
lake exe cache get
lake build
lake env lean FLTPA/Check.lean
```

[Check.lean](FLTPA/Check.lean) prints the axiom dependencies of the main results
and checks declarations in the `FLTPA` namespace against the allowed list
`propext`, `Classical.choice`, and `Quot.sound`. A theorem with an explicit hypothesis
can pass this check. Read the theorem types in [Conditional.lean](FLTPA/Conditional.lean)
to see precisely what remains to be proved.
