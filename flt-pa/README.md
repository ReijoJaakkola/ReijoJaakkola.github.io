# Fermat’s Last Theorem in Peano arithmetic

[Read the 72-page manuscript](note.pdf) · 16 December 2026 · *The four-party crossing argument*

**The manuscript proposes a proof. The full result remains unverified.** The accompanying
Lean development proves the exponent-three and exponent-four cases in Peano arithmetic (PA).
It also proves that PA decides Fermat’s Last Theorem (FLT) **if** the uniform height bound in Theorem 1.3
holds. The main open obligation in this project is to prove that bound.

The manuscript is an AI-generated research draft for mathematical review. Its claim about
PA and FLT should not be cited as an established result.

## Status of the formalization

The main decision result is in [Conditional.lean](FLTPA/Conditional.lean).
[Contact/Five.lean](FLTPA/Contact/Five.lean) gives an additional sufficient condition. Earlier versions of
the reduction took three hypotheses. Normalization and exponent three are now theorems
about arbitrary models of PA, including nonstandard models. The height theorem remains a
hypothesis.

| Claim | Lean declaration in `FLTPA` | Status |
|---|---|---|
| The encoded sentence says exactly Mathlib’s FLT on the natural numbers | [`nat_models_flt_iff`](FLTPA/Statement.lean) | Proved |
| A solution with exponent at least four yields a primitive one with bounds on all coordinates | [`normalization`](FLTPA/Normalize.lean) | Proved |
| Every model of PA satisfies the exponent-three case | [`exponent_three_in`](FLTPA/Cube/Descent.lean) | Proved |
| PA proves the exponent-three sentence | [`provable_fltThree`](FLTPA/Conditional.lean) | Proved |
| PA proves the exponent-four sentence | [`provable_fltFour`](FLTPA/Four/Descent.lean) | Proved |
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
3. **Compactness.** Section 1.1 uses compactness with one new constant for the height.
   [Pointed.lean](FLTPA/Pointed.lean) realizes a sequence of one-variable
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

## Checked work on the height problem

[Contact/Triple.lean](FLTPA/Contact/Triple.lean) treats the arithmetic input to §13.1.
It takes a hypothetical `LargeSolution` and constructs the three contact divisors in
the same model. The checked results include pairwise coprimality, the standard range
`4 ≤ e ≤ 15`, divisibility after scaling, and the two-sided gain estimate.
[`ContactTriple.gain`](FLTPA/Contact/Triple.lean) uses integer ceiling heights and
clears the denominator `10000 h`. This avoids real logarithms in this step.

### An alternative sufficient condition

[Contact/Six.lean](FLTPA/Contact/Six.lean) reduces the twelve choices in the
manuscript to **six fixed exponents**. For each of `e = 4, 5, 6, 7, 8, 10`, consider

```text
x^e u + y^e v = z^e w = c
u³ ≤ x^(e−4)     v³ ≤ y^(e−4)     w³ ≤ z^(e−4)
```

All variables are positive and `x,y,z` are pairwise coprime. For each fixed `e`, ask
whether some standard numeral bounds `c` provably in PA. The exact formula
[`Contact.output`](FLTPA/Contact/Polynomial.lean) uses only arithmetic terms, comparisons
and existential quantifiers. Each power is a fixed product.

**One bound is proved. Five are open here.** When `e = 4`, all three cofactors are one.
[Triangle.lean](FLTPA/Four/Triangle.lean) and [Descent.lean](FLTPA/Four/Descent.lean)
rule out `x⁴ + y⁴ = z²` for positive elements of any PA model. This gives
[`Contact.bound_four`](FLTPA/Contact/Five.lean).

[`Contact.decides_of_five_bounds`](FLTPA/Contact/Five.lean) proves that bounds for
**5, 6, 7, 8 and 10** would suffice for the decision theorem. This is a separate
sufficient condition. No equivalence to the original height theorem is claimed.
The minimality theorem
`Profile.six_required` applies only to covers satisfying the two block inequalities
`je ≤ r` and `3r ≤ 4j(e−1)` for every `r ≥ 4`. It says nothing about the number of cases
required by other methods.

### The four-party crossing test

The reduction in §6 uses tables and sums whose dimensions may be nonstandard.
[Internal/Sum.lean](FLTPA/Internal/Sum.lean) codes an initial segment of a definable
function by a model element and computes prefix sums by primitive recursion.
[Integral.lean](FLTPA/Internal/Integral.lean) and
[SignedSum.lean](FLTPA/Internal/SignedSum.lean) give the signed version, including
changes of summation order. These results apply to functions with Σ₁ arithmetic graphs, allowing parameters.

[Trial.lean](FLTPA/Crossing/Trial.lean) defines the ternary test `F` and the integer
test `G` in a PA model. The checked steps are

- [Four-table digit expansion](FLTPA/Crossing/Expand.lean). A single list of ternary rows
  works simultaneously for every input. The [count estimate](FLTPA/Crossing/Counts.lean)
  holds from width `2D(64+4CD)` onwards, including for nonstandard `C`.
- [Normalization](FLTPA/Crossing/Normalize.lean). Lowering precision by one unit
  permits an exponent window. The [cropping calculation](FLTPA/Crossing/Crop.lean)
  controls both the absolute error and the integer multiple.
- [The crossing implication](FLTPA/Crossing/Obstruction.lean).
  `G.to_F` turns `G(A+1,2D,C,k)` into `F(A,D,k)` above the threshold.
  `BadScales.noCrossing` proves that Theorem 6.3 implies the obstruction of
  Corollary 6.4 in every PA model.

[Code.lean](FLTPA/Crossing/Code.lean) replaces a trial by one number coding its
metadata and four tables. [TestFormula.lean](FLTPA/Crossing/TestFormula.lean)
defines actual formulas of first-order arithmetic for both tests and proves
that they agree with the model interpretation. The two nested sums use
[SumFormula.lean](FLTPA/Internal/SumFormula.lean).

In [Crossing/PA.lean](FLTPA/Crossing/PA.lean),
`Arith.provable_digit_reduction` and `Arith.provable_implication` establish
PA proofs of the reductions. The outstanding statement
`Crossing.Arith.FiniteObstruction` asks for **five standard constants**
and a PA proof of the two-list obstruction with those constants.
`Arith.provable_noCrossing_of_finite` depends on that statement.
Neither the obstruction nor the spectral plane follows from the reductions alone.

### An exact block size for §6.3

The test widths in Theorem 6.3 are powers of two. Choose a standard power of two
`b` with `4D ≤ b < 8D`. All sufficiently large test widths are then exactly
`b · 2^m`. Section 6.3, [Blocks.lean](FLTPA/Crossing/Blocks.lean) and
[BlockFormula.lean](FLTPA/Crossing/BlockFormula.lean) all use this exact division.
Under `FiniteObstruction`, PA refutes
`powerComparisonDef` at such a standard block size. The test allows arbitrary
dyadic row coefficients and at most `2^n · 2^n` rows for `n = 2^m` blocks.

[DirectSum.lean](FLTPA/Crossing/DirectSum.lean) treats the sum over words once
the four local maps are indexed by image and word. It absorbs the coefficient of
each image into its first map. The translation from the full blocked tensor
preorder of §3 to these indexed maps remains to be formalized.

### The approximation calculation in Appendix B

[Choice.lean](FLTPA/Internal/Choice.lean) gives one coded sequence of witnesses
for an arbitrary arithmetic relation on a model-finite interval. This justifies
choosing the integer multiples simultaneously in
[Precision.lean](FLTPA/Crossing/Precision.lean). Summing at most `2^a` errors
costs `a` bits of absolute precision with no loss in modular precision.

[Uncross.lean](FLTPA/Crossing/Uncross.lean) sums one local crossing replacement
over all old assignments. [Propagation.lean](FLTPA/Crossing/Propagation.lean)
checks the one-step estimate for the earlier depth-dependent precision. These lemmas
assume the old state labels, weights and bounds are supplied. They do not
construct the graph decomposition. The final contradiction between two quarter
errors modulo two and a unit difference is checked as `Near.diagonal`.

### One precision at every depth

Appendix B and [FixedPrecision.lean](FLTPA/Crossing/FixedPrecision.lean) use **one test precision**
`J(2a+C+1)` when `U = Jk`, the target precision is `aU`, the state count is at most
`2^(CU)` and `k ≥ 2h` for standard depth `h`. Both track the cumulative
exponent along a path. [Pruning.lean](FLTPA/Crossing/Pruning.lean) discards a whole
integer subtree when it is small enough or divisible by the modulus.
[Paths.lean](FLTPA/Crossing/Paths.lean) gives one list of slots, independent of
the boundary input, with at most `2^(k/2)` slots.

The exact hypothesis on the supplied plan is
[`Plan.Built`](FLTPA/Crossing/Replacement.lean). It allows one crossing
replacement or a step that passes a value through unchanged. The result covers
the error estimate for such plans. It does not prove that every patch has one.

[Exact.lean](FLTPA/Crossing/Exact.lean) combines this estimate with the
[terminal decomposition](FLTPA/Crossing/Terminal.lean), [term count](FLTPA/Crossing/TermCount.lean)
and [restoration of equality](FLTPA/Crossing/Restore.lean). Given a plan and
`Plan.Decoded` for the terminal values, `Plan.fixed_exact` obtains the exact
identity using at most `2^(2U)` terms, including two blocks of correction digits.
The construction of the plan and terminal decoder is still needed.

## Where the manuscript goes beyond the checked proof

The formalization covers the reduction in §1, parts of §6 and Appendix B,
the arithmetic input in §13.1 and the additional fourth-power descent above. **The following arguments have not been verified in this
Lean development.**

| Manuscript | Proposed argument |
|---|---|
| §§2–6 and Appendices A–E | Establish the spectral theory and prove Theorem 6.3 for internal tables at possibly nonstandard sizes. Deduce a spectral plane from the four-party comparison. |
| §§7–9 | Choose a minimal plane, control its width and derive the power height estimate using finite tests, grid smoothing and an integral contradiction. |
| §§10–12 | Compare rational lifts and use the sum bound for one fixed tensor to bound the number of primes admitting the matrix data of §12.2. This gives the proposed matrix obstruction in Theorem 12.1. |
| §§13.2–17 | Use the contact data to construct the integer matrices, rational transports and residue-field tests. |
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
