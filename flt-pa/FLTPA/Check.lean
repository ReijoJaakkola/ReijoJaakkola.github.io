module

public import FLTPA
import Lean.Util.CollectAxioms

@[expose] public section

/-!
# Axiom check

Not part of the library.  Build it with

```
lake env lean FLTPA/Check.lean
```

Every theorem below must report only Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).  In particular `sorryAx` must not appear:
its presence would mean something was left unproved.
-/

-- adequacy: the sentence `flt` says Fermat's Last Theorem on the standard model
#print axioms FLTPA.nat_models_flt_iff

-- exponentiation is pinned by its recursion equations in every model of `𝗜𝚺₁`
#print axioms FLTPA.pow_zero
#print axioms FLTPA.pow_succ
#print axioms FLTPA.eval_powDef
#print axioms FLTPA.pow_natCast

-- the height is functional, so `UniformHeightBound` is not a restatement of the conclusion
#print axioms FLTPA.Height.unique

-- the bridge from the note's syntactic Theorem 1.3 to the semantic form used here
#print axioms FLTPA.standard_of_provable_bound

-- unconditional: a proof either way settles Fermat's Last Theorem itself
#print axioms FLTPA.fermatLastTheorem_of_provable
#print axioms FLTPA.not_fermatLastTheorem_of_provable_not

-- the conditional main results
#print axioms FLTPA.decides_of_uniformBound
#print axioms FLTPA.decides_of_uniformBound_of_cube
#print axioms FLTPA.provable_of_uniformBound_of_cube

-- PA induction and normalization
#print axioms FLTPA.pa_least
#print axioms FLTPA.normalization

-- The exact formula and countable compactness, with a distinguished point
#print axioms FLTPA.eval_heightOfSolutionDef
#print axioms FLTPA.Pointed.countable_realization
#print axioms FLTPA.provableHeightBound_iff_obstruction

-- Signed arithmetic, the descent and the resulting PA proof for exponent three
#print axioms FLTPA.Signed.positive_min
#print axioms FLTPA.Cube.Bezout.extract
#print axioms FLTPA.Eis.bezout
#print axioms FLTPA.Eis.extract_parameters
#print axioms FLTPA.Signed.no_signed_cube
#print axioms FLTPA.exponent_three
#print axioms FLTPA.provable_fltThree

-- The only mathematical hypothesis of the decision theorem is now HeightObstruction
#print axioms FLTPA.decides_of_height_obstruction
#print axioms FLTPA.decides_of_provable_height_bound
#print axioms FLTPA.provable_of_height_obstruction


-- The arithmetic input to §13.1 and the optional reduction to polynomial bounds
#print axioms FLTPA.LargeSolution.pairwise_coprime
#print axioms FLTPA.Profile.exists_of_four
#print axioms FLTPA.ContactTriple.scaled_divisibility
#print axioms FLTPA.ContactTriple.gain
#print axioms FLTPA.Profile.six
#print axioms FLTPA.Profile.six_required
#print axioms FLTPA.Contact.bound_iff_excluded
#print axioms FLTPA.Contact.decides_of_six_bounds


-- The fourth-power descent and the remaining five polynomial bounds
#print axioms FLTPA.Four.no_sum_fourth_model
#print axioms FLTPA.provable_fltFour
#print axioms FLTPA.Contact.bound_four
#print axioms FLTPA.Contact.decides_of_five_bounds

-- Internal arithmetic and the conditional crossing argument in §6
#print axioms FLTPA.Internal.zsum_comm
#print axioms FLTPA.Crossing.digit_count
#print axioms FLTPA.Crossing.block_budget
#print axioms FLTPA.Crossing.Trial.expandRows_value
#print axioms FLTPA.Crossing.normalize
#print axioms FLTPA.Crossing.F.mono
#print axioms FLTPA.Crossing.G.to_F
#print axioms FLTPA.Crossing.BadScales.noCrossing

-- A single code for each trial, its formulas and the derivations in PA
#print axioms FLTPA.Crossing.coded_iff
#print axioms FLTPA.Internal.eval_zsumDef
#print axioms FLTPA.Crossing.Arith.eval_ternary
#print axioms FLTPA.Crossing.Arith.eval_integer
#print axioms FLTPA.Crossing.Arith.provable_digit_reduction
#print axioms FLTPA.Crossing.Arith.provable_implication
#print axioms FLTPA.Crossing.Arith.provable_noCrossing_of_finite

-- The dyadic block choice avoids leftover widths
#print axioms FLTPA.Crossing.BadScales.exact_blocks
#print axioms FLTPA.Crossing.Arith.provable_exact_blocks
#print axioms FLTPA.Crossing.Arith.provable_noncomparison_of_finite

-- Absorption of coefficients in the direct sum
#print axioms FLTPA.Crossing.Trial.weight_value
#print axioms FLTPA.Crossing.BadScales.reject_direct

-- Internal choice and the error propagation in Appendix B
#print axioms FLTPA.Internal.choose_table
#print axioms FLTPA.Crossing.Near.sum
#print axioms FLTPA.Crossing.Near.diagonal
#print axioms FLTPA.Crossing.Trial.uncross
#print axioms FLTPA.Crossing.Trial.patch_step

-- Fixed precision and the common list of terminal paths
#print axioms FLTPA.Crossing.Plan.valid_run
#print axioms FLTPA.Crossing.Plan.route_cases
#print axioms FLTPA.Crossing.Plan.flatten
#print axioms FLTPA.Crossing.Plan.slots_bound
#print axioms FLTPA.Crossing.Plan.fixed_precision

-- Terminal decoding, lists of the stated size and exact restoration
#print axioms FLTPA.Crossing.Restore.equality
#print axioms FLTPA.Crossing.Plan.Decoded.value
#print axioms FLTPA.Crossing.Plan.restored_count
#print axioms FLTPA.Crossing.Plan.fixed_exact

-- Check every declaration in the project namespace, including intermediate results.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (n, _) in env.constants do
    if (`FLTPA).isPrefixOf n then
      count := count + 1
      for ax in ← collectAxioms n do
        unless allowed.contains ax do
          throwError "{n} depends on an unexpected axiom {ax}"
  if count == 0 then throwError "No FLTPA declarations found"
  logInfo m!"Checked {count} FLTPA declarations"
