module

public import FLTPA.Reduction
public import FLTPA.Cube.Descent

/-!
# What remains of the proposed PA proof

The exponent-three theorem and normalization are unconditional. To obtain the
decision theorem it now suffices to rule out `LargeSolution` in a countable
model of PA. This file does not establish that height obstruction.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- The arithmetic sentence for the exponent-three case, using the same graph as `flt`. -/
def fltThree : ArithmeticSentence :=
  “∀ x y z, 0 < x → 0 < y → 0 < z →
     ∀ a b c, !powDef.val a 3 x → !powDef.val b 3 y → !powDef.val c 3 z → a + b ≠ c”

theorem models_fltThree_iff (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    V↓[ℒₒᵣ] ⊧ fltThree ↔ ExponentThreeIn V := by
  simp [fltThree, models_iff, ExponentThreeIn]
  constructor
  · intro h x y z hx hy hz
    exact h x y z hx hy hz _ _ _ rfl rfl rfl
  · rintro h x y z hx hy hz a b c rfl rfl rfl
    exact h x y z hx hy hz

/-- An unconditional PA provability statement, limited to exponent three. -/
theorem provable_fltThree : 𝗣𝗔 ⊢ fltThree :=
  Arithmetic.complete.{0} _ _ fun V _ _ ↦ (models_fltThree_iff V).mpr exponent_three_in

/-- Conditional decision, without assuming the truth of FLT. -/
theorem decides_of_height_obstruction (h : HeightObstruction) :
    (𝗣𝗔 ⊢ flt) ∨ (𝗣𝗔 ⊢ ∼flt) :=
  decides_of_height_and_cube h exponent_three

/-- The syntactic formulation of the same conditional result. -/
theorem decides_of_provable_height_bound (h : ProvableHeightBound) :
    (𝗣𝗔 ⊢ flt) ∨ (𝗣𝗔 ⊢ ∼flt) :=
  decides_of_height_obstruction (provableHeightBound_iff_obstruction.mp h)

/-- The external theorem about the natural numbers selects the positive disjunct. -/
theorem provable_of_height_obstruction (h : HeightObstruction) (hW : FermatLastTheorem) :
    𝗣𝗔 ⊢ flt :=
  provable_of_height_and_cube h exponent_three hW

end FLTPA
