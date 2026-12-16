module

public import FLTPA.Main
public import FLTPA.Normalize
public import FLTPA.HeightCompactness

/-!
# Reduction to a countable model with a distinguished solution

The data in `LargeSolution` match the opening of the height argument. The fields
`high` and `tight` play different roles. Minimality is a statement of arithmetic.
Being above all standard numerals is external and must never be used as an
induction predicate in the model.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

structure LargeSolution (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  x : V
  y : V
  z : V
  r : V
  t : V
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z
  hr : 4 ≤ r
  primitive : ∀ d : V, d ∣ x → d ∣ y → d ∣ z → d = 1
  equation : pow x r + pow y r = pow z r
  tight : Height (pow z r) t
  high : Nonstandard t

namespace LargeSolution

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (s : LargeSolution V)

lemma height_of_solution : HeightOfSolution s.t :=
  ⟨s.x, s.y, s.z, s.r, s.hx, s.hy, s.hz, s.hr, s.primitive, s.equation, s.tight⟩

lemma bounds :
    s.x ≤ pow 2 s.t ∧ s.y ≤ pow 2 s.t ∧ s.z ≤ pow 2 s.t ∧ s.r ≤ s.t :=
  solution_bounds s.hx s.hy s.hz (lt_of_lt_of_le (by norm_num) s.hr) s.equation s.tight

lemma above_power (n : ℕ) : ((2 ^ n : ℕ) : V) < pow s.z s.r := by
  rw [← pow_two_natCast]
  exact lt_of_not_ge (s.tight.2 n (s.high n))

end LargeSolution

/-- The nonstandard model goal of the height argument. -/
def HeightObstruction : Prop :=
  ∀ (V : Type) [Countable V] [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔], LargeSolution V → False

theorem obstruction_iff_noLargeHeights : HeightObstruction ↔ NoLargeHeights := by
  constructor
  · rintro h V _ _ _ t ⟨x, y, z, r, hx, hy, hz, hr, hp, he, ht⟩ hl
    exact h V ⟨x, y, z, r, t, hx, hy, hz, hr, hp, he, ht, hl⟩
  · intro h V _ _ _ s
    exact h V s.t s.height_of_solution s.high

/-- Equivalence with the syntactic height theorem, including the direction requiring
compactness. -/
theorem provableHeightBound_iff_obstruction : ProvableHeightBound ↔ HeightObstruction :=
  provableHeightBound_iff_noLargeHeights.trans obstruction_iff_noLargeHeights.symm

theorem decides_of_height_and_cube (hb : HeightObstruction) (h3 : ExponentThree) :
    (𝗣𝗔 ⊢ flt) ∨ (𝗣𝗔 ⊢ ∼flt) :=
  decides_of_uniformBound h3 normalization
    (uniformHeightBound_iff.mpr (obstruction_iff_noLargeHeights.mp hb))

theorem provable_of_height_and_cube (hb : HeightObstruction) (h3 : ExponentThree)
    (hW : FermatLastTheorem) : 𝗣𝗔 ⊢ flt :=
  (decides_of_height_and_cube hb h3).resolve_right
    (fun h ↦ not_fermatLastTheorem_of_provable_not h hW)

end FLTPA
