module

public import FLTPA.Decision
public import FLTPA.Bound

/-!
# The PA sentence in the height bound

The equivalence is proved for the exact predicate of the manuscript. The model
interpretation includes nonstandard exponents and the least possible height.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- No common divisor except one. -/
def primitiveDef : ArithmeticSemisentence 3 :=
  “x y z. ∀ d, (∃ i, x = d * i) → (∃ j, y = d * j) → (∃ k, z = d * k) → d = 1”

@[simp] lemma eval_primitiveDef {x y z : V} :
    primitiveDef.Evalb ![x, y, z] ↔ ∀ d : V, d ∣ x → d ∣ y → d ∣ z → d = 1 := by
  simp [primitiveDef, dvd_def]

/-- The formula checks minimality as well as the upper bound. -/
def heightDef : ArithmeticSemisentence 2 :=
  “c t. (∃ u, !powDef.val u t 2 ∧ c ≤ u) ∧
     ∀ s < t, ∀ v, !powDef.val v s 2 → ¬ c ≤ v”

@[simp] lemma eval_heightDef {c t : V} :
    heightDef.Evalb ![c, t] ↔ Height c t := by
  simp [heightDef, Height]

def heightOfSolutionDef : ArithmeticSemisentence 1 :=
  “t. ∃ x y z r, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 ≤ r ∧ !primitiveDef x y z ∧
     ∃ a b c, !powDef.val a r x ∧ !powDef.val b r y ∧ !powDef.val c r z ∧
     a + b = c ∧ !heightDef c t”

@[simp] lemma eval_heightOfSolutionDef {t : V} :
    heightOfSolutionDef.Evalb ![t] ↔ HeightOfSolution t := by
  simp [heightOfSolutionDef, HeightOfSolution]

def ProvableHeightBound : Prop :=
  ∃ b : ℕ, 𝗣𝗔 ⊢ “∀ t, !heightOfSolutionDef t → t ≤ ↑b”

lemma models_height_bound_iff (b : ℕ) :
    V↓[ℒₒᵣ] ⊧ “∀ t, !heightOfSolutionDef t → t ≤ ↑b” ↔
      ∀ t : V, HeightOfSolution t → t ≤ (b : V) := by
  simp [models_iff, numeral_eq_natCast]

theorem provableHeightBound_iff : ProvableHeightBound ↔ UniformHeightBound := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, fun V _ _ ↦ (models_height_bound_iff b).mp
      (consequence_iff'.mp (Theory.Proof.sound hb) V)⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, Arithmetic.complete.{0} _ _ fun V _ _ ↦ (models_height_bound_iff b).mpr (hb V)⟩

end FLTPA
