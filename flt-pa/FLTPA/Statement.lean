module

public import FLTPA.Pow
public import Mathlib.NumberTheory.FLT.Basic

/-!
# The statement

`flt` is the sentence on the note's title page,

  `∀ x y z r ((xyz > 0 ∧ r ≥ 3) → xʳ + yʳ ≠ zʳ)`,

in the language of arithmetic, with `powDef` abbreviating exponentiation.

`nat_models_flt_iff` is the adequacy lemma: on the standard model `flt` says exactly what
Mathlib's `FermatLastTheorem` says.  Without it a mis-encoded sentence would be invisible.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- Fermat's Last Theorem as a sentence of the language of arithmetic. -/
def flt : ArithmeticSentence :=
  “∀ x y z r, 0 < x → 0 < y → 0 < z → 3 ≤ r →
     ∀ a b c, !powDef.val a r x → !powDef.val b r y → !powDef.val c r z → a + b ≠ c”

/-- A model carries a Fermat solution: the negation of `flt`, read in the model. -/
def HasSolution (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∃ x y z r : V, 0 < x ∧ 0 < y ∧ 0 < z ∧ 3 ≤ r ∧ pow x r + pow y r = pow z r

lemma models_flt_iff (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    V↓[ℒₒᵣ] ⊧ flt ↔ ¬ HasSolution V := by
  simp [flt, HasSolution, models_iff]
  constructor
  · intro h x hx y hy z hz r hr
    exact h x y z r hx hy hz hr _ _ _ rfl rfl rfl
  · intro h x y z r hx hy hz hr a b c ha hb hc
    subst ha; subst hb; subst hc
    exact h x hx y hy z hz r hr

lemma hasSolution_nat_iff : HasSolution ℕ ↔ ¬ FermatLastTheorem := by
  constructor
  · rintro ⟨x, y, z, r, hx, hy, hz, hr, h⟩ hFLT
    simp only [pow_nat] at h
    rw [Arithmetic.le_def] at hr
    exact hFLT r (by omega) x y z hx.ne' hy.ne' hz.ne' h
  · intro h
    by_contra hns
    exact h fun r hr x y z hx hy hz heq ↦
      hns ⟨x, y, z, r, Nat.pos_of_ne_zero hx, Nat.pos_of_ne_zero hy, Nat.pos_of_ne_zero hz,
        Arithmetic.le_def.mpr (by omega), by simpa using heq⟩

/-- **Adequacy.**  On the standard model the sentence says exactly Fermat's Last Theorem. -/
theorem nat_models_flt_iff : ℕ↓[ℒₒᵣ] ⊧ flt ↔ FermatLastTheorem := by
  rw [models_flt_iff, hasSolution_nat_iff, not_not]

end FLTPA
