module

public import FLTPA.Crossing.FixedPrecision
public import FLTPA.Crossing.Terminal

/-!
# Size of the list after terminal decoding and the two corrections
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Plan

lemma linear_square {C U : V} (hu : 64 ≤ U) (hc : C+1 ≤ U) :
    (C*U+1)*(C*U+1) ≤ Exp.exp U := by
  have h₁ : 1 ≤ U := le_trans (by norm_num) hu
  have h₂ : C*U+1 ≤ U^2 := calc
    _ ≤ C*U+U := add_le_add (le_refl _) h₁
    _ = (C+1)*U := by ring
    _ ≤ U*U := Arithmetic.mul_le_mul_right hc
    _ = _ := by ring
  have h₃ : U^2 ≤ U^4 := calc
    _ ≤ U^2 * U^2 := Arithmetic.le_mul_of_pos_right (pow_pos (pos_iff_one_le.mpr h₁) _)
    _ = _ := by ring
  have hh := h₂.trans h₃
  exact (mul_le_mul hh hh (by simp) (by simp)).trans
    (by rw [show U^4 * U^4 = U^8 by ring]; exact Crossing.eighth_le hu)

lemma terminal_count {k C U : V} (hu : 64 ≤ U) (hc : C+1 ≤ U) (hk : k ≤ U) (h : ℕ) :
    slots (k/(2*(h:V))) h * (C*U+1) ≤ Exp.exp U := by
  let m := slots (k/(2*(h:V))) h
  have hh : m*m ≤ Exp.exp U := (slots_bound h k).trans (exp_monotone_le.mpr hk)
  rcases le_total m (C*U+1) with h₁|h₁
  · exact (Arithmetic.mul_le_mul_right h₁).trans (linear_square hu hc)
  · exact (Arithmetic.mul_le_mul_left h₁).trans hh

lemma restored_count {n M U : V} (hu : 64 ≤ U) (hm : M+1 ≤ U) (hn : n ≤ Exp.exp U) :
    n + 2*(M*U+1) ≤ Exp.exp (2*U) := by
  have he : 3 ≤ Exp.exp U := le_trans (le_trans (by norm_num) hu) (lt_exp U).le
  have hl : M*U+1 ≤ Exp.exp U :=
    (Arithmetic.le_mul_of_pos_left (by simp)).trans (linear_square hu hm)
  calc
    _ ≤ Exp.exp U + 2*Exp.exp U := add_le_add hn (Arithmetic.mul_le_mul_left hl)
    _ = 3*Exp.exp U := by ring
    _ ≤ Exp.exp U * Exp.exp U := Arithmetic.mul_le_mul_right he
    _ = _ := by rw [← exp_add, two_mul]

end Plan
end FLTPA.Crossing
