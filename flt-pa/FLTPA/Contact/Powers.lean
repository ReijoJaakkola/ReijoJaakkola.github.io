module

public import FLTPA.PowerLemmas

/-!
# Comparing heights with internal exponents

Every inequality uses integer powers. The lower estimate for a ceiling costs
one binary digit, so no construction of real logarithms is needed.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma pow_sum (x a b : V) : pow x (a + b) = pow x a * pow x b := by
  induction b using pa_induction
  · exact ⟨“i. ∃ u v w, !powDef.val.emb u (&a + i) &x ∧ !powDef.val.emb v &a &x ∧
       !powDef.val.emb w i &x ∧ u = v * w”, by intro i; simp⟩
  case zero => simp
  case succ i ih => rw [← add_assoc, pow_succ, ih, pow_succ, mul_assoc]

lemma pow_product (x a b : V) : pow x (a * b) = pow (pow x a) b := by
  induction b using pa_induction
  · exact ⟨“i. ∃ u v w, !powDef.val.emb u (&a * i) &x ∧ !powDef.val.emb v &a &x ∧
       !powDef.val.emb w i v ∧ u = w”, by intro i; simp⟩
  case zero => simp
  case succ i ih => rw [mul_add, mul_one, pow_sum, ih, pow_succ]

lemma pow_mono_exponent {x a b : V} (hx : 0 < x) (h : a ≤ b) : pow x a ≤ pow x b := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  rw [pow_sum]
  exact Arithmetic.le_mul_of_pos_right (pow_positive hx _)

lemma pow_dvd_of_le (x : V) {a b : V} (h : a ≤ b) : pow x a ∣ pow x b := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  rw [pow_sum]
  exact dvd_mul_right _ _

lemma pow_two_le {a b : V} : pow 2 a ≤ pow 2 b ↔ a ≤ b := by
  rw [pow_two_exp, pow_two_exp, exp_monotone_le]

namespace Height

variable {x y t s : V}

lemma le_of_upper (hx : Height x t) (hu : x ≤ pow 2 s) : t ≤ s :=
  le_of_not_gt (fun h ↦ hx.2 s h hu)

lemma mono (hx : Height x t) (hy : Height y s) (h : x ≤ y) : t ≤ s :=
  hx.le_of_upper (h.trans hy.1)

lemma lower (hx : Height x t) (hp : 0 < x) : pow 2 t ≤ x * 2 := by
  rcases zero_or_succ t with rfl | ⟨k, rfl⟩
  · rw [pow_zero]
    exact pos_iff_one_le.mp (mul_pos hp (by simp))
  · rw [pow_succ]
    exact Arithmetic.mul_le_mul_right (le_of_not_ge (hx.2 k (by simp)))

lemma product_upper (hx : Height x t) (hy : Height y s) : x * y ≤ pow 2 (t + s) := by
  rw [pow_sum]
  exact mul_le_mul hx.1 hy.1 (by simp) (by simp)

lemma power_upper (hx : Height x t) (a : V) : pow x a ≤ pow 2 (t * a) := by
  rw [pow_product]
  exact pow_mono_base hx.1 a

lemma power_lower (hx : Height x t) (hp : 0 < x) (a : V) :
    pow 2 (t * a) ≤ pow x a * pow 2 a := by
  rw [pow_product, ← pow_mul_base]
  exact pow_mono_base (hx.lower hp) _

lemma pow_compare {a b : V} (hx : Height x t) (hy : Height y s) (hp : 0 < x)
    (h : pow x a ≤ pow y b) : t * a ≤ s * b + a := by
  apply pow_two_le.mp
  rw [pow_sum]
  exact (hx.power_lower hp _).trans (Arithmetic.mul_le_mul_right (h.trans (hy.power_upper _)))

end Height

end FLTPA
