module

public import FLTPA.Induction

/-!
# Internal arithmetic of the height

The exponent ranges over the model. In particular `pow_two_exp` identifies the defined
power function with Foundation's exponential even for a nonstandard exponent.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma pow_mul_base (a b r : V) : pow (a * b) r = pow a r * pow b r := by
  induction r using pa_induction
  · exact ⟨“i. ∃ x y z, !powDef.val.emb x i &a ∧ !powDef.val.emb y i &b ∧
       !powDef.val.emb z i (&a * &b) ∧ z = x * y”, by intro i; simp⟩
  case zero => simp
  case succ i ih => rw [pow_succ, ih, pow_succ, pow_succ]; ring

lemma pow_two_exp (r : V) : pow 2 r = Exp.exp r := by
  induction r using pa_induction
  · exact ⟨“i. ∃ x, !powDef.val.emb x i 2 ∧ !exponentialDef.val.emb i x”,
      by intro i; simp [exponential_graph]⟩
  case zero => simp
  case succ i ih => rw [pow_succ, ih, exp_succ, mul_comm]

lemma pow_positive {a : V} (ha : 0 < a) (r : V) : 0 < pow a r := by
  induction r using pa_induction
  · exact ⟨“i. ∃ x, !powDef.val.emb x i &a ∧ 0 < x”, by intro i; simp⟩
  case zero => simp
  case succ i ih => rw [pow_succ]; exact mul_pos ih ha

lemma pow_mono_base {a b : V} (hab : a ≤ b) (r : V) : pow a r ≤ pow b r := by
  induction r using pa_induction
  · exact ⟨“i. ∃ x y, !powDef.val.emb x i &a ∧ !powDef.val.emb y i &b ∧ x ≤ y”, by intro i; simp⟩
  case zero => simp
  case succ i ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih hab (by simp) (by simp)

@[simp] lemma pow_one_base (r : V) : pow 1 r = 1 := by
  induction r using pa_induction
  · exact ⟨“i. !powDef.val.emb 1 i 1”, by intro i; simp [eq_comm]⟩
  case zero => simp
  case succ i ih => simp [ih]

lemma le_pow_of_positive {a r : V} (ha : 0 < a) (hr : 0 < r) : a ≤ pow a r := by
  obtain ⟨k, rfl⟩ := eq_succ_of_pos hr
  rw [pow_succ]
  exact Arithmetic.le_mul_of_pos_left (pow_positive ha k)

lemma height_exists (c : V) : ∃ t, Height c t := by
  refine pa_least (P := fun t ↦ c ≤ pow 2 t) ?_ ⟨c, ?_⟩
  · exact ⟨“t. ∃ x, !powDef.val.emb x t 2 ∧ &c ≤ x”, by intro t; simp⟩
  · rw [pow_two_exp]
    exact (lt_exp c).le

lemma exponent_le_height {z r t : V} (hz : 2 ≤ z) (ht : Height (pow z r) t) :
    r ≤ t := by
  have h := (pow_mono_base hz r).trans ht.1
  rwa [pow_two_exp, pow_two_exp, exp_monotone_le] at h

lemma two_le_output {x y z r : V} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq : pow x r + pow y r = pow z r) : 2 ≤ z := by
  refine one_lt_iff_two_le.mp ((pos_iff_one_le.mp hz).lt_of_ne ?_)
  rintro rfl
  have hlt : 1 < pow x r + pow y r :=
    (pos_iff_one_le.mp (pow_positive hx r)).trans_lt (lt_add_of_pos_right _ (pow_positive hy r))
  rw [heq, pow_one_base] at hlt
  exact (Arithmetic.lt_irrefl _) hlt

end FLTPA
