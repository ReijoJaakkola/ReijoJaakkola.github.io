module

public import FLTPA.PowerLemmas

/-!
# Normalization in models of PA

Minimize the output base for a fixed exponent. Dividing by any common divisor greater
than one produces a smaller output, so there is no need to construct a greatest common
divisor or run a Euclidean algorithm.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- A fixed exponent has a solution with output base `z`. -/
def OutputAt (r z : V) : Prop :=
  ∃ x y : V, 0 < x ∧ 0 < y ∧ 0 < z ∧ pow x r + pow y r = pow z r

lemma outputAt_arith (r : V) : ArithPred (OutputAt r) := by
  refine ⟨“z. ∃ x y, 0 < x ∧ 0 < y ∧ 0 < z ∧
    ∃ a b c, !powDef.val.emb a &r x ∧ !powDef.val.emb b &r y ∧
      !powDef.val.emb c &r z ∧ a + b = c”, ?_⟩
  intro z
  simp [OutputAt]

/-- At the least output base a common divisor greater than one is impossible.
The primitivity argument works at any exponent. -/
lemma primitive_at_minimum {x y z r : V} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq : pow x r + pow y r = pow z r) (hmin : ∀ w, w < z → ¬ OutputAt r w) :
    ∀ d : V, d ∣ x → d ∣ y → d ∣ z → d = 1 := by
  rintro d ⟨u, rfl⟩ ⟨v, rfl⟩ ⟨w, rfl⟩
  have hd : 0 < d := pos_iff_ne_zero.mpr (left_ne_zero_of_mul hx.ne')
  have hu : 0 < u := pos_iff_ne_zero.mpr (right_ne_zero_of_mul hx.ne')
  have hv : 0 < v := pos_iff_ne_zero.mpr (right_ne_zero_of_mul hy.ne')
  have hw : 0 < w := pos_iff_ne_zero.mpr (right_ne_zero_of_mul hz.ne')
  by_contra hd1
  have hlt : w < d * w :=
    lt_mul_of_pos_of_one_lt_left hw ((pos_iff_one_le.mp hd).lt_of_ne (Ne.symm hd1))
  refine hmin w hlt ⟨u, v, hu, hv, hw, ?_⟩
  rw [pow_mul_base, pow_mul_base, pow_mul_base, ← mul_add] at heq
  exact mul_left_cancel₀ (pow_positive hd r).ne' heq

lemma primitive_output {r : V} (h : ∃ z, OutputAt r z) :
    ∃ x y z : V, 0 < x ∧ 0 < y ∧ 0 < z ∧
     (∀ d : V, d ∣ x → d ∣ y → d ∣ z → d = 1) ∧ pow x r + pow y r = pow z r := by
  obtain ⟨z, ⟨x, y, hx, hy, hz, heq⟩, hmin⟩ := pa_least (outputAt_arith r) h
  exact ⟨x, y, z, hx, hy, hz, primitive_at_minimum hx hy hz heq hmin, heq⟩

lemma solution_bounds {x y z r t : V} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hr : 0 < r) (heq : pow x r + pow y r = pow z r) (ht : Height (pow z r) t) :
    x ≤ pow 2 t ∧ y ≤ pow 2 t ∧ z ≤ pow 2 t ∧ r ≤ t := by
  have hxy : pow x r + pow y r ≤ pow 2 t := heq ▸ ht.1
  refine ⟨(le_pow_of_positive hx hr).trans ?_, (le_pow_of_positive hy hr).trans ?_,
    (le_pow_of_positive hz hr).trans ht.1, exponent_le_height (two_le_output hx hy hz heq) ht⟩
  · exact (le_add_of_nonneg_right (pow_positive hy r).le).trans hxy
  · exact (le_add_of_nonneg_left (pow_positive hx r).le).trans hxy

/-- Normalization in an arbitrary model, keeping the exponent fixed. -/
theorem normalization_in : NormalizationIn V := by
  intro x y z r hx hy hz hr heq
  obtain ⟨a, b, c, ha, hb, hc, hprim, hsol⟩ :=
    primitive_output (r := r) ⟨z, x, y, hx, hy, hz, heq⟩
  obtain ⟨t, ht⟩ := height_exists (pow c r)
  exact ⟨a, b, c, r, t, ha, hb, hc, hr, hprim, hsol, ht,
    solution_bounds ha hb hc (lt_of_lt_of_le (by norm_num) hr) hsol ht⟩

theorem normalization : Normalization := fun _ _ _ ↦ normalization_in

end FLTPA
