module

public import FLTPA.Cube.Division
public import Mathlib.Tactic.LinearCombination

/-!
# Congruences for the descent

Centered division by three gives the three residues. Expanding their cubes
gives the congruence modulo nine for all elements of the signed model.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Signed

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma discrete_step {a b : Signed V} (h : a < b) : a + 1 ≤ b := by
  have hh := one_le_of_pos (sub_pos.mpr h)
  linarith

lemma three_remainder (x : Signed V) :
    ∃ q, x = 3 * q ∨ x = 3 * q + 1 ∨ x = 3 * q - 1 := by
  obtain ⟨q, h₁, h₂⟩ := nearest x (b := 3) (by norm_num)
  refine ⟨q, ?_⟩
  rcases lt_trichotomy x (3 * q) with h | h | h
  · have hh := discrete_step h
    right; right
    apply le_antisymm (by linarith)
    exact le_of_not_gt (fun hl ↦ by have := discrete_step hl; linarith)
  · exact .inl h
  · have hh := discrete_step h
    right; left
    apply le_antisymm _ hh
    exact le_of_not_gt (fun hl ↦ by have := discrete_step hl; linarith)

lemma coprime_three {x : Signed V} (hx : ¬ (3 : Signed V) ∣ x) : IsCoprime 3 x := by
  obtain ⟨q, h | h | h⟩ := three_remainder x
  · exact False.elim (hx ⟨q,h⟩)
  · exact ⟨-q, 1, by rw [h]; ring⟩
  · exact ⟨q, -1, by rw [h]; ring⟩

lemma three_dvd_of_cube {x : Signed V} (h : (3 : Signed V) ∣ x ^ 3) : (3 : Signed V) ∣ x := by
  by_contra hn
  have hu := ((coprime_three hn).pow_right (n := 3)).isUnit_of_dvd h
  rcases unit_iff.mp hu with h | h <;> norm_num at h

lemma cube_mod_nine {x : Signed V} (hx : ¬ (3 : Signed V) ∣ x) :
    ∃ q, x ^ 3 = 9 * q + 1 ∨ x ^ 3 = 9 * q - 1 := by
  obtain ⟨q, h | h | h⟩ := three_remainder x
  · exact False.elim (hx ⟨q,h⟩)
  · exact ⟨3 * q ^ 3 + 3 * q ^ 2 + q, Or.inl (by rw [h]; ring)⟩
  · exact ⟨3 * q ^ 3 - 3 * q ^ 2 + q, Or.inr (by rw [h]; ring)⟩

lemma three_dvd_some {x y z : Signed V} (heq : x ^ 3 + y ^ 3 = z ^ 3) :
    (3 : Signed V) ∣ x ∨ (3 : Signed V) ∣ y ∨ (3 : Signed V) ∣ z := by
  by_contra! h
  obtain ⟨a, ha⟩ := cube_mod_nine h.1
  obtain ⟨b, hb⟩ := cube_mod_nine h.2.1
  obtain ⟨c, hc⟩ := cube_mod_nine h.2.2
  have hsmall : |9 * (a + b - c)| < |(9 : Signed V)| := by
    rw [abs_of_pos (by norm_num : (0 : Signed V) < 9), abs_lt]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
      constructor <;> linarith
  have hzero := eq_zero_of_dvd_lt (dvd_mul_right _ _) hsmall
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;> linarith

/-- The factor nine in the sum is essential. After removing it the remaining
integer equation has no extra factor of three. -/
lemma split_sum {x y z : Signed V} (heq : x ^ 3 + y ^ 3 = z ^ 3)
    (hz : (3 : Signed V) ∣ z) (hy : ¬ (3 : Signed V) ∣ y) :
    ∃ t c, x + y = 9 * t ∧ z = 3 * c ∧
      t * (27 * t ^ 2 - 9 * t * y + y ^ 2) = c ^ 3 := by
  obtain ⟨c, rfl⟩ := hz
  have hs : (3 : Signed V) ∣ x + y := by
    apply three_dvd_of_cube
    exact ⟨9 * c ^ 3 + x * y * (x + y), by linear_combination heq⟩
  obtain ⟨l, hl⟩ := hs
  have hx : x = 3 * l - y := by linarith
  subst x
  have hd : (3 : Signed V) ∣ l * y ^ 2 := by
    refine ⟨c ^ 3 - l ^ 3 + l ^ 2 * y, ?_⟩
    apply mul_left_cancel₀ (by norm_num : (9 : Signed V) ≠ 0)
    linear_combination heq
  obtain ⟨t, rfl⟩ := ((coprime_three hy).pow_right (n := 2)).dvd_of_dvd_mul_right hd
  refine ⟨t, c, by ring, rfl, ?_⟩
  apply mul_left_cancel₀ (by norm_num : (27 : Signed V) ≠ 0)
  linear_combination heq

end FLTPA.Signed
