module

public import FLTPA.Four.Triangle
public import FLTPA.Cube.Descent

/-!
# Descent for fourth powers in models of PA

We minimize the positive hypotenuse of a solution of `x⁴ + y⁴ = z²`.
Two applications of the primitive triangle parametrization, followed by
Bézout extraction of squares, give a smaller solution. This is the classical
descent also used in Mathlib's `NumberTheory.FLT.Four` for standard integers.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Four

open Signed

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

structure Least (x y z : Signed V) : Prop where
  hx : x ≠ 0
  hy : y ≠ 0
  hz : 0 < z
  eq : x ^ 4 + y ^ 4 = z ^ 2
  least : ∀ a b c : Signed V, a ≠ 0 → b ≠ 0 → 0 < c → a ^ 4 + b ^ 4 = c ^ 2 → z ≤ c

lemma least_exists {x y z : Signed V} (hx : x ≠ 0) (hy : y ≠ 0) (hz : 0 < z)
    (he : x ^ 4 + y ^ 4 = z ^ 2) : ∃ a b c : Signed V, Least a b c := by
  let P (t : Signed V) := ∃ a b : Signed V, a ≠ 0 ∧ b ≠ 0 ∧ a ^ 4 + b ^ 4 = t ^ 2
  have hp : Formula (fun v : Vec V 1 ↦ P (inc (v 0))) := by
    unfold P
    signed_formula
  obtain ⟨c, hc, ⟨a, b, ha, hb, hab⟩, hmin⟩ := positive_min hp ⟨z, hz, x, y, hx, hy, he⟩
  exact ⟨a, b, c, ha, hb, hc, hab, fun i j k hi hj hk h ↦ hmin k hk ⟨i, j, hi, hj, h⟩⟩

namespace Least

variable {x y z : Signed V} (h : Least x y z)

include h

lemma swap : Least y x z :=
  ⟨h.hy, h.hx, h.hz, by rw [add_comm]; exact h.eq, h.least⟩

lemma coprime : IsCoprime x y := by
  apply bezout.coprime h.hx
  rintro d ⟨a, rfl⟩ ⟨b, rfl⟩
  have hd := left_ne_zero_of_mul h.hx
  have hd' := sq_pos_of_ne_zero hd
  have hdiv : (d ^ 2)^2 ∣ z ^ 2 := by
    rw [← h.eq]
    exact ⟨a ^ 4 + b ^ 4, by ring⟩
  obtain ⟨c, rfl⟩ := dvd_of_square hd'.ne' hdiv
  have hc : 0 < c := pos_of_mul_pos_right h.hz hd'.le
  have he : a ^ 4 + b ^ 4 = c ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hd)
    linear_combination h.eq
  have hle := h.least a b c (right_ne_zero_of_mul h.hx) (right_ne_zero_of_mul h.hy) hc he
  have hh : d ^ 2 ≤ 1 := le_of_mul_le_mul_right (by simpa using hle) hc
  have hu : 1 ≤ d ^ 2 := one_le_of_pos hd'
  exact unit_iff.mpr (_root_.sq_eq_one_iff.mp (le_antisymm hh hu))

lemma orient : ∃ a b : Signed V, Least a b z ∧ ¬ (2 : Signed V) ∣ a := by
  by_cases hx : (2 : Signed V) ∣ x
  · refine ⟨y, x, h.swap, ?_⟩
    intro hy
    rcases unit_iff.mp (h.coprime.isUnit_of_dvd' hx hy) with hh | hh <;> norm_num at hh
  · exact ⟨x, y, h, hx⟩

end Least

lemma two_triangles {x y z : Signed V} (h : Least x y z) (hx : ¬ (2 : Signed V) ∣ x) :
    ∃ m n p q t : Signed V, 0 < m ∧ 0 < n ∧ 0 < p ∧ 0 < q ∧
      IsCoprime m (p*q) ∧ IsCoprime p q ∧ m = p ^ 2 + q ^ 2 ∧ z = m ^ 2 + n ^ 2 ∧
      m * (p*q) = t ^ 2 := by
  have he : (x^2)^2 + (y^2)^2 = z^2 := by linear_combination h.eq
  have hy2 := even_other (square_odd hx) he
  have hy : (2 : Signed V) ∣ y := by
    by_contra hn
    exact square_odd hn hy2
  obtain ⟨t, ht⟩ := hy
  obtain ⟨v, hv⟩ := hy2
  have hvp : 0 < v := pos_of_mul_pos_right (hv ▸ sq_pos_of_ne_zero h.hy) (by norm_num)
  have hc : IsCoprime (x ^ 2) v :=
    Cube.coprime_dvd (h.coprime.pow_left.pow_right (n := 2)) (dvd_refl _)
      ⟨2, by rw [hv, mul_comm]⟩
  rw [hv] at he
  obtain ⟨m, n, hm, hn, hmn, hz, hx', hv'⟩ := triangle (square_odd hx) hvp h.hz hc he
  have hpy : x ^ 2 + n ^ 2 = m ^ 2 := by rw [hx']; ring
  obtain ⟨w, hw⟩ := even_other hx hpy
  have hwp : 0 < w := pos_of_mul_pos_right (hw ▸ hn) (by norm_num)
  have hwc : IsCoprime x w := by
    apply Cube.coprime_dvd (h.coprime.pow_right (n := 2)) (dvd_refl _)
    exact ⟨4*m, by rw [hv, hv', hw]; ring⟩
  rw [hw] at hpy
  obtain ⟨p, q, hp, hq, hpq, hm', _, hw'⟩ := triangle hx hwp hm hwc hpy
  have hmpq : IsCoprime m (p*q) :=
    Cube.coprime_dvd hmn (dvd_refl _) ⟨2, by rw [hw, hw', mul_comm]⟩
  refine ⟨m, n, p, q, t, hm, hn, hp, hq, hmpq, hpq, hm', hz, ?_⟩
  rw [ht, hv', hw, hw'] at hv
  linarith

theorem no_least {x y z : Signed V} (h : Least x y z) : False := by
  obtain ⟨a, b, hab, ha⟩ := h.orient
  obtain ⟨m, n, p, q, t, hm, hn, hp, hq, hmpq, hpq, he, hz, ht⟩ := two_triangles hab ha
  obtain ⟨u, hu, mu⟩ := square_of_coprime hm hmpq ht
  obtain ⟨hm₁, hm₂⟩ := IsCoprime.mul_right_iff.mp hmpq
  obtain ⟨v, hv, pv⟩ := square_of_coprime hp (hm₁.symm.mul_right hpq) (c := t)
    (by rw [← ht]; ring)
  obtain ⟨w, hw, qw⟩ := square_of_coprime hq (hm₂.symm.mul_right hpq.symm) (c := t)
    (by rw [← ht]; ring)
  have hsmall : v ^ 4 + w ^ 4 = u ^ 2 := by rw [← mu, he, pv, qw]; ring
  have hle := h.least v w u hv.ne' hw.ne' hu hsmall
  have hu1 := one_le_of_pos hu
  have hm1 := one_le_of_pos hm
  have hum : u ≤ m := by rw [mu]; nlinarith
  have hmz : m < z := by rw [hz]; nlinarith [sq_pos_of_pos hn]
  exact not_lt_of_ge hle (hum.trans_lt hmz)

theorem no_sum_fourth {x y z : Signed V} (hx : x ≠ 0) (hy : y ≠ 0) (hz : 0 < z) :
    x ^ 4 + y ^ 4 ≠ z ^ 2 := by
  intro he
  obtain ⟨_, _, _, h⟩ := least_exists hx hy hz he
  exact no_least h

theorem no_sum_fourth_model {x y z : V} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x ^ 4 + y ^ 4 ≠ z ^ 2 := by
  intro he
  apply no_sum_fourth (inc_pos.mpr hx).ne' (inc_pos.mpr hy).ne' (inc_pos.mpr hz)
  simpa only [map_add, map_pow] using congrArg inc he

theorem no_fourth_model {x y z : V} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x ^ 4 + y ^ 4 ≠ z ^ 4 := by
  intro h
  exact no_sum_fourth_model hx hy (sq_pos_of_pos hz) (by rwa [← pow_mul])

end FLTPA.Four

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

def fltFour : ArithmeticSentence :=
  “∀ x y z, 0 < x → 0 < y → 0 < z →
     ∀ a b c, !powDef.val a 4 x → !powDef.val b 4 y → !powDef.val c 4 z → a + b ≠ c”

theorem provable_fltFour : 𝗣𝗔 ⊢ fltFour := by
  refine Arithmetic.complete.{0} _ _ (fun V _ _ ↦ ?_)
  have hf (x : V) : pow x 4 = x ^ 4 := by simpa using pow_standard_exponent x 4
  simp [fltFour, models_iff, hf]
  rintro x y z hx hy hz a b c rfl rfl rfl
  exact Four.no_fourth_model hx hy hz

end FLTPA
