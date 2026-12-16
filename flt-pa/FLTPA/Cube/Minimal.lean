module

public import FLTPA.Cube.Three

/-!
# A minimal signed solution

Squaring the product allows minimization via a polynomial equation. A common
nonunit would produce a solution of smaller measure. Bézout then upgrades this to
pairwise coprimality without using prime factorization.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Signed

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Least *squared* product, so neither the signs nor the order of the three
variables affect the measure. -/
structure Minimal (x y z : Signed V) : Prop where
  nz : x * y * z ≠ 0
  eq : x ^ 3 + y ^ 3 = z ^ 3
  least : ∀ a b c : Signed V, a * b * c ≠ 0 → a ^ 3 + b ^ 3 = c ^ 3 →
    (x * y * z) ^ 2 ≤ (a * b * c) ^ 2

lemma minimal_exists {x y z : Signed V} (hne : x * y * z ≠ 0)
    (he : x ^ 3 + y ^ 3 = z ^ 3) : ∃ a b c : Signed V, Minimal a b c := by
  let P (t : Signed V) := ∃ a b c : Signed V, a ^ 3 + b ^ 3 = c ^ 3 ∧ t = (a*b*c) ^ 2
  have hp : Formula (fun v : Vec V 1 ↦ P (inc (v 0))) := by
    unfold P
    signed_formula
  obtain ⟨t, ht, ⟨a, b, c, heq, rfl⟩, hmin⟩ :=
    positive_min hp ⟨(x * y * z) ^ 2, sq_pos_of_ne_zero hne, x, y, z, he, rfl⟩
  refine ⟨a, b, c, ?_, heq, fun u v w hn hu ↦ ?_⟩
  · exact fun hz ↦ by simp [hz] at ht
  · exact hmin _ (sq_pos_of_ne_zero hn) ⟨u, v, w, hu, rfl⟩

namespace Minimal

variable {x y z : Signed V} (h : Minimal x y z)

include h

lemma hx : x ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h.nz)
lemma hy : y ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h.nz)
lemma hz : z ≠ 0 := right_ne_zero_of_mul h.nz

lemma rotate : Minimal y (-z) (-x) := by
  have hprod : y * (-z) * (-x) = x * y * z := by ring
  exact ⟨by rw [hprod]; exact h.nz, by linarith [h.eq], by rw [hprod]; exact h.least⟩

lemma primitive (d : Signed V) (dx : d ∣ x) (dy : d ∣ y) (dz : d ∣ z) : IsUnit d := by
  obtain ⟨a, rfl⟩ := dx
  obtain ⟨b, rfl⟩ := dy
  obtain ⟨c, rfl⟩ := dz
  have hd := left_ne_zero_of_mul h.hx
  have hprod : d*a * (d*b) * (d*c) = d ^ 3 * (a*b*c) := by ring
  have hn := h.nz
  rw [hprod] at hn
  have hn' := right_ne_zero_of_mul hn
  have he : a ^ 3 + b ^ 3 = c ^ 3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hd)
    simpa only [mul_pow, mul_add] using h.eq
  have hle := h.least a b c hn' he
  rw [hprod] at hle
  by_contra hu
  have hl : 1 < |d| :=
    (one_le_abs hd).lt_of_ne (fun he ↦ hu (unit_iff.mpr ((abs_eq (by norm_num)).mp he.symm)))
  apply not_lt_of_ge hle
  rw [_root_.sq_lt_sq, abs_mul (d ^ 3), abs_pow]
  exact lt_mul_of_one_lt_left (abs_pos.mpr hn') (one_lt_pow₀ hl (by decide))

lemma coprime : IsCoprime x y := by
  apply bezout.coprime h.hx
  intro d dx dy
  have hd : d ≠ 0 := by
    rintro rfl
    exact h.hx (zero_dvd_iff.mp dx)
  have hc : IsCoprime d z := by
    apply bezout.coprime hd
    exact fun e ed ez ↦ h.primitive e (ed.trans dx) (ed.trans dy) ez
  exact hc.pow_right.isUnit_of_dvd (show d ∣ z ^ 3 by
    rw [← h.eq]
    exact dvd_add (dvd_pow dx (by decide)) (dvd_pow dy (by decide)))

end Minimal

lemma orient {x y z : Signed V} (h : Minimal x y z) :
    ∃ a b c : Signed V, Minimal a b c ∧ (3 : Signed V) ∣ c := by
  rcases three_dvd_some h.eq with hx | hy | hz
  · exact ⟨_, _, _, h.rotate, dvd_neg.mpr hx⟩
  · exact ⟨_, _, _, h.rotate.rotate, dvd_neg.mpr hy⟩
  · exact ⟨_, _, _, h, hz⟩

lemma Minimal.prepare {x y z : Signed V} (h : Minimal x y z) (hz : (3 : Signed V) ∣ z) :
    ∃ t c, t ≠ 0 ∧ x + y = 9 * t ∧ z = 3 * c ∧ IsCoprime (3 * t) y ∧
      t * (27 * t ^ 2 - 9 * t * y + y ^ 2) = c ^ 3 := by
  have hy : ¬ (3 : Signed V) ∣ y := by
    intro hy
    have hu := h.rotate.coprime.isUnit_of_dvd' hy (dvd_neg.mpr hz)
    rcases unit_iff.mp hu with he | he <;> norm_num at he
  obtain ⟨t, c, ht, hc, heq⟩ := split_sum h.eq hz hy
  have hn : t ≠ 0 := by
    rintro rfl
    have : c = 0 := by simpa using heq.symm
    exact h.hz (by simp [hc, this])
  have hs : IsCoprime (9 * t) y := by
    rw [← ht]
    simpa using h.coprime.add_mul_left_left 1
  exact ⟨t, c, hn, ht, hc, Cube.coprime_dvd hs ⟨3, by ring⟩ (dvd_refl _), heq⟩

end FLTPA.Signed
