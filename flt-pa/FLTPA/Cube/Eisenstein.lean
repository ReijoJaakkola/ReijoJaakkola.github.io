module

public import FLTPA.Cube.Division
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Eisenstein arithmetic inside a model

Use Mathlib's quadratic algebra with `ω² = -1 - ω`. Rounding a quotient is done
with signed division in the model. The remainder estimate and a definable least
positive norm yield exactly the Bézout property used for cube extraction.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- Eisenstein integers over the signed part of a PA model. -/
abbrev Eis (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] :=
  QuadraticAlgebra (Signed V) (-1) (-1)

namespace Eis

open QuadraticAlgebra
open scoped QuadraticAlgebra

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma norm_formula (z : Eis V) : norm z = z.re ^ 2 - z.re * z.im + z.im ^ 2 := by
  rw [norm_def]
  ring

lemma norm_positive {z : Eis V} (hz : z ≠ 0) : 0 < norm z := by
  rw [norm_formula]
  by_contra! h
  have ha := sq_nonneg (z.re - z.im)
  apply hz
  ext
  · have hh : z.re ^ 2 = 0 := by nlinarith [sq_nonneg z.im, sq_nonneg z.re]
    simpa using hh
  · have hh : z.im ^ 2 = 0 := by nlinarith [sq_nonneg z.im, sq_nonneg z.re]
    simpa using hh

lemma norm_nonneg (z : Eis V) : 0 ≤ norm z := by
  by_cases h : z = 0
  · simp [h]
  · exact (norm_positive h).le

instance : IsDomain (Eis V) := by
  have : NoZeroDivisors (Eis V) := by
    constructor
    intro x y h
    by_contra! hn
    have hh := mul_pos (norm_positive hn.1) (norm_positive hn.2)
    rw [← map_mul, h, norm_zero] at hh
    exact (_root_.lt_irrefl _) hh
  exact NoZeroDivisors.to_isDomain _

lemma rounding_bound (z : Eis V) {b : Signed V} (hb : 0 < b)
    (hx : -b ≤ 2 * z.re ∧ 2 * z.re ≤ b) (hy : -b ≤ 2 * z.im ∧ 2 * z.im ≤ b) :
    norm z < b ^ 2 := by
  rw [norm_formula]
  have hr := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)
  have hi := mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hy.1)
  nlinarith [sq_nonneg (z.re + z.im), sq_pos_of_pos hb]

lemma division (x : Eis V) {y : Eis V} (hy : y ≠ 0) :
    ∃ q, norm (x - q * y) < norm y := by
  have hb := norm_positive hy
  obtain ⟨u, hu⟩ := Signed.nearest (x * star y).re hb
  obtain ⟨v, hv⟩ := Signed.nearest (x * star y).im hb
  let q : Eis V := ⟨u,v⟩
  have he : (x - q * y) * star y =
      x * star y - algebraMap (Signed V) (Eis V) (norm y) * q := by
    rw [algebraMap_norm_eq_mul_star]
    ring
  refine ⟨q, ?_⟩
  have hl : norm ((x - q * y) * star y) < norm y ^ 2 := by
    rw [he]
    apply rounding_bound _ hb
    · simpa [q] using hu
    · simpa [q] using hv
  rw [map_mul, norm_star, sq] at hl
  exact lt_of_mul_lt_mul_right hl hb.le

lemma exists_coords {P : Eis V → Prop} : (∃ z, P z) ↔ ∃ x y, P ⟨x,y⟩ :=
  ⟨fun ⟨⟨x,y⟩, h⟩ ↦ ⟨x,y,h⟩, fun ⟨x,y,h⟩ ↦ ⟨⟨x,y⟩,h⟩⟩

lemma norm_combinations (a b : Eis V) :
    Signed.Formula (fun w : Signed.Vec V 1 ↦
      ∃ u v : Eis V, Signed.inc (w 0) = norm (u * a + v * b)) := by
  simp only [exists_coords, norm_formula, re_add, re_mul, im_add, im_mul]
  signed_formula

/-- Minimize the norm of a nonzero combination. Both coefficients are internal
Eisenstein integers, each represented by two differences of model elements. -/
lemma bezout : Cube.Bezout (Eis V) := by
  intro a b ha
  let P (t : Signed V) : Prop := ∃ u v : Eis V, t = norm (u * a + v * b)
  have he : ∃ t, 0 < t ∧ P t := ⟨norm a, norm_positive ha, 1, 0, by simp⟩
  obtain ⟨t, ht, ⟨u, v, rfl⟩, hmin⟩ := Signed.positive_min (P := P) (norm_combinations a b) he
  let d := u * a + v * b
  have hd : d ≠ 0 := by
    change 0 < norm d at ht
    rintro h
    simp [h] at ht
  have hdiv (x : Eis V) (hx : ∃ i j, x = i * a + j * b) : d ∣ x := by
    obtain ⟨q, hq⟩ := division x hd
    by_cases hr : x - q * d = 0
    · exact ⟨q, by rw [mul_comm]; exact sub_eq_zero.mp hr⟩
    obtain ⟨i, j, hx⟩ := hx
    refine False.elim (not_lt_of_ge (hmin _ (norm_positive hr) ?_) hq)
    exact ⟨i - q * u, j - q * v, by rw [hx]; congr 1; dsimp [d]; ring⟩
  exact ⟨d, hdiv a ⟨1,0,by ring⟩, hdiv b ⟨0,1,by ring⟩, u, v, rfl⟩

end Eis

end FLTPA
