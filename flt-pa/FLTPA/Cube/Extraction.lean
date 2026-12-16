module

public import FLTPA.Cube.Eisenstein
public import FLTPA.Cube.Three

/-!
# Extraction of a cube in the Eisenstein ring

Taking the imaginary part yields the three coprime factors for scalar descent.
The unit is fixed by congruences, using the norm to show it is real.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

namespace Eis

open QuadraticAlgebra
open scoped QuadraticAlgebra

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma cube_im (a : Eis V) : (a ^ 3).im = 3 * a.re * a.im * (a.re - a.im) := by
  simp only [_root_.pow_three, im_mul, re_mul]
  ring

lemma cube_im_three (a : Eis V) : (3 : Signed V) ∣ (a ^ 3).im :=
  ⟨a.re * a.im * (a.re - a.im), by rw [cube_im]; ring⟩

lemma real_unit {e : Eis V} (he : IsUnit e) (hdiv : (3 : Signed V) ∣ e.im) :
    e = 1 ∨ e = -1 := by
  have hn : norm e = 1 := by
    rcases Signed.unit_iff.mp (he.map norm) with h | h
    · exact h
    · exfalso
      linarith [norm_nonneg e]
  have hi : e.im = 0 := by
    apply Signed.eq_zero_of_dvd_lt hdiv
    rw [norm_formula] at hn
    rw [abs_lt, abs_of_pos (by norm_num : (0 : Signed V) < 3)]
    constructor <;> nlinarith [sq_nonneg (2 * e.re - e.im)]
  rw [norm_formula, hi] at hn
  have hr : e.re ^ 2 = 1 := by simpa using hn
  rcases _root_.sq_eq_one_iff.mp hr with hr | hr
  · left; ext <;> simp [hr, hi]
  · right; ext <;> simp [hr, hi]

lemma remove_unit {z e d : Eis V} (he : IsUnit e) (h : z = e * d ^ 3)
    (hc : IsCoprime z.re z.im) (hi : (3 : Signed V) ∣ z.im) : ∃ w : Eis V, z = w ^ 3 := by
  have hr : ¬ (3 : Signed V) ∣ (d ^ 3).re := by
    intro hd
    have hz : (3 : Signed V) ∣ z.re := by
      rw [h, re_mul]
      exact dvd_add (dvd_mul_of_dvd_right hd e.re)
        (dvd_mul_of_dvd_right (cube_im_three d) _)
    rcases Signed.unit_iff.mp (hc.isUnit_of_dvd' hz hi) with hh | hh <;> norm_num at hh
  have hd : (3 : Signed V) ∣ e.im := by
    apply (Signed.coprime_three hr).dvd_of_dvd_mul_right
    rw [h, im_mul] at hi
    have h₁ := dvd_mul_of_dvd_right (cube_im_three d) e.re
    have h₂ := dvd_mul_of_dvd_right (cube_im_three d) (-1 * e.im)
    exact (dvd_add_right h₁).mp ((dvd_add_left h₂).mp hi)
  rcases real_unit he hd with rfl | rfl
  · exact ⟨d, by simpa using h⟩
  · exact ⟨-d, by rw [h]; ring⟩

abbrev scalar (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] :=
  algebraMap (Signed V) (Eis V)

lemma coprime_im {z : Eis V} (hc : IsCoprime z.re z.im) :
    IsCoprime z (scalar V z.im) := by
  have he : z = scalar V z.re + scalar V z.im * (⟨0, 1⟩ : Eis V) := by
    ext <;> simp [scalar]
  have h := (hc.map (scalar V)).add_mul_left_left (⟨0, 1⟩ : Eis V)
  rwa [← he] at h

lemma coprime_star {z : Eis V} (hc : IsCoprime z.re z.im)
    (hi : (3 : Signed V) ∣ z.im) : IsCoprime z (star z) := by
  let ρ : Eis V := ⟨1,2⟩
  have hρ : ρ ∣ scalar V 3 := ⟨-ρ, by ext <;> simp [ρ, scalar] <;> ring⟩
  have hd : ρ ∣ scalar V z.im := hρ.trans (map_dvd (scalar V) hi)
  have hc' := coprime_im hc
  have hp := (Cube.coprime_dvd hc' (dvd_refl _) hd).mul_right hc'
  have he : star z = -(ρ * scalar V z.im) + z * 1 := by
    ext <;> simp [ρ, scalar] <;> ring
  rw [he]
  exact hp.neg_right.add_mul_left_right 1

/-- Descending to the two scalar coordinates needs only the forward implication
of the scalar divisibility criterion in the quadratic algebra. -/
lemma coprime_coords {w : Eis V} (hw : w ≠ 0)
    (hc : IsCoprime (w ^ 3).re (w ^ 3).im) : IsCoprime w.re w.im := by
  have h : ∀ a : Signed V, a ∣ w.re → a ∣ w.im → IsUnit a := by
    intro a hr hi
    have hd : scalar V a ∣ w := algebraMap_dvd_iff.mpr ⟨hr, hi⟩
    have hd' := algebraMap_dvd_iff.mp (dvd_pow hd (show 3 ≠ 0 by decide))
    exact hc.isUnit_of_dvd' hd'.1 hd'.2
  by_cases hr : w.re = 0
  · have hi : w.im ≠ 0 := fun h' ↦ hw (by ext <;> simp [hr, h'])
    exact (Signed.bezout.coprime hi (fun a ha hb ↦ h a hb ha)).symm
  · exact Signed.bezout.coprime hr h

/-- With `x + y = 9t`, the Eisenstein factor after division by the prime
above three has coordinates `(6t - y, 3t)`. Its imaginary part gives the
three scalar factors directly. -/
theorem extract_parameters {t y c : Signed V} (ht : t ≠ 0) (hc : IsCoprime (3 * t) y)
    (heq : t * (27 * t ^ 2 - 9 * t * y + y ^ 2) = c ^ 3) :
    ∃ u v : Signed V, IsCoprime u v ∧ t = u * v * (u - v) := by
  let z : Eis V := ⟨6 * t - y, 3 * t⟩
  have hn : norm z = 27 * t ^ 2 - 9 * t * y + y ^ 2 := by
    rw [norm_formula]
    dsimp [z]
    ring
  have hz : z ≠ 0 := by
    intro hz
    have hh := congrArg QuadraticAlgebra.im hz
    change 3 * t = 0 at hh
    exact (mul_ne_zero (by norm_num) ht) hh
  have hi : (3 : Signed V) ∣ z.im := ⟨t, rfl⟩
  have hp : IsCoprime z.re z.im := by
    change IsCoprime (6*t - y) (3*t)
    rw [show 6*t - y = 2 * (3*t) + (-y) by ring]
    exact hc.symm.neg_left.mul_add_right_left 2
  have hd : scalar V t ∣ scalar V z.im := map_dvd _ (dvd_mul_left _ _)
  have hc' : IsCoprime z (scalar V t * star z) :=
    (Cube.coprime_dvd (coprime_im hp) (dvd_refl _) hd).mul_right (coprime_star hp hi)
  have he : z * (scalar V t * star z) = scalar V c ^ 3 := by
    calc
      _ = scalar V t * (z * star z) := by ring
      _ = _ := by
        rw [← algebraMap_norm_eq_mul_star, hn]
        change scalar V t * scalar V _ = _
        rw [← map_mul, heq, map_pow]
  obtain ⟨d, e, hu, he⟩ := bezout.extract hz hc' he
  obtain ⟨w, hw⟩ := remove_unit hu he hp hi
  have hw' : w ≠ 0 := fun h ↦ hz (by rw [hw, h]; simp)
  have hi' := congrArg QuadraticAlgebra.im hw
  change 3 * t = (w ^ 3).im at hi'
  rw [cube_im] at hi'
  refine ⟨w.re, w.im, coprime_coords hw' (by rwa [← hw]), ?_⟩
  apply mul_left_cancel₀ (by norm_num : (3 : Signed V) ≠ 0)
  rw [hi']
  ring

end Eis

end FLTPA
