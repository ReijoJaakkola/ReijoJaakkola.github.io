module

public import FLTPA.Cube.Division
public import Mathlib.Tactic.LinearCombination

/-!
# Squares and primitive right triangles over a model of PA

The Bézout and signed division theorems from the cubic descent suffice.
All arithmetic takes place inside the chosen model.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Four

open Signed

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma dvd_of_square {a b : Signed V} (ha : a ≠ 0) (hd : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  obtain ⟨d, ⟨u, rfl⟩, ⟨v, rfl⟩, p, q, he⟩ := bezout a b ha
  have hn := left_ne_zero_of_mul ha
  have hc : IsCoprime u v := by
    refine ⟨p, q, mul_left_cancel₀ hn ?_⟩
    rw [mul_one]
    calc
      _ = p * (d*u) + q * (d*v) := by ring
      _ = d := he.symm
  obtain ⟨w, hw⟩ := hd
  have hv : u ^ 2 ∣ v ^ 2 := by
    refine ⟨w, mul_left_cancel₀ (pow_ne_zero 2 hn) ?_⟩
    rw [← mul_assoc, ← mul_pow, ← mul_pow]
    exact hw
  have hu : IsUnit u := hc.pow_right.isUnit_of_dvd ((dvd_pow_self u (by decide : 2 ≠ 0)).trans hv)
  exact mul_dvd_mul (dvd_refl d) hu.dvd

lemma square_of_coprime {a b c : Signed V} (ha : 0 < a) (hc : IsCoprime a b)
    (heq : a * b = c ^ 2) : ∃ t : Signed V, 0 < t ∧ a = t ^ 2 := by
  obtain ⟨d, hda, hdc, u, v, hd⟩ := bezout a c ha.ne'
  have h₁ : a ∣ d ^ 2 := by
    refine ⟨u ^ 2 * a + 2 * u * v * c + v ^ 2 * b, ?_⟩
    rw [hd]
    linear_combination -(v ^ 2) * heq
  have h₂ : d ^ 2 ∣ a := by
    obtain ⟨p, q, hpq⟩ := hc
    have hsum : a = p * a ^ 2 + q * c ^ 2 := by
      rw [← heq]
      linear_combination -a * hpq
    exact hsum.symm ▸ dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hda 2) p)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdc 2) q)
  obtain ⟨e, he⟩ := associated_of_dvd_dvd h₂ h₁
  rcases unit_iff.mp e.isUnit with hh | hh
  · rw [hh, mul_one] at he
    have hn : d ≠ 0 := by rintro rfl; simp [← he] at ha
    exact ⟨|d|, abs_pos.mpr hn, by rw [sq_abs, he]⟩
  · rw [hh] at he
    exfalso
    nlinarith [sq_nonneg d]

lemma odd_rep {a : Signed V} (ha : ¬ (2 : Signed V) ∣ a) :
    ∃ q, a = 2 * q + 1 := by
  obtain ⟨q, r, h, hr, hlt⟩ := remainder a (b := 2) (by norm_num)
  have hpos : 0 < r := hr.lt_of_ne (by
    rintro hh
    exact ha ⟨q, by simpa [← hh] using h⟩)
  have hu : r ≤ 1 := by
    refine le_of_not_gt fun hu ↦ ?_
    have hl := one_le_of_pos (sub_pos.mpr hu)
    linarith
  exact ⟨q, by rwa [le_antisymm hu (one_le_of_pos hpos)] at h⟩

lemma square_odd {a : Signed V} (ha : ¬ (2 : Signed V) ∣ a) :
    ¬ (2 : Signed V) ∣ a ^ 2 := by
  obtain ⟨q, hq⟩ := odd_rep ha
  have hc : IsCoprime 2 a := ⟨-q, 1, by rw [hq]; ring⟩
  intro hd
  rcases unit_iff.mp (hc.pow_right.isUnit_of_dvd hd) with h | h <;> norm_num at h

lemma square_mod_four (a : Signed V) :
    ∃ q, a ^ 2 = 4 * q ∨ a ^ 2 = 4 * q + 1 := by
  by_cases h : (2 : Signed V) ∣ a
  · obtain ⟨q, rfl⟩ := h
    exact ⟨q^2, Or.inl (by ring)⟩
  · obtain ⟨q, rfl⟩ := odd_rep h
    exact ⟨q^2+q, Or.inr (by ring)⟩

lemma even_other {u v w : Signed V} (hu : ¬ (2 : Signed V) ∣ u)
    (he : u ^ 2 + v ^ 2 = w ^ 2) : (2 : Signed V) ∣ v := by
  by_contra hv
  obtain ⟨p, ha | ha⟩ := square_mod_four u
  · exact square_odd hu ⟨2 * p, by rw [ha]; ring⟩
  obtain ⟨q, hb | hb⟩ := square_mod_four v
  · exact square_odd hv ⟨2 * q, by rw [hb]; ring⟩
  obtain ⟨r, hr⟩ := square_mod_four w
  have hlt : |4 * (r-p-q)| < |(4 : Signed V)| := by
    rw [abs_of_pos (by norm_num : (0 : Signed V) < 4), abs_lt]
    rcases hr with hr | hr <;> constructor <;> linarith
  have hz := eq_zero_of_dvd_lt (dvd_mul_right _ _) hlt
  rcases hr with hr | hr <;> linarith

/-- Parametrize the two legs of a primitive right triangle, writing the
even leg as `2 * v`. The hypotheses imply that the two half sums are
positive coprime factors of the square `v²`. -/
lemma triangle {u v w : Signed V} (hu : ¬ (2 : Signed V) ∣ u)
    (hv : 0 < v) (hw : 0 < w) (hc : IsCoprime u v)
    (he : u ^ 2 + (2*v) ^ 2 = w ^ 2) :
    ∃ m n, 0 < m ∧ 0 < n ∧ IsCoprime m n ∧
      w = m^2 + n^2 ∧ u = m^2 - n^2 ∧ v = m*n := by
  have hw' : ¬ (2 : Signed V) ∣ w := by
    intro hd
    have d := dvd_pow hd (by decide : 2 ≠ 0)
    rw [← he] at d
    exact square_odd hu ((dvd_add_left (dvd_pow (dvd_mul_right _ _) (by decide : 2 ≠ 0))).mp d)
  obtain ⟨i, hi⟩ := odd_rep hu
  obtain ⟨j, hj⟩ := odd_rep hw'
  let a := j + i + 1
  let b := j - i
  have hsum : w = a+b := by dsimp [a,b]; linarith
  have hdiff : u = a-b := by dsimp [a,b]; linarith
  have heq : a*b = v^2 := by rw [hsum, hdiff] at he; linarith
  have hab : 0 < a*b := heq.symm ▸ sq_pos_of_pos hv
  have ha : 0 < a := by
    by_contra! h
    have h' : 0 ≤ b := by linarith
    exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h h') hab
  have hb : 0 < b := pos_of_mul_pos_right hab ha.le
  have hcop : IsCoprime a b := by
    apply bezout.coprime ha.ne'
    intro d da db
    have hd : d ∣ u := hdiff.symm ▸ dvd_sub da db
    have hd' : d ∣ v^2 := heq ▸ dvd_mul_of_dvd_left da b
    exact hc.pow_right.isUnit_of_dvd' hd hd'
  obtain ⟨m, hm, ma⟩ := square_of_coprime ha hcop heq
  obtain ⟨n, hn, nb⟩ := square_of_coprime hb hcop.symm ((mul_comm b a).trans heq)
  rw [ma, nb] at hsum hdiff heq hcop
  have hv' : v = m*n := by
    rw [← mul_pow] at heq
    exact (sq_eq_sq₀ hv.le (mul_pos hm hn).le).mp heq.symm
  exact ⟨m, n, hm, hn, Cube.coprime_dvd hcop (dvd_pow_self _ (by decide))
    (dvd_pow_self _ (by decide)), hsum, hdiff, hv'⟩

end FLTPA.Four
