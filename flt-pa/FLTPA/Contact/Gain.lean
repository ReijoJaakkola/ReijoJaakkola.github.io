module

public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace FLTPA.Contact

/-- Only polynomial inequalities enter the final estimate. Here `S` is the sum
of the two input heights, `U` is its scaled counterpart, `G` is the sum of the
three contact heights, `e = k + 1` and `b` is the rounded coefficient. -/
theorem gain_numeric {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {h S U G k e A b : R} (hh : 1000 ≤ h) (hS : S ≤ 2*h)
    (hu : 10000*U ≤ 10000*S + 2*h)
    (hg : 0 ≤ G) (he : e = k + 1) (he₁ : 4 ≤ e) (he₂ : e ≤ 15)
    (hl : (S+h)*3 ≤ G*(k*4) + 9) (ht : G*e ≤ S+h + 3*e)
    (hA : 1000 ≤ A)
    (hb : 10000*b + A ≤ 10000*k*A) (hb' : 10000*k*A ≤ 10000*b + A + 10000) :
    10001*A*U + 2000*A*h ≤ 10000*b*G ∧ b*G ≤ 4*A*h := by
  have ha : 0 ≤ A := by linarith
  have heG : G * e ≤ 4 * h := by linarith
  have hG : G ≤ h := by
    have := mul_le_mul_of_nonneg_left he₁ hg
    linarith
  have hgain : 10001*U + 2011*h ≤ 10000*k*G := by
    linarith only [hu, hS, hh, hl]
  have hround : (A + 10000)*G ≤ 11*A*h := by
    have h₁ := mul_le_mul_of_nonneg_left hG ha
    linarith only [h₁, mul_le_mul_of_nonneg_right hA hg, hG]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hgain ha,
      mul_le_mul_of_nonneg_right hb' hg, hround]
  · have hb₁ : b ≤ A * e := by
      rw [he]
      linarith
    linarith only [mul_le_mul_of_nonneg_right hb₁ hg, mul_le_mul_of_nonneg_left heG ha]

/-- The coefficient is exactly the floor of `(e - 1 - 1/10000) * A`. -/
def coefficient (e A : ℕ) : ℕ :=
  (10000 * (e-1) * A - A) / 10000

lemma coefficient_bounds {e : ℕ} (he : 4 ≤ e) (A : ℕ) :
    10000 * coefficient e A + A ≤ 10000 * (e-1) * A ∧
    10000 * (e-1) * A ≤ 10000 * coefficient e A + A + 10000 := by
  have h : A ≤ 10000 * (e-1) * A := by
    simpa using Nat.mul_le_mul_right A (show 1 ≤ 10000 * (e-1) by omega)
  unfold coefficient
  omega

end FLTPA.Contact
