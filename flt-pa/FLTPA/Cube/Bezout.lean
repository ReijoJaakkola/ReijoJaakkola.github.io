module

public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace FLTPA.Cube

variable {R : Type*} [CommRing R]

/-- The only gcd data needed below. No normalization of gcds or factorization
into irreducibles is required. -/
def Bezout (R : Type*) [CommRing R] : Prop :=
  ∀ a b : R, a ≠ 0 → ∃ d : R, d ∣ a ∧ d ∣ b ∧ ∃ u v, d = u * a + v * b

lemma Bezout.coprime (h : Bezout R) {a b : R} (ha : a ≠ 0)
    (hu : ∀ d : R, d ∣ a → d ∣ b → IsUnit d) : IsCoprime a b := by
  obtain ⟨d, hda, hdb, u, v, rfl⟩ := h a b ha
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp (hu _ hda hdb)
  exact ⟨w * u, w * v, by rw [← hw]; ring⟩

lemma coprime_dvd {a b x y : R} (h : IsCoprime a b) (hx : x ∣ a) (hy : y ∣ b) :
    IsCoprime x y := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨d, rfl⟩ := hy
  exact (IsCoprime.mul_right_iff.mp (IsCoprime.mul_left_iff.mp h).1).1

/-- If `a * b = c³` and `a,b` are coprime, then the cube of a Bézout gcd of
`a,c` is associated to `a`. This replaces both uses of factorization in the descent. -/
lemma Bezout.extract [IsDomain R] (h : Bezout R) {a b c : R}
    (ha : a ≠ 0) (hab : IsCoprime a b) (heq : a * b = c ^ 3) :
    ∃ d ε : R, IsUnit ε ∧ a = ε * d ^ 3 := by
  obtain ⟨d, hda, hdc, u, v, hd⟩ := h a c ha
  have h₁ : a ∣ d ^ 3 := by
    refine ⟨u ^ 3 * a ^ 2 + 3 * u ^ 2 * a * v * c + 3 * u * v ^ 2 * c ^ 2 + v ^ 3 * b, ?_⟩
    rw [hd]
    calc
      _ = a * (u ^ 3 * a ^ 2 + 3 * u ^ 2 * a * v * c + 3 * u * v ^ 2 * c ^ 2) +
          v ^ 3 * c ^ 3 := by ring
      _ = _ := by rw [← heq]; ring
  have h₂ : d ^ 3 ∣ a := by
    obtain ⟨p, q, hpq⟩ := hab.pow_left (m := 2)
    have hsum : a = p * a ^ 3 + q * c ^ 3 := by
      rw [← heq]
      calc
        a = (p * a ^ 2 + q * b) * a := by rw [hpq, one_mul]
        _ = _ := by ring
    exact hsum.symm ▸ dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hda 3) p)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdc 3) q)
  obtain ⟨e, he⟩ := associated_of_dvd_dvd h₂ h₁
  exact ⟨d, e, e.isUnit, by rw [mul_comm, he]⟩

end FLTPA.Cube
