module

public import FLTPA.Signed
public import FLTPA.Contact.Powers

/-!
# Contact exponents in §13.1

For `r < 8` use a block of length one. Otherwise use `j = r / 8` and
`e = r / j`. Proving the upper bound before extracting a numeral is
essential because both divisions take place in the model.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- A standard contact exponent, even when both the exponent `r` and the
block length `j` in the model are nonstandard. -/
structure Profile (r : V) where
  j : V
  e : ℕ
  hj : 0 < j
  lo : 4 ≤ e
  hi : e ≤ 15
  fits : j * (e : V) ≤ r
  gain : r * 3 ≤ j * ((e - 1 : ℕ) : V) * 4

namespace Profile

open Signed

lemma short {r : V} (hr : 4 ≤ r) (hu : r < 8) : Nonempty (Profile r) := by
  obtain ⟨e, rfl⟩ := eq_nat_of_le_nat (n := 8) (by exact_mod_cast hu.le)
  have he : 4 ≤ e := by exact_mod_cast hr
  have he' : e < 8 := by exact_mod_cast hu
  refine ⟨⟨1, e, by simp, he, by omega, by simp, ?_⟩⟩
  have h : e * 3 ≤ 1 * (e - 1) * 4 := by omega
  exact_mod_cast h

lemma long {r : V} (hr : 8 ≤ r) : Nonempty (Profile r) := by
  let j := r / 8
  have hb : 8 * j ≤ r := Arithmetic.mul_div_le r _
  have hr' : r < 8 * (j + 1) := lt_mul_div_succ _ (by norm_num)
  have hj : 0 < j := by
    by_contra! h
    have hz : j = 0 := le_antisymm h (by simp)
    rw [hz, zero_add, mul_one] at hr'
    exact not_lt_of_ge hr hr'
  have hu : r < j * 16 := by
    have h1 := pos_iff_one_le.mp hj
    have h2 : inc r < inc j * 16 := by
      have hh := inc_lt.mpr hr'
      have hl := inc_le.mpr h1
      simp only [map_mul, map_add, map_ofNat, map_one] at hh hl
      linarith
    exact inc_lt.mp (by simpa only [map_mul, map_ofNat] using h2)
  have ha := Arithmetic.mul_div_le r j
  have hc := Arithmetic.lt_mul_div_succ r hj
  have hm : 8 ≤ r / j := by
    rw [mul_comm] at hb
    exact lt_succ_iff_le.mp (Arithmetic.lt_of_mul_lt_mul_left (hb.trans_lt hc))
  have hl : r / j < 16 := Arithmetic.lt_of_mul_lt_mul_left (ha.trans_lt hu)
  obtain ⟨e, he⟩ := eq_nat_of_le_nat (n := 16) (by exact_mod_cast hl.le)
  rw [he] at hm hl ha hc
  have he1 : 8 ≤ e := by exact_mod_cast hm
  have he2 : e < 16 := by exact_mod_cast hl
  refine ⟨⟨j, e, hj, by omega, by omega, ha, ?_⟩⟩
  have hp : (e : V) = ((e - 1 : ℕ) : V) + 1 := by
    exact_mod_cast (show e = (e - 1) + 1 by omega)
  rw [hp] at hc
  apply inc_le.mp
  have h₁ := inc_le.mpr hb
  have h₂ := inc_lt.mpr hc
  simp only [map_mul, map_add, map_ofNat, map_one] at h₁ h₂ ⊢
  linarith

lemma exists_of_four {r : V} (hr : 4 ≤ r) : Nonempty (Profile r) := by
  rcases lt_or_ge r 8 with h | h
  · exact short hr h
  · exact long h

end Profile

/-- Divisibility and a lower estimate for one of the three contacts.
Clearing logarithms gives precisely the power comparison below. -/
structure ContactTerm (a g : V) (e : ℕ) : Prop where
  positive : 0 < a
  base_pos : 0 < g
  divides : pow g (e : V) ∣ a
  large : pow a 3 ≤ pow g (((e - 1 : ℕ) : V) * 4)

lemma Profile.term {r : V} (p : Profile r) {x : V} (hx : 0 < x) :
    ContactTerm (pow x r) (pow x p.j) p.e := by
  refine ⟨pow_positive hx _, pow_positive hx _, ?_, ?_⟩
  · rw [← pow_product]
    exact pow_dvd_of_le _ p.fits
  · rw [← pow_product, ← pow_product, ← mul_assoc]
    exact pow_mono_exponent hx p.gain

lemma ContactTerm.heights {a g t u : V} {e : ℕ} (p : ContactTerm a g e)
    (ht : Height a t) (hu : Height g u) :
    t * 3 ≤ u * (((e - 1 : ℕ) : V) * 4) + 3 ∧ u * (e : V) ≤ t + (e : V) := by
  refine ⟨ht.pow_compare hu p.positive p.large, ?_⟩
  have h : pow g (e : V) ≤ pow a 1 := by
    have hh : pow a 1 = a := by simpa using pow_succ a 0
    rw [hh]
    exact Arithmetic.le_of_dvd p.positive p.divides
  simpa only [mul_one] using hu.pow_compare ht p.base_pos h

end FLTPA
