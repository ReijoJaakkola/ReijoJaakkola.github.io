module

public import FLTPA.Contact.Profile
public import FLTPA.Contact.Coprime
public import FLTPA.Contact.Gain

/-!
# Contact triples and the gain inequality of §13.1

The construction works in the original model and keeps the original height.
The numerical statement is expressed after clearing all powers of ten and
the common positive denominator, the model's height.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Signed

/-- Arithmetic data for the contact argument. No original Fermat exponent
or bases occur in this structure. -/
structure ContactTriple (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  a : V
  b : V
  c : V
  g₁ : V
  g₂ : V
  g₃ : V
  e : ℕ
  lo : 4 ≤ e
  hi : e ≤ 15
  equation : a + b = c
  first : ContactTerm a g₁ e
  second : ContactTerm b g₂ e
  third : ContactTerm c g₃ e
  coprime : IsCoprime (inc g₁) (inc g₂) ∧ IsCoprime (inc g₁) (inc g₃) ∧
    IsCoprime (inc g₂) (inc g₃)
  h : V
  tight : Height c h
  high : Nonstandard h

namespace LargeSolution

/-- Construct the three contacts in the given model. -/
noncomputable def contacts (s : LargeSolution V) (p : Profile s.r) : ContactTriple V where
  a := pow s.x s.r
  b := pow s.y s.r
  c := pow s.z s.r
  g₁ := pow s.x p.j
  g₂ := pow s.y p.j
  g₃ := pow s.z p.j
  e := p.e
  lo := p.lo
  hi := p.hi
  equation := s.equation
  first := p.term s.hx
  second := p.term s.hy
  third := p.term s.hz
  coprime := by
    obtain ⟨h₁, h₂, h₃⟩ := s.pairwise_coprime
    exact ⟨coprime_powers h₁ _ _, coprime_powers h₂ _ _, coprime_powers h₃ _ _⟩
  h := s.t
  tight := s.tight
  high := s.high

end LargeSolution

namespace ContactTriple

variable (s : ContactTriple V)

lemma scaled_divisibility (μ : V) :
    pow s.g₁ (s.e : V) ∣ μ * s.a ∧ pow s.g₂ (s.e : V) ∣ μ * s.b ∧
    pow s.g₃ (s.e : V) ∣ μ * s.a + μ * s.b := by
  rw [← mul_add, s.equation]
  exact ⟨dvd_mul_of_dvd_right s.first.divides μ, dvd_mul_of_dvd_right s.second.divides μ,
    dvd_mul_of_dvd_right s.third.divides μ⟩

lemma scaled_upper {a u t μ : V} (ha : Height a t) (hu : Height (μ * a) u)
    (hμ : μ ≤ pow 2 (s.h / 10000)) : u ≤ t + s.h / 10000 := by
  apply hu.le_of_upper
  rw [pow_sum, mul_comm μ]
  exact mul_le_mul ha.1 hμ (by simp) (by simp)

/-- The arithmetic form of the gain estimate of §13.1. Multiplying the stated
inequality by `10000 * h` removes both weights and fractions. -/
theorem gain {μ u v i j k : V} (hu : Height (μ * s.a) u) (hv : Height (μ * s.b) v)
    (hi : Height s.g₁ i) (hj : Height s.g₂ j) (hk : Height s.g₃ k)
    (hμ : μ ≤ pow 2 (s.h / 10000)) {A : ℕ} (hA : 1000 ≤ A) :
    10001 * (A : V) * (u + v) + 2000 * (A : V) * s.h ≤
      10000 * (Contact.coefficient s.e A : V) * (i + j + k) ∧
    (Contact.coefficient s.e A : V) * (i + j + k) ≤ 4 * (A : V) * s.h := by
  obtain ⟨ta, hta⟩ := height_exists s.a
  obtain ⟨tb, htb⟩ := height_exists s.b
  have ha := inc_le.mpr (hta.mono s.tight (by rw [← s.equation]; simp))
  have hb := inc_le.mpr (htb.mono s.tight (by rw [← s.equation]; simp))
  have hs₁ := inc_le.mpr (s.scaled_upper hta hu hμ)
  have hs₂ := inc_le.mpr (s.scaled_upper htb hv hμ)
  have hs₃ := inc_le.mpr (Arithmetic.mul_div_le s.h 10000)
  obtain ⟨h₁, u₁⟩ := s.first.heights hta hi
  obtain ⟨h₂, u₂⟩ := s.second.heights htb hj
  obtain ⟨h₃, u₃⟩ := s.third.heights s.tight hk
  rw [← inc_le] at h₁ h₂ h₃ u₁ u₂ u₃
  have he : (s.e : Signed V) = ((s.e - 1 : ℕ) : Signed V) + 1 := by
    have := s.lo
    exact_mod_cast (show s.e = (s.e - 1) + 1 by omega)
  have hh : (1000 : Signed V) ≤ inc s.h := by
    have hh := inc_lt.mpr (s.high 1000)
    rw [map_natCast] at hh
    exact_mod_cast hh.le
  have hgg := inc_nonneg (i + j + k)
  obtain ⟨h₄, h₅⟩ := Contact.coefficient_bounds s.lo A
  rw [← inc_le, ← inc_le]
  simp only [map_mul, map_add, map_natCast, map_ofNat] at hs₁ hs₂ hs₃ h₁ h₂ h₃ u₁ u₂ u₃ hgg ⊢
  refine Contact.gain_numeric (S := inc ta + inc tb) hh ?_ ?_ hgg he
    (by exact_mod_cast s.lo) (by exact_mod_cast s.hi) ?_ ?_ (by exact_mod_cast hA)
    (by exact_mod_cast h₄) (by exact_mod_cast h₅)
  · linarith only [ha, hb]
  · linarith only [hs₁, hs₂, hs₃]
  · linarith only [h₁, h₂, h₃]
  · linarith only [u₁, u₂, u₃]

end ContactTriple

end FLTPA
