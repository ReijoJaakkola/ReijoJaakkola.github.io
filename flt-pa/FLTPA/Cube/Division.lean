module

public import FLTPA.SignedFormula
public import FLTPA.Cube.Bezout
public import Mathlib.Tactic.Linarith

/-!
# Division, Bézout and cubes of signed integers

A least positive linear combination exists by number induction applied to
an explicitly definable set. Division then proves the Bézout property.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Signed

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma nat_remainder {a b : Signed V} (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ q r, a = b * q + r ∧ 0 ≤ r ∧ r < b := by
  obtain ⟨x, rfl⟩ := of_nonneg ha
  obtain ⟨y, rfl⟩ := of_nonneg hb.le
  refine ⟨inc (x / y), inc (x % y), ?_, inc_nonneg _, inc_lt.mpr (mod_lt x (inc_pos.mp hb))⟩
  rw [← map_mul, ← map_add, div_add_mod]

/-- Division with nonnegative remainder, including a negative dividend. -/
lemma remainder (a : Signed V) {b : Signed V} (hb : 0 < b) :
    ∃ q r, a = b * q + r ∧ 0 ≤ r ∧ r < b := by
  rcases le_total 0 a with ha | ha
  · exact nat_remainder ha hb
  obtain ⟨q, r, h, hr, hlt⟩ := nat_remainder (neg_nonneg.mpr ha) hb
  rcases hr.eq_or_lt with he | hp
  · exact ⟨-q, 0, by linarith, le_rfl, hb⟩
  · exact ⟨-q - 1, b - r, by linarith, by linarith, by linarith⟩

lemma nearest (a : Signed V) {b : Signed V} (hb : 0 < b) :
    ∃ q, -b ≤ 2 * (a - b * q) ∧ 2 * (a - b * q) ≤ b := by
  obtain ⟨q, r, h, hr, hlt⟩ := remainder a hb
  by_cases h2 : 2 * r ≤ b
  · exact ⟨q, by linarith, by linarith⟩
  · exact ⟨q + 1, by linarith, by linarith⟩

lemma one_le_abs {a : Signed V} (ha : a ≠ 0) : 1 ≤ |a| :=
  one_le_of_pos (abs_pos.mpr ha)

lemma eq_zero_of_dvd_lt {a b : Signed V} (hd : a ∣ b) (hlt : |b| < |a|) : b = 0 := by
  obtain ⟨c, rfl⟩ := hd
  by_contra hb
  rw [abs_mul] at hlt
  exact not_lt_of_ge (le_mul_of_one_le_right (abs_nonneg _) (one_le_abs (right_ne_zero_of_mul hb))) hlt

lemma unit_iff {a : Signed V} : IsUnit a ↔ a = 1 ∨ a = -1 := by
  constructor
  · intro h
    have hu : |a| ≤ 1 := by
      by_contra! hlt
      have hh := eq_zero_of_dvd_lt (a := a) (b := 1) h.dvd (by simpa)
      exact one_ne_zero hh
    exact abs_eq (by norm_num : (0 : Signed V) ≤ 1) |>.mp (le_antisymm hu (one_le_abs h.ne_zero))
  · rintro (rfl | rfl) <;> simp

lemma bezout : Cube.Bezout (Signed V) := by
  intro a b ha
  let P (t : Signed V) : Prop := ∃ u v, t = u * a + v * b
  have hp : Formula (fun v : Vec V 1 ↦ P (inc (v 0))) := by
    unfold P
    signed_formula
  have he : ∃ t, 0 < t ∧ P t := by
    rcases lt_or_gt_of_ne ha with h | h
    · exact ⟨-a, neg_pos.mpr h, -1, 0, by ring⟩
    · exact ⟨a, h, 1, 0, by ring⟩
  obtain ⟨d, hd, ⟨u, v, huv⟩, hmin⟩ := positive_min hp he
  have hdiv (x : Signed V) (hx : P x) : d ∣ x := by
    obtain ⟨q, r, h, hr, hlt⟩ := remainder x hd
    have hrP : P r := by
      obtain ⟨i, j, hx⟩ := hx
      refine ⟨i - q * u, j - q * v, ?_⟩
      rw [huv] at h
      rw [hx] at h
      linarith
    rcases hr.eq_or_lt with he | hp
    · exact ⟨q, by simpa [← he] using h⟩
    · exact False.elim (not_lt_of_ge (hmin r hp hrP) hlt)
  exact ⟨d, hdiv a ⟨1, 0, by ring⟩, hdiv b ⟨0, 1, by ring⟩, u, v, huv⟩

lemma cube_of_coprime {a b c : Signed V} (ha : a ≠ 0) (hab : IsCoprime a b)
    (heq : a * b = c ^ 3) : ∃ d, a = d ^ 3 := by
  obtain ⟨d, ε, hε, h⟩ := bezout.extract ha hab heq
  rcases unit_iff.mp hε with rfl | rfl
  · exact ⟨d, by rw [h, one_mul]⟩
  · exact ⟨-d, by rw [h]; ring⟩

end FLTPA.Signed
