module

public import FLTPA.Reduction
public import FLTPA.Cube.Division

/-!
# Coprimality for internal powers

Bézout coefficients are signed differences. The induction proving preservation
of coprimality under exponentiation has a formula witness even when the exponent
is nonstandard.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma ArithPred.pow_index {P : V → Prop} (hp : ArithPred P) (y : V) :
    ArithPred (fun r ↦ P (pow y r)) := by
  obtain ⟨φ, hφ⟩ := hp
  exact ⟨“r. ∃ v, !powDef.val.emb v r &y ∧ !φ v”, by intro r; simp [hφ]⟩

lemma base_divides_pow (x : V) {r : V} (hr : 0 < r) : x ∣ pow x r := by
  obtain ⟨k, rfl⟩ := eq_succ_of_pos hr
  rw [pow_succ]
  exact dvd_mul_left _ _

namespace Signed

lemma inc_dvd {a b : V} : inc a ∣ inc b ↔ a ∣ b := by
  refine ⟨?_, map_dvd inc⟩
  rintro ⟨w, hw⟩
  rcases cases_sign w with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact ⟨c, inc_inj.mp (hw.trans (map_mul inc a c).symm)⟩
  · have hb : inc b ≤ 0 := by
      rw [hw, mul_neg, ← map_mul]
      exact neg_nonpos.mpr (inc_nonneg _)
    have h : b = 0 := inc_inj.mp (by rw [map_zero]; exact le_antisymm hb (inc_nonneg _))
    simp [h]

lemma coprime_power_right {d : Signed V} {x : V} (h : IsCoprime d (inc x)) (r : V) :
    IsCoprime d (inc (pow x r)) := by
  induction r using pa_induction
  · apply ArithPred.pow_index (P := fun n ↦ IsCoprime d (inc n))
    have ha : Formula (fun v : Vec V 1 ↦ IsCoprime d (inc (v 0))) := by
      unfold IsCoprime
      signed_formula
    obtain ⟨φ, hφ⟩ := ha
    exact ⟨φ, fun n ↦ hφ ![n]⟩
  case zero => rw [pow_zero, map_one]; exact isCoprime_one_right
  case succ i ih =>
    rw [pow_succ, map_mul]
    exact ih.mul_right h

lemma coprime_powers {x y : V} (h : IsCoprime (inc x) (inc y)) (r s : V) :
    IsCoprime (inc (pow x r)) (inc (pow y s)) :=
  coprime_power_right (coprime_power_right h.symm r).symm s

lemma coprime_from_powers {x y z r : V} (hx : 0 < x)
    (hp : ∀ d : Signed V, d ∣ inc x → d ∣ inc y → d ∣ inc z → IsUnit d)
    (he : ∀ d : Signed V, d ∣ inc x → d ∣ inc y → d ∣ inc (pow z r)) :
    IsCoprime (inc x) (inc y) := by
  apply bezout.coprime (inc_pos.mpr hx).ne'
  intro d dx dy
  have hd : d ≠ 0 := by
    rintro rfl
    exact (inc_pos.mpr hx).ne' (zero_dvd_iff.mp dx)
  have hc : IsCoprime d (inc z) :=
    bezout.coprime hd (fun e ed ez ↦ hp e (ed.trans dx) (ed.trans dy) ez)
  exact (coprime_power_right hc r).isUnit_of_dvd (he d dx dy)

end Signed

namespace LargeSolution

open Signed

variable (s : LargeSolution V)

lemma signed_primitive (d : Signed V) (dx : d ∣ inc s.x) (dy : d ∣ inc s.y) (dz : d ∣ inc s.z) :
    IsUnit d := by
  rcases cases_sign d with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have h := s.primitive a (inc_dvd.mp dx) (inc_dvd.mp dy) (inc_dvd.mp dz)
    simp [h]
  · have h := s.primitive a (inc_dvd.mp (neg_dvd.mp dx)) (inc_dvd.mp (neg_dvd.mp dy))
      (inc_dvd.mp (neg_dvd.mp dz))
    simp [h]

lemma pairwise_coprime :
    IsCoprime (inc s.x) (inc s.y) ∧ IsCoprime (inc s.x) (inc s.z) ∧
    IsCoprime (inc s.y) (inc s.z) := by
  have hr : 0 < s.r := lt_of_lt_of_le (by norm_num) s.hr
  have he : inc (pow s.x s.r) + inc (pow s.y s.r) = inc (pow s.z s.r) := by
    rw [← map_add, s.equation]
  have hd (d : Signed V) {a : V} (ha : d ∣ inc a) : d ∣ inc (pow a s.r) :=
    ha.trans (inc_dvd.mpr (base_divides_pow _ hr))
  refine ⟨coprime_from_powers (r := s.r) s.hx s.signed_primitive ?_, ?_, ?_⟩
  · intro d dx dy
    rw [← he]
    exact dvd_add (hd d dx) (hd d dy)
  · apply coprime_from_powers (z := s.y) (r := s.r) s.hx
    · exact fun d dx dz dy ↦ s.signed_primitive d dx dy dz
    · exact fun d dx dz ↦ (dvd_add_right (hd d dx)).mp (by rw [he]; exact hd d dz)
  · apply coprime_from_powers (z := s.x) (r := s.r) s.hy
    · exact fun d dy dz dx ↦ s.signed_primitive d dx dy dz
    · exact fun d dy dz ↦ (dvd_add_left (hd d dy)).mp (by rw [he]; exact hd d dz)

end LargeSolution

end FLTPA
