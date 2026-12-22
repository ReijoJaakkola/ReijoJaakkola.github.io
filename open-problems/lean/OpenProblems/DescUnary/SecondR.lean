import OpenProblems.DescUnary.Unary
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# 015: the second-largest probability `q₍₂₎`

For a real function `q` on the complete unary types (a law in Theorem `una:thm:weighted`),
`secondR q` is its second-largest value counted with multiplicity: the largest `min (q π) (q σ)`
over pairs of distinct types, i.e. `q₍₂₎` when `q₍₁₎ ≥ q₍₂₎ ≥ ⋯ ≥ q₍ₜ₎` lists the values with
ties counted with multiplicity. (With a single type, `k = 0`, it is `0`.)

* `secondR_eq`: if `π₀` carries a largest value, every other type has value at most `v`, and some
  other type has value `v`, then `secondR q = v`.
* `secondR_lip`: taking the second-largest value is `1`-Lipschitz in the supremum norm.
* `secondR_natCast`: on counts it agrees with `second`, so `m₂(𝔐) = secondR (|·|_𝔐)`.
* `one_sub_sum_sq_le`: `1 − Σ q_π² ≤ 2 (t − 1) q₍₂₎` for a law `q` (proof of `una:thm:weighted`).
-/

namespace OpenProblems

open Dissertation

namespace DescUnary

variable {k : ℕ}

/-- The second-largest value `q₍₂₎` of `q`, counted with multiplicity: the largest
`min (q π) (q σ)` over pairs of distinct types (`0` if there is only one type). -/
noncomputable def secondR (q : UType k → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (UType k)).offDiag.Nonempty then
    (Finset.univ.offDiag).sup' h fun p => min (q p.1) (q p.2)
  else 0

theorem offDiag_nonempty {a b : UType k} (hab : a ≠ b) :
    (Finset.univ : Finset (UType k)).offDiag.Nonempty :=
  ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩⟩

theorem min_le_secondR (q : UType k → ℝ) {a b : UType k} (hab : a ≠ b) :
    min (q a) (q b) ≤ secondR q := by
  have hmem : (a, b) ∈ (Finset.univ : Finset (UType k)).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩
  unfold secondR
  rw [dite_eq_left (offDiag_nonempty hab)]
  exact Finset.le_sup' (fun p : UType k × UType k => min (q p.1) (q p.2)) hmem

theorem secondR_le_of_ne (q : UType k → ℝ) {c : ℝ}
    (hc : ∀ a b, a ≠ b → min (q a) (q b) ≤ c) {a b : UType k} (hab : a ≠ b) :
    secondR q ≤ c := by
  unfold secondR
  rw [dite_eq_left (offDiag_nonempty hab)]
  refine Finset.sup'_le _ _ fun p hp => ?_
  obtain ⟨-, -, hp⟩ := Finset.mem_offDiag.mp hp
  exact hc p.1 p.2 hp

theorem secondR_of_not_nonempty (q : UType k → ℝ)
    (h : ¬ (Finset.univ : Finset (UType k)).offDiag.Nonempty) : secondR q = 0 := by
  unfold secondR
  rw [dite_eq_right h]

/-- `secondR` is attained by a pair of distinct types. -/
theorem exists_secondR (q : UType k → ℝ)
    (h : (Finset.univ : Finset (UType k)).offDiag.Nonempty) :
    ∃ a b, a ≠ b ∧ secondR q = min (q a) (q b) := by
  obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_sup' h fun p : UType k × UType k => min (q p.1) (q p.2)
  obtain ⟨-, -, hp⟩ := Finset.mem_offDiag.mp hp
  refine ⟨p.1, p.2, hp, ?_⟩
  unfold secondR
  rw [dite_eq_left h]
  exact heq

/-- **The second-largest value through a largest one.** If `π₀` carries a largest value of `q`,
every other type has value at most `v`, and some other type has value `v`, then
`secondR q = v`. -/
theorem secondR_eq (q : UType k → ℝ) (π₀ : UType k) (hmax : ∀ π, q π ≤ q π₀) (v : ℝ)
    (hle : ∀ σ, σ ≠ π₀ → q σ ≤ v) (σ₀ : UType k) (hσ₀ : σ₀ ≠ π₀) (hv : q σ₀ = v) :
    secondR q = v := by
  apply le_antisymm
  · refine secondR_le_of_ne q (fun a b hab => ?_) hσ₀
    by_cases ha : a = π₀
    · subst ha
      exact (min_le_right _ _).trans (hle b (Ne.symm hab))
    · exact (min_le_left _ _).trans (hle a ha)
  · have := min_le_secondR q hσ₀
    rwa [min_eq_left (hmax σ₀), hv] at this

/-- Every type other than one carrying a largest value has value at most `secondR q`. -/
theorem le_secondR (q : UType k → ℝ) (π₀ : UType k) (hmax : ∀ π, q π ≤ q π₀) {σ : UType k}
    (hσ : σ ≠ π₀) : q σ ≤ secondR q := by
  have := min_le_secondR q hσ
  rwa [min_eq_left (hmax σ)] at this

theorem secondR_nonneg (q : UType k → ℝ) (hq : ∀ π, 0 ≤ q π) : 0 ≤ secondR q := by
  by_cases h : (Finset.univ : Finset (UType k)).offDiag.Nonempty
  · obtain ⟨a, b, -, heq⟩ := exists_secondR q h
    rw [heq]
    exact le_min (hq a) (hq b)
  · rw [secondR_of_not_nonempty q h]

/-- **Lipschitz property.** Taking the second-largest value is `1`-Lipschitz in the supremum
norm. -/
theorem secondR_lip (f g : UType k → ℝ) {ε : ℝ} (hε : ∀ π, |f π - g π| ≤ ε) :
    |secondR f - secondR g| ≤ ε := by
  by_cases h : (Finset.univ : Finset (UType k)).offDiag.Nonempty
  · obtain ⟨p, hp⟩ := h
    obtain ⟨-, -, hp⟩ := Finset.mem_offDiag.mp hp
    have key : ∀ f g : UType k → ℝ, (∀ π, |f π - g π| ≤ ε) → secondR f ≤ secondR g + ε := by
      intro f g hfg
      refine secondR_le_of_ne f (fun a b hab => ?_) hp
      have ha := (abs_le.mp (hfg a)).2
      have hb := (abs_le.mp (hfg b)).2
      calc min (f a) (f b) ≤ min (g a + ε) (g b + ε) := min_le_min (by linarith) (by linarith)
        _ = min (g a) (g b) + ε := min_add_add_right _ _ _
        _ ≤ secondR g + ε := by linarith [min_le_secondR g hab]
    have h1 := key f g hε
    have h2 := key g f (fun π => by rw [abs_sub_comm]; exact hε π)
    rw [abs_le]
    constructor <;> linarith
  · rw [secondR_of_not_nonempty f h, secondR_of_not_nonempty g h, sub_self, abs_zero]
    exact le_trans (abs_nonneg _) (hε fun _ => false)

/-- On natural numbers `secondR` agrees with `second`. -/
theorem secondR_natCast (f : UType k → ℕ) : secondR (fun π => (f π : ℝ)) = (second f : ℝ) := by
  by_cases h : (Finset.univ : Finset (UType k)).offDiag.Nonempty
  · obtain ⟨a, b, hab, heq⟩ := exists_secondR (fun π => (f π : ℝ)) h
    apply le_antisymm
    · rw [heq]
      have := min_le_second f hab
      exact_mod_cast this
    · obtain ⟨p, hp, hsup⟩ := Finset.exists_mem_eq_sup _ h
        fun p : UType k × UType k => min (f p.1) (f p.2)
      obtain ⟨-, -, hp⟩ := Finset.mem_offDiag.mp hp
      have hs : second f = min (f p.1) (f p.2) := hsup
      rw [hs, Nat.cast_min]
      exact min_le_secondR (fun π => (f π : ℝ)) hp
  · rw [secondR_of_not_nonempty _ h]
    unfold second
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sup_empty]
    simp

theorem secondR_const_mul (q : UType k → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    secondR (fun π => c * q π) = c * secondR q := by
  by_cases h : (Finset.univ : Finset (UType k)).offDiag.Nonempty
  · obtain ⟨a, b, hab, heq⟩ := exists_secondR q h
    apply le_antisymm
    · refine secondR_le_of_ne _ (fun a' b' hab' => ?_) hab
      rw [← mul_min_of_nonneg _ _ hc]
      exact mul_le_mul_of_nonneg_left (min_le_secondR q hab') hc
    · rw [heq, mul_min_of_nonneg _ _ hc]
      exact min_le_secondR (fun π => c * q π) hab
  · rw [secondR_of_not_nonempty _ h, secondR_of_not_nonempty _ h, mul_zero]

theorem exists_max_type (q : UType k → ℝ) : ∃ π₀, ∀ π, q π ≤ q π₀ := by
  obtain ⟨π₀, -, h⟩ := Finset.exists_max_image (Finset.univ : Finset (UType k)) q
    ⟨fun _ => false, Finset.mem_univ _⟩
  exact ⟨π₀, fun π => h π (Finset.mem_univ π)⟩

/-- For a law `q`: `1 − Σ_π q_π² ≤ 2 (t − 1) q₍₂₎` with `t = 2^k`. -/
theorem one_sub_sum_sq_le (q : UType k → ℝ) (hq0 : ∀ π, 0 ≤ q π) (hq1 : ∑ π, q π = 1) :
    1 - ∑ π, q π ^ 2 ≤ 2 * ((2 : ℝ) ^ k - 1) * secondR q := by
  obtain ⟨π₀, hmax⟩ := exists_max_type q
  have hsq : q π₀ ^ 2 ≤ ∑ π, q π ^ 2 :=
    Finset.single_le_sum (f := fun π => q π ^ 2) (fun π _ => sq_nonneg (q π)) (Finset.mem_univ π₀)
  have hle1 : q π₀ ≤ 1 := by
    rw [← hq1]
    exact Finset.single_le_sum (fun π _ => hq0 π) (Finset.mem_univ π₀)
  have hrest : 1 - q π₀ ≤ ((2 : ℝ) ^ k - 1) * secondR q := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (UType k)) q (Finset.mem_univ π₀)
    rw [hq1] at hsplit
    have hb : ∑ π ∈ Finset.univ.erase π₀, q π ≤
        ((Finset.univ.erase π₀).card : ℝ) * secondR q := by
      have := Finset.sum_le_card_nsmul (Finset.univ.erase π₀) q (secondR q) (by
        intro σ hσ
        exact le_secondR q π₀ hmax (Finset.ne_of_mem_erase hσ))
      simpa [nsmul_eq_mul] using this
    have hcard : ((Finset.univ.erase π₀).card : ℝ) = (2 : ℝ) ^ k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_utype]
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      push_cast [Nat.cast_sub this]
      ring
    rw [hcard] at hb
    linarith
  have hq0' := hq0 π₀
  nlinarith

end DescUnary

end OpenProblems
