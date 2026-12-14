import CQC.AK.Background
import CQC.Prop5

/-!
# The Shannon inequalities and the conditional support bound

`shannonIneq : ShannonIneq α` (entropy vectors are polymatroids) and
`condSupport : CondSupport α`, both from Gibbs' inequality, with the entropy written as
`H(Z) = -∑_ω p(ω) log₂ P(Z = Z(ω))`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace CQC

namespace Ent

variable {Ω : Type} [Fintype Ω] (p : Ω → ℝ)

/-- The probability of the class of `ω` under `Z`. -/
noncomputable def cp {β : Type} [DecidableEq β] (Z : Ω → β) (ω : Ω) : ℝ :=
  ∑ ω' ∈ univ.filter (fun ω' => Z ω' = Z ω), p ω'

variable {p}

theorem cp_eq {β : Type} [DecidableEq β] (Z : Ω → β) (ω : Ω) :
    cp p Z ω = ∑ ω', if Z ω' = Z ω then p ω' else 0 := by
  rw [cp, Finset.sum_filter]

theorem le_cp (hp : ∀ ω, 0 ≤ p ω) {β : Type} [DecidableEq β] (Z : Ω → β) (ω : Ω) :
    p ω ≤ cp p Z ω :=
  Finset.single_le_sum (fun ω' _ => hp ω') (by simp : ω ∈ univ.filter fun ω' => Z ω' = Z ω)

theorem cp_nonneg (hp : ∀ ω, 0 ≤ p ω) {β : Type} [DecidableEq β] (Z : Ω → β) (ω : Ω) :
    0 ≤ cp p Z ω := (hp ω).trans (le_cp hp Z ω)

theorem cp_congr {β γ : Type} [DecidableEq β] [DecidableEq γ] {Z : Ω → β} {W : Ω → γ}
    (h : ∀ ω ω', Z ω' = Z ω ↔ W ω' = W ω) (ω : Ω) : cp p Z ω = cp p W ω := by
  unfold cp
  rw [Finset.filter_congr (fun ω' _ => h ω ω')]

theorem cp_mono (hp : ∀ ω, 0 ≤ p ω) {β γ : Type} [DecidableEq β] [DecidableEq γ] {Z : Ω → β}
    {W : Ω → γ} (h : ∀ ω ω', Z ω' = Z ω → W ω' = W ω) (ω : Ω) : cp p Z ω ≤ cp p W ω := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ω' hω'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω' ⊢
    exact h ω ω' hω'
  · intro ω' _ _
    exact hp ω'

theorem Hc_eq_cp {β : Type} [DecidableEq β] (Z : Ω → β) :
    Hc p Z = -∑ ω, p ω * Real.logb 2 (cp p Z ω) := rfl

/-- **Monotonicity**: a function of `Z` has smaller entropy. -/
theorem Hc_mono (hp : ∀ ω, 0 ≤ p ω) {β γ : Type} [DecidableEq β] [DecidableEq γ] {Z : Ω → β}
    {W : Ω → γ} (h : ∀ ω ω', Z ω' = Z ω → W ω' = W ω) : Hc p W ≤ Hc p Z := by
  rw [Hc_eq_cp, Hc_eq_cp, neg_le_neg_iff]
  apply Finset.sum_le_sum
  intro ω _
  rcases (hp ω).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, zero_mul]
  · apply mul_le_mul_of_nonneg_left _ hpos.le
    exact Real.logb_le_logb_of_le (by norm_num) (hpos.trans_le (le_cp hp Z ω))
      (cp_mono hp h ω)

theorem div_self_mul_le {a b : ℝ} (ha : 0 ≤ a) : a * b / b ≤ a := by
  rcases eq_or_ne b 0 with hb | hb
  · rw [hb, div_zero]; exact ha
  · rw [mul_div_assoc, div_self hb, mul_one]

/-- The key estimate for submodularity. -/
theorem key_submod (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) {β₁ β₂ β₀ γ : Type} [DecidableEq β₁]
    [DecidableEq β₂] [DecidableEq β₀] [DecidableEq γ] (X : Ω → β₁) (Y : Ω → β₂) (U : Ω → γ)
    (V : Ω → β₀) (hU : ∀ ω ω', U ω' = U ω ↔ X ω' = X ω ∧ Y ω' = Y ω)
    (hX : ∀ ω ω', X ω' = X ω → V ω' = V ω) (hY : ∀ ω ω', Y ω' = Y ω → V ω' = V ω) :
    ∑ ω, p ω * (cp p X ω * cp p Y ω / (cp p U ω * cp p V ω)) ≤ 1 := by
  have e1 : ∀ ω, p ω * (cp p X ω * cp p Y ω / (cp p U ω * cp p V ω)) =
      ∑ ω₁, ∑ ω₂, if X ω₁ = X ω ∧ Y ω₂ = Y ω then
        p ω * p ω₁ * p ω₂ / (cp p U ω * cp p V ω) else 0 := by
    intro ω
    rw [cp_eq X, cp_eq Y, Finset.sum_mul_sum, mul_div_assoc', Finset.mul_sum,
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ω₁ _
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ω₂ _
    by_cases h1 : X ω₁ = X ω <;> by_cases h2 : Y ω₂ = Y ω <;> simp [h1, h2] <;> ring
  simp only [e1]
  rw [Finset.sum_comm]
  calc ∑ ω₁, ∑ ω, ∑ ω₂, (if X ω₁ = X ω ∧ Y ω₂ = Y ω then
          p ω * p ω₁ * p ω₂ / (cp p U ω * cp p V ω) else 0)
      = ∑ ω₁, ∑ ω₂, ∑ ω, (if X ω₁ = X ω ∧ Y ω₂ = Y ω then
          p ω * p ω₁ * p ω₂ / (cp p U ω * cp p V ω) else 0) := by
        apply Finset.sum_congr rfl; intro ω₁ _; rw [Finset.sum_comm]
    _ ≤ ∑ ω₁, ∑ ω₂, (if V ω₂ = V ω₁ then p ω₁ * p ω₂ / cp p V ω₁ else 0) := by
        apply Finset.sum_le_sum; intro ω₁ _
        apply Finset.sum_le_sum; intro ω₂ _
        set s := ∑ ω, if X ω = X ω₁ ∧ Y ω = Y ω₂ then p ω else 0 with hsdef
        have hterm : ∀ ω, (if X ω₁ = X ω ∧ Y ω₂ = Y ω then
            p ω * p ω₁ * p ω₂ / (cp p U ω * cp p V ω) else 0) =
            (if X ω = X ω₁ ∧ Y ω = Y ω₂ then p ω else 0) * (p ω₁ * p ω₂ / (s * cp p V ω₁)) := by
          intro ω
          by_cases hxy : X ω = X ω₁ ∧ Y ω = Y ω₂
          · rw [if_pos ⟨hxy.1.symm, hxy.2.symm⟩, if_pos hxy]
            have hu : cp p U ω = s := by
              rw [cp_eq, hsdef]
              apply Finset.sum_congr rfl
              intro ω' _
              have : U ω' = U ω ↔ X ω' = X ω₁ ∧ Y ω' = Y ω₂ := by
                rw [hU, hxy.1, hxy.2]
              simp only [this]
            have hVV : V ω = V ω₁ := hX ω₁ ω hxy.1
            have hv : cp p V ω = cp p V ω₁ := by simp only [cp, hVV]
            rw [hu, hv]
            ring
          · rw [if_neg (fun h => hxy ⟨h.1.symm, h.2.symm⟩), if_neg hxy, zero_mul]
        rw [Finset.sum_congr rfl fun ω _ => hterm ω, ← Finset.sum_mul, ← hsdef]
        by_cases hs0 : s = 0
        · rw [hs0, zero_mul]
          split_ifs
          · exact div_nonneg (mul_nonneg (hp _) (hp _)) (cp_nonneg hp V ω₁)
          · exact le_rfl
        · obtain ⟨ω, -, hω⟩ : ∃ ω ∈ univ, (if X ω = X ω₁ ∧ Y ω = Y ω₂ then p ω else 0) ≠ 0 := by
            by_contra hcon
            push Not at hcon
            exact hs0 (Finset.sum_eq_zero hcon)
          have hxy : X ω = X ω₁ ∧ Y ω = Y ω₂ := by
            by_contra hn; rw [if_neg hn] at hω; exact hω rfl
          have hV : V ω₂ = V ω₁ := ((hY ω₂ ω hxy.2).symm).trans (hX ω₁ ω hxy.1)
          rw [if_pos hV, mul_div_assoc', mul_div_mul_left _ _ hs0]
    _ ≤ ∑ ω₁, p ω₁ := by
        apply Finset.sum_le_sum; intro ω₁ _
        have : ∑ ω₂, (if V ω₂ = V ω₁ then p ω₁ * p ω₂ / cp p V ω₁ else 0) =
            p ω₁ * cp p V ω₁ / cp p V ω₁ := by
          rw [cp_eq V, Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro ω₂ _
          split_ifs <;> simp
        rw [this]
        exact div_self_mul_le (hp ω₁)
    _ = 1 := hs

/-- Gibbs' inequality on the outcomes. -/
theorem gibbs_omega (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) (F : Ω → ℝ) (hF : ∀ ω, 0 ≤ F ω)
    (hpos : ∀ ω, 0 < p ω → 0 < F ω) :
    ∑ ω, p ω * Real.log (F ω / p ω) ≤ Real.log (∑ ω, F ω) :=
  Prop5.gibbs univ p F (fun ω _ => hp ω) hs (fun ω _ => hF ω) (fun ω _ => hpos ω)

theorem logb_eq_log (x : ℝ) : Real.logb 2 x = Real.log x / Real.log 2 := rfl

/-- **Submodularity.** -/
theorem Hc_submod (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) {β₁ β₂ β₀ γ : Type} [DecidableEq β₁]
    [DecidableEq β₂] [DecidableEq β₀] [DecidableEq γ] (X : Ω → β₁) (Y : Ω → β₂) (U : Ω → γ)
    (V : Ω → β₀) (hU : ∀ ω ω', U ω' = U ω ↔ X ω' = X ω ∧ Y ω' = Y ω)
    (hX : ∀ ω ω', X ω' = X ω → V ω' = V ω) (hY : ∀ ω ω', Y ω' = Y ω → V ω' = V ω) :
    Hc p U + Hc p V ≤ Hc p X + Hc p Y := by
  set F : Ω → ℝ := fun ω => p ω * (cp p X ω * cp p Y ω / (cp p U ω * cp p V ω)) with hF
  have hpos : ∀ ω, 0 < p ω → 0 < F ω := by
    intro ω h
    have := le_cp hp X ω; have := le_cp hp Y ω; have := le_cp hp U ω; have := le_cp hp V ω
    simp only [hF]
    apply mul_pos h
    apply div_pos <;> apply mul_pos <;> linarith
  have hF0 : ∀ ω, 0 ≤ F ω := fun ω => mul_nonneg (hp ω) (div_nonneg
    (mul_nonneg (cp_nonneg hp X ω) (cp_nonneg hp Y ω))
    (mul_nonneg (cp_nonneg hp U ω) (cp_nonneg hp V ω)))
  have hG := gibbs_omega hp hs F hF0 hpos
  have hsum : Real.log (∑ ω, F ω) ≤ 0 :=
    Real.log_nonpos (Finset.sum_nonneg fun ω _ => hF0 ω) (key_submod hp hs X Y U V hU hX hY)
  have hterm : ∀ ω, p ω * Real.log (F ω / p ω) =
      (p ω * Real.logb 2 (cp p X ω) + p ω * Real.logb 2 (cp p Y ω) -
        p ω * Real.logb 2 (cp p U ω) - p ω * Real.logb 2 (cp p V ω)) * Real.log 2 := by
    intro ω
    rcases (hp ω).eq_or_lt with h0 | hpω
    · rw [← h0]; ring
    · have ha := hpω.trans_le (le_cp hp X ω)
      have hb := hpω.trans_le (le_cp hp Y ω)
      have hu := hpω.trans_le (le_cp hp U ω)
      have hv := hpω.trans_le (le_cp hp V ω)
      have : F ω / p ω = cp p X ω * cp p Y ω / (cp p U ω * cp p V ω) := by
        simp only [hF]; field_simp
      rw [this, Real.log_div (by positivity) (by positivity), Real.log_mul ha.ne' hb.ne',
        Real.log_mul hu.ne' hv.ne', logb_eq_log, logb_eq_log, logb_eq_log, logb_eq_log]
      field_simp
      ring
  have hl2 := Real.log_pos (one_lt_two : (1 : ℝ) < 2)
  simp only [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hG
  rw [Hc_eq_cp, Hc_eq_cp, Hc_eq_cp, Hc_eq_cp]
  nlinarith

/-- **The conditional support bound.** -/
theorem Hc_condSupport (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) {β γ δ : Type} [DecidableEq β]
    [DecidableEq γ] [DecidableEq δ] (S : Ω → β) (T : Ω → γ) (U : Ω → δ)
    (hU : ∀ ω ω', U ω' = U ω ↔ S ω' = S ω ∧ T ω' = T ω) (M : ℕ)
    (hM : ∀ ω, ((univ.filter fun ω' => T ω' = T ω).image S).card ≤ M) :
    Hc p U - Hc p T ≤ Real.logb 2 M := by
  set F : Ω → ℝ := fun ω => p ω * cp p T ω / cp p U ω with hF
  have hpos : ∀ ω, 0 < p ω → 0 < F ω := by
    intro ω h
    have := le_cp hp T ω; have := le_cp hp U ω
    simp only [hF]
    apply div_pos (mul_pos h (by linarith)) (by linarith)
  have hF0 : ∀ ω, 0 ≤ F ω := fun ω =>
    div_nonneg (mul_nonneg (hp ω) (cp_nonneg hp T ω)) (cp_nonneg hp U ω)
  -- the sum of `F` is at most `M`
  have hsumF : ∑ ω, F ω ≤ M := by
    have e1 : ∀ ω, F ω = ∑ ω₁, if T ω₁ = T ω then p ω₁ * (p ω / cp p U ω) else 0 := by
      intro ω
      simp only [hF, cp_eq T]
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro ω₁ _
      split_ifs <;> ring
    simp only [e1]
    rw [Finset.sum_comm]
    calc ∑ ω₁, ∑ ω, (if T ω₁ = T ω then p ω₁ * (p ω / cp p U ω) else 0)
        ≤ ∑ ω₁, p ω₁ * M := by
          apply Finset.sum_le_sum; intro ω₁ _
          have e2 : ∑ ω, (if T ω₁ = T ω then p ω₁ * (p ω / cp p U ω) else 0) =
              p ω₁ * ∑ ω ∈ univ.filter (fun ω => T ω = T ω₁), p ω / cp p U ω := by
            rw [Finset.mul_sum, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro ω _
            by_cases h : T ω = T ω₁
            · rw [if_pos h.symm, if_pos h]
            · rw [if_neg (fun h' => h h'.symm), if_neg h]
          rw [e2]
          apply mul_le_mul_of_nonneg_left _ (hp ω₁)
          set fib := univ.filter fun ω => T ω = T ω₁ with hfib
          rw [← Finset.sum_fiberwise_of_maps_to (g := S) (t := fib.image S)
            (fun ω hω => Finset.mem_image_of_mem S hω)]
          calc ∑ s ∈ fib.image S, ∑ ω ∈ fib.filter (fun ω => S ω = s), p ω / cp p U ω
              ≤ ∑ s ∈ fib.image S, (1 : ℝ) := by
                apply Finset.sum_le_sum
                intro s _
                set us := ∑ ω ∈ fib.filter (fun ω => S ω = s), p ω with hus
                have hcls : ∀ ω ∈ fib.filter (fun ω => S ω = s), cp p U ω = us := by
                  intro ω hω
                  simp only [hfib, Finset.mem_filter, Finset.mem_univ, true_and] at hω
                  rw [cp, hus, hfib, Finset.filter_filter]
                  apply Finset.sum_congr _ (fun _ _ => rfl)
                  ext ω'
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hU, hω.1, hω.2]
                  tauto
                rw [Finset.sum_congr rfl fun ω hω => by rw [hcls ω hω], ← Finset.sum_div, ← hus]
                rcases eq_or_ne us 0 with h0 | h0
                · rw [h0, div_zero]; exact zero_le_one
                · rw [div_self h0]
            _ = (fib.image S).card := by simp
            _ ≤ M := by exact_mod_cast hM ω₁
      _ = M := by rw [← Finset.sum_mul, hs, one_mul]
  have hG := gibbs_omega hp hs F hF0 hpos
  have hpM : (0 : ℝ) < M := by
    have h1 : (0 : ℝ) < ∑ ω, F ω := by
      obtain ⟨ω, hω⟩ : ∃ ω, 0 < p ω := by
        by_contra hcon
        push Not at hcon
        have : ∑ ω, p ω ≤ 0 := Finset.sum_nonpos fun ω _ => hcon ω
        linarith
      exact lt_of_lt_of_le (hpos ω hω) (Finset.single_le_sum (fun ω _ => hF0 ω) (Finset.mem_univ ω))
    linarith
  have hlogM : Real.log (∑ ω, F ω) ≤ Real.log M := by
    apply Real.log_le_log _ hsumF
    obtain ⟨ω, hω⟩ : ∃ ω, 0 < p ω := by
      by_contra hcon
      push Not at hcon
      have : ∑ ω, p ω ≤ 0 := Finset.sum_nonpos fun ω _ => hcon ω
      linarith
    exact lt_of_lt_of_le (hpos ω hω) (Finset.single_le_sum (fun ω _ => hF0 ω) (Finset.mem_univ ω))
  have hterm : ∀ ω, p ω * Real.log (F ω / p ω) =
      (p ω * Real.logb 2 (cp p T ω) - p ω * Real.logb 2 (cp p U ω)) * Real.log 2 := by
    intro ω
    rcases (hp ω).eq_or_lt with h0 | hpω
    · rw [← h0]; ring
    · have ht := hpω.trans_le (le_cp hp T ω)
      have hu := hpω.trans_le (le_cp hp U ω)
      have : F ω / p ω = cp p T ω / cp p U ω := by
        simp only [hF]; field_simp
      rw [this, Real.log_div ht.ne' hu.ne', logb_eq_log, logb_eq_log]
      field_simp
  have hl2 := Real.log_pos (one_lt_two : (1 : ℝ) < 2)
  simp only [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib] at hG
  rw [Hc_eq_cp, Hc_eq_cp, logb_eq_log, le_div_iff₀ hl2]
  nlinarith

end Ent

/-! ### Entropy vectors -/

namespace FinRV

variable {α : Type} [DecidableEq α] (X : FinRV α)

theorem joint_eq_iff (A : Finset α) (ω ω' : X.Ω) :
    X.joint A ω' = X.joint A ω ↔ ∀ ℓ ∈ A, X.val ℓ ω' = X.val ℓ ω := by
  constructor
  · intro h ℓ hℓ
    exact congrFun h ⟨ℓ, hℓ⟩
  · intro h
    funext ℓ
    exact h ℓ.1 ℓ.2

end FinRV

open FinRV

/-- **The Shannon inequalities**: entropy vectors are polymatroids. -/
theorem shannonIneq (α : Type) [DecidableEq α] : ShannonIneq α := by
  intro X
  constructor
  · intro s t hst
    rw [X.entropy_eq_Hc, X.entropy_eq_Hc]
    apply Ent.Hc_mono X.p_nonneg
    intro ω ω' h
    rw [joint_eq_iff] at h ⊢
    exact fun ℓ hℓ => h ℓ (hst hℓ)
  · intro s t
    rw [X.entropy_eq_Hc, X.entropy_eq_Hc, X.entropy_eq_Hc, X.entropy_eq_Hc]
    apply Ent.Hc_submod X.p_nonneg X.p_sum
    · intro ω ω'
      simp only [joint_eq_iff, Finset.mem_union]
      constructor
      · intro h; exact ⟨fun ℓ hℓ => h ℓ (Or.inl hℓ), fun ℓ hℓ => h ℓ (Or.inr hℓ)⟩
      · rintro ⟨h1, h2⟩ ℓ (hℓ | hℓ)
        · exact h1 ℓ hℓ
        · exact h2 ℓ hℓ
    · intro ω ω' h
      rw [joint_eq_iff] at h ⊢
      exact fun ℓ hℓ => h ℓ (Finset.mem_inter.mp hℓ).1
    · intro ω ω' h
      rw [joint_eq_iff] at h ⊢
      exact fun ℓ hℓ => h ℓ (Finset.mem_inter.mp hℓ).2

/-- **The conditional support bound.** -/
theorem condSupport (α : Type) [DecidableEq α] : CondSupport α := by
  intro X S T M hM
  rw [X.entropy_eq_Hc, X.entropy_eq_Hc]
  apply Ent.Hc_condSupport X.p_nonneg X.p_sum (X.joint S) (X.joint T) (X.joint (S ∪ T)) _ M hM
  intro ω ω'
  simp only [joint_eq_iff, Finset.mem_union]
  constructor
  · intro h; exact ⟨fun ℓ hℓ => h ℓ (Or.inl hℓ), fun ℓ hℓ => h ℓ (Or.inr hℓ)⟩
  · rintro ⟨h1, h2⟩ ℓ (hℓ | hℓ)
    · exact h1 ℓ hℓ
    · exact h2 ℓ hℓ

end CQC
