import CQC.AK.Background
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# The size of a type class

`card_typeClass_mul`: `|T| · ∏_z (m k_z)! = (m ∑_z k_z)!` (orbit–stabilizer for the action of
permutations of the positions), and `typeClassBound : TypeClassBound`, from Stirling's estimate
`log n! = n log n - n + O(log n)`.
-/

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace CQC

namespace Ent

open Equiv

variable {β : Type} [DecidableEq β] (Z : Finset β) (k : β → ℕ) (m : ℕ)

/-! ### A sequence in the type class -/

/-- The blocks: `m k_z` positions for each `z ∈ Z`. -/
def blocks : Finset (Σ _ : β, ℕ) := Z.sigma fun z => range (m * k z)

theorem card_blocks : (blocks Z k m).card = m * ∑ z ∈ Z, k z := by
  rw [blocks, Finset.card_sigma, Finset.mul_sum]
  simp

/-- A sequence with `m k_z` occurrences of each `z ∈ Z`. -/
noncomputable def tc0 : Fin (m * ∑ z ∈ Z, k z) → β := fun i =>
  (((blocks Z k m).equivFin.trans (finCongr (card_blocks Z k m))).symm i).1.1

theorem tc0_mem (i : Fin (m * ∑ z ∈ Z, k z)) : tc0 Z k m i ∈ Z := by
  unfold tc0
  set x := ((blocks Z k m).equivFin.trans (finCongr (card_blocks Z k m))).symm i
  have := x.2
  simp only [blocks, Finset.mem_sigma] at this
  exact this.1

theorem cnt_tc0 {z : β} (hz : z ∈ Z) : cnt (tc0 Z k m) z = m * k z := by
  unfold cnt tc0
  set e := ((blocks Z k m).equivFin.trans (finCongr (card_blocks Z k m))).symm
  have h1 : (univ.filter fun i => (e i).1.1 = z).card =
      (univ.filter fun x : {x // x ∈ blocks Z k m} => x.1.1 = z).card := by
    apply Finset.card_bij (fun i _ => e i)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i _ j _ h
      exact e.injective h
    · intro x hx
      exact ⟨e.symm x, by simpa using hx, by simp⟩
  rw [h1]
  have h2 : (univ.filter fun x : {x // x ∈ blocks Z k m} => x.1.1 = z).card =
      ((blocks Z k m).filter fun x => x.1 = z).card := by
    rw [← Finset.card_attach (s := (blocks Z k m).filter fun x => x.1 = z)]
    apply Finset.card_bij (fun x hx => ⟨x.1, by simpa using hx⟩)
    · intro x _; exact Finset.mem_attach _ _
    · intro x _ y _ h
      exact Subtype.ext (by simpa using h)
    · intro y _
      refine ⟨⟨y.1, (Finset.mem_filter.mp y.2).1⟩, ?_, rfl⟩
      simpa using (Finset.mem_filter.mp y.2).2
  rw [h2]
  have h3 : (blocks Z k m).filter (fun x => x.1 = z) =
      (range (m * k z)).map (Function.Embedding.sigmaMk (β := fun _ => ℕ) z) := by
    ext ⟨a, j⟩
    simp only [blocks, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_map,
      Function.Embedding.sigmaMk_apply]
    constructor
    · rintro ⟨⟨ha, hj⟩, rfl⟩
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j', hj', h⟩
      cases h
      exact ⟨⟨hz, hj'⟩, rfl⟩
  rw [h3, Finset.card_map, Finset.card_range]

theorem tc0_mem_typeClass : tc0 Z k m ∈ typeClass Z k m := by
  simp only [typeClass, Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨tc0_mem Z k m, fun z hz => cnt_tc0 Z k m hz⟩

/-! ### Orbit–stabilizer -/

theorem cnt_comp_perm {n : ℕ} (t : Fin n → β) (σ : Perm (Fin n)) (z : β) :
    cnt (t ∘ σ) z = cnt t z := by
  unfold cnt
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi
    simpa using hi
  · intro i _ j _ h
    exact σ.injective h
  · intro j hj
    exact ⟨σ.symm j, by simpa using hj, by simp⟩

theorem cnt_eq_card {n : ℕ} (t : Fin n → β) (z : β) :
    cnt t z = Fintype.card {a // t a = z} := by
  rw [cnt, Fintype.card_subtype]

theorem cnt_eq_zero {n : ℕ} {t : Fin n → β} (ht : ∀ i, t i ∈ Z) {z : β} (hz : z ∉ Z) :
    cnt t z = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ h
  exact hz (h ▸ ht i)

theorem exists_perm {t : Fin (m * ∑ z ∈ Z, k z) → β} (ht : t ∈ typeClass Z k m) :
    ∃ σ : Perm (Fin (m * ∑ z ∈ Z, k z)), tc0 Z k m ∘ σ = t := by
  simp only [typeClass, Finset.mem_filter, Fintype.mem_piFinset] at ht
  have hcard : ∀ c, Fintype.card {a // tc0 Z k m a = c} = Fintype.card {a // t a = c} := by
    intro c
    rw [← cnt_eq_card, ← cnt_eq_card]
    by_cases hc : c ∈ Z
    · rw [cnt_tc0 Z k m hc, ht.2 c hc]
    · rw [cnt_eq_zero Z (tc0_mem Z k m) hc, cnt_eq_zero Z ht.1 hc]
  set e := Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hcard c) with he
  refine ⟨e.symm, ?_⟩
  funext x
  rw [Function.comp_apply]
  have h := Equiv.ofFiberEquiv_map (fun c => Fintype.equivOfCardEq (hcard c)) (e.symm x)
  rw [← he, Equiv.apply_symm_apply] at h
  exact h.symm

theorem card_fiber_perm {n : ℕ} (t₀ t : Fin n → β) (σ₁ : Perm (Fin n)) (h₁ : t₀ ∘ σ₁ = t) :
    (univ.filter fun σ : Perm (Fin n) => t₀ ∘ σ = t).card =
      (univ.filter fun σ : Perm (Fin n) => t₀ ∘ σ = t₀).card := by
  apply Finset.card_bij (fun σ _ => σ * σ₁⁻¹)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    funext x
    have := congrFun hσ (σ₁⁻¹ x)
    rw [← h₁] at this
    simpa using this
  · intro σ _ τ _ h
    simpa using h
  · intro τ hτ
    refine ⟨τ * σ₁, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    rw [← h₁]
    funext x
    have := congrFun hτ (σ₁ x)
    simpa using this

theorem card_stab :
    (univ.filter fun σ : Perm (Fin (m * ∑ z ∈ Z, k z)) => tc0 Z k m ∘ σ = tc0 Z k m).card =
      ∏ z ∈ Z, (m * k z).factorial := by
  rw [← Fintype.card_subtype, DomMulAct.stabilizer_card']
  have himg : univ.image (tc0 Z k m) ⊆ Z := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact tc0_mem Z k m i
  rw [Finset.prod_subset himg]
  · apply Finset.prod_congr rfl
    intro z hz
    rw [← cnt_eq_card, cnt_tc0 Z k m hz]
  · intro z hz hzi
    rw [← cnt_eq_card]
    have : cnt (tc0 Z k m) z = 0 := by
      unfold cnt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ h
      exact hzi (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
    rw [this, Nat.factorial_zero]

/-- **The size of a type class**: `|T| · ∏_z (m k_z)! = (m ∑_z k_z)!`. -/
theorem card_typeClass_mul :
    (typeClass Z k m).card * ∏ z ∈ Z, (m * k z).factorial = (m * ∑ z ∈ Z, k z).factorial := by
  have hmaps : Set.MapsTo (fun σ : Perm (Fin (m * ∑ z ∈ Z, k z)) => tc0 Z k m ∘ σ)
      ((univ : Finset (Perm (Fin (m * ∑ z ∈ Z, k z)))) : Set (Perm (Fin (m * ∑ z ∈ Z, k z))))
      ((typeClass Z k m : Finset _) : Set (Fin (m * ∑ z ∈ Z, k z) → β)) := by
    intro σ _
    simp only [Finset.mem_coe, typeClass, Finset.mem_filter, Fintype.mem_piFinset,
      Function.comp_apply]
    refine ⟨fun i => tc0_mem Z k m (σ i), fun z hz => ?_⟩
    rw [cnt_comp_perm, cnt_tc0 Z k m hz]
  have h := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h
  refine Eq.trans ?_ h.symm
  have hconst : ∀ t ∈ typeClass Z k m,
      (univ.filter fun σ : Perm (Fin (m * ∑ z ∈ Z, k z)) => tc0 Z k m ∘ σ = t).card =
        ∏ z ∈ Z, (m * k z).factorial := by
    intro t ht
    obtain ⟨σ₁, h₁⟩ := exists_perm Z k m ht
    rw [card_fiber_perm _ _ σ₁ h₁, card_stab]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

end Ent

namespace Ent

/-! ### Stirling's estimate -/

/-- The remainder in `log j! = j log j - j + L j`. -/
noncomputable def Lr (j : ℕ) : ℝ := Real.log j.factorial - (j * Real.log j - j)

theorem Lr_nonneg (j : ℕ) : 0 ≤ Lr j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [Lr]
  · have h := Stirling.le_log_factorial_stirling (n := j) hj.ne'
    have h1 : 0 ≤ Real.log j := Real.log_natCast_nonneg j
    have h2 : 0 < Real.log (2 * Real.pi) := Real.log_pos (by nlinarith [Real.two_le_pi])
    unfold Lr
    linarith

theorem Lr_le (j : ℕ) : Lr j ≤ 1 + Real.log j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [Lr]
  · have hform := Stirling.log_stirlingSeq_formula j
    have hle : Stirling.stirlingSeq j ≤ Stirling.stirlingSeq 1 := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact Stirling.stirlingSeq'_antitone (Nat.zero_le i)
    have hpos : 0 < Stirling.stirlingSeq j := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact Stirling.stirlingSeq'_pos i
    have hlog : Real.log (Stirling.stirlingSeq j) ≤ 1 - Real.log 2 / 2 := by
      have := Real.log_le_log hpos hle
      rw [Stirling.stirlingSeq_one, Real.log_div (Real.exp_pos 1).ne'
        (Real.sqrt_pos.mpr two_pos).ne', Real.log_exp, Real.log_sqrt (by norm_num)] at this
      linarith
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have e1 : Real.log (2 * (j : ℝ)) = Real.log 2 + Real.log j :=
      Real.log_mul (by norm_num) hj'.ne'
    have e2 : Real.log ((j : ℝ) / Real.exp 1) = Real.log j - 1 := by
      rw [Real.log_div hj'.ne' (Real.exp_pos 1).ne', Real.log_exp]
    rw [e1, e2] at hform
    unfold Lr
    have h1 : 0 ≤ Real.log j := Real.log_natCast_nonneg j
    nlinarith

theorem log_factorial_eq (j : ℕ) : Real.log j.factorial = j * Real.log j - j + Lr j := by
  unfold Lr; ring

end Ent

open Ent

/-- **The size of a type class**: `log₂ |T| / n → H`. -/
theorem typeClassBound : TypeClassBound := by
  intro β _ Z k hN
  set N := ∑ z ∈ Z, k z with hNdef
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set Hn := ∑ z ∈ Z, -((k z : ℝ) / N) * Real.log ((k z : ℝ) / N) with hHn
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hNc : (∑ z ∈ Z, (k z : ℝ)) = N := by rw [hNdef, Nat.cast_sum]
  have hK : entK Z k = Hn / Real.log 2 := by
    rw [entK, hNc, hHn, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    rw [Real.logb]
    ring
  -- the entropy identity
  have hid : ∀ m : ℕ, ((m * N : ℕ) : ℝ) * Real.log ((m * N : ℕ) : ℝ) -
      ∑ z ∈ Z, ((m * k z : ℕ) : ℝ) * Real.log ((m * k z : ℕ) : ℝ) = ((m * N : ℕ) : ℝ) * Hn := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    have hA : ((m * N : ℕ) : ℝ) = ∑ z ∈ Z, ((m * k z : ℕ) : ℝ) := by
      push_cast; rw [hNc.symm, Finset.mul_sum]
    have e1 : ((m * N : ℕ) : ℝ) * Real.log ((m * N : ℕ) : ℝ) =
        ∑ z ∈ Z, ((m * k z : ℕ) : ℝ) * Real.log ((m * N : ℕ) : ℝ) := by
      rw [← Finset.sum_mul, ← hA]
    rw [e1, ← Finset.sum_sub_distrib, hHn]
    rw [show ((m * N : ℕ) : ℝ) * ∑ z ∈ Z, -((k z : ℝ) / N) * Real.log ((k z : ℝ) / N) =
      ∑ z ∈ Z, ((m * N : ℕ) : ℝ) * (-((k z : ℝ) / N) * Real.log ((k z : ℝ) / N)) from
      Finset.mul_sum _ _ _]
    apply Finset.sum_congr rfl
    intro z _
    rcases Nat.eq_zero_or_pos (k z) with hz | hz
    · simp [hz]
    have hzr : (0 : ℝ) < k z := by exact_mod_cast hz
    push_cast
    have hl : Real.log ((m : ℝ) * N) - Real.log ((m : ℝ) * k z) = -Real.log ((k z : ℝ) / N) := by
      rw [← Real.log_div (by positivity) (by positivity), ← Real.log_inv]
      congr 1
      field_simp
    calc (m : ℝ) * k z * Real.log (m * N) - m * k z * Real.log (m * k z) =
        m * k z * (Real.log (m * N) - Real.log (m * k z)) := by ring
      _ = _ := by rw [hl]; field_simp
  -- the error term
  set E : ℕ → ℝ := fun m => Lr (m * N) - ∑ z ∈ Z, Lr (m * k z) with hE
  have hkey : ∀ m : ℕ, 1 ≤ m → Real.logb 2 (typeClass Z k m).card / ((m * N : ℕ) : ℝ) =
      Hn / Real.log 2 + E m / (((m * N : ℕ) : ℝ) * Real.log 2) := by
    intro m hm
    have hcard := card_typeClass_mul Z k m
    have hT : 0 < (typeClass Z k m).card :=
      Finset.card_pos.mpr ⟨_, tc0_mem_typeClass Z k m⟩
    have hmN : (0 : ℝ) < ((m * N : ℕ) : ℝ) := by
      have : 0 < m * N := Nat.mul_pos hm hN
      exact_mod_cast this
    have hlog : Real.log (typeClass Z k m).card =
        Real.log (m * N).factorial - ∑ z ∈ Z, Real.log (m * k z).factorial := by
      have h := congrArg (fun x : ℕ => Real.log (x : ℝ)) hcard
      simp only [Nat.cast_mul, Nat.cast_prod] at h
      rw [Real.log_mul (by exact_mod_cast hT.ne') (Finset.prod_ne_zero_iff.mpr fun z _ => by
        exact_mod_cast (Nat.factorial_pos _).ne'), Real.log_prod (fun z _ => by
          exact_mod_cast (Nat.factorial_pos _).ne')] at h
      push_cast
      linarith
    rw [Real.logb, hlog, log_factorial_eq]
    simp only [log_factorial_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs : ∑ z ∈ Z, ((m * k z : ℕ) : ℝ) = ((m * N : ℕ) : ℝ) := by
      push_cast; rw [hNdef, Nat.cast_sum, Finset.mul_sum]
    have := hid m
    rw [hs]
    simp only [hE]
    field_simp
    linarith
  -- the error is `O(log n)`
  have hbound : ∀ m : ℕ, 1 ≤ m → |E m / (((m * N : ℕ) : ℝ) * Real.log 2)| ≤
      ((Z.card + 1) / Real.log 2) * ((1 + Real.log ((m * N : ℕ) : ℝ)) / ((m * N : ℕ) : ℝ)) := by
    intro m hm
    have hmN : (0 : ℝ) < ((m * N : ℕ) : ℝ) := by
      have : 0 < m * N := Nat.mul_pos hm hN
      exact_mod_cast this
    have hlogpos : 0 ≤ Real.log ((m * N : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have hLz : ∀ z ∈ Z, Lr (m * k z) ≤ 1 + Real.log ((m * N : ℕ) : ℝ) := by
      intro z hz
      have hlog : Real.log ((m * k z : ℕ) : ℝ) ≤ Real.log ((m * N : ℕ) : ℝ) := by
        rcases Nat.eq_zero_or_pos (m * k z) with h0 | h0
        · rw [h0, Nat.cast_zero, Real.log_zero]; exact hlogpos
        · apply Real.log_le_log (by exact_mod_cast h0)
          have : m * k z ≤ m * N := Nat.mul_le_mul_left m (Finset.single_le_sum
            (fun z _ => Nat.zero_le (k z)) hz)
          exact_mod_cast this
      linarith [Lr_le (m * k z)]
    have hsumL : ∑ z ∈ Z, Lr (m * k z) ≤ Z.card * (1 + Real.log ((m * N : ℕ) : ℝ)) := by
      have := Finset.sum_le_sum hLz
      rw [Finset.sum_const, nsmul_eq_mul] at this
      exact this
    have hsum0 : 0 ≤ ∑ z ∈ Z, Lr (m * k z) := Finset.sum_nonneg fun z _ => Lr_nonneg _
    have hE1 : |E m| ≤ (Z.card + 1) * (1 + Real.log ((m * N : ℕ) : ℝ)) := by
      have h1 := Lr_le (m * N)
      have h2 := Lr_nonneg (m * N)
      simp only [hE]
      rw [abs_le]
      constructor <;> nlinarith
    rw [abs_div, abs_of_pos (mul_pos hmN hl2), div_le_iff₀ (mul_pos hmN hl2)]
    calc |E m| ≤ (Z.card + 1) * (1 + Real.log ((m * N : ℕ) : ℝ)) := hE1
      _ = (Z.card + 1) / Real.log 2 * ((1 + Real.log ((m * N : ℕ) : ℝ)) /
          ((m * N : ℕ) : ℝ)) * (((m * N : ℕ) : ℝ) * Real.log 2) := by
        field_simp
  have hlim0 : Tendsto (fun m : ℕ => (1 + Real.log ((m * N : ℕ) : ℝ)) / ((m * N : ℕ) : ℝ))
      atTop (𝓝 0) := by
    have hx : Tendsto (fun x : ℝ => (1 + Real.log x) / x) atTop (𝓝 0) := by
      have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 := tendsto_inv_atTop_zero (𝕜 := ℝ)
      have := h2.add h1
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp
      ring
    have hm : Tendsto (fun m : ℕ => ((m * N : ℕ) : ℝ)) atTop atTop := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hNr
      refine this.congr fun m => ?_
      push_cast; ring
    exact hx.comp hm
  have herr : Tendsto (fun m : ℕ => E m / (((m * N : ℕ) : ℝ) * Real.log 2)) atTop (𝓝 0) := by
    have := hlim0.const_mul ((Z.card + 1) / Real.log 2)
    rw [mul_zero] at this
    apply squeeze_zero_norm' _ this
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [Real.norm_eq_abs]
    exact hbound m hm
  rw [hK]
  have := herr.const_add (Hn / Real.log 2)
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact (hkey m hm).symm

end CQC
