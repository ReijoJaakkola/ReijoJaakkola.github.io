import OpenProblems.DescUnary.Expect
import Mathlib.Probability.StrongLaw

/-!
# 015: the almost sure limit `C(𝔐_n)/n → 3 q₍₂₎`

The closing remark of the manuscript: for a fixed law `q` on the complete unary types, let `𝔐_n`
be the structure formed by the first `n` draws of one infinite sample. Then
`C(𝔐_n)/n → 3 q₍₂₎` almost surely, by the strong law of large numbers for the finitely many type
counts and Theorem `una:thm:det`.

* `tendsto_C_div`: the deterministic core. If along a sequence of types the frequency of every
  type `π` among the first `n` entries tends to `q π`, then `C(𝔐_n)/n → 3 q₍₂₎`.
* `slln`: the probabilistic statement. If the random types `X₀, X₁, …` are identically distributed
  with law `q` and pairwise independent (in particular, if they are independent and identically
  distributed), then almost surely `C(𝔐_n)/n → 3 q₍₂₎`.
-/

namespace OpenProblems

open Dissertation

namespace DescUnary

open FO Filter Topology MeasureTheory ProbabilityTheory

variable {k : ℕ}

theorem cnt_prefix (X : ℕ → UType k) (n : ℕ) (π : UType k) :
    (cnt (fun l : Fin n => X l) π : ℝ) =
      ∑ i ∈ Finset.range n, (if X i = π then 1 else 0 : ℝ) := by
  unfold cnt
  rw [← Fin.sum_univ_eq_sum_range (fun i => if X i = π then (1 : ℝ) else 0) n, Finset.sum_boole]

/-- `m₂(𝔐_n)/n` is the second-largest of the type frequencies among the first `n` entries. -/
theorem m₂_prefix_div (X : ℕ → UType k) (n : ℕ) :
    (m₂ (structOf fun l : Fin n => X l) : ℝ) / n =
      secondR fun π => (∑ i ∈ Finset.range n, (if X i = π then 1 else 0 : ℝ)) / n := by
  unfold m₂
  have e : (fun π => (∑ i ∈ Finset.range n, (if X i = π then 1 else 0 : ℝ)) / n) =
      fun π => (n : ℝ)⁻¹ * (mult (structOf fun l : Fin n => X l) π : ℝ) := by
    funext π
    rw [mult_structOf, cnt_prefix, div_eq_inv_mul]
  rw [e, secondR_const_mul _ (inv_nonneg.mpr (Nat.cast_nonneg n)), secondR_natCast,
    div_eq_inv_mul]

/-- **The deterministic core.** If the frequency of every type `π` among the first `n` entries of
the sequence `X` tends to `q π`, then `C(𝔐_n)/n → 3 q₍₂₎`, where `𝔐_n` is the structure formed by
the first `n` entries. -/
theorem tendsto_C_div (X : ℕ → UType k) (q : UType k → ℝ)
    (h : ∀ π, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (if X i = π then 1 else 0 : ℝ)) / n)
      atTop (𝓝 (q π))) :
    Tendsto (fun n : ℕ => (C (structOf fun l : Fin n => X l) : ℝ) / n) atTop
      (𝓝 (3 * secondR q)) := by
  set F : ℕ → UType k → ℝ :=
    fun n π => (∑ i ∈ Finset.range n, (if X i = π then 1 else 0 : ℝ)) / n with hF
  -- the second-largest frequency tends to `q₍₂₎`
  set e : ℕ → ℝ := fun n => ∑ π, |F n π - q π| with he
  have het : Tendsto e atTop (𝓝 0) := by
    have : Tendsto e atTop (𝓝 (∑ π : UType k, |q π - q π|)) :=
      tendsto_finsetSum _ fun π _ => ((h π).sub tendsto_const_nhds).abs
    simpa using this
  have hsec : ∀ n, |secondR (F n) - secondR q| ≤ e n := fun n =>
    secondR_lip (F n) q fun π => Finset.single_le_sum (f := fun π => |F n π - q π|)
      (fun π _ => abs_nonneg _) (Finset.mem_univ π)
  have hst : Tendsto (fun n => secondR (F n)) atTop (𝓝 (secondR q)) := by
    have hlo : Tendsto (fun n => secondR q - e n) atTop (𝓝 (secondR q)) := by
      simpa using (tendsto_const_nhds (x := secondR q)).sub het
    have hhi : Tendsto (fun n => secondR q + e n) atTop (𝓝 (secondR q)) := by
      simpa using (tendsto_const_nhds (x := secondR q)).add het
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n => ?_) (fun n => ?_)
    · linarith [(abs_le.mp (hsec n)).1]
    · linarith [(abs_le.mp (hsec n)).2]
  -- the two bounds of Theorem `una:thm:det`, divided by `n`
  have h3n : Tendsto (fun n : ℕ => 3 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 3
  have hKn : Tendsto (fun n : ℕ => Kdet k * (1 + Real.sqrt n) / (3 * n)) atTop (𝓝 0) :=
    (tendsto_bound (Kdet k)).comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ => 3 * secondR (F n) - 3 / (n : ℝ)) atTop
      (𝓝 (3 * secondR q)) := by
    simpa using (hst.const_mul 3).sub h3n
  have hhi : Tendsto (fun n : ℕ => 3 * secondR (F n) +
      3 * (Kdet k * (1 + Real.sqrt n) / (3 * n))) atTop (𝓝 (3 * secondR q)) := by
    simpa using (hst.const_mul 3).add (hKn.const_mul 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hm := m₂_prefix_div X n
    obtain ⟨h1, -⟩ := det_bounds (structOf fun l : Fin n => X l)
    rw [show secondR (F n) = (m₂ (structOf fun l : Fin n => X l) : ℝ) / n from hm.symm,
      show 3 * ((m₂ (structOf fun l : Fin n => X l) : ℝ) / n) - 3 / n =
        (3 * (m₂ (structOf fun l : Fin n => X l) : ℝ) - 3) / n by ring]
    exact (div_le_div_iff_of_pos_right hpos).mpr h1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := hpos.ne'
    have hm := m₂_prefix_div X n
    obtain ⟨-, h2⟩ := det_bounds (structOf fun l : Fin n => X l)
    have hmn : (m₂ (structOf fun l : Fin n => X l) : ℝ) ≤ n := by
      have h2m : ((2 * m₂ (structOf fun l : Fin n => X l) : ℕ) : ℝ) ≤ n := by
        exact_mod_cast two_mul_m₂_le (structOf fun l : Fin n => X l)
      push_cast at h2m
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ m₂ (structOf fun l : Fin n => X l))]
    have hsq : Real.sqrt ((m₂ (structOf fun l : Fin n => X l) : ℝ) + 1) ≤ 1 + Real.sqrt n := by
      have h1 : (m₂ (structOf fun l : Fin n => X l) : ℝ) + 1 ≤ (1 + Real.sqrt n) ^ 2 := by
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n), Real.sqrt_nonneg (n : ℝ)]
      calc Real.sqrt ((m₂ (structOf fun l : Fin n => X l) : ℝ) + 1)
          ≤ Real.sqrt ((1 + Real.sqrt n) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 1 + Real.sqrt n := Real.sqrt_sq (by positivity)
    have hK := Kdet_nonneg k
    have hC : (C (structOf fun l : Fin n => X l) : ℝ) ≤
        3 * (m₂ (structOf fun l : Fin n => X l) : ℝ) + Kdet k * (1 + Real.sqrt n) := by
      nlinarith [mul_le_mul_of_nonneg_left hsq hK]
    rw [show secondR (F n) = (m₂ (structOf fun l : Fin n => X l) : ℝ) / n from hm.symm,
      show 3 * ((m₂ (structOf fun l : Fin n => X l) : ℝ) / n) +
          3 * (Kdet k * (1 + Real.sqrt n) / (3 * n)) =
        (3 * (m₂ (structOf fun l : Fin n => X l) : ℝ) + Kdet k * (1 + Real.sqrt n)) / n by
        ring]
    exact (div_le_div_iff_of_pos_right hpos).mpr hC

/-- **The almost sure limit.** Let `X₀, X₁, …` be random complete unary types that are identically
distributed with law `q` and pairwise independent (for instance, an independent sample from `q`),
and let `𝔐_n` be the structure formed by the first `n` of them. Then almost surely
`C(𝔐_n)/n → 3 q₍₂₎`. -/
theorem slln {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → UType k) (hX : ∀ i, Measurable (X i))
    (hindep : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (q : UType k → ℝ) (hq : ∀ π, μ.real (X 0 ⁻¹' {π}) = q π) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (C (structOf fun l : Fin n => X l ω) : ℝ) / n) atTop
      (𝓝 (3 * secondR q)) := by
  have hfreq : ∀ π, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n,
      (if X i ω = π then 1 else 0 : ℝ)) / n) atTop (𝓝 (q π)) := by
    intro π
    let g : UType k → ℝ := fun σ => if σ = π then 1 else 0
    have hg : Measurable g := measurable_of_countable g
    let Y : ℕ → Ω → ℝ := fun i => g ∘ X i
    have hint : Integrable (Y 0) μ := by
      refine Integrable.of_bound (hg.comp (hX 0)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => ?_)
      show ‖g (X 0 ω)‖ ≤ 1
      by_cases h : X 0 ω = π
      · simp [g, h]
      · simp [g, h]
    have hind : Pairwise (Function.onFun (fun f g => IndepFun f g μ) Y) := by
      intro i j hij
      exact (hindep hij).comp hg hg
    have hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i => (hident i).comp hg
    have hmean : ∫ ω, Y 0 ω ∂μ = q π := by
      have e : Y 0 = (X 0 ⁻¹' {π}).indicator 1 := by
        funext ω
        by_cases h : X 0 ω = π
        · simp [Y, g, h]
        · simp [Y, g, h]
      rw [e, integral_indicator_one (hX 0 (measurableSet_singleton π)), hq]
    filter_upwards [strong_law_ae_real Y hint hind hid] with ω hω
    rw [← hmean]
    exact hω
  filter_upwards [ae_all_iff.mpr hfreq] with ω hω
  exact tendsto_C_div (fun i => X i ω) q hω

end DescUnary

end OpenProblems
