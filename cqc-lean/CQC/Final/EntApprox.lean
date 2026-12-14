import CQC.AK.Background
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rational approximation of entropy vectors

`rationalApprox : RationalApprox α`: the entropy of each joint variable is a continuous function of
the law; the laws `⌊N p⌋ / ∑ ⌊N p⌋` converge to `p`; only the finitely many sets of labels inside
the support matter.
-/

open Finset Filter Topology

namespace CQC

namespace FinRV

variable {α : Type} [DecidableEq α] (X : FinRV α)

/-- The entropy of the variables in `T` under the law `q`. -/
noncomputable def entOf (T : Finset α) (q : X.Ω → ℝ) : ℝ :=
  ∑ y ∈ univ.image (X.joint T),
    -(∑ ω ∈ univ.filter (fun ω => X.joint T ω = y), q ω) *
      Real.logb 2 (∑ ω ∈ univ.filter (fun ω => X.joint T ω = y), q ω)

theorem entropy_eq_entOf (T : Finset α) : X.entropy T = X.entOf T X.p := rfl

theorem reweight_entropy (c : X.Ω → ℕ) (hc : 0 < ∑ ω, c ω) (T : Finset α) :
    (X.reweight c hc).entropy T = X.entOf T fun ω => (c ω : ℝ) / ((∑ ω, c ω : ℕ) : ℝ) := rfl

theorem continuous_negMulLogb : Continuous fun x : ℝ => -x * Real.logb 2 x := by
  have : (fun x : ℝ => -x * Real.logb 2 x) = fun x => Real.negMulLog x / Real.log 2 := by
    funext x
    rw [Real.negMulLog, Real.logb]
    ring
  rw [this]
  exact Real.continuous_negMulLog.div_const _

theorem continuous_entOf (T : Finset α) : Continuous (X.entOf T) := by
  unfold entOf
  apply continuous_finsetSum
  intro y _
  exact continuous_negMulLogb.comp (continuous_finsetSum _ fun ω _ => continuous_apply ω)

end FinRV

open FinRV

/-- **Rational approximation** of entropy vectors. -/
theorem rationalApprox (α : Type) [DecidableEq α] : RationalApprox α := by
  intro X ε hε
  -- the approximating laws
  let c : ℕ → X.Ω → ℕ := fun N ω => ⌊(N : ℝ) * X.p ω⌋₊
  have hfl : ∀ ω, Tendsto (fun N : ℕ => (c N ω : ℝ) / N) atTop (𝓝 (X.p ω)) := by
    intro ω
    have := (tendsto_nat_floor_mul_div_atTop (X.p_nonneg ω)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine this.congr fun N => ?_
    simp [c, mul_comm]
  have hsum : Tendsto (fun N : ℕ => ((∑ ω, c N ω : ℕ) : ℝ) / N) atTop (𝓝 1) := by
    rw [← X.p_sum]
    have := tendsto_finsetSum (univ : Finset X.Ω) fun ω _ => hfl ω
    refine this.congr fun N => ?_
    rw [Nat.cast_sum, Finset.sum_div]
  let q : ℕ → X.Ω → ℝ := fun N ω => (c N ω : ℝ) / ((∑ ω, c N ω : ℕ) : ℝ)
  have hq : Tendsto q atTop (𝓝 X.p) := by
    rw [tendsto_pi_nhds]
    intro ω
    have := (hfl ω).div hsum one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp only [q]
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    show (c N ω : ℝ) / N / (((∑ ω, c N ω : ℕ) : ℝ) / N) = _
    rw [div_div_div_cancel_right₀ hN']
  -- positivity of the total mass, eventually
  have hpos : ∀ᶠ N in atTop, 0 < ∑ ω, c N ω := by
    have := hsum.eventually (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
    filter_upwards [this] with N hN
    by_contra h
    push Not at h
    have : ∑ ω, c N ω = 0 := Nat.le_zero.mp h
    rw [this, Nat.cast_zero, zero_div] at hN
    exact lt_irrefl _ hN
  -- convergence of the finitely many relevant entropies
  have hent : ∀ᶠ N in atTop, ∀ T ∈ X.support.powerset, dist (X.entOf T (q N)) (X.entOf T X.p) < ε := by
    rw [eventually_all_finset]
    intro T _
    have := ((X.continuous_entOf T).tendsto X.p).comp hq
    exact this.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨N, hN1, hN2⟩ := (hpos.and hent).exists
  refine ⟨c N, hN1, fun T => ?_⟩
  rw [(X.reweight (c N) hN1).entropy_inter_support T, X.entropy_inter_support T]
  have hsupp : (X.reweight (c N) hN1).support = X.support := rfl
  rw [hsupp, reweight_entropy, entropy_eq_entOf]
  have := hN2 (T ∩ X.support) (Finset.mem_powerset.mpr Finset.inter_subset_right)
  rw [Real.dist_eq] at this
  exact this.le

end CQC
