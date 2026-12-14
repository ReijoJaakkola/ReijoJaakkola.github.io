import CQC.AK.Construct

/-!
# Lemma 3, part 5: the estimates

Dividing the entropies of `akRV` by the length `n` and letting `n → ∞` (`TypeClassBound`):

* old coordinates converge to their prescribed values;
* `H(a | U) = 0` exactly;
* `H(B | a) / n → H(B | V)` for `B ⊆ U`: the upper bound comes from `akRV_BA_le`; for the lower
  bound, `H(B | a) = H(U | a) - H(U | B a)` with `H(U | a) = H(U) - H(a) ≥ H(U) - log₂ L` and
  `akRV_UBA_le`, where `log₂ L ≤ n I(U; V) + o(n)` by the choice of the list length;
* the new coordinates stay bounded: `H(T a) ≤ H(T) + log₂ L`.
-/

open Finset Filter Topology

namespace CQC.AK

/-- `log₂ (n K + 2) / n → 0` along `n = m d`. -/
theorem tendsto_err (K : ℝ) (hK : 0 ≤ K) (d : ℕ) (hd : 0 < d) :
    Tendsto (fun m : ℕ => Real.logb 2 (((m * d : ℕ) : ℝ) * K + 2) / ((m * d : ℕ) : ℝ)) atTop
      (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using this
  have h2 : Tendsto (fun x : ℝ => (Real.logb 2 (K + 2) + Real.logb 2 x) / x) atTop (𝓝 0) := by
    have h3 : Tendsto (fun x : ℝ => Real.logb 2 (K + 2) / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h4 : Tendsto (fun x : ℝ => Real.logb 2 x / x) atTop (𝓝 0) := by
      have := h1.div_const (Real.log 2)
      simp only [zero_div] at this
      refine this.congr fun x => ?_
      rw [Real.logb]
      ring
    have := h3.add h4
    simp only [add_zero] at this
    refine this.congr fun x => ?_
    ring
  have h5 : Tendsto (fun x : ℝ => Real.logb 2 (x * K + 2) / x) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    · filter_upwards [eventually_ge_atTop 1] with x hx
      apply div_nonneg _ (by linarith)
      apply Real.logb_nonneg (by norm_num)
      nlinarith
    · filter_upwards [eventually_ge_atTop 1] with x hx
      apply div_le_div_of_nonneg_right _ (by linarith)
      rw [← Real.logb_mul (by positivity) (by positivity)]
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      nlinarith
  have h6 : Tendsto (fun m : ℕ => ((m * d : ℕ) : ℝ)) atTop atTop := by
    have : Tendsto (fun m : ℕ => (m : ℝ) * d) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by exact_mod_cast hd)
    refine this.congr fun m => ?_
    push_cast
    ring
  exact h5.comp h6

variable {α : Type} [DecidableEq α]

/-- The pair `(X_B, X_V)` and the joint variable `X_{B ∪ V}` have the same entropy. -/
theorem Hc_pairB (X : FinRV α) (V₀ B : Finset α) :
    Hc X.p (pairB X V₀ B) = X.entropy (B ∪ V₀) := by
  rw [FinRV.entropy_eq_Hc]
  apply Hc_congr
  intro ω ω'
  constructor
  · intro h
    funext ℓ
    rcases mem_union.mp ℓ.2 with hℓ | hℓ
    · exact congrFun (congrArg Prod.fst h) ⟨ℓ.1, hℓ⟩
    · exact congrFun (congrArg Prod.snd h) ⟨ℓ.1, hℓ⟩
  · intro h
    exact Prod.ext (funext fun ℓ => congrFun h ⟨ℓ.1, mem_union_left _ ℓ.2⟩)
      (funext fun ℓ => congrFun h ⟨ℓ.1, mem_union_right _ ℓ.2⟩)

/-- **The approximate extension** for a rational law: for every `ε > 0` there is a family `Y`
(the extension `akRV` at a large length `n`) whose entropy vector divided by `n` is `ε`-close to
that of `X` on the old labels and satisfies the extension property up to `ε`. -/
theorem approx_AK (hTC : TypeClassBound) (hCS : CondSupport α) (X : FinRV α) [DecidableEq X.Ω]
    (c : X.Ω → ℕ) (hc : 0 < ∑ ω, c ω) (hp : ∀ ω, X.p ω = (c ω : ℝ) / ((∑ ω, c ω : ℕ) : ℝ))
    (a : α) (S₀ U₀ V₀ : Finset α) (haS : a ∉ S₀) (hU : U₀ ⊆ S₀) (hV : V₀ ⊆ S₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℝ) (Y : FinRV α), 0 < n ∧ Y.support ⊆ insert a S₀ ∧
      (∀ T ⊆ S₀, |Y.entropy T / n - X.entropy T| ≤ ε) ∧
      Y.entropy (insert a U₀) = Y.entropy U₀ ∧
      (∀ B ⊆ U₀, |(Y.entropy (B ∪ {a}) - Y.entropy {a}) / n -
          (X.entropy (B ∪ V₀) - X.entropy V₀)| ≤ ε) ∧
      (∀ T ⊆ S₀, Y.entropy (insert a T) / n ≤
          Y.entropy T / n + (X.entropy U₀ + X.entropy V₀ - X.entropy (U₀ ∪ V₀)) + ε) := by
  set d := ∑ ω, c ω with hd
  have hXp : X.p = fun ω => (c ω : ℝ) / ((d : ℕ) : ℝ) := funext hp
  set δ := ε / 8 with hδ
  have hδpos : 0 < δ := by positivity
  -- the limits
  have lim1 : ∀ T : Finset α, Tendsto (fun m : ℕ => Real.logb 2 (Tm c m (X.joint T)).card /
      ((m * d : ℕ) : ℝ)) atTop (𝓝 (X.entropy T)) := by
    intro T
    have h := tendsto_Tm hTC c hc (X.joint T)
    rw [← hXp, ← FinRV.entropy_eq_Hc] at h
    exact h
  have lim2 : ∀ B : Finset α, Tendsto (fun m : ℕ => Real.logb 2 (Tm c m (pairB X V₀ B)).card /
      ((m * d : ℕ) : ℝ)) atTop (𝓝 (X.entropy (B ∪ V₀))) := by
    intro B
    have h := tendsto_Tm hTC c hc (pairB X V₀ B)
    rw [← hXp, Hc_pairB] at h
    exact h
  have hΩ : 1 ≤ Fintype.card X.Ω := by
    rcases Nat.eq_zero_or_pos (Fintype.card X.Ω) with h0 | h0
    · have : (univ : Finset X.Ω) = ∅ := Finset.univ_eq_empty_iff.mpr (Fintype.card_eq_zero_iff.mp h0)
      rw [hd, this, Finset.sum_empty] at hc
      exact absurd hc (lt_irrefl 0)
    · exact h0
  set K := Real.log (Fintype.card X.Ω) with hK
  have hK0 : 0 ≤ K := Real.log_nonneg (by exact_mod_cast hΩ)
  have lim3 := tendsto_err K hK0 d hc
  have ev1 : ∀ᶠ m in atTop, ∀ T ∈ S₀.powerset, |Real.logb 2 (Tm c m (X.joint T)).card /
      ((m * d : ℕ) : ℝ) - X.entropy T| < δ := by
    rw [Filter.eventually_all_finset]
    intro T _
    filter_upwards [Metric.tendsto_nhds.mp (lim1 T) δ hδpos] with m hm
    rwa [Real.dist_eq] at hm
  have ev2 : ∀ᶠ m in atTop, ∀ B ∈ U₀.powerset, |Real.logb 2 (Tm c m (pairB X V₀ B)).card /
      ((m * d : ℕ) : ℝ) - X.entropy (B ∪ V₀)| < δ := by
    rw [Filter.eventually_all_finset]
    intro B _
    filter_upwards [Metric.tendsto_nhds.mp (lim2 B) δ hδpos] with m hm
    rwa [Real.dist_eq] at hm
  have ev3 : ∀ᶠ m in atTop,
      Real.logb 2 (((m * d : ℕ) : ℝ) * K + 2) / ((m * d : ℕ) : ℝ) < δ := by
    filter_upwards [Metric.tendsto_nhds.mp lim3 δ hδpos] with m hm
    rw [Real.dist_eq, sub_zero] at hm
    exact lt_of_abs_lt hm
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ :=
    (ev1.and (ev2.and (ev3.and (eventually_ge_atTop 1)))).exists
  -- the list
  set 𝒰 := Tm c m (X.joint U₀) with h𝒰def
  set 𝒱 := Tm c m (X.joint V₀) with h𝒱def
  set 𝒲 := Tm c m (pairB X V₀ U₀) with h𝒲def
  have h𝒰 : 0 < 𝒰.card := card_pos.mpr ((T0_nonempty c m).image _)
  have h𝒱 : 0 < 𝒱.card := card_pos.mpr ((T0_nonempty c m).image _)
  have h𝒲 : 0 < 𝒲.card := card_pos.mpr ((T0_nonempty c m).image _)
  set D := 𝒲.card / 𝒰.card with hDdef
  have hDu : ∀ u ∈ 𝒰, (𝒱.filter (Compat X c m U₀ V₀ u)).card = D := fun u hu =>
    (Nat.div_eq_of_eq_mul_left h𝒰 (card_compat_mul hu).symm).symm
  obtain ⟨u₀, hu₀⟩ := (T0_nonempty c m).image (fun s => X.joint U₀ ∘ s)
  have hDmul : D * 𝒰.card = 𝒲.card := by rw [← hDu u₀ hu₀]; exact card_compat_mul hu₀
  have hD1 : 1 ≤ D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0, zero_mul] at hDmul; omega
    · exact h0
  have hDN : D ≤ 𝒱.card := by rw [← hDu u₀ hu₀]; exact card_filter_le _ _
  set L := ⌈(𝒱.card : ℝ) / D * (Real.log 𝒰.card + 1)⌉₊ with hLdef
  obtain ⟨f, hfV, hcov⟩ := exists_cover 𝒰 𝒱 (Compat X c m U₀ V₀) D L
    (fun u hu => (hDu u hu).ge) (cover_count 𝒰.card 𝒱.card D h𝒰 hD1 hDN)
  set Y := akRV X c m a S₀ U₀ V₀ L f with hY
  set n : ℝ := ((m * d : ℕ) : ℝ) with hn
  have hnpos : 0 < n := by
    rw [hn]; exact_mod_cast Nat.mul_pos (by omega) hc
  -- the logarithms of the class sizes
  set lU := Real.logb 2 𝒰.card
  set lV := Real.logb 2 𝒱.card
  set lW := Real.logb 2 𝒲.card
  set err := Real.logb 2 (n * K + 2) with herr
  -- bound on `log₂ L`
  have hL : Real.logb 2 L ≤ lV - lW + lU + err := by
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD1
    have hU1 : (1 : ℝ) ≤ 𝒰.card := by exact_mod_cast h𝒰
    have hlogU : 0 ≤ Real.log 𝒰.card := Real.log_nonneg hU1
    have hND : (1 : ℝ) ≤ (𝒱.card : ℝ) / D := by
      rw [le_div_iff₀ hDr, one_mul]; exact_mod_cast hDN
    have hL1 : (1 : ℝ) ≤ L := by
      have := Nat.le_ceil ((𝒱.card : ℝ) / D * (Real.log 𝒰.card + 1))
      nlinarith
    have hLle := cover_len_le 𝒰.card 𝒱.card D h𝒰 hD1 hDN
    have hlogUn : Real.log 𝒰.card ≤ n * K := by
      have hcard : 𝒰.card ≤ Fintype.card X.Ω ^ (m * d) := by
        calc 𝒰.card ≤ (T0 c m).card := card_image_le
          _ ≤ Fintype.card (Fin (m * d) → X.Ω) := card_le_univ _
          _ = Fintype.card X.Ω ^ (m * d) := by simp
      calc Real.log 𝒰.card ≤ Real.log ((Fintype.card X.Ω : ℝ) ^ (m * d)) :=
            Real.log_le_log (by positivity) (by exact_mod_cast hcard)
        _ = n * K := by rw [Real.log_pow, hn, hK]
    have hDl : Real.logb 2 D = lW - lU := by
      have : (D : ℝ) = 𝒲.card / 𝒰.card := by
        rw [eq_div_iff (by positivity)]; exact_mod_cast hDmul
      rw [this, Real.logb_div (by positivity) (by positivity)]
    calc Real.logb 2 L ≤ Real.logb 2 ((𝒱.card : ℝ) / D * (Real.log 𝒰.card + 2)) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) hLle
      _ = lV - Real.logb 2 D + Real.logb 2 (Real.log 𝒰.card + 2) := by
          rw [Real.logb_mul (by positivity) (by positivity),
            Real.logb_div (by positivity) (by positivity)]
      _ ≤ lV - (lW - lU) + err := by
          rw [hDl]
          have : Real.logb 2 (Real.log 𝒰.card + 2) ≤ err :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
          linarith
      _ = lV - lW + lU + err := by ring
  -- the entropies of `Y`
  have hold : ∀ T ⊆ S₀, Y.entropy T = Real.logb 2 (Tm c m (X.joint T)).card :=
    fun T hT => akRV_old haS hT
  have hA0 : Y.entropy {a} ≤ Real.logb 2 L := by
    have h := akRV_A_le (a := a) (S₀ := S₀) hcov hCS (∅ : Finset α)
    rw [union_empty, FinRV.entropy_empty, sub_zero] at h
    exact h
  have hUA : Y.entropy (insert a U₀) = Y.entropy U₀ := akRV_UA haS hU
  -- the eventual bounds at `m`
  have hT := fun T (hT : T ⊆ S₀) => hm1 T (mem_powerset.mpr hT)
  have hB := fun B (hB : B ⊆ U₀) => hm2 B (mem_powerset.mpr hB)
  have herrδ : err / n < δ := by rw [herr, hn]; exact hm3
  have hVδ := hT V₀ hV
  have hUδ := hT U₀ hU
  have hWδ := hB U₀ subset_rfl
  refine ⟨n, Y, hnpos, subset_rfl, ?_, hUA, ?_, ?_⟩
  · intro T hTS
    rw [hold T hTS]
    exact (hT T hTS).le.trans (by linarith)
  · intro B hBU
    have hup := akRV_BA_le hcov hCS haS hU hfV hBU
    rw [Real.logb_div (by exact_mod_cast (card_pos.mpr ((T0_nonempty c m).image _)).ne')
      (by exact_mod_cast h𝒱.ne')] at hup
    have hlow := akRV_UBA_le hcov hCS haS hU hBU
    rw [Real.logb_div (by exact_mod_cast h𝒲.ne')
      (by exact_mod_cast (card_pos.mpr ((T0_nonempty c m).image _)).ne')] at hlow
    rw [hUA, hold U₀ hU] at hlow
    have hBδ := hB B hBU
    set lB := Real.logb 2 (Tm c m (pairB X V₀ B)).card
    have e1 : Y.entropy (B ∪ {a}) - Y.entropy {a} ≤ lB - lV := hup
    have e2 : lB - lV - err ≤ Y.entropy (B ∪ {a}) - Y.entropy {a} := by linarith
    have f1 : (Y.entropy (B ∪ {a}) - Y.entropy {a}) / n ≤ lB / n - lV / n := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right e1 hnpos.le
    have f2 : lB / n - lV / n - err / n ≤ (Y.entropy (B ∪ {a}) - Y.entropy {a}) / n := by
      rw [← sub_div, ← sub_div]; exact div_le_div_of_nonneg_right e2 hnpos.le
    rw [abs_le]
    rw [abs_lt] at hBδ hVδ
    constructor <;> linarith
  · intro T hTS
    have h := akRV_A_le (a := a) (S₀ := S₀) hcov hCS T
    rw [show ({a} : Finset α) ∪ T = insert a T from rfl] at h
    have e1 : Y.entropy (insert a T) ≤ Y.entropy T + (lV - lW + lU + err) := by linarith
    have f1 : Y.entropy (insert a T) / n ≤ Y.entropy T / n + (lV / n - lW / n + lU / n + err / n) := by
      have := div_le_div_of_nonneg_right e1 hnpos.le
      rw [add_div, add_div, add_div, sub_div] at this
      linarith
    rw [abs_lt] at hVδ hUδ hWδ
    have hW' : X.entropy (U₀ ∪ V₀) - δ < lW / n := by linarith
    linarith

end CQC.AK
