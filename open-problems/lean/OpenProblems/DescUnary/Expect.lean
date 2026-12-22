import OpenProblems.DescUnary.Det
import OpenProblems.DescUnary.SecondR
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# 015: Theorem `una:thm:weighted` (the expectation)

The types of the `n` elements are drawn independently from a law `q` on the `t = 2^k` complete
unary types. A draw is a function `ω : Fin n → UType k` (element `l` gets type `ω l`); it has
probability `wt q ω = ∏ₗ q(ω l)`, and `structOf ω` is the resulting structure `𝔐_n`. The
expectation of a quantity `f` is the explicit finite sum `Σ_ω wt q ω · f ω` over all type
assignments (product weights; no measure theory is involved).

* `weighted`: `E|C(𝔐_n) − 3nq₍₂₎| ≤ K_τ (1 + √(nq₍₂₎))` with `K_τ = 2^k (K'_τ + 6)`, where
  `K'_τ = Kdet k` is the constant of Theorem `una:thm:det`.
* `weighted_tendsto`: `E C(𝔐_n) ∼ 3nq₍₂₎`, i.e. the ratio tends to `1`, for any sequence of sizes
  `N j` and laws `Q j` with `N j · q₍₂₎(Q j) → ∞` (so also for a sequence of laws `q = q_n`).

The proof follows the manuscript: the second-largest count is `1`-Lipschitz in the counts
(`secondR_lip`), the mean square deviation of the counts is `n (1 − Σ q_π²) ≤ 2 (t − 1) n q₍₂₎`
(`sum_E_dev_sq`, `one_sub_sum_sq_le`), and the Cauchy–Schwarz (Jensen) inequality
`E √Z ≤ √(E Z)` (`E_sqrt_le`) combines them with Theorem `una:thm:det`.
-/

namespace OpenProblems

open Dissertation

namespace DescUnary

open FO Filter Topology

variable {k n : ℕ}

/-! ## The random structure -/

/-- The structure on `Fin n` in which element `l` has type `ω l`. -/
def structOf (ω : Fin n → UType k) : (uvoc k).Interp (Fin n) := fun i v => ω (v 0) i = true

theorem typeOf_structOf (ω : Fin n → UType k) (l : Fin n) : typeOf (structOf ω) l = ω l := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [typeOf_eq_true]
  rfl

/-- The number of elements of type `π` under the assignment `ω`. -/
def cnt (ω : Fin n → UType k) (π : UType k) : ℕ := (Finset.univ.filter fun l => ω l = π).card

theorem mult_structOf (ω : Fin n → UType k) (π : UType k) : mult (structOf ω) π = cnt ω π := by
  unfold mult cnt
  simp only [typeOf_structOf]

/-- The probability `∏ₗ q(ω l)` of the type assignment `ω`. -/
noncomputable def wt (q : UType k → ℝ) (ω : Fin n → UType k) : ℝ := ∏ l, q (ω l)

theorem sum_prod_types (g : Fin n → UType k → ℝ) :
    ∑ ω : Fin n → UType k, ∏ l, g l (ω l) = ∏ l, ∑ σ, g l σ := by
  rw [← Finset.sum_prod_piFinset Finset.univ g, Fintype.piFinset_univ]

section Moments

variable {q : UType k → ℝ}

theorem wt_nonneg (hq0 : ∀ π, 0 ≤ q π) (ω : Fin n → UType k) : 0 ≤ wt q ω :=
  Finset.prod_nonneg fun _ _ => hq0 _

theorem sum_wt (hq1 : ∑ π, q π = 1) : ∑ ω : Fin n → UType k, wt q ω = 1 := by
  have := sum_prod_types (n := n) (fun _ σ => q σ)
  simp only [hq1, Finset.prod_const_one] at this
  exact this

/-- The type of a single element has law `q`. -/
theorem marg1 (hq1 : ∑ π, q π = 1) (l : Fin n) (h : UType k → ℝ) :
    ∑ ω : Fin n → UType k, wt q ω * h (ω l) = ∑ σ, q σ * h σ := by
  have e : ∀ ω : Fin n → UType k, wt q ω * h (ω l) =
      ∏ j, (q (ω j) * if j = l then h (ω j) else 1) := by
    intro ω
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ l (fun j => h (ω j))]
    simp [wt]
  simp_rw [e]
  rw [sum_prod_types (fun j σ => q σ * if j = l then h σ else 1)]
  rw [Finset.prod_eq_single l]
  · simp
  · intro j _ hj
    simp [hj, hq1]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

/-- The types of two distinct elements are independent. -/
theorem marg2 (hq1 : ∑ π, q π = 1) {l l' : Fin n} (hll : l ≠ l') (h h' : UType k → ℝ) :
    ∑ ω : Fin n → UType k, wt q ω * (h (ω l) * h' (ω l')) =
      (∑ σ, q σ * h σ) * ∑ σ, q σ * h' σ := by
  have e : ∀ ω : Fin n → UType k, wt q ω * (h (ω l) * h' (ω l')) =
      ∏ j, (q (ω j) * ((if j = l then h (ω j) else 1) * if j = l' then h' (ω j) else 1)) := by
    intro ω
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ l (fun j => h (ω j)),
      Finset.prod_ite_eq' Finset.univ l' (fun j => h' (ω j))]
    simp [wt]
  simp_rw [e]
  rw [sum_prod_types
    (fun j σ => q σ * ((if j = l then h σ else 1) * if j = l' then h' σ else 1))]
  have hfac : ∀ j : Fin n, (∑ σ, q σ * ((if j = l then h σ else 1) * if j = l' then h' σ else 1)) =
      (if j = l then ∑ σ, q σ * h σ else 1) * (if j = l' then ∑ σ, q σ * h' σ else 1) := by
    intro j
    by_cases hj : j = l
    · subst hj
      simp [hll]
    · by_cases hj' : j = l'
      · subst hj'
        simp [hj]
      · simp [hj, hj', hq1]
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ l,
    Finset.prod_ite_eq' Finset.univ l']
  simp

/-- **Second moment of a count.** `E (N_π − n q_π)² = n q_π (1 − q_π)`. -/
theorem E_dev_sq (hq1 : ∑ π, q π = 1) (π : UType k) :
    ∑ ω : Fin n → UType k, wt q ω * ((cnt ω π : ℝ) - n * q π) ^ 2 = n * (q π * (1 - q π)) := by
  set Y : UType k → ℝ := fun σ => (if σ = π then 1 else 0) - q π with hY
  have hdev : ∀ ω : Fin n → UType k, (cnt ω π : ℝ) - n * q π = ∑ l, Y (ω l) := by
    intro ω
    simp only [hY, cnt, Finset.sum_sub_distrib, Finset.natCast_card_filter, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hY1 : ∑ σ, q σ * Y σ = 0 := by
    simp only [hY, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul, hq1, one_mul, sub_self]
  have hY2 : ∑ σ, q σ * (Y σ * Y σ) = q π * (1 - q π) := by
    have e : ∀ σ, q σ * (Y σ * Y σ) =
        (if σ = π then q σ else 0) * (1 - 2 * q π) + q σ * q π ^ 2 := by
      intro σ
      simp only [hY]
      split_ifs <;> ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hq1,
      Finset.sum_ite_eq' Finset.univ π, ite_eq_left (Finset.mem_univ π)]
    ring
  calc ∑ ω : Fin n → UType k, wt q ω * ((cnt ω π : ℝ) - n * q π) ^ 2
      = ∑ ω : Fin n → UType k, ∑ l, ∑ l', wt q ω * (Y (ω l) * Y (ω l')) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [hdev, sq, Finset.sum_mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
    _ = ∑ l, ∑ l', ∑ ω : Fin n → UType k, wt q ω * (Y (ω l) * Y (ω l')) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ l : Fin n, ∑ l' : Fin n, if l = l' then q π * (1 - q π) else 0 := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
        by_cases hll : l = l'
        · subst hll
          rw [ite_eq_left rfl, marg1 hq1 l (fun σ => Y σ * Y σ)]
          exact hY2
        · rw [ite_eq_right hll, marg2 hq1 hll Y Y, hY1, zero_mul]
    _ = n * (q π * (1 - q π)) := by
        simp [Finset.sum_ite_eq]

/-- `Σ_π E (N_π − n q_π)² = n (1 − Σ_π q_π²)`. -/
theorem sum_E_dev_sq (hq1 : ∑ π, q π = 1) :
    ∑ ω : Fin n → UType k, wt q ω * ∑ π, ((cnt ω π : ℝ) - n * q π) ^ 2 =
      n * (1 - ∑ π, q π ^ 2) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [E_dev_sq hq1]
  rw [← Finset.mul_sum]
  congr 1
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hq1, sq]

end Moments

/-- **Jensen's inequality for the square root** (by Cauchy–Schwarz): for weights `w ≥ 0` with
`Σ w = 1` and `Z ≥ 0`, `Σ w √Z ≤ √(Σ w Z)`. -/
theorem E_sqrt_le {ι : Type*} [Fintype ι] (w Z : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hZ : ∀ i, 0 ≤ Z i) : ∑ i, w i * Real.sqrt (Z i) ≤ Real.sqrt (∑ i, w i * Z i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * Real.sqrt (Z i))
  have e1 : ∀ i, Real.sqrt (w i) * (Real.sqrt (w i) * Real.sqrt (Z i)) =
      w i * Real.sqrt (Z i) := by
    intro i
    rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  have e2 : ∀ i, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw i)
  have e3 : ∀ i, (Real.sqrt (w i) * Real.sqrt (Z i)) ^ 2 = w i * Z i := by
    intro i
    rw [mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hZ i)]
  simp only [e1, e2, e3, hw1, one_mul] at hcs
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt hcs)

/-- The constant `K_τ = 2^k (K'_τ + 6)` of Theorem `una:thm:weighted`. -/
noncomputable def Kw (k : ℕ) : ℝ := 2 ^ k * (Kdet k + 6)

theorem Kdet_nonneg (k : ℕ) : 0 ≤ Kdet k := by
  unfold Kdet
  positivity

/-- **Theorem `una:thm:weighted`.** Draw the types of the `n` elements independently from a law
`q` on the complete unary types. Then

  `E |C(𝔐_n) − 3 n q₍₂₎| ≤ K_τ (1 + √(n q₍₂₎))`,  `K_τ = 2^k (K'_τ + 6)`,

where the expectation is the finite sum over all type assignments `ω : Fin n → UType k` with the
product weights `∏ₗ q(ω l)`, and `K_τ` depends only on `k`. -/
theorem weighted (q : UType k → ℝ) (hq0 : ∀ π, 0 ≤ q π) (hq1 : ∑ π, q π = 1) (n : ℕ) :
    ∑ ω : Fin n → UType k, wt q ω * |(C (structOf ω) : ℝ) - 3 * n * secondR q| ≤
      Kw k * (1 + Real.sqrt (n * secondR q)) := by
  -- notation
  set x : ℝ := n * secondR q with hx
  set t : ℝ := (2 : ℝ) ^ k with ht
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg n) (secondR_nonneg q hq0)
  have ht1 : 1 ≤ t := one_le_pow₀ (by norm_num)
  have hK0 := Kdet_nonneg k
  set m : (Fin n → UType k) → ℝ := fun ω => (m₂ (structOf ω) : ℝ) with hm
  set Z : (Fin n → UType k) → ℝ := fun ω => ∑ π, ((cnt ω π : ℝ) - n * q π) ^ 2 with hZ
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => Finset.sum_nonneg fun π _ => sq_nonneg _
  have hm0 : ∀ ω, 0 ≤ m ω := fun ω => Nat.cast_nonneg _
  have hw := wt_nonneg (n := n) hq0
  have hw1 := sum_wt (n := n) hq1
  -- the second-largest count is close to `x`
  have hlip : ∀ ω, |m ω - x| ≤ Real.sqrt (Z ω) := by
    intro ω
    have e1 : m ω = secondR (fun π => (cnt ω π : ℝ)) := by
      simp only [hm, m₂]
      rw [← secondR_natCast]
      simp only [mult_structOf]
    have e2 : x = secondR (fun π => (n : ℝ) * q π) := by
      rw [secondR_const_mul q (Nat.cast_nonneg n)]
    rw [e1, e2]
    apply secondR_lip
    intro π
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact Finset.single_le_sum (f := fun π => ((cnt ω π : ℝ) - n * q π) ^ 2)
      (fun π _ => sq_nonneg _) (Finset.mem_univ π)
  -- Theorem `una:thm:det`
  have hdet : ∀ ω, |(C (structOf ω) : ℝ) - 3 * m ω| ≤ (Kdet k + 3) * Real.sqrt (m ω + 1) := by
    intro ω
    obtain ⟨h1, h2⟩ := det_bounds (structOf ω)
    have hs1 : 1 ≤ Real.sqrt (m ω + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (m ω + 1) := Real.sqrt_le_sqrt (by linarith [hm0 ω])
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  have hpt : ∀ ω, |(C (structOf ω) : ℝ) - 3 * n * secondR q| ≤
      (Kdet k + 3) * Real.sqrt (m ω + 1) + 3 * Real.sqrt (Z ω) := by
    intro ω
    have e : (C (structOf ω) : ℝ) - 3 * n * secondR q =
        ((C (structOf ω) : ℝ) - 3 * m ω) + 3 * (m ω - x) := by
      rw [hx]; ring
    rw [e]
    calc |((C (structOf ω) : ℝ) - 3 * m ω) + 3 * (m ω - x)|
        ≤ |(C (structOf ω) : ℝ) - 3 * m ω| + |3 * (m ω - x)| := abs_add_le _ _
      _ = |(C (structOf ω) : ℝ) - 3 * m ω| + 3 * |m ω - x| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ _ := by linarith [hdet ω, hlip ω]
  -- the mean square deviation
  have hEZ : ∑ ω, wt q ω * Z ω ≤ 2 * (t - 1) * x := by
    rw [hZ]
    simp only
    rw [sum_E_dev_sq hq1]
    have := one_sub_sum_sq_le q hq0 hq1
    rw [hx]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hsq : Real.sqrt (2 * (t - 1) * x) ≤ t * Real.sqrt x := by
    have e : t * Real.sqrt x = Real.sqrt (t ^ 2 * x) := by
      rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq (by linarith)]
    rw [e]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sq_nonneg (t - 1)) hx0]
  have hESZ : ∑ ω, wt q ω * Real.sqrt (Z ω) ≤ t * Real.sqrt x :=
    le_trans (E_sqrt_le _ Z hw hw1 hZ0) (le_trans (Real.sqrt_le_sqrt hEZ) hsq)
  -- the square root of the second-largest count
  have hEm : ∑ ω, wt q ω * (m ω + 1) ≤ 1 + x + t * Real.sqrt x := by
    have : ∀ ω, wt q ω * (m ω + 1) ≤ wt q ω * (x + 1) + wt q ω * Real.sqrt (Z ω) := by
      intro ω
      have := (abs_le.mp (hlip ω)).2
      have := hw ω
      nlinarith
    calc ∑ ω, wt q ω * (m ω + 1)
        ≤ ∑ ω, (wt q ω * (x + 1) + wt q ω * Real.sqrt (Z ω)) := Finset.sum_le_sum fun ω _ => this ω
      _ = (x + 1) + ∑ ω, wt q ω * Real.sqrt (Z ω) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
      _ ≤ 1 + x + t * Real.sqrt x := by linarith
  have hsx := Real.sqrt_nonneg x
  have hsxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
  have hESm : ∑ ω, wt q ω * Real.sqrt (m ω + 1) ≤ t * (1 + Real.sqrt x) := by
    refine le_trans (E_sqrt_le _ (fun ω => m ω + 1) hw hw1 fun ω => by linarith [hm0 ω]) ?_
    refine le_trans (Real.sqrt_le_sqrt hEm) ?_
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ t * (1 + Real.sqrt x))]
    apply Real.sqrt_le_sqrt
    have h1 : 0 ≤ t ^ 2 - 1 := by nlinarith
    have h2 : 0 ≤ 2 * t ^ 2 - t := by nlinarith
    nlinarith [mul_nonneg h1 hx0, mul_nonneg h2 hsx, hsxx]
  -- assembling
  calc ∑ ω, wt q ω * |(C (structOf ω) : ℝ) - 3 * n * secondR q|
      ≤ ∑ ω, wt q ω * ((Kdet k + 3) * Real.sqrt (m ω + 1) + 3 * Real.sqrt (Z ω)) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hw ω)
    _ = (Kdet k + 3) * ∑ ω, wt q ω * Real.sqrt (m ω + 1) +
          3 * ∑ ω, wt q ω * Real.sqrt (Z ω) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        ring
    _ ≤ (Kdet k + 3) * (t * (1 + Real.sqrt x)) + 3 * (t * Real.sqrt x) := by
        have h3 : (0 : ℝ) ≤ Kdet k + 3 := by linarith
        nlinarith
    _ ≤ Kw k * (1 + Real.sqrt x) := by
        unfold Kw
        rw [← ht]
        nlinarith

/-- `K (1 + √x) / (3x) → 0` as `x → ∞`. -/
theorem tendsto_bound (K : ℝ) :
    Tendsto (fun x : ℝ => K * (1 + Real.sqrt x) / (3 * x)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h2 : Tendsto (fun x : ℝ => (Real.sqrt x)⁻¹) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at this
    refine this.congr fun x => ?_
    simp only [Function.comp, Real.sqrt_inv]
  have h3 : Tendsto (fun x : ℝ => K / 3 * (x⁻¹ + (Real.sqrt x)⁻¹)) atTop
      (𝓝 (K / 3 * (0 + 0))) :=
    (h1.add h2).const_mul (K / 3)
  rw [add_zero, mul_zero] at h3
  apply h3.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  field_simp
  have e : K * Real.sqrt x * (1 + Real.sqrt x) = K * Real.sqrt x + K * (Real.sqrt x * Real.sqrt x) := by
    ring
  rw [e, hs]
  ring

/-- The ratio bound behind `weighted_tendsto`. -/
theorem weighted_ratio_bound (N : ℕ) (Q : UType k → ℝ) (hQ0 : ∀ π, 0 ≤ Q π)
    (hQ1 : ∑ π, Q π = 1) (hj : 0 < (N : ℝ) * secondR Q) :
    |(∑ ω : Fin N → UType k, wt Q ω * (C (structOf ω) : ℝ)) / (3 * N * secondR Q) - 1| ≤
      Kw k * (1 + Real.sqrt ((N : ℝ) * secondR Q)) / (3 * ((N : ℝ) * secondR Q)) := by
  set x := (N : ℝ) * secondR Q with hxj
  have hw1 := sum_wt (n := N) hQ1
  have hbound := weighted Q hQ0 hQ1 N
  rw [← hxj] at hbound
  have hdiff : |(∑ ω : Fin N → UType k, wt Q ω * (C (structOf ω) : ℝ)) - 3 * x| ≤
      Kw k * (1 + Real.sqrt x) := by
    have e : (∑ ω : Fin N → UType k, wt Q ω * (C (structOf ω) : ℝ)) - 3 * x =
        ∑ ω : Fin N → UType k, wt Q ω * ((C (structOf ω) : ℝ) - 3 * N * secondR Q) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, hxj]
      ring
    rw [e]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (le_of_eq ?_) hbound)
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [abs_mul, abs_of_nonneg (wt_nonneg hQ0 ω)]
  have h3x : 3 * (N : ℝ) * secondR Q = 3 * x := by rw [hxj]; ring
  rw [h3x]
  have hx3 : 0 < 3 * x := by linarith
  rw [div_sub_one hx3.ne', abs_div, abs_of_pos hx3]
  exact div_le_div_of_nonneg_right hdiff hx3.le

/-- **Asymptotics in Theorem `una:thm:weighted`.** For any sequence of domain sizes `N j` and laws
`Q j` with `N j · q₍₂₎(Q j) → ∞`, the expected description complexity is asymptotic to
`3 N j q₍₂₎(Q j)`: the ratio tends to `1`. -/
theorem weighted_tendsto (N : ℕ → ℕ) (Q : ℕ → UType k → ℝ) (hQ0 : ∀ j π, 0 ≤ Q j π)
    (hQ1 : ∀ j, ∑ π, Q j π = 1)
    (hx : Tendsto (fun j => (N j : ℝ) * secondR (Q j)) atTop atTop) :
    Tendsto (fun j => (∑ ω : Fin (N j) → UType k, wt (Q j) ω * (C (structOf ω) : ℝ)) /
      (3 * N j * secondR (Q j))) atTop (𝓝 1) := by
  have hb := (tendsto_bound (Kw k)).comp hx
  have hlo : Tendsto (fun j => 1 - ((fun x : ℝ => Kw k * (1 + Real.sqrt x) / (3 * x)) ∘
      fun j => (N j : ℝ) * secondR (Q j)) j) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hb
  have hhi : Tendsto (fun j => 1 + ((fun x : ℝ => Kw k * (1 + Real.sqrt x) / (3 * x)) ∘
      fun j => (N j : ℝ) * secondR (Q j)) j) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hb
  have key : ∀ᶠ j in atTop, |(∑ ω : Fin (N j) → UType k, wt (Q j) ω * (C (structOf ω) : ℝ)) /
      (3 * N j * secondR (Q j)) - 1| ≤ ((fun x : ℝ => Kw k * (1 + Real.sqrt x) / (3 * x)) ∘
        fun j => (N j : ℝ) * secondR (Q j)) j := by
    filter_upwards [hx.eventually (eventually_gt_atTop 0)] with j hj
    exact weighted_ratio_bound (N j) (Q j) (hQ0 j) (hQ1 j) hj
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [key] with j hj
    linarith [(abs_le.mp hj).1]
  · filter_upwards [key] with j hj
    linarith [(abs_le.mp hj).2]

/-- The case of a fixed law `q` with `q₍₂₎ > 0`: `E C(𝔐_n) / (3 n q₍₂₎) → 1`. -/
theorem weighted_tendsto_fixed (q : UType k → ℝ) (hq0 : ∀ π, 0 ≤ q π) (hq1 : ∑ π, q π = 1)
    (hq2 : 0 < secondR q) :
    Tendsto (fun n : ℕ => (∑ ω : Fin n → UType k, wt q ω * (C (structOf ω) : ℝ)) /
      (3 * n * secondR q)) atTop (𝓝 1) :=
  weighted_tendsto (fun n => n) (fun _ => q) (fun _ => hq0) (fun _ => hq1)
    (Tendsto.atTop_mul_const hq2 tendsto_natCast_atTop_atTop)

end DescUnary

end OpenProblems
