import OpenProblems.DescUnary.Expect

/-!
# 015: the intermediate claims in the proofs of Theorems `una:thm:det` and `una:thm:weighted`

The inequalities stated inside the two proofs, as separate statements, and the remark that the
new upper bound resolves the leading term.

* `length_capsOf_le_sum`, `card_capsOf_values`: the blocks. Splitting the `r` interval lengths
  `ls` (of total length `m`) into blocks of capacity at most `b` gives at most `m/b + r` blocks
  (`length_capsOf`), at most `m` blocks, and at most `r + 1` distinct capacities.
* `m₂_eq_zero`: if `m = 0`, a single type `π` is realized and `∀x π(x)` defines `𝔐`.
* `abs_C_sub_le`: Theorem `una:thm:det` in the form `|C(𝔐) − 3m| ≤ (K'_τ + 3) √(1 + m)`.
* `sum_sq_chain`: `1 − Σ_π q_π² ≤ 1 − q₍₁₎² ≤ 2 (1 − q₍₁₎) ≤ 2 (t − 1) q₍₂₎`.
* `E_chain`: the display in the proof of Theorem `una:thm:weighted`, with `x = n q₍₂₎`:
  `E|m − x| ≤ E max_π |N_π − n q_π| ≤ (Σ_π E(N_π − n q_π)²)^{1/2} = √(n (1 − Σ_π q_π²))
  ≤ √(2 (t − 1) x)`.
* `E_sqrt_chain`: `E √(1 + m) ≤ √(1 + x + √(2 (t − 1) x)) ≤ t (1 + √x)` (Jensen's inequality).
* `leading_term`: along any sequence of structures with `m₂ → ∞`, `C(𝔐)/(3 m₂(𝔐)) → 1`.
-/

namespace OpenProblems

open Dissertation

namespace DescUnary

open FO Filter Topology

variable {k : ℕ}

/-! ## The blocks -/

/-- Every block is non-empty, so there are at most `m` blocks. -/
theorem length_capsOf_le_sum {b : ℕ} (hb : 0 < b) (ls : List ℕ) :
    (capsOf b ls).length ≤ ls.sum := by
  rw [← sum_capsOf b ls]
  exact length_le_sum_of_one_le _ fun c hc => (mem_capsOf hb ls c hc).1

/-- All blocks but at most one per interval have the full capacity `b`, so there are at most
`r + 1` distinct capacities. -/
theorem card_capsOf_values (b : ℕ) (ls : List ℕ) :
    (capsOf b ls).toFinset.card ≤ ls.length + 1 := by
  have hsub : (capsOf b ls).toFinset ⊆
      insert b ((capsOf b ls).filter (fun c => c ≠ b)).toFinset := by
    intro c hc
    rw [Finset.mem_insert, List.mem_toFinset, List.mem_filter]
    rw [List.mem_toFinset] at hc
    by_cases h : c = b
    · exact Or.inl h
    · exact Or.inr ⟨hc, by simpa using h⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le b ((capsOf b ls).filter (fun c => c ≠ b)).toFinset
  have h3 := List.toFinset_card_le (l := (capsOf b ls).filter (fun c => c ≠ b))
  have h4 := length_filter_capsOf b ls
  omega

/-! ## The case `m = 0` -/

/-- **The case `m = 0` of the upper bound.** If the second-largest multiplicity is `0`, then a
single type `π` is realized, the sentence `∀x π(x)` defines `𝔐` among the structures on `n`
elements, and `C(𝔐) ≤ 2k + 3`. -/
theorem m₂_eq_zero {n : ℕ} (I : (uvoc k).Interp (Fin n)) (h : m₂ I = 0) :
    ∃ π : UType k, (∀ a, typeOf I a = π) ∧
      DefinesAmongCard (.all 0 (tyF π 0) : Fml (uvoc k)) n I ∧ C I ≤ 2 * k + 3 := by
  have hsame : ∀ a b : Fin n, typeOf I a = typeOf I b := by
    intro a b
    by_contra hab
    have h1 : 1 ≤ mult I (typeOf I a) := (mult_pos_iff I _).mpr ⟨a, rfl⟩
    have h2 : 1 ≤ mult I (typeOf I b) := (mult_pos_iff I _).mpr ⟨b, rfl⟩
    have h3 := min_le_second (mult I) hab
    unfold m₂ at h
    omega
  obtain ⟨π, hπ⟩ : ∃ π : UType k, ∀ a : Fin n, typeOf I a = π := by
    rcases Nat.lt_or_ge n 1 with hn | hn
    · exact ⟨fun _ => false, fun a => absurd a.2 (by omega)⟩
    · exact ⟨typeOf I ⟨0, by omega⟩, fun a => hsame a _⟩
  have hdef := defines_const I π hπ
  refine ⟨π, hπ, hdef, ?_⟩
  have h1 := C_le hdef
  have h2 := size_tyF_le π 0
  simp only [Fml.size] at h1
  omega

/-! ## Theorem `una:thm:det` with an increased constant -/

/-- Theorem `una:thm:det` in the form used for the expectation:
`|C(𝔐) − 3m| ≤ (K'_τ + 3) √(1 + m)`. -/
theorem abs_C_sub_le {n : ℕ} (I : (uvoc k).Interp (Fin n)) :
    |(C I : ℝ) - 3 * m₂ I| ≤ (Kdet k + 3) * Real.sqrt (m₂ I + 1) := by
  obtain ⟨h1, h2⟩ := det_bounds I
  have hK0 := Kdet_nonneg k
  have hs1 : 1 ≤ Real.sqrt ((m₂ I : ℝ) + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((m₂ I : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg (m₂ I) : (0 : ℝ) ≤ m₂ I)])
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

/-! ## The variance bound -/

/-- The largest value `q₍₁₎` of `q`. -/
noncomputable def firstR (q : UType k → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty q

/-- **The chain `1 − Σ q_π² ≤ 1 − q₍₁₎² ≤ 2(1 − q₍₁₎) ≤ 2(t − 1) q₍₂₎`** for a law `q`, with
`t = 2^k`. -/
theorem sum_sq_chain (q : UType k → ℝ) (hq0 : ∀ π, 0 ≤ q π) (hq1 : ∑ π, q π = 1) :
    1 - ∑ π, q π ^ 2 ≤ 1 - firstR q ^ 2 ∧ 1 - firstR q ^ 2 ≤ 2 * (1 - firstR q) ∧
      2 * (1 - firstR q) ≤ 2 * ((2 : ℝ) ^ k - 1) * secondR q := by
  obtain ⟨π₀, -, h₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := UType k)) q
  have h₀' : firstR q = q π₀ := h₀
  have hmax : ∀ π, q π ≤ q π₀ := fun π => by
    rw [← h₀']
    exact Finset.le_sup' q (Finset.mem_univ π)
  rw [h₀']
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
  refine ⟨by linarith, by nlinarith [sq_nonneg (1 - q π₀)], by linarith⟩

/-! ## The display in the proof of Theorem `una:thm:weighted` -/

/-- The largest deviation `max_π |N_π − n q_π|` of the type counts from their means. -/
noncomputable def devMax {n : ℕ} (q : UType k → ℝ) (ω : Fin n → UType k) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun π => |(cnt ω π : ℝ) - n * q π|

theorem le_devMax {n : ℕ} (q : UType k → ℝ) (ω : Fin n → UType k) (π : UType k) :
    |(cnt ω π : ℝ) - n * q π| ≤ devMax q ω :=
  Finset.le_sup' (fun π => |(cnt ω π : ℝ) - n * q π|) (Finset.mem_univ π)

theorem devMax_le_sqrt {n : ℕ} (q : UType k → ℝ) (ω : Fin n → UType k) :
    devMax q ω ≤ Real.sqrt (∑ π, ((cnt ω π : ℝ) - n * q π) ^ 2) := by
  obtain ⟨π, -, h⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := UType k))
    fun π => |(cnt ω π : ℝ) - n * q π|
  have h' : devMax q ω = |(cnt ω π : ℝ) - n * q π| := h
  rw [h']
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun π => ((cnt ω π : ℝ) - n * q π) ^ 2)
    (fun π _ => sq_nonneg _) (Finset.mem_univ π)

/-- **The display in the proof of Theorem `una:thm:weighted`.** With `N_π` the count of type `π`,
`m` the second-largest count and `x = n q₍₂₎`:
`E|m − x| ≤ E max_π |N_π − n q_π| ≤ (Σ_π E(N_π − n q_π)²)^{1/2} = √(n (1 − Σ_π q_π²))`
and `√(n (1 − Σ_π q_π²)) ≤ √(2 (t − 1) x)`. -/
theorem E_chain (q : UType k → ℝ) (hq0 : ∀ π, 0 ≤ q π) (hq1 : ∑ π, q π = 1) (n : ℕ) :
    ∑ ω : Fin n → UType k, wt q ω * |(m₂ (structOf ω) : ℝ) - n * secondR q| ≤
        ∑ ω : Fin n → UType k, wt q ω * devMax q ω ∧
      ∑ ω : Fin n → UType k, wt q ω * devMax q ω ≤
        Real.sqrt (∑ π, ∑ ω : Fin n → UType k, wt q ω * ((cnt ω π : ℝ) - n * q π) ^ 2) ∧
      ∑ π, ∑ ω : Fin n → UType k, wt q ω * ((cnt ω π : ℝ) - n * q π) ^ 2 =
        n * (1 - ∑ π, q π ^ 2) ∧
      Real.sqrt (n * (1 - ∑ π, q π ^ 2)) ≤
        Real.sqrt (2 * ((2 : ℝ) ^ k - 1) * (n * secondR q)) := by
  have hw := wt_nonneg (n := n) hq0
  have hw1 := sum_wt (n := n) hq1
  have hswap : ∑ π, ∑ ω : Fin n → UType k, wt q ω * ((cnt ω π : ℝ) - n * q π) ^ 2 =
      ∑ ω : Fin n → UType k, wt q ω * ∑ π, ((cnt ω π : ℝ) - n * q π) ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  have hEZ : ∑ π, ∑ ω : Fin n → UType k, wt q ω * ((cnt ω π : ℝ) - n * q π) ^ 2 =
      n * (1 - ∑ π, q π ^ 2) := by
    rw [hswap, sum_E_dev_sq hq1]
  refine ⟨?_, ?_, hEZ, ?_⟩
  · refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hw ω)
    have e1 : (m₂ (structOf ω) : ℝ) = secondR (fun π => (cnt ω π : ℝ)) := by
      unfold m₂
      rw [← secondR_natCast]
      simp only [mult_structOf]
    have e2 : (n : ℝ) * secondR q = secondR (fun π => (n : ℝ) * q π) := by
      rw [secondR_const_mul q (Nat.cast_nonneg n)]
    rw [e1, e2]
    exact secondR_lip _ _ fun π => le_devMax q ω π
  · rw [hswap]
    refine le_trans (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (devMax_le_sqrt q ω) (hw ω)) ?_
    exact E_sqrt_le _ _ hw hw1 fun ω => Finset.sum_nonneg fun π _ => sq_nonneg _
  · apply Real.sqrt_le_sqrt
    have h := mul_le_mul_of_nonneg_left (one_sub_sum_sq_le q hq0 hq1)
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    calc (n : ℝ) * (1 - ∑ π, q π ^ 2) ≤ n * (2 * ((2 : ℝ) ^ k - 1) * secondR q) := h
      _ = 2 * ((2 : ℝ) ^ k - 1) * (n * secondR q) := by ring

/-- **Jensen's inequality for the square root.** With `x = n q₍₂₎` and `t = 2^k`:
`E √(1 + m) ≤ √(1 + x + √(2 (t − 1) x)) ≤ t (1 + √x)`. -/
theorem E_sqrt_chain (q : UType k → ℝ) (hq0 : ∀ π, 0 ≤ q π) (hq1 : ∑ π, q π = 1) (n : ℕ) :
    ∑ ω : Fin n → UType k, wt q ω * Real.sqrt (1 + m₂ (structOf ω)) ≤
        Real.sqrt (1 + n * secondR q + Real.sqrt (2 * ((2 : ℝ) ^ k - 1) * (n * secondR q))) ∧
      Real.sqrt (1 + n * secondR q + Real.sqrt (2 * ((2 : ℝ) ^ k - 1) * (n * secondR q))) ≤
        (2 : ℝ) ^ k * (1 + Real.sqrt (n * secondR q)) := by
  obtain ⟨h1, h2, h3, h4⟩ := E_chain q hq0 hq1 n
  have hw := wt_nonneg (n := n) hq0
  have hw1 := sum_wt (n := n) hq1
  set x : ℝ := n * secondR q with hx
  set t : ℝ := (2 : ℝ) ^ k with ht
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg n) (secondR_nonneg q hq0)
  have ht1 : 1 ≤ t := one_le_pow₀ (by norm_num)
  have habs : ∑ ω : Fin n → UType k, wt q ω * |(m₂ (structOf ω) : ℝ) - x| ≤
      Real.sqrt (2 * (t - 1) * x) := by
    rw [h3] at h2
    linarith
  have hEm : ∑ ω : Fin n → UType k, wt q ω * (1 + (m₂ (structOf ω) : ℝ)) ≤
      1 + x + Real.sqrt (2 * (t - 1) * x) := by
    have hpt : ∀ ω : Fin n → UType k, wt q ω * (1 + (m₂ (structOf ω) : ℝ)) ≤
        wt q ω * (1 + x) + wt q ω * |(m₂ (structOf ω) : ℝ) - x| := by
      intro ω
      have := le_abs_self ((m₂ (structOf ω) : ℝ) - x)
      have := hw ω
      nlinarith
    calc ∑ ω : Fin n → UType k, wt q ω * (1 + (m₂ (structOf ω) : ℝ))
        ≤ ∑ ω : Fin n → UType k,
            (wt q ω * (1 + x) + wt q ω * |(m₂ (structOf ω) : ℝ) - x|) :=
          Finset.sum_le_sum fun ω _ => hpt ω
      _ = (1 + x) + ∑ ω : Fin n → UType k, wt q ω * |(m₂ (structOf ω) : ℝ) - x| := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
      _ ≤ 1 + x + Real.sqrt (2 * (t - 1) * x) := by linarith
  constructor
  · refine le_trans (E_sqrt_le _ (fun ω => 1 + (m₂ (structOf ω) : ℝ)) hw hw1
      fun ω => by positivity) ?_
    exact Real.sqrt_le_sqrt hEm
  · have hsx := Real.sqrt_nonneg x
    have hsxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
    have hsq : Real.sqrt (2 * (t - 1) * x) ≤ t * Real.sqrt x := by
      have e : t * Real.sqrt x = Real.sqrt (t ^ 2 * x) := by
        rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq (by linarith)]
      rw [e]
      apply Real.sqrt_le_sqrt
      nlinarith [mul_nonneg (sq_nonneg (t - 1)) hx0]
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ t * (1 + Real.sqrt x))]
    apply Real.sqrt_le_sqrt
    have h1 : 0 ≤ t ^ 2 - 1 := by nlinarith
    have h2 : 0 ≤ 2 * t ^ 2 - t := by nlinarith
    nlinarith [mul_nonneg h1 hx0, mul_nonneg h2 hsx, hsxx]

/-! ## The leading term -/

theorem abs_C_div_sub_one {n : ℕ} (I : (uvoc k).Interp (Fin n)) (hm : 1 ≤ m₂ I) :
    |(C I : ℝ) / (3 * m₂ I) - 1| ≤ (Kdet k + 3) * (1 + Real.sqrt (m₂ I)) / (3 * m₂ I) := by
  have hm1 : (1 : ℝ) ≤ m₂ I := by exact_mod_cast hm
  have hpos : (0 : ℝ) < 3 * m₂ I := by linarith
  have e : (C I : ℝ) / (3 * m₂ I) - 1 = ((C I : ℝ) - 3 * m₂ I) / (3 * m₂ I) := by
    rw [sub_div, div_self hpos.ne']
  rw [e, abs_div, abs_of_pos hpos]
  apply (div_le_div_iff_of_pos_right hpos).mpr
  refine le_trans (abs_C_sub_le I) (mul_le_mul_of_nonneg_left ?_ (by linarith [Kdet_nonneg k]))
  have hm0 : (0 : ℝ) ≤ m₂ I := Nat.cast_nonneg _
  have h1 : (m₂ I : ℝ) + 1 ≤ (1 + Real.sqrt (m₂ I)) ^ 2 := by
    nlinarith [Real.sq_sqrt hm0, Real.sqrt_nonneg (m₂ I : ℝ)]
  calc Real.sqrt ((m₂ I : ℝ) + 1) ≤ Real.sqrt ((1 + Real.sqrt (m₂ I)) ^ 2) := Real.sqrt_le_sqrt h1
    _ = 1 + Real.sqrt (m₂ I) := Real.sqrt_sq (by positivity)

/-- **The leading term.** Along any sequence of structures over `τ` whose second-largest
multiplicity tends to infinity, `C(𝔐)/(3 m₂(𝔐)) → 1`. -/
theorem leading_term (N : ℕ → ℕ) (I : ∀ j, (uvoc k).Interp (Fin (N j)))
    (hm : Tendsto (fun j => m₂ (I j)) atTop atTop) :
    Tendsto (fun j => (C (I j) : ℝ) / (3 * m₂ (I j))) atTop (𝓝 1) := by
  have hmR : Tendsto (fun j => (m₂ (I j) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hb := (tendsto_bound (Kdet k + 3)).comp hmR
  have hlo : Tendsto (fun j => 1 - (Kdet k + 3) * (1 + Real.sqrt (m₂ (I j))) / (3 * m₂ (I j)))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hb
  have hhi : Tendsto (fun j => 1 + (Kdet k + 3) * (1 + Real.sqrt (m₂ (I j))) / (3 * m₂ (I j)))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hm.eventually_ge_atTop 1] with j hj
    have := abs_le.mp (abs_C_div_sub_one (I j) hj)
    linarith [this.1]
  · filter_upwards [hm.eventually_ge_atTop 1] with j hj
    have := abs_le.mp (abs_C_div_sub_one (I j) hj)
    linarith [this.2]

end DescUnary

end OpenProblems
