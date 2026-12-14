import CQC.AK.Approx
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Lemma 3 (entropy extension), proved from the background facts

`almostEnt_akClosed`: the class `C` (`AlmostEnt`) has the Ahlswede–Körner extension property.
Following the note: approximate a member of `C` by a positive multiple of an entropy vector,
approximate that by a rational law (`RationalApprox`), extend it (`approx_AK`), divide by `n`,
and take a convergent subsequence of the extended vectors (Bolzano–Weierstrass); the new
coordinates are bounded by `H(T a) ≤ H(T) + log₂ L`.

`lemma3`: `Lemma3 α` (as used in `CQC/Main.lean`) follows from the background facts.
-/

open Finset Filter Topology

namespace CQC.AK

variable {α : Type} [DecidableEq α]

/-- A sequence within `C / (k + 1)` of `L` converges to `L` along any subsequence. -/
theorem tendsto_of_bound {u : ℕ → ℝ} {L C : ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (h : ∀ k, |u k - L| ≤ C / (k + 1)) : Tendsto (fun j => u (φ j)) atTop (𝓝 L) := by
  have h0 : Tendsto (fun j : ℕ => C / ((j : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
    simp only [mul_zero] at this
    refine this.congr fun j => ?_
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun j => norm_nonneg _) _ h0
  intro j
  rw [Real.norm_eq_abs]
  have hC : 0 ≤ C := le_trans (abs_nonneg _) ((h 0).trans (by simp))
  calc |u (φ j) - L| ≤ C / ((φ j : ℝ) + 1) := h (φ j)
    _ ≤ C / ((j : ℝ) + 1) := by
        apply div_le_div_of_nonneg_left hC (by positivity)
        have := hφ.id_le j
        exact_mod_cast Nat.add_le_add_right this 1

/-- **Step 1**: approximate extensions with bounded new coordinates. -/
theorem approx_step (hTC : TypeClassBound) (hRA : RationalApprox α) (hCS : CondSupport α)
    {h : Finset α → ℝ} {S : Finset α}
    (happ : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ X : FinRV α,
      X.support ⊆ S ∧ ∀ T ⊆ S, |h T - c * X.entropy T| ≤ ε)
    (a : α) (U₀ V₀ : Finset α) (hU : U₀ ⊆ S.erase a) (hV : V₀ ⊆ S.erase a)
    (R₀ : ℝ) (hR₀ : ∀ T ⊆ S.erase a, |h T| ≤ R₀) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ Y : FinRV α, Y.support ⊆ insert a (S.erase a) ∧
      (∀ T ⊆ S.erase a, |c * Y.entropy T - h T| ≤ 3 * ε) ∧
      c * Y.entropy (insert a U₀) = c * Y.entropy U₀ ∧
      (∀ B ⊆ U₀, |(c * Y.entropy (B ∪ {a}) - c * Y.entropy {a}) - (h (B ∪ V₀) - h V₀)| ≤ 5 * ε) ∧
      (∀ T ⊆ insert a (S.erase a), 0 ≤ c * Y.entropy T ∧ c * Y.entropy T ≤ 4 * R₀ + 10) := by
  classical
  have hS₀ : S.erase a ⊆ S := erase_subset _ _
  obtain ⟨c₁, hc₁, X, -, hX⟩ := happ ε hε
  obtain ⟨cr, hcr, hXr⟩ := hRA X (ε / c₁) (by positivity)
  set X' := X.reweight cr hcr
  obtain ⟨n, Y, hn, hYS, h1, h2, h3, h4⟩ := approx_AK hTC hCS X' cr hcr (fun ω => rfl) a (S.erase a)
    U₀ V₀ (notMem_erase a S) hU hV (ε / c₁) (by positivity)
  refine ⟨c₁ / n, by positivity, Y, hYS, ?_, ?_, ?_, ?_⟩
  · intro T hT
    have e1 := h1 T hT
    have e2 := hXr T
    have e3 := hX T (hT.trans hS₀)
    have k1 : |c₁ / n * Y.entropy T - c₁ * X'.entropy T| ≤ ε := by
      rw [show c₁ / n * Y.entropy T - c₁ * X'.entropy T = c₁ * (Y.entropy T / n - X'.entropy T)
        by ring, abs_mul, abs_of_pos hc₁]
      calc c₁ * |Y.entropy T / n - X'.entropy T| ≤ c₁ * (ε / c₁) :=
            mul_le_mul_of_nonneg_left e1 hc₁.le
        _ = ε := by field_simp
    have k2 : |c₁ * X'.entropy T - c₁ * X.entropy T| ≤ ε := by
      rw [← mul_sub, abs_mul, abs_of_pos hc₁]
      calc c₁ * |X'.entropy T - X.entropy T| ≤ c₁ * (ε / c₁) :=
            mul_le_mul_of_nonneg_left e2 hc₁.le
        _ = ε := by field_simp
    rw [abs_le] at k1 k2 e3 ⊢
    constructor <;> linarith
  · rw [h2]
  · intro B hB
    have e1 := h3 B hB
    have hBV : B ∪ V₀ ⊆ S.erase a := union_subset (hB.trans hU) hV
    have k1 : |(c₁ / n * Y.entropy (B ∪ {a}) - c₁ / n * Y.entropy {a}) -
        c₁ * (X'.entropy (B ∪ V₀) - X'.entropy V₀)| ≤ ε := by
      rw [show (c₁ / n * Y.entropy (B ∪ {a}) - c₁ / n * Y.entropy {a}) -
          c₁ * (X'.entropy (B ∪ V₀) - X'.entropy V₀) =
          c₁ * ((Y.entropy (B ∪ {a}) - Y.entropy {a}) / n - (X'.entropy (B ∪ V₀) - X'.entropy V₀))
          by ring, abs_mul, abs_of_pos hc₁]
      calc c₁ * |(Y.entropy (B ∪ {a}) - Y.entropy {a}) / n -
            (X'.entropy (B ∪ V₀) - X'.entropy V₀)| ≤ c₁ * (ε / c₁) :=
            mul_le_mul_of_nonneg_left e1 hc₁.le
        _ = ε := by field_simp
    have k2 : ∀ T, |c₁ * X'.entropy T - c₁ * X.entropy T| ≤ ε := by
      intro T
      rw [← mul_sub, abs_mul, abs_of_pos hc₁]
      calc c₁ * |X'.entropy T - X.entropy T| ≤ c₁ * (ε / c₁) :=
            mul_le_mul_of_nonneg_left (hXr T) hc₁.le
        _ = ε := by field_simp
    have k3 := k2 (B ∪ V₀)
    have k4 := k2 V₀
    have k5 := hX (B ∪ V₀) (hBV.trans hS₀)
    have k6 := hX V₀ (hV.trans hS₀)
    rw [abs_le] at k1 k3 k4 k5 k6 ⊢
    constructor <;> nlinarith
  · intro T hT
    have hY0 : 0 ≤ c₁ / n * Y.entropy T := mul_nonneg (by positivity) (Y.entropy_nonneg T)
    refine ⟨hY0, ?_⟩
    -- the old part
    have hold : ∀ T' ⊆ S.erase a, c₁ / n * Y.entropy T' ≤ R₀ + 3 := by
      intro T' hT'
      have e1 := h1 T' hT'
      have e2 := hXr T'
      have e3 := hX T' (hT'.trans hS₀)
      have e4 := hR₀ T' hT'
      have k1 : c₁ / n * Y.entropy T' ≤ c₁ * X'.entropy T' + ε := by
        rw [abs_le] at e1
        have : Y.entropy T' / n ≤ X'.entropy T' + ε / c₁ := by linarith
        calc c₁ / n * Y.entropy T' = c₁ * (Y.entropy T' / n) := by ring
          _ ≤ c₁ * (X'.entropy T' + ε / c₁) := mul_le_mul_of_nonneg_left this hc₁.le
          _ = c₁ * X'.entropy T' + ε := by field_simp
      have k2 : c₁ * X'.entropy T' ≤ c₁ * X.entropy T' + ε := by
        rw [abs_le] at e2
        have : X'.entropy T' ≤ X.entropy T' + ε / c₁ := by linarith
        calc c₁ * X'.entropy T' ≤ c₁ * (X.entropy T' + ε / c₁) :=
              mul_le_mul_of_nonneg_left this hc₁.le
          _ = c₁ * X.entropy T' + ε := by field_simp
      rw [abs_le] at e3 e4
      linarith
    by_cases haT : a ∈ T
    · have hT' : T.erase a ⊆ S.erase a := by
        intro x hx
        have hx' := mem_erase.mp hx
        have := hT hx'.2
        rcases mem_insert.mp this with h' | h'
        · exact absurd h' hx'.1
        · exact h'
      have e1 := h4 (T.erase a) hT'
      rw [insert_erase haT] at e1
      have e2 := hold (T.erase a) hT'
      -- `c₁ * (I(U;V) for X')` is bounded by `R₀`-terms
      have k : ∀ T' ⊆ S.erase a, |c₁ * X'.entropy T' - h T'| ≤ 2 * ε := by
        intro T' hT''
        have e5 := hXr T'
        have e6 := hX T' (hT''.trans hS₀)
        have : |c₁ * X'.entropy T' - c₁ * X.entropy T'| ≤ ε := by
          rw [← mul_sub, abs_mul, abs_of_pos hc₁]
          calc c₁ * |X'.entropy T' - X.entropy T'| ≤ c₁ * (ε / c₁) :=
                mul_le_mul_of_nonneg_left e5 hc₁.le
            _ = ε := by field_simp
        rw [abs_le] at this e6 ⊢
        constructor <;> linarith
      have kU := k U₀ hU
      have kV := k V₀ hV
      have kUV := k (U₀ ∪ V₀) (union_subset hU hV)
      have rU := hR₀ U₀ hU
      have rV := hR₀ V₀ hV
      have rUV := hR₀ (U₀ ∪ V₀) (union_subset hU hV)
      have k1 : c₁ / n * Y.entropy T ≤ c₁ / n * Y.entropy (T.erase a) +
          c₁ * (X'.entropy U₀ + X'.entropy V₀ - X'.entropy (U₀ ∪ V₀)) + ε := by
        have := mul_le_mul_of_nonneg_left e1 hc₁.le
        have e7 : c₁ * (Y.entropy T / n) = c₁ / n * Y.entropy T := by ring
        have e8 : c₁ * (Y.entropy (T.erase a) / n +
            (X'.entropy U₀ + X'.entropy V₀ - X'.entropy (U₀ ∪ V₀)) + ε / c₁) =
            c₁ / n * Y.entropy (T.erase a) +
              c₁ * (X'.entropy U₀ + X'.entropy V₀ - X'.entropy (U₀ ∪ V₀)) + ε := by
          field_simp
        linarith
      rw [abs_le] at kU kV kUV rU rV rUV
      nlinarith
    · have hT' : T ⊆ S.erase a := by
        intro x hx
        rcases mem_insert.mp (hT hx) with h' | h'
        · exact absurd (h' ▸ hx) haT
        · exact h'
      have := hold T hT'
      have hR : 0 ≤ R₀ := le_trans (abs_nonneg _) (hR₀ ∅ (empty_subset _))
      linarith

section FinsetIdentities

variable {a : α} {S T U B V : Finset α}

theorem inter_insert_erase_of_notMem (haT : a ∉ T) : T ∩ insert a (S.erase a) = T ∩ S.erase a := by
  ext x
  simp only [mem_inter, mem_insert, mem_erase]
  constructor
  · rintro ⟨hx, h | h⟩
    · exact absurd (h ▸ hx) haT
    · exact ⟨hx, h⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, Or.inr h⟩

theorem inter_erase_of_notMem (haT : a ∉ T) : T ∩ S = T ∩ S.erase a := by
  ext x
  simp only [mem_inter, mem_erase]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun h' => haT (h' ▸ hx), h⟩
  · rintro ⟨hx, -, h⟩
    exact ⟨hx, h⟩

theorem union_singleton_inter_insert (haB : a ∉ B) :
    (B ∪ {a}) ∩ insert a (S.erase a) = (B ∩ S.erase a) ∪ {a} := by
  ext x
  simp only [mem_inter, mem_union, mem_insert, mem_erase, mem_singleton]
  constructor
  · rintro ⟨hx | hx, h | h⟩
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr hx
    · exact Or.inr hx
  · rintro (⟨hx, h⟩ | hx)
    · exact ⟨Or.inl hx, Or.inr h⟩
    · exact ⟨Or.inr hx, Or.inl hx⟩

theorem singleton_inter_insert : ({a} : Finset α) ∩ insert a (S.erase a) = {a} := by
  ext x
  simp only [mem_inter, mem_insert, mem_singleton, mem_erase]
  constructor
  · rintro ⟨hx, -⟩; exact hx
  · intro hx; exact ⟨hx, Or.inl hx⟩

theorem singleton_union_inter_insert (haU : a ∉ U) :
    ({a} ∪ U) ∩ insert a (S.erase a) = insert a (U ∩ S.erase a) := by
  ext x
  simp only [mem_inter, mem_union, mem_insert, mem_erase, mem_singleton]
  constructor
  · rintro ⟨hx | hx, h | h⟩
    · exact Or.inl hx
    · exact Or.inl hx
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  · rintro (hx | ⟨hx, h⟩)
    · exact ⟨Or.inl hx, Or.inl hx⟩
    · exact ⟨Or.inr hx, Or.inr h⟩

end FinsetIdentities

/-- **Lemma 3** (Ahlswede–Körner extension) for the class `C`, from the background facts. -/
theorem almostEnt_akClosed (hTC : TypeClassBound) (hRA : RationalApprox α)
    (hCS : CondSupport α) : AKClosed (AlmostEnt (α := α)) := by
  classical
  intro h hK U V a haU haV
  obtain ⟨S, hS, happ⟩ := hK
  set S₀ := S.erase a with hS₀def
  set S' := insert a S₀ with hS'def
  set U₀ := U ∩ S₀ with hU₀def
  set V₀ := V ∩ S₀ with hV₀def
  have hU₀ : U₀ ⊆ S₀ := inter_subset_right
  have hV₀ : V₀ ⊆ S₀ := inter_subset_right
  set R₀ := ∑ T ∈ S₀.powerset, |h T| with hR₀def
  have hR₀ : ∀ T ⊆ S₀, |h T| ≤ R₀ := fun T hT =>
    single_le_sum (f := fun T => |h T|) (fun _ _ => abs_nonneg _) (mem_powerset.mpr hT)
  have step := fun k : ℕ => approx_step hTC hRA hCS happ a U₀ V₀ hU₀ hV₀ R₀ hR₀
    (1 / ((k : ℝ) + 1)) (by positivity)
    (by rw [div_le_one (by positivity)]; have := Nat.cast_nonneg (α := ℝ) k; linarith)
  choose c hc Y hYS hY1 hY2 hY3 hY4 using step
  -- the extended vectors, restricted to the subsets of `S'`
  let ι := {T // T ∈ S'.powerset}
  let x : ℕ → (ι → ℝ) := fun k T => c k * (Y k).entropy T.1
  have hx : ∀ k, x k ∈ Metric.closedBall (0 : ι → ℝ) (4 * R₀ + 10) := by
    intro k
    have hR : 0 ≤ 4 * R₀ + 10 := by
      have : 0 ≤ R₀ := le_trans (abs_nonneg _) (hR₀ ∅ (empty_subset _))
      linarith
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR]
    intro T
    obtain ⟨h0, h1⟩ := hY4 k T.1 (mem_powerset.mp T.2)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  -- Bolzano–Weierstrass
  obtain ⟨G, -, φ, hφ, hconv⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hx
  have hcoord : ∀ T (hT : T ⊆ S'), Tendsto (fun j => c (φ j) * (Y (φ j)).entropy T) atTop
      (𝓝 (G ⟨T, mem_powerset.mpr hT⟩)) := fun T hT =>
    tendsto_pi_nhds.mp hconv ⟨T, mem_powerset.mpr hT⟩
  let h' : Finset α → ℝ := fun T => G ⟨T ∩ S', mem_powerset.mpr inter_subset_right⟩
  have hh' : ∀ T (hT : T ⊆ S'), h' T = G ⟨T, mem_powerset.mpr hT⟩ := by
    intro T hT
    show G _ = G _
    congr 1
    exact Subtype.ext (inter_eq_left.mpr hT)
  -- agreement off `a`
  have hagree : ∀ T : Finset α, (∀ x ∈ T, x ≠ a) → h' T = h T := by
    intro T hT
    have haT : a ∉ T := fun h => hT a h rfl
    have hsub : T ∩ S₀ ⊆ S' := inter_subset_right.trans (subset_insert _ _)
    have e1 : h' T = G ⟨T ∩ S₀, mem_powerset.mpr hsub⟩ := by
      show G _ = G _
      congr 1
      exact Subtype.ext (inter_insert_erase_of_notMem haT)
    rw [e1, hS T, inter_erase_of_notMem (S := S) haT]
    have hl2 : Tendsto (fun j => c (φ j) * (Y (φ j)).entropy (T ∩ S₀)) atTop
        (𝓝 (h (T ∩ S₀))) := by
      apply tendsto_of_bound (u := fun k => c k * (Y k).entropy (T ∩ S₀)) (C := 3) hφ
      intro k
      have := hY1 k (T ∩ S₀) inter_subset_right
      rwa [mul_one_div] at this
    exact tendsto_nhds_unique (hcoord _ hsub) hl2
  refine ⟨h', ⟨S', fun T => ?_, fun ε hε => ?_⟩, hagree, ?_, ?_⟩
  · have e : T ∩ S' ∩ S' = T ∩ S' := by rw [inter_assoc, inter_self]
    show G _ = G _
    congr 1
    exact Subtype.ext e.symm
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv ε hε
    refine ⟨c (φ N), hc _, Y (φ N), hYS _, fun T hT => ?_⟩
    have hd := dist_le_pi_dist (x (φ N)) G ⟨T, mem_powerset.mpr hT⟩
    have hN' := hN N le_rfl
    rw [hh' T hT, abs_sub_comm]
    rw [Real.dist_eq] at hd
    exact (hd.trans hN'.le)
  · -- `H(a | U) = 0`
    unfold H
    have e1 : ({a} ∪ U) ∩ S' = insert a U₀ := singleton_union_inter_insert haU
    have e2 : U ∩ S' = U₀ := inter_insert_erase_of_notMem haU
    have hs1 : insert a U₀ ⊆ S' := insert_subset_insert _ hU₀
    have hs2 : U₀ ⊆ S' := hU₀.trans (subset_insert _ _)
    have q1 : h' ({a} ∪ U) = G ⟨insert a U₀, mem_powerset.mpr hs1⟩ := by
      show G _ = G _; congr 1; exact Subtype.ext e1
    have q2 : h' U = G ⟨U₀, mem_powerset.mpr hs2⟩ := by
      show G _ = G _; congr 1; exact Subtype.ext e2
    rw [q1, q2, sub_eq_zero]
    exact tendsto_nhds_unique (hcoord _ hs1)
      ((hcoord _ hs2).congr fun j => (hY2 (φ j)).symm)
  · -- `H(B | a) = H(B | V)` for `B ⊆ U`
    intro B hB
    unfold H
    have haB : a ∉ B := fun h => haU (hB h)
    set B₀ := B ∩ S₀ with hB₀def
    have hB₀ : B₀ ⊆ U₀ := inter_subset_inter_right hB
    have hs1 : B₀ ∪ {a} ⊆ S' := union_subset ((hB₀.trans hU₀).trans (subset_insert _ _))
      (singleton_subset_iff.mpr (mem_insert_self _ _))
    have hs2 : ({a} : Finset α) ⊆ S' := singleton_subset_iff.mpr (mem_insert_self _ _)
    have q1 : h' (B ∪ {a}) = G ⟨B₀ ∪ {a}, mem_powerset.mpr hs1⟩ := by
      show G _ = G _; congr 1; exact Subtype.ext (union_singleton_inter_insert haB)
    have q2 : h' {a} = G ⟨{a}, mem_powerset.mpr hs2⟩ := by
      show G _ = G _; congr 1; exact Subtype.ext singleton_inter_insert
    have haBV : ∀ y ∈ B ∪ V, y ≠ a := by
      intro y hy hya
      rcases mem_union.mp hy with h | h
      · exact haB (hya ▸ h)
      · exact haV (hya ▸ h)
    have haV' : ∀ x ∈ V, x ≠ a := fun x hx h' => haV (h' ▸ hx)
    rw [q1, q2, hagree _ haBV, hagree _ haV', hS (B ∪ V), hS V,
      inter_erase_of_notMem (fun h => haBV a h rfl), inter_erase_of_notMem haV,
      union_inter_distrib_right]
    have hl := (hcoord _ hs1).sub (hcoord _ hs2)
    have hl2 : Tendsto (fun j => c (φ j) * (Y (φ j)).entropy (B₀ ∪ {a}) -
        c (φ j) * (Y (φ j)).entropy {a}) atTop (𝓝 (h (B₀ ∪ V₀) - h V₀)) := by
      apply tendsto_of_bound (u := fun k => c k * (Y k).entropy (B₀ ∪ {a}) -
        c k * (Y k).entropy {a}) (C := 5) hφ
      intro k
      have := hY3 k B₀ hB₀
      rwa [mul_one_div] at this
    exact tendsto_nhds_unique hl hl2

/-- **Lemma 3**, in the form used for Theorem 2 (`CQC.Lemma3`), from the background facts. -/
theorem lemma3 (hTC : TypeClassBound) (hRA : RationalApprox α) (hSh : ShannonIneq α)
    (hCS : CondSupport α) : Lemma3 α :=
  ⟨AlmostEnt, almostEnt_akClosed hTC hRA hCS, fun _ hh => hh.isPoly hSh, almostEnt_entropy⟩

end CQC.AK
