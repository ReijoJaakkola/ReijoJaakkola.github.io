import CQC.AK.Types

/-!
# Lemma 3, part 3: covering

"A list of `⌈n² / p_n⌉` independent choices misses it with probability at most `exp(-n²)`. There
are at most exponentially many `U`-sequences, so some list covers them all": the union bound,
done by counting lists.
-/

open Finset

namespace CQC.AK

/-- **Covering by a list** (union bound): if every `u ∈ 𝒰` is compatible with at least `D`
elements of `𝒱` and `|𝒰| (|𝒱| - D)^L < |𝒱|^L`, some list of `L` elements of `𝒱` contains an
element compatible with each `u ∈ 𝒰`. -/
theorem exists_cover {γ δ : Type} [DecidableEq δ] (𝒰 : Finset γ) (𝒱 : Finset δ)
    (R : γ → δ → Prop) [∀ u, DecidablePred (R u)] (D L : ℕ)
    (hD : ∀ u ∈ 𝒰, D ≤ (𝒱.filter (R u)).card)
    (hL : (𝒰.card : ℝ) * ((𝒱.card : ℝ) - D) ^ L < (𝒱.card : ℝ) ^ L) :
    ∃ f : Fin L → δ, (∀ i, f i ∈ 𝒱) ∧ ∀ u ∈ 𝒰, ∃ i, R u (f i) := by
  classical
  let all := Fintype.piFinset fun _ : Fin L => 𝒱
  let bad := fun u => Fintype.piFinset fun _ : Fin L => 𝒱.filter (fun v => ¬ R u v)
  have h1 : ∀ u ∈ 𝒰, ((bad u).card : ℝ) ≤ ((𝒱.card : ℝ) - D) ^ L := by
    intro u hu
    simp only [bad, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    push_cast
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    have e := Finset.card_filter_add_card_filter_not (s := 𝒱) (R u)
    have hDu := hD u hu
    have e' : ((𝒱.filter fun v => ¬ R u v).card : ℝ) = 𝒱.card - (𝒱.filter (R u)).card := by
      rw [← e]; push_cast; ring
    rw [e']
    have : (D : ℝ) ≤ (𝒱.filter (R u)).card := by exact_mod_cast hDu
    linarith
  have h2 : ((𝒰.biUnion bad).card : ℝ) < (all.card : ℝ) := by
    calc ((𝒰.biUnion bad).card : ℝ) ≤ ∑ u ∈ 𝒰, ((bad u).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ u ∈ 𝒰, ((𝒱.card : ℝ) - D) ^ L := sum_le_sum h1
      _ = 𝒰.card * ((𝒱.card : ℝ) - D) ^ L := by rw [sum_const, nsmul_eq_mul]
      _ < (𝒱.card : ℝ) ^ L := hL
      _ = all.card := by simp [all, Fintype.card_piFinset]
  have h3 : (𝒰.biUnion bad).card < all.card := by exact_mod_cast h2
  obtain ⟨f, hf, hfb⟩ := exists_mem_notMem_of_card_lt_card h3
  refine ⟨f, fun i => Fintype.mem_piFinset.mp hf i, fun u hu => ?_⟩
  by_contra hno
  push Not at hno
  apply hfb
  exact mem_biUnion.mpr ⟨u, hu, Fintype.mem_piFinset.mpr fun i =>
    mem_filter.mpr ⟨Fintype.mem_piFinset.mp hf i, hno i⟩⟩

/-- The list length `L = ⌈(N / D)(ln U + 1)⌉` suffices. -/
theorem cover_count (U N D : ℕ) (hU : 1 ≤ U) (hD : 1 ≤ D) (hDN : D ≤ N) :
    (U : ℝ) * ((N : ℝ) - D) ^ ⌈(N : ℝ) / D * (Real.log U + 1)⌉₊ <
      (N : ℝ) ^ ⌈(N : ℝ) / D * (Real.log U + 1)⌉₊ := by
  set L := ⌈(N : ℝ) / D * (Real.log U + 1)⌉₊ with hLdef
  have hN : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le hD hDN
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hUr : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hx : (0 : ℝ) ≤ 1 - (D : ℝ) / N := by
    rw [sub_nonneg, div_le_one hN]; exact_mod_cast hDN
  have hNL : (0 : ℝ) < (N : ℝ) ^ L := pow_pos hN L
  have e1 : ((N : ℝ) - D) ^ L = (N : ℝ) ^ L * (1 - (D : ℝ) / N) ^ L := by
    rw [← mul_pow]; congr 1; field_simp
  have e2 : (1 - (D : ℝ) / N) ^ L ≤ Real.exp (-((D : ℝ) / N * L)) := by
    calc (1 - (D : ℝ) / N) ^ L ≤ (Real.exp (-((D : ℝ) / N))) ^ L :=
          pow_le_pow_left₀ hx (Real.one_sub_le_exp_neg _) L
      _ = Real.exp (-((D : ℝ) / N * L)) := by
          rw [← Real.exp_natCast_mul]; ring_nf
  have e3 : Real.log U + 1 ≤ (D : ℝ) / N * L := by
    have hc : (N : ℝ) / D * (Real.log U + 1) ≤ L := Nat.le_ceil _
    calc Real.log U + 1 = (D : ℝ) / N * ((N : ℝ) / D * (Real.log U + 1)) := by
          field_simp
      _ ≤ (D : ℝ) / N * L := mul_le_mul_of_nonneg_left hc (by positivity)
  have e4 : Real.exp (-((D : ℝ) / N * L)) ≤ Real.exp (-1) / U := by
    calc Real.exp (-((D : ℝ) / N * L)) ≤ Real.exp (-(Real.log U + 1)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-1) / U := by
          rw [show -(Real.log U + 1) = -1 - Real.log U by ring, Real.exp_sub,
            Real.exp_log (by linarith)]
  have he : Real.exp (-1) < 1 := by simp
  calc (U : ℝ) * ((N : ℝ) - D) ^ L = U * (N : ℝ) ^ L * (1 - (D : ℝ) / N) ^ L := by
        rw [e1]; ring
    _ ≤ U * (N : ℝ) ^ L * (Real.exp (-1) / U) :=
        mul_le_mul_of_nonneg_left (e2.trans e4) (by positivity)
    _ = (N : ℝ) ^ L * Real.exp (-1) := by field_simp
    _ < (N : ℝ) ^ L := by nlinarith

/-- The list length is at most `(N / D)(ln U + 2)`. -/
theorem cover_len_le (U N D : ℕ) (hU : 1 ≤ U) (hD : 1 ≤ D) (hDN : D ≤ N) :
    (⌈(N : ℝ) / D * (Real.log U + 1)⌉₊ : ℝ) ≤ (N : ℝ) / D * (Real.log U + 2) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hND : (1 : ℝ) ≤ (N : ℝ) / D := by
    rw [le_div_iff₀ hDr, one_mul]; exact_mod_cast hDN
  have hlog : 0 ≤ Real.log U := Real.log_nonneg (by exact_mod_cast hU)
  have := Nat.ceil_lt_add_one (R := ℝ) (show 0 ≤ (N : ℝ) / D * (Real.log U + 1) by positivity)
  nlinarith

end CQC.AK
