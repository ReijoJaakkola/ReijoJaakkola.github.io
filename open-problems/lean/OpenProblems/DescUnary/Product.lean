import OpenProblems.DescUnary.Expect

/-!
# 015: independent predicates, equation `una:eq:product` and the remarks after it

When the predicates hold independently, `P_i` with probability `pᵢ`, the law of the type of an
element is the product law `q(π) = ∏ᵢ (pᵢ if π ∋ P_i, else 1 − pᵢ)` (`prodLaw`). With
`bᵢ = max(pᵢ, 1 − pᵢ)` and `aᵢ = min(pᵢ, 1 − pᵢ)`:

* `eq_product` (equation `una:eq:product`): `q₍₂₎ = (∏ᵢ bᵢ) · maxᵢ aᵢ/bᵢ` (for `k ≥ 1`).
  The type `topT p` taking the more probable value at each coordinate is most likely
  (`prodLaw_le_top`), and every most likely type takes a more probable value at each coordinate
  (`most_likely_coord`); flipping a set of coordinates multiplies the probability by the ratios
  `aᵢ/bᵢ ≤ 1` (`prodLaw_eq_flips`), and the largest product over a non-empty set comes from a
  single flip (`prodLaw_le_flip`, `prodLaw_flip`).
* `fair_tie`: a fair coordinate `pⱼ = 1/2` gives a tie at the maximum, `q₍₂₎ = q₍₁₎`.
* `uniform_second`: all `pᵢ = 1/2` gives `q₍₂₎ = 2^{−k}`, and `uniform_bound`/`uniform_tendsto`
  are Theorem `una:thm:weighted` for this law (the case of Theorem 12 of
  Jaakkola–Kuusisto–Vilander).
* `deterministic_second`, `deterministic_C_le`: if every predicate is deterministic
  (`pᵢ ∈ {0, 1}`), then `q₍₂₎ = 0`, every draw of positive probability realizes a single type,
  and `C(𝔐_n) ≤ 2k + 3`.
* `weights_type`, `weights_structure`: literal weights `w⁺ᵢ, w⁻ᵢ ≥ 0` with positive sums give
  the product law with `pᵢ = w⁺ᵢ/(w⁺ᵢ + w⁻ᵢ)`: the normalized weight of a type, and of a whole
  structure, is its probability under this law.
-/

namespace OpenProblems

open Dissertation

namespace DescUnary

open FO Filter Topology

variable {k : ℕ}

/-- The product law: the predicates hold independently, `P_i` with probability `p i`. -/
noncomputable def prodLaw (p : Fin k → ℝ) (π : UType k) : ℝ :=
  ∏ i, if π i then p i else 1 - p i

/-- `bᵢ = max(pᵢ, 1 − pᵢ)`. -/
noncomputable def bP (p : Fin k → ℝ) (i : Fin k) : ℝ := max (p i) (1 - p i)

/-- `aᵢ = min(pᵢ, 1 − pᵢ)`. -/
noncomputable def aP (p : Fin k → ℝ) (i : Fin k) : ℝ := min (p i) (1 - p i)

/-- A most likely type: the more probable value at each coordinate. -/
noncomputable def topT (p : Fin k → ℝ) : UType k := fun i => decide (1 - p i ≤ p i)

theorem sum_prod_bool (g : Fin k → Bool → ℝ) :
    ∑ π : UType k, ∏ i, g i (π i) = ∏ i, ∑ v, g i v := by
  rw [← Finset.sum_prod_piFinset Finset.univ g, Fintype.piFinset_univ]

section Law

variable (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)

include hp in
theorem prodLaw_nonneg (π : UType k) : 0 ≤ prodLaw p π :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [hp i]

/-- The product law is a law. -/
theorem sum_prodLaw : ∑ π, prodLaw p π = 1 := by
  unfold prodLaw
  rw [sum_prod_bool (fun i v => if v then p i else 1 - p i)]
  simp

theorem factor_eq (i : Fin k) (v : Bool) :
    (if v then p i else 1 - p i) = if v = topT p i then bP p i else aP p i := by
  unfold topT bP aP
  by_cases h : 1 - p i ≤ p i
  · cases v <;> simp [h]
  · have h' : p i ≤ 1 - p i := by linarith
    cases v <;> simp [h, max_eq_right h', min_eq_left h']

theorem prodLaw_eq (π : UType k) :
    prodLaw p π = ∏ i, if π i = topT p i then bP p i else aP p i := by
  unfold prodLaw
  exact Finset.prod_congr rfl fun i _ => factor_eq p i (π i)

include hp in
theorem aP_nonneg (i : Fin k) : 0 ≤ aP p i := by
  unfold aP; exact le_min (hp i).1 (by linarith [hp i])

theorem aP_le_bP (i : Fin k) : aP p i ≤ bP p i := by
  unfold aP bP; exact le_trans (min_le_left _ _) (le_max_left _ _)

theorem half_le_bP (i : Fin k) : 1 / 2 ≤ bP p i := by
  unfold bP
  rcases le_total (p i) (1 - p i) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

theorem bP_pos (i : Fin k) : 0 < bP p i := lt_of_lt_of_le (by norm_num) (half_le_bP p i)

theorem prodLaw_top : prodLaw p (topT p) = ∏ i, bP p i := by
  rw [prodLaw_eq]
  simp

include hp in
/-- A most likely type takes the more probable value at each coordinate. -/
theorem prodLaw_le_top (π : UType k) : prodLaw p π ≤ prodLaw p (topT p) := by
  rw [prodLaw_eq, prodLaw_top]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · split_ifs
    · exact (bP_pos p i).le
    · exact aP_nonneg p hp i
  · split_ifs
    · exact le_rfl
    · exact aP_le_bP p i

include hp in
/-- Flipping coordinate `j` (and possibly others) gives at most `(∏ bᵢ) · aⱼ/bⱼ`. -/
theorem prodLaw_le_flip (σ : UType k) (j : Fin k) (hj : σ j ≠ topT p j) :
    prodLaw p σ ≤ (∏ i, bP p i) * (aP p j / bP p j) := by
  rw [prodLaw_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (bP p) (Finset.mem_univ j), ite_eq_right hj]
  have hb := bP_pos p j
  have hrest : ∏ i ∈ Finset.univ.erase j, (if σ i = topT p i then bP p i else aP p i) ≤
      ∏ i ∈ Finset.univ.erase j, bP p i := by
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · split_ifs
      · exact (bP_pos p i).le
      · exact aP_nonneg p hp i
    · split_ifs
      · exact le_rfl
      · exact aP_le_bP p i
  calc aP p j * ∏ i ∈ Finset.univ.erase j, (if σ i = topT p i then bP p i else aP p i)
      ≤ aP p j * ∏ i ∈ Finset.univ.erase j, bP p i :=
        mul_le_mul_of_nonneg_left hrest (aP_nonneg p hp j)
    _ = bP p j * (∏ i ∈ Finset.univ.erase j, bP p i) * (aP p j / bP p j) := by
        field_simp

/-- **Flipping coordinates.** The probability of a type is that of the most likely type `topT p`,
multiplied by the ratios `aᵢ/bᵢ ≤ 1` of the coordinates where the two differ. -/
theorem prodLaw_eq_flips (σ : UType k) :
    prodLaw p σ = (∏ i, bP p i) *
      ∏ i ∈ Finset.univ.filter (fun i => σ i ≠ topT p i), (aP p i / bP p i) := by
  rw [prodLaw_eq, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hb := (bP_pos p i).ne'
  by_cases h : σ i = topT p i
  · have h' : ¬ (σ i ≠ topT p i) := fun h' => h' h
    rw [ite_eq_left h, ite_eq_right h', mul_one]
  · rw [ite_eq_right h, ite_eq_left (show σ i ≠ topT p i from h)]
    field_simp

theorem aP_div_bP_le_one (i : Fin k) : aP p i / bP p i ≤ 1 :=
  (div_le_one (bP_pos p i)).mpr (aP_le_bP p i)

/-- Flipping exactly the coordinate `j` gives `(∏ bᵢ) · aⱼ/bⱼ`. -/
theorem prodLaw_flip (j : Fin k) :
    prodLaw p (Function.update (topT p) j (!topT p j)) = (∏ i, bP p i) * (aP p j / bP p j) := by
  rw [prodLaw_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (bP p) (Finset.mem_univ j)]
  have hb := bP_pos p j
  have h1 : (if Function.update (topT p) j (!topT p j) j = topT p j then bP p j else aP p j) =
      aP p j := by
    rw [Function.update_self]
    cases topT p j <;> simp
  have h2 : ∏ i ∈ Finset.univ.erase j,
      (if Function.update (topT p) j (!topT p j) i = topT p i then bP p i else aP p i) =
      ∏ i ∈ Finset.univ.erase j, bP p i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), ite_eq_left rfl]
  rw [h1, h2]
  field_simp

theorem flip_ne_top (j : Fin k) : Function.update (topT p) j (!topT p j) ≠ topT p := by
  intro h
  have := congrFun h j
  rw [Function.update_self] at this
  cases hj : topT p j <;> simp [hj] at this

include hp in
/-- **A most likely type takes a more probable value at each coordinate:** if `π` has the largest
probability, then at every coordinate its factor is `bᵢ = max(pᵢ, 1 − pᵢ)`. -/
theorem most_likely_coord (π : UType k) (hπ : ∀ σ, prodLaw p σ ≤ prodLaw p π) (i : Fin k) :
    (if π i then p i else 1 - p i) = bP p i := by
  rw [factor_eq]
  by_contra hne
  have hi : π i ≠ topT p i := fun h => hne (ite_eq_left h)
  rw [ite_eq_right hi] at hne
  have hlt : aP p i < bP p i := lt_of_le_of_ne (aP_le_bP p i) hne
  have h1 := prodLaw_le_flip p hp π i hi
  have h2 := hπ (topT p)
  rw [prodLaw_top] at h2
  have hpos : 0 < ∏ j, bP p j := Finset.prod_pos fun j _ => bP_pos p j
  have h3 : aP p i / bP p i < 1 := (div_lt_one (bP_pos p i)).mpr hlt
  have h4 : (∏ j, bP p j) * (aP p i / bP p i) < ∏ j, bP p j := by
    calc (∏ j, bP p j) * (aP p i / bP p i) < (∏ j, bP p j) * 1 := mul_lt_mul_of_pos_left h3 hpos
      _ = ∏ j, bP p j := mul_one _
  linarith

include hp in
/-- **Equation `una:eq:product`.** For independent predicates with probabilities `pᵢ`,
`q₍₂₎ = (∏ᵢ bᵢ) · maxᵢ aᵢ/bᵢ` with `bᵢ = max(pᵢ, 1 − pᵢ)` and `aᵢ = min(pᵢ, 1 − pᵢ)`. -/
theorem eq_product (hk : 1 ≤ k) :
    secondR (prodLaw p) = (∏ i, bP p i) *
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun i => aP p i / bP p i) := by
  set ne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' ne fun i => aP p i / bP p i
  have hprod : 0 ≤ ∏ i, bP p i := Finset.prod_nonneg fun i _ => (bP_pos p i).le
  refine secondR_eq (prodLaw p) (topT p) (prodLaw_le_top p hp) _ ?_
    (Function.update (topT p) j₀ (!topT p j₀)) (flip_ne_top p j₀) ?_
  · intro σ hσ
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hσ
    refine le_trans (prodLaw_le_flip p hp σ j hj) (mul_le_mul_of_nonneg_left ?_ hprod)
    exact Finset.le_sup' (fun i => aP p i / bP p i) (Finset.mem_univ j)
  · rw [prodLaw_flip, hj₀]

include hp in
/-- **A fair coordinate gives a tie at the maximum:** if `pⱼ = 1/2`, then `q₍₂₎ = q₍₁₎`. -/
theorem fair_tie {j : Fin k} (hj : p j = 1 / 2) :
    secondR (prodLaw p) = prodLaw p (topT p) ∧ ∀ π, prodLaw p π ≤ prodLaw p (topT p) := by
  refine ⟨?_, prodLaw_le_top p hp⟩
  have hab : aP p j = bP p j := by
    unfold aP bP
    rw [hj]
    norm_num
  refine secondR_eq (prodLaw p) (topT p) (prodLaw_le_top p hp) _ (fun σ _ => prodLaw_le_top p hp σ)
    (Function.update (topT p) j (!topT p j)) (flip_ne_top p j) ?_
  rw [prodLaw_flip, prodLaw_top, hab, div_self (bP_pos p j).ne', mul_one]

end Law

/-- The uniform law: every predicate holds with probability `1/2`. -/
noncomputable def halfP (k : ℕ) : Fin k → ℝ := fun _ => 1 / 2

theorem halfP_bounds : ∀ i : Fin k, 0 ≤ halfP k i ∧ halfP k i ≤ 1 := fun _ => by
  unfold halfP; constructor <;> norm_num

/-- **All `pᵢ = 1/2`:** `q₍₂₎ = 2^{−k}`. -/
theorem uniform_second (hk : 1 ≤ k) : secondR (prodLaw (halfP k)) = (1 / 2) ^ k := by
  rw [(fair_tie (halfP k) halfP_bounds (j := ⟨0, hk⟩) rfl).1, prodLaw_top]
  unfold bP halfP
  rw [show max (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 by norm_num, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Theorem `una:thm:weighted` for the uniform law:
`E |C(𝔐_n) − 3n/2^k| ≤ K_τ (1 + √(n/2^k))`. -/
theorem uniform_bound (hk : 1 ≤ k) (n : ℕ) :
    ∑ ω : Fin n → UType k, wt (prodLaw (halfP k)) ω *
        |(C (structOf ω) : ℝ) - 3 * n * (1 / 2) ^ k| ≤
      Kw k * (1 + Real.sqrt (n * (1 / 2) ^ k)) := by
  have := weighted (prodLaw (halfP k)) (prodLaw_nonneg (halfP k) halfP_bounds)
    (sum_prodLaw (halfP k)) n
  rwa [uniform_second hk] at this

/-- For the uniform law, `E C(𝔐_n) ∼ 3n/2^k`. -/
theorem uniform_tendsto (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (∑ ω : Fin n → UType k, wt (prodLaw (halfP k)) ω *
      (C (structOf ω) : ℝ)) / (3 * n * (1 / 2) ^ k)) atTop (𝓝 1) := by
  have := weighted_tendsto_fixed (prodLaw (halfP k)) (prodLaw_nonneg (halfP k) halfP_bounds)
    (sum_prodLaw (halfP k)) (by rw [uniform_second hk]; positivity)
  rwa [uniform_second hk] at this

section Deterministic

variable (p : Fin k → ℝ) (hdet : ∀ i, p i = 0 ∨ p i = 1)

include hdet in
/-- With deterministic predicates the law is the point mass at `topT p`. -/
theorem deterministic_law (π : UType k) : prodLaw p π = if π = topT p then 1 else 0 := by
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i => by rcases hdet i with h | h <;> rw [h] <;> norm_num
  have hb : ∀ i, bP p i = 1 := fun i => by
    unfold bP; rcases hdet i with h | h <;> rw [h] <;> norm_num
  have ha : ∀ i, aP p i = 0 := fun i => by
    unfold aP; rcases hdet i with h | h <;> rw [h] <;> norm_num
  rw [prodLaw_eq]
  simp only [hb, ha]
  by_cases hπ : π = topT p
  · rw [ite_eq_left hπ]
    exact Finset.prod_eq_one fun i _ => by rw [hπ, ite_eq_left rfl]
  · rw [ite_eq_right hπ]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hπ
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [ite_eq_right hj])

include hdet in
/-- **Deterministic predicates:** `q₍₂₎ = 0`. -/
theorem deterministic_second : secondR (prodLaw p) = 0 := by
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i => by rcases hdet i with h | h <;> rw [h] <;> norm_num
  apply le_antisymm
  · by_cases h : (Finset.univ : Finset (UType k)).offDiag.Nonempty
    · obtain ⟨⟨a, b⟩, hab⟩ := h
      obtain ⟨-, -, hab⟩ := Finset.mem_offDiag.mp hab
      refine secondR_le_of_ne _ (fun a' b' hab' => ?_) hab
      rw [deterministic_law p hdet, deterministic_law p hdet]
      by_cases ha' : a' = topT p
      · have hb' : b' ≠ topT p := fun hb' => hab' (ha'.trans hb'.symm)
        rw [ite_eq_right hb']
        exact min_le_right _ _
      · rw [ite_eq_right ha']
        exact min_le_left _ _
    · rw [secondR_of_not_nonempty _ h]
  · exact secondR_nonneg _ (prodLaw_nonneg p hp)

include hdet in
/-- **Deterministic predicates:** every draw of positive probability realizes the single type
`topT p`, and then `C(𝔐_n) ≤ 2k + 3`. -/
theorem deterministic_C_le {n : ℕ} (ω : Fin n → UType k) (hω : wt (prodLaw p) ω ≠ 0) :
    (∀ l, ω l = topT p) ∧ C (structOf ω) ≤ 2 * k + 3 := by
  have hall : ∀ l, ω l = topT p := by
    intro l
    by_contra hl
    apply hω
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [deterministic_law p hdet, ite_eq_right hl])
  refine ⟨hall, ?_⟩
  have h1 := C_le (defines_const (structOf ω) (topT p) fun l => by rw [typeOf_structOf, hall l])
  have h2 := size_tyF_le (topT p) 0
  simp only [Fml.size] at h1
  omega

include hdet in
/-- With deterministic predicates, `E C(𝔐_n) ≤ 2k + 3`. -/
theorem deterministic_E_le (n : ℕ) :
    ∑ ω : Fin n → UType k, wt (prodLaw p) ω * (C (structOf ω) : ℝ) ≤ 2 * k + 3 := by
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i => by rcases hdet i with h | h <;> rw [h] <;> norm_num
  have hw := wt_nonneg (n := n) (prodLaw_nonneg p hp)
  have hw1 := sum_wt (n := n) (sum_prodLaw p)
  calc ∑ ω : Fin n → UType k, wt (prodLaw p) ω * (C (structOf ω) : ℝ)
      ≤ ∑ ω : Fin n → UType k, wt (prodLaw p) ω * (2 * k + 3) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases h0 : wt (prodLaw p) ω = 0
        · rw [h0, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ?_ (hw ω)
          exact_mod_cast (deterministic_C_le p hdet ω h0).2
    _ = 2 * k + 3 := by rw [← Finset.sum_mul, hw1, one_mul]

end Deterministic

section Weights

variable (wp wm : Fin k → ℝ) (hs : ∀ i, 0 < wp i + wm i)

include hs in
/-- **Literal weights.** Weights `w⁺ᵢ, w⁻ᵢ` with positive sums give the product law with
`pᵢ = w⁺ᵢ/(w⁺ᵢ + w⁻ᵢ)`: the normalized weight of a type is its probability. -/
theorem weights_type (π : UType k) :
    (∏ i, if π i then wp i else wm i) / ∏ i, (wp i + wm i) =
      prodLaw (fun i => wp i / (wp i + wm i)) π := by
  unfold prodLaw
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := (hs i).ne'
  split_ifs
  · rfl
  · field_simp
    ring

include hs in
/-- **Literal weights on structures.** The weight of a structure, the product of the literal
weights over its elements, normalized by the total weight of all structures on `Fin n`, is its
probability under the product law with `pᵢ = w⁺ᵢ/(w⁺ᵢ + w⁻ᵢ)`. -/
theorem weights_structure {n : ℕ} (ω : Fin n → UType k) :
    (∏ l, ∏ i, if ω l i then wp i else wm i) /
        (∑ ω' : Fin n → UType k, ∏ l, ∏ i, if ω' l i then wp i else wm i) =
      wt (prodLaw fun i => wp i / (wp i + wm i)) ω := by
  have htot : (∑ ω' : Fin n → UType k, ∏ l, ∏ i, if ω' l i then wp i else wm i) =
      ∏ _l : Fin n, ∏ i, (wp i + wm i) := by
    rw [sum_prod_types (fun _ π => ∏ i, if π i then wp i else wm i)]
    refine Finset.prod_congr rfl fun _ _ => ?_
    rw [sum_prod_bool (fun i v => if v then wp i else wm i)]
    simp
  rw [htot, ← Finset.prod_div_distrib]
  unfold wt
  exact Finset.prod_congr rfl fun l _ => weights_type wp wm hs (ω l)

end Weights

end DescUnary

end OpenProblems
