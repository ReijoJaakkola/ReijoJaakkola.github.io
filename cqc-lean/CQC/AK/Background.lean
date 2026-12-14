import CQC.Main

/-!
# Lemma 3, part 1: the background facts, and the class `C`

The proof of Lemma 3 in the note uses, without proof, the following textbook facts. They are
only *stated* here; they are the hypotheses of `lemma3` (`CQC/AK/Lemma3.lean`).

* `TypeClassBound`: a type class at length `n` has `2^{nH + o(n)}` elements (the multinomial
  estimate, "by the multinomial formula" in the note);
* `RationalApprox`: entropy vectors are limits of entropy vectors of rational laws on the same
  variables (continuity of entropy; "rational approximation" in the note);
* `ShannonIneq`: entropy vectors are polymatroids (§2 of the note);
* `CondSupport`: `H(S | T) ≤ log₂ M` when `S` takes at most `M` values on every fibre of `T`.

`AlmostEnt` is the class `C` of the note (limits of positive multiples of entropy vectors), for set
functions supported on a finite set of labels.
-/

open Finset Filter Topology

namespace CQC

/-- The number of occurrences of `z` in the sequence `t`. -/
def cnt {β : Type} [DecidableEq β] {n : ℕ} (t : Fin n → β) (z : β) : ℕ :=
  (univ.filter fun i => t i = z).card

/-- The **type class** of the counts `k` on the finite alphabet `Z`, at length
`m * ∑_{z ∈ Z} k z`: the sequences over `Z` in which every `z ∈ Z` occurs `m * k z` times. -/
def typeClass {β : Type} [DecidableEq β] (Z : Finset β) (k : β → ℕ) (m : ℕ) :
    Finset (Fin (m * ∑ z ∈ Z, k z) → β) :=
  (Fintype.piFinset fun _ => Z).filter fun t => ∀ z ∈ Z, cnt t z = m * k z

/-- The entropy (in bits) of the law `k / ∑ k` on `Z`. -/
noncomputable def entK {β : Type} (Z : Finset β) (k : β → ℕ) : ℝ :=
  ∑ z ∈ Z, -((k z : ℝ) / ∑ z ∈ Z, (k z : ℝ)) * Real.logb 2 ((k z : ℝ) / ∑ z ∈ Z, (k z : ℝ))

/-- **The size of a type class** (the multinomial estimate, e.g. Cover–Thomas, Thm. 11.1.3:
`log₂ |T| = n H + O(log n)` at length `n`). Only `log₂ |T| / n → H` is used. -/
def TypeClassBound : Prop :=
  ∀ (β : Type) [DecidableEq β] (Z : Finset β) (k : β → ℕ), 0 < ∑ z ∈ Z, k z →
    Tendsto (fun m : ℕ => Real.logb 2 (typeClass Z k m).card / ((m * ∑ z ∈ Z, k z : ℕ) : ℝ))
      atTop (𝓝 (entK Z k))

namespace FinRV

variable {α : Type} [DecidableEq α]

/-- The same variables with the law `c / ∑ c`. -/
noncomputable def reweight (X : FinRV α) (c : X.Ω → ℕ) (hc : 0 < ∑ ω, c ω) : FinRV α where
  Ω := X.Ω
  fin := X.fin
  p ω := (c ω : ℝ) / ((∑ ω, c ω : ℕ) : ℝ)
  p_nonneg ω := by positivity
  p_sum := by
    rw [← Finset.sum_div, ← Nat.cast_sum, div_self]
    exact_mod_cast hc.ne'
  val := X.val
  support := X.support
  const := X.const

end FinRV

/-- **Rational approximation** (continuity of entropy in the law): every entropy vector is a limit
of entropy vectors of the same variables under rational laws. -/
def RationalApprox (α : Type) [DecidableEq α] : Prop :=
  ∀ (X : FinRV α) (ε : ℝ), 0 < ε → ∃ (c : X.Ω → ℕ) (hc : 0 < ∑ ω, c ω),
    ∀ T : Finset α, |(X.reweight c hc).entropy T - X.entropy T| ≤ ε

/-- **Shannon inequalities**: entropy vectors are polymatroids. -/
def ShannonIneq (α : Type) [DecidableEq α] : Prop := ∀ X : FinRV α, IsPoly X.entropy

/-- **Conditional support bound**: `H(S | T) ≤ log₂ M` when `S` takes at most `M` values on every
fibre of `T`. -/
def CondSupport (α : Type) [DecidableEq α] : Prop :=
  ∀ (X : FinRV α) (S T : Finset α) (M : ℕ),
    (∀ ω, ((univ.filter fun ω' => X.joint T ω' = X.joint T ω).image (X.joint S)).card ≤ M) →
      X.entropy (S ∪ T) - X.entropy T ≤ Real.logb 2 M

/-- The background facts, for every label type. -/
def EntropyBackground : Prop :=
  TypeClassBound ∧
    ∀ (α : Type) [DecidableEq α], RationalApprox α ∧ ShannonIneq α ∧ CondSupport α

/-- **The class `C`** of the note: set functions supported on a finite set `S` of labels that are
limits of positive multiples of entropy vectors with support in `S`. -/
def AlmostEnt {α : Type} [DecidableEq α] (h : Finset α → ℝ) : Prop :=
  ∃ S : Finset α, (∀ T, h T = h (T ∩ S)) ∧ ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ X : FinRV α,
    X.support ⊆ S ∧ ∀ T ⊆ S, |h T - c * X.entropy T| ≤ ε

/-! ### Elementary facts about entropy vectors (proved) -/

/-- Entropy of a random element `Z` of a finite probability space, as a sum over outcomes. -/
noncomputable def Hc {Ω β : Type} [Fintype Ω] [DecidableEq β] (p : Ω → ℝ) (Z : Ω → β) : ℝ :=
  -∑ ω, p ω * Real.logb 2 (∑ ω' ∈ univ.filter (fun ω' => Z ω' = Z ω), p ω')

/-- `Hc` only depends on the partition of the outcomes by the values of `Z`. -/
theorem Hc_congr {Ω β γ : Type} [Fintype Ω] [DecidableEq β] [DecidableEq γ] (p : Ω → ℝ)
    (Z : Ω → β) (W : Ω → γ) (h : ∀ ω ω', Z ω' = Z ω ↔ W ω' = W ω) : Hc p Z = Hc p W := by
  unfold Hc
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.filter_congr (fun ω' _ => h ω ω')]

/-- `Hc` as a sum over values. -/
theorem Hc_eq_sum_image {Ω β : Type} [Fintype Ω] [DecidableEq β] (p : Ω → ℝ) (Z : Ω → β) :
    Hc p Z = ∑ y ∈ univ.image Z, -(∑ ω ∈ univ.filter (fun ω => Z ω = y), p ω) *
      Real.logb 2 (∑ ω ∈ univ.filter (fun ω => Z ω = y), p ω) := by
  unfold Hc
  rw [← Finset.sum_fiberwise_of_maps_to (g := Z) (t := univ.image Z)
    (fun ω _ => mem_image_of_mem _ (mem_univ _)), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro y _
  have e : ∀ ω ∈ univ.filter (fun ω => Z ω = y), p ω * Real.logb 2
      (∑ ω' ∈ univ.filter (fun ω' => Z ω' = Z ω), p ω') =
      p ω * Real.logb 2 (∑ ω' ∈ univ.filter (fun ω' => Z ω' = y), p ω') := by
    intro ω hω
    rw [(mem_filter.mp hω).2]
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul]
  ring

/-- The entropy of a uniform law whose fibres all have `F` elements. -/
theorem Hc_uniform {Ω β : Type} [Fintype Ω] [DecidableEq β] (Z : Ω → β) (F : ℕ)
    (hF : ∀ ω, (univ.filter fun ω' => Z ω' = Z ω).card = F) (hΩ : 0 < Fintype.card Ω) :
    Hc (fun _ => 1 / (Fintype.card Ω : ℝ)) Z = Real.logb 2 ((Fintype.card Ω : ℝ) / F) := by
  unfold Hc
  have e : ∀ ω, (∑ ω' ∈ univ.filter (fun ω' => Z ω' = Z ω), 1 / (Fintype.card Ω : ℝ)) =
      F / Fintype.card Ω := by
    intro ω
    rw [Finset.sum_const, hF, nsmul_eq_mul]
    ring
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast hΩ.ne'
  have hi : (F : ℝ) / Fintype.card Ω = ((Fintype.card Ω : ℝ) / F)⁻¹ := (inv_div _ _).symm
  rw [hi, Real.logb_inv]
  field_simp

namespace FinRV

variable {α : Type} (X : FinRV α)

theorem entropy_eq_Hc (A : Finset α) : X.entropy A = Hc X.p (X.joint A) := by
  rw [Hc_eq_sum_image]
  rfl

theorem prob_le_one [DecidableEq α] (A : Finset α) (y : A → ℕ) : X.prob A y ≤ 1 := by
  rw [← X.p_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun ω _ _ => X.p_nonneg ω)

theorem prob_nonneg (A : Finset α) (y : A → ℕ) : 0 ≤ X.prob A y :=
  Finset.sum_nonneg fun ω _ => X.p_nonneg ω

theorem entropy_nonneg [DecidableEq α] (A : Finset α) : 0 ≤ X.entropy A := by
  unfold entropy
  apply Finset.sum_nonneg
  intro y _
  apply mul_nonneg_of_nonpos_of_nonpos
  · exact neg_nonpos.mpr (X.prob_nonneg A y)
  · exact Real.logb_nonpos (by norm_num) (X.prob_nonneg A y) (X.prob_le_one A y)

theorem entropy_empty : X.entropy ∅ = 0 := by
  rw [entropy_eq_Hc]
  unfold Hc
  have e : ∀ ω, (∑ ω' ∈ univ.filter (fun ω' => X.joint ∅ ω' = X.joint ∅ ω), X.p ω') = 1 := by
    intro ω
    rw [Finset.filter_true_of_mem (fun ω' _ => funext fun ℓ => (Finset.notMem_empty ℓ.1 ℓ.2).elim), X.p_sum]
  simp [e]

variable [DecidableEq α]

/-- An entropy vector only depends on the labels in the support. -/
theorem entropy_inter_support (T : Finset α) : X.entropy T = X.entropy (T ∩ X.support) := by
  rw [entropy_eq_Hc, entropy_eq_Hc]
  apply Hc_congr
  intro ω ω'
  constructor
  · intro h
    funext ℓ
    exact congrFun h ⟨ℓ.1, (mem_inter.mp ℓ.2).1⟩
  · intro h
    funext ℓ
    by_cases hs : ℓ.1 ∈ X.support
    · exact congrFun h ⟨ℓ.1, mem_inter.mpr ⟨ℓ.2, hs⟩⟩
    · exact X.const ℓ.1 hs ω' ω

end FinRV

variable {α : Type} [DecidableEq α]

/-- Entropy vectors belong to `C`. -/
theorem almostEnt_entropy (X : FinRV α) : AlmostEnt X.entropy :=
  ⟨X.support, X.entropy_inter_support, fun ε hε => ⟨1, one_pos, X, subset_rfl,
    fun T _ => by simp [hε.le]⟩⟩

/-- Members of `C` are polymatroids (given the Shannon inequalities for entropy vectors). -/
theorem AlmostEnt.isPoly (hSh : ShannonIneq α) {h : Finset α → ℝ} (hh : AlmostEnt h) :
    IsPoly h := by
  obtain ⟨S, hS, happ⟩ := hh
  constructor
  · intro s t hst
    rw [hS s, hS t]
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨c, hc, X, -, hX⟩ := happ (ε / 2) (by positivity)
    have h1 := hX (s ∩ S) inter_subset_right
    have h2 := hX (t ∩ S) inter_subset_right
    have h3 := (hSh X).mono (inter_subset_inter_right hst : s ∩ S ⊆ t ∩ S)
    have h4 := mul_le_mul_of_nonneg_left h3 hc.le
    rw [abs_le] at h1 h2
    linarith
  · intro s t
    rw [hS (s ∪ t), hS (s ∩ t), hS s, hS t]
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨c, hc, X, -, hX⟩ := happ (ε / 4) (by positivity)
    have h1 := hX ((s ∪ t) ∩ S) inter_subset_right
    have h2 := hX ((s ∩ t) ∩ S) inter_subset_right
    have h3 := hX (s ∩ S) inter_subset_right
    have h4 := hX (t ∩ S) inter_subset_right
    have h5 := (hSh X).submod (s ∩ S) (t ∩ S)
    have e1 : s ∩ S ∪ t ∩ S = (s ∪ t) ∩ S := (union_inter_distrib_right s t S).symm
    have e2 : s ∩ S ∩ (t ∩ S) = (s ∩ t) ∩ S := by
      ext x; simp only [mem_inter]; tauto
    rw [e1, e2] at h5
    have h6 := mul_le_mul_of_nonneg_left h5 hc.le
    rw [abs_le] at h1 h2 h3 h4
    nlinarith

end CQC
