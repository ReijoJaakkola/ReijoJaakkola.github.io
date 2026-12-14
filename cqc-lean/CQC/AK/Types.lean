import CQC.AK.Background

/-!
# Lemma 3, part 2: type classes and their symmetry

For a rational law `c / ∑ c` on a finite set of outcomes `Ω` and `m ≥ 1`, `T0 c m` is the set of
sequences of length `n = m ∑ c` with exact empirical law `c / ∑ c`, and `Tm c m φ` is the set of
marginal sequences `φ ∘ s`. Coordinate permutations act transitively on each of them, so:

* `Tm_eq_filter`: `Tm c m φ` is the type class of the pushforward law (so `TypeClassBound`
  applies, `tendsto_Tm`);
* `fiber_card_mul`: for `t ↦ g ∘ t : Tm φ → Tm (g ∘ φ)` all fibres have `|Tm φ| / |Tm (g ∘ φ)|`
  elements ("every marginal sequence is uniform on its marginal type class by coordinate
  permutations").
-/

open Finset Filter Topology

namespace CQC.AK

/-! ### Counts and permutations -/

theorem cnt_comp_perm {β : Type} [DecidableEq β] {n : ℕ} (t : Fin n → β)
    (σ : Equiv.Perm (Fin n)) (z : β) : cnt (t ∘ σ) z = cnt t z := by
  unfold cnt
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi
    simpa using hi
  · intro i _ j _ h
    exact σ.injective h
  · intro j hj
    exact ⟨σ.symm j, by simpa using hj, by simp⟩

/-- Sequences with the same counts differ by a permutation of the coordinates. -/
theorem exists_perm_of_cnt {β : Type} [DecidableEq β] {n : ℕ} {t t' : Fin n → β}
    (h : ∀ z, cnt t z = cnt t' z) : ∃ σ : Equiv.Perm (Fin n), t' = t ∘ σ := by
  have e : ∀ z, {i // t' i = z} ≃ {i // t i = z} := fun z =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact (h z).symm)
  refine ⟨Equiv.ofFiberEquiv e, ?_⟩
  funext i
  exact (Equiv.ofFiberEquiv_map e i).symm

/-- Counts of a composite, fibrewise. -/
theorem cnt_comp {β γ : Type} [DecidableEq β] [DecidableEq γ] {n : ℕ} (t : Fin n → β)
    (g : β → γ) (Z : Finset β) (hZ : ∀ i, t i ∈ Z) (z : γ) :
    cnt (g ∘ t) z = ∑ y ∈ Z.filter (fun y => g y = z), cnt t y := by
  unfold cnt
  rw [Finset.card_eq_sum_card_fiberwise (f := t) (t := Z.filter (fun y => g y = z))]
  · apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro i _
    simp only [Function.comp]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h
      refine ⟨?_, h⟩
      rw [h]
      exact (mem_filter.mp hy).2
  · intro i hi
    exact mem_filter.mpr ⟨hZ i, (mem_filter.mp hi).2⟩

/-- Values not occurring have count zero. -/
theorem cnt_eq_zero {β : Type} [DecidableEq β] {n : ℕ} (t : Fin n → β) (z : β)
    (h : ∀ i, t i ≠ z) : cnt t z = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i _ => h i

/-! ### Type classes of a rational law -/

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (c : Ω → ℕ) (m : ℕ)

/-- The sequences of length `m ∑ c` with exact empirical law `c / ∑ c`. -/
def T0 : Finset (Fin (m * ∑ ω, c ω) → Ω) :=
  univ.filter fun s => ∀ ω, cnt s ω = m * c ω

/-- The marginal type class of `φ`: the sequences `φ ∘ s` for `s ∈ T0 c m`. -/
def Tm {β : Type} [DecidableEq β] (φ : Ω → β) : Finset (Fin (m * ∑ ω, c ω) → β) :=
  (T0 c m).image fun s => φ ∘ s

/-- The counts of the pushforward law. -/
def cpush {β : Type} [DecidableEq β] (φ : Ω → β) (z : β) : ℕ :=
  ∑ ω ∈ univ.filter (fun ω => φ ω = z), c ω

variable {c m}

theorem mem_T0_perm {s : Fin (m * ∑ ω, c ω) → Ω} (hs : s ∈ T0 c m)
    (σ : Equiv.Perm (Fin (m * ∑ ω, c ω))) : s ∘ σ ∈ T0 c m := by
  simp only [T0, mem_filter, mem_univ, true_and] at hs ⊢
  intro ω
  rw [cnt_comp_perm, hs ω]

variable (c m)

theorem T0_nonempty : (T0 c m).Nonempty := by
  have hcard : Fintype.card (Fin (m * ∑ ω, c ω)) = Fintype.card (Σ ω : Ω, Fin (m * c ω)) := by
    simp [Fintype.card_sigma, Finset.mul_sum]
  let e := Fintype.equivOfCardEq hcard
  refine ⟨fun i => (e i).1, ?_⟩
  simp only [T0, mem_filter, mem_univ, true_and]
  intro ω
  unfold cnt
  have h1 : (univ.filter fun i => (e i).1 = ω).card =
      (univ.filter fun x : (Σ ω : Ω, Fin (m * c ω)) => x.1 = ω).card := by
    apply Finset.card_bij (fun i _ => e i)
    · intro i hi; simpa using hi
    · intro i _ j _ h; exact e.injective h
    · intro x hx; exact ⟨e.symm x, by simpa using hx, by simp⟩
  rw [h1]
  have h2 : (univ.filter fun x : (Σ ω : Ω, Fin (m * c ω)) => x.1 = ω).card =
      (univ : Finset (Fin (m * c ω))).card := by
    apply Finset.card_bij (fun x hx => (mem_filter.mp hx).2 ▸ x.2)
    · intro x _; exact mem_univ _
    · rintro ⟨a, x⟩ ha ⟨b, y⟩ hb h
      simp only [mem_filter, mem_univ, true_and] at ha hb
      subst ha; subst hb
      simp_all
    · intro y _
      exact ⟨⟨ω, y⟩, by simp, rfl⟩
  rw [h2, Finset.card_univ, Fintype.card_fin]

theorem T0_card_pos : 0 < (T0 c m).card := Finset.card_pos.mpr (T0_nonempty c m)

variable {c m}

theorem cnt_of_mem_T0 {β : Type} [DecidableEq β] (φ : Ω → β) {s : Fin (m * ∑ ω, c ω) → Ω}
    (hs : s ∈ T0 c m) (z : β) : cnt (φ ∘ s) z = m * cpush c φ z := by
  simp only [T0, mem_filter, mem_univ, true_and] at hs
  rw [cnt_comp s φ univ (fun _ => mem_univ _), cpush,
    show m * ∑ ω ∈ univ.filter (fun ω => φ ω = z), c ω =
      ∑ ω ∈ univ.filter (fun ω => φ ω = z), m * c ω from Finset.mul_sum _ _ _]
  exact Finset.sum_congr rfl fun ω _ => hs ω

theorem cnt_of_mem_Tm {β : Type} [DecidableEq β] {φ : Ω → β} {t : Fin (m * ∑ ω, c ω) → β}
    (ht : t ∈ Tm c m φ) (z : β) : cnt t z = m * cpush c φ z := by
  obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
  exact cnt_of_mem_T0 φ hs z

theorem mem_Tm_perm {β : Type} [DecidableEq β] {φ : Ω → β} {t : Fin (m * ∑ ω, c ω) → β}
    (ht : t ∈ Tm c m φ) (σ : Equiv.Perm (Fin (m * ∑ ω, c ω))) : t ∘ σ ∈ Tm c m φ := by
  obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
  exact mem_image.mpr ⟨s ∘ σ, mem_T0_perm hs σ, rfl⟩

theorem Tm_comp {β γ : Type} [DecidableEq β] [DecidableEq γ] (φ : Ω → β) (g : β → γ) :
    Tm c m (g ∘ φ) = (Tm c m φ).image (fun t => g ∘ t) := by
  unfold Tm
  rw [Finset.image_image]
  rfl

theorem Tm_id : Tm c m (id : Ω → Ω) = T0 c m := by
  unfold Tm
  simp

/-- **Equal fibres** (coordinate permutations). -/
theorem fiber_card_eq {β γ : Type} [DecidableEq β] [DecidableEq γ] (φ : Ω → β) (g : β → γ)
    {t₂ t₂' : Fin (m * ∑ ω, c ω) → γ} (h₂ : t₂ ∈ Tm c m (g ∘ φ)) (h₂' : t₂' ∈ Tm c m (g ∘ φ)) :
    ((Tm c m φ).filter (fun t => g ∘ t = t₂)).card =
      ((Tm c m φ).filter (fun t => g ∘ t = t₂')).card := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_cnt (t := t₂) (t' := t₂') (fun z => by
    rw [cnt_of_mem_Tm h₂, cnt_of_mem_Tm h₂'])
  apply Finset.card_bij' (fun t _ => t ∘ σ) (fun t _ => t ∘ σ.symm)
  · intro t ht
    obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨mem_Tm_perm ht1 σ, ?_⟩
    rw [hσ, ← ht2]
    rfl
  · intro t ht
    obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨mem_Tm_perm ht1 σ.symm, ?_⟩
    have : g ∘ t ∘ σ.symm = (g ∘ t) ∘ σ.symm := rfl
    rw [this, ht2, hσ]
    funext i
    simp
  · intro t _
    funext i
    simp
  · intro t _
    funext i
    simp

/-- All fibres of `t ↦ g ∘ t : Tm φ → Tm (g ∘ φ)` have `|Tm φ| / |Tm (g ∘ φ)|` elements. -/
theorem fiber_card_mul {β γ : Type} [DecidableEq β] [DecidableEq γ] (φ : Ω → β) (g : β → γ)
    {t₂ : Fin (m * ∑ ω, c ω) → γ} (h₂ : t₂ ∈ Tm c m (g ∘ φ)) :
    ((Tm c m φ).filter (fun t => g ∘ t = t₂)).card * (Tm c m (g ∘ φ)).card =
      (Tm c m φ).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t => g ∘ t) (s := Tm c m φ)
    (t := Tm c m (g ∘ φ)) (fun t ht => by rw [Tm_comp]; exact mem_image_of_mem _ ht)]
  rw [Finset.sum_const_nat (m := ((Tm c m φ).filter (fun t => g ∘ t = t₂)).card)
    (fun t₂' h₂' => fiber_card_eq φ g h₂' h₂)]
  ring

/-- The marginal type class is the type class of the pushforward law. -/
theorem Tm_eq_filter {β : Type} [DecidableEq β] (φ : Ω → β) :
    Tm c m φ = (Fintype.piFinset fun _ : Fin (m * ∑ ω, c ω) => Finset.image φ univ).filter
      (fun t : Fin (m * ∑ ω, c ω) → β => ∀ z ∈ Finset.image φ univ, cnt t z = m * cpush c φ z) := by
  ext t
  constructor
  · intro ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ (mem_univ _), ?_⟩
    intro z _
    exact cnt_of_mem_T0 φ hs z
  · intro ht
    obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
    rw [Fintype.mem_piFinset] at ht1
    obtain ⟨s₀, hs₀⟩ := T0_nonempty c m
    have hcnt : ∀ z, cnt (φ ∘ s₀) z = cnt t z := by
      intro z
      by_cases hz : z ∈ univ.image φ
      · rw [cnt_of_mem_T0 φ hs₀ z, ht2 z hz]
      · rw [cnt_eq_zero (φ ∘ s₀) z (fun i h => hz (h ▸ mem_image_of_mem _ (mem_univ _))),
          cnt_eq_zero t z (fun i h => hz (h ▸ ht1 i))]
    obtain ⟨σ, hσ⟩ := exists_perm_of_cnt hcnt
    exact mem_image.mpr ⟨s₀ ∘ σ, mem_T0_perm hs₀ σ, by rw [hσ]; rfl⟩

theorem sum_cpush {β : Type} [DecidableEq β] (φ : Ω → β) :
    ∑ z ∈ univ.image φ, cpush c φ z = ∑ ω, c ω := by
  unfold cpush
  rw [Finset.sum_fiberwise_of_maps_to (fun ω _ => mem_image_of_mem _ (mem_univ _))]

theorem card_typeClass_eq {β : Type} [DecidableEq β] (Z : Finset β) (k : β → ℕ) (n : ℕ)
    (hn : m * ∑ z ∈ Z, k z = n) :
    (typeClass Z k m).card = ((Fintype.piFinset fun _ : Fin n => Z).filter
      (fun t : Fin n → β => ∀ z ∈ Z, cnt t z = m * k z)).card := by
  subst hn
  rfl

theorem card_Tm_eq {β : Type} [DecidableEq β] (φ : Ω → β) :
    (Tm c m φ).card = (typeClass (univ.image φ) (cpush c φ) m).card := by
  rw [card_typeClass_eq _ _ (m * ∑ ω, c ω) (by rw [sum_cpush]), Tm_eq_filter]

/-- **`log₂ |Tm φ| / n → H(φ)`**, from `TypeClassBound`. -/
theorem tendsto_Tm (hTC : TypeClassBound) (c : Ω → ℕ) (hc : 0 < ∑ ω, c ω) {β : Type}
    [DecidableEq β] (φ : Ω → β) :
    Tendsto (fun m : ℕ => Real.logb 2 (Tm c m φ).card / ((m * ∑ ω, c ω : ℕ) : ℝ)) atTop
      (𝓝 (Hc (fun ω => (c ω : ℝ) / ((∑ ω, c ω : ℕ) : ℝ)) φ)) := by
  have hk : 0 < ∑ z ∈ univ.image φ, cpush c φ z := by rw [sum_cpush]; exact hc
  have h := hTC β (univ.image φ) (cpush c φ) hk
  have e1 : entK (univ.image φ) (cpush c φ) = Hc (fun ω => (c ω : ℝ) / ((∑ ω, c ω : ℕ) : ℝ)) φ := by
    rw [Hc_eq_sum_image, entK]
    have hD : (∑ z ∈ univ.image φ, (cpush c φ z : ℝ)) = ((∑ ω, c ω : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, sum_cpush]
    apply Finset.sum_congr rfl
    intro y _
    have : (cpush c φ y : ℝ) / ∑ z ∈ univ.image φ, (cpush c φ z : ℝ) =
        ∑ ω ∈ univ.filter (fun ω => φ ω = y), (c ω : ℝ) / ((∑ ω, c ω : ℕ) : ℝ) := by
      rw [hD, ← Finset.sum_div, cpush, Nat.cast_sum]
    rw [this]
  rw [e1] at h
  refine h.congr fun m' => ?_
  rw [card_Tm_eq]
  congr 1
  rw [sum_cpush]

end CQC.AK
