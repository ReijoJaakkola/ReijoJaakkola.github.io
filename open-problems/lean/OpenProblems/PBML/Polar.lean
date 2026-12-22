import Mathlib.SetTheory.Cardinal.Embedding
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Lemma `mod:lem:polar`: at most one sign of a cell is bounded

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`), Section "Tuple counting", Lemma `mod:lem:polar`:
*in a realizable cell with at least two positions of size greater than `H`, at least one of the two
signs has no bounded position.*

A cell is a product `X₀ × ⋯ × X_{r-1}` of non-empty sets, and a realization colours each of its
tuples with a sign (`col`, `true` for membership in the accessibility relation). The *degree* of a
sign at a vertex `v` of position `i` is the number of tuples of that sign with `v` at position
`i` (`deg`, in `ℕ∞`). In the manuscript a sign is *bounded* at position `i` when some matching
occurrence of that sign is false in the type of `Xᵢ`; in a realization every vertex of `Xᵢ` then
has fewer than `K` tuples of the sign. That consequence is the hypothesis used by the proof, and
`BoundedAt` states it.

`polar` proves the lemma with `2K + 1` in place of the manuscript's `H = 32 (K + 1)²` (the proof
only varies two coordinates over `2K + 1` values each), and `polar_H` restates it with `H`.
The sets may be infinite.
-/

namespace OpenProblems

namespace PBML

namespace Count

variable {r : ℕ} {X : Fin r → Type*}

/-- The degree of the sign `c` at the vertex `v` of position `i`: the number of tuples with `v` at
position `i` and colour `c`. -/
noncomputable def deg (col : (∀ i, X i) → Bool) (c : Bool) (i : Fin r) (v : X i) : ℕ∞ :=
  {t : ∀ i, X i | t i = v ∧ col t = c}.encard

/-- The sign `c` is bounded at position `i`: every vertex there has fewer than `K` tuples of that
sign. -/
def BoundedAt (col : (∀ i, X i) → Bool) (K : ℕ) (c : Bool) (i : Fin r) : Prop :=
  ∀ v : X i, deg col c i v < K

/-- A finite set mapped injectively into a set with fewer than `K` elements has fewer than `K`
elements. -/
theorem card_lt_of_injOn {ι α : Type*} (s : Finset ι) (g : ι → α) (hg : Set.InjOn g s)
    (A : Set α) (hA : ∀ x ∈ s, g x ∈ A) {K : ℕ} (hK : A.encard < K) : s.card < K := by
  have h1 : (g '' (s : Set ι)).encard = s.card := by
    rw [hg.encard_image, Set.encard_coe_eq_coe_finsetCard]
  have h2 : (g '' (s : Set ι)).encard ≤ A.encard :=
    Set.encard_le_encard (by rintro _ ⟨x, hx, rfl⟩; exact hA x hx)
  have h3 : (s.card : ℕ∞) < K := h1 ▸ h2.trans_lt hK
  exact_mod_cast h3

/-- An embedding of `Fin n` into a type with at least `n` elements. -/
theorem nonempty_embedding_of_le {α : Type*} {n : ℕ} (h : (n : ℕ∞) ≤ ENat.card α) :
    Nonempty (Fin n ↪ α) := by
  obtain ⟨y, -⟩ := Fin.Embedding.exists_embedding_disjoint_range_of_add_le_ENat_card
    (s := (∅ : Set α)) (n := n) (by simpa using h)
  exact ⟨y⟩

section Square

variable [DecidableEq (Fin r)] {N : ℕ} {i₁ i₂ : Fin r}

/-- The tuple of the square with `a α` at `i₁`, `b β` at `i₂` and `t₀` elsewhere. -/
def sq (t₀ : ∀ i, X i) (a : Fin N → X i₁) (b : Fin N → X i₂) (p : Fin N × Fin N) : ∀ i, X i :=
  Function.update (Function.update t₀ i₁ (a p.1)) i₂ (b p.2)

theorem sq_i₁ (hne : i₁ ≠ i₂) (t₀ : ∀ i, X i) (a : Fin N → X i₁) (b : Fin N → X i₂)
    (p : Fin N × Fin N) : sq t₀ a b p i₁ = a p.1 := by
  simp [sq, Function.update_of_ne hne]

theorem sq_i₂ (t₀ : ∀ i, X i) (a : Fin N → X i₁) (b : Fin N → X i₂) (p : Fin N × Fin N) :
    sq t₀ a b p i₂ = b p.2 := by
  simp [sq]

theorem sq_other {i : Fin r} (h₁ : i ≠ i₁) (h₂ : i ≠ i₂) (t₀ : ∀ i, X i) (a : Fin N → X i₁)
    (b : Fin N → X i₂) (p : Fin N × Fin N) : sq t₀ a b p i = t₀ i := by
  simp [sq, Function.update_of_ne h₁, Function.update_of_ne h₂]

theorem sq_injective (hne : i₁ ≠ i₂) (t₀ : ∀ i, X i) {a : Fin N → X i₁} {b : Fin N → X i₂}
    (ha : Function.Injective a) (hb : Function.Injective b) : Function.Injective (sq t₀ a b) := by
  intro p q h
  have h1 := congrFun h i₁
  have h2 := congrFun h i₂
  rw [sq_i₁ hne, sq_i₁ hne] at h1
  rw [sq_i₂, sq_i₂] at h2
  exact Prod.ext (ha h1) (hb h2)

/-- A bounded sign has at most `N K` tuples on the square. -/
theorem card_square_le (hne : i₁ ≠ i₂) (col : (∀ i, X i) → Bool) {K : ℕ} {c : Bool} {i : Fin r}
    (hbd : BoundedAt col K c i) (t₀ : ∀ i, X i) {a : Fin N → X i₁} {b : Fin N → X i₂}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    (Finset.univ.filter fun p => col (sq t₀ a b p) = c).card ≤ N * K := by
  classical
  have hinj := sq_injective hne t₀ ha hb
  by_cases h₁ : i = i₁
  · subst h₁
    -- rows: fix `α`
    have hrow : ∀ α : Fin N,
        (Finset.univ.filter fun β : Fin N => col (sq t₀ a b (α, β)) = c).card < K := by
      intro α
      refine card_lt_of_injOn _ (fun β => sq t₀ a b (α, β))
        (fun β _ β' _ h => by simpa using hinj h)
        {t | t i = a α ∧ col t = c} (fun β hβ => ⟨sq_i₁ hne _ _ _ _, (Finset.mem_filter.1 hβ).2⟩)
        (hbd (a α))
    calc (Finset.univ.filter fun p : Fin N × Fin N => col (sq t₀ a b p) = c).card
        = ∑ α : Fin N, (Finset.univ.filter fun β : Fin N => col (sq t₀ a b (α, β)) = c).card := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.card_filter]
      _ ≤ ∑ _α : Fin N, K := Finset.sum_le_sum fun α _ => (hrow α).le
      _ = N * K := by simp
  by_cases h₂ : i = i₂
  · subst h₂
    have hcol : ∀ β : Fin N,
        (Finset.univ.filter fun α : Fin N => col (sq t₀ a b (α, β)) = c).card < K := by
      intro β
      refine card_lt_of_injOn _ (fun α => sq t₀ a b (α, β))
        (fun α _ α' _ h => by simpa using hinj h)
        {t | t i = b β ∧ col t = c} (fun α hα => ⟨sq_i₂ _ _ _ _, (Finset.mem_filter.1 hα).2⟩)
        (hbd (b β))
    calc (Finset.univ.filter fun p : Fin N × Fin N => col (sq t₀ a b p) = c).card
        = ∑ β : Fin N, (Finset.univ.filter fun α : Fin N => col (sq t₀ a b (α, β)) = c).card := by
          rw [Finset.card_filter, Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.card_filter]
      _ ≤ ∑ _β : Fin N, K := Finset.sum_le_sum fun β _ => (hcol β).le
      _ = N * K := by simp
  · -- the bounded position is fixed on the square
    have hall : (Finset.univ.filter fun p : Fin N × Fin N => col (sq t₀ a b p) = c).card < K :=
      card_lt_of_injOn _ (sq t₀ a b) (fun p _ q _ h => hinj h) {t | t i = t₀ i ∧ col t = c}
        (fun p hp => ⟨sq_other h₁ h₂ _ _ _ _, (Finset.mem_filter.1 hp).2⟩) (hbd (t₀ i))
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp
    · calc _ ≤ K := hall.le
        _ ≤ N * K := Nat.le_mul_of_pos_left K hN

end Square

/-- **Lemma `mod:lem:polar`.** If two distinct positions have at least `2K + 1` elements and all
positions are non-empty, then one of the two signs is bounded at no position. -/
theorem polar [∀ i, Nonempty (X i)] (col : (∀ i, X i) → Bool) (K : ℕ) {i₁ i₂ : Fin r}
    (hne : i₁ ≠ i₂) (h₁ : ((2 * K + 1 : ℕ) : ℕ∞) ≤ ENat.card (X i₁))
    (h₂ : ((2 * K + 1 : ℕ) : ℕ∞) ≤ ENat.card (X i₂)) :
    (∀ i, ¬ BoundedAt col K true i) ∨ (∀ i, ¬ BoundedAt col K false i) := by
  classical
  by_contra hcon
  simp only [not_or, not_forall, not_not] at hcon
  obtain ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ := hcon
  obtain ⟨a⟩ := nonempty_embedding_of_le h₁
  obtain ⟨b⟩ := nonempty_embedding_of_le h₂
  let t₀ : ∀ i, X i := fun i => Classical.arbitrary (X i)
  have hT := card_square_le hne col hi t₀ a.injective b.injective
  have hF := card_square_le hne col hi' t₀ a.injective b.injective
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * K + 1) × Fin (2 * K + 1))))
    (fun p => col (sq t₀ a b p) = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsum
  have : (2 * K + 1) * (2 * K + 1) ≤ (2 * K + 1) * K + (2 * K + 1) * K := by omega
  nlinarith

/-- The manuscript's cutoff `H = 32 (K + 1)²`. -/
def H (K : ℕ) : ℕ := 32 * (K + 1) ^ 2

/-- **Lemma `mod:lem:polar`**, with the manuscript's hypothesis: two distinct positions of size
greater than `H`. -/
theorem polar_H [∀ i, Nonempty (X i)] (col : (∀ i, X i) → Bool) (K : ℕ) {i₁ i₂ : Fin r}
    (hne : i₁ ≠ i₂) (h₁ : ((H K : ℕ) : ℕ∞) < ENat.card (X i₁))
    (h₂ : ((H K : ℕ) : ℕ∞) < ENat.card (X i₂)) :
    (∀ i, ¬ BoundedAt col K true i) ∨ (∀ i, ¬ BoundedAt col K false i) := by
  have hle : ((2 * K + 1 : ℕ) : ℕ∞) ≤ (H K : ℕ) := by
    norm_cast
    unfold H
    nlinarith
  exact polar col K hne (hle.trans h₁.le) (hle.trans h₂.le)

end Count

end PBML

end OpenProblems
