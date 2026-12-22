import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq

/-!
# Combinatorics of the grid construction

The finite combinatorics behind the proof of Lemma `alg:lem:grid`.

* `tournament_trans`: a tournament on `M` vertices whose in-degrees `d_x` satisfy
  `∑ d_x² = ∑_{i<M} i²` is transitive. The manuscript writes the condition as equation (2),
  `6 ∑ d_x² = M(M-1)(2M-1)`; `six_sum_sq` is the identity between the two forms. The proof is the
  manuscript's: `∑ d_x = C(M,2)`, so `∑ C(d_x,2) = C(M,3)`; the sum counts the triples with a sink,
  each triple has at most one sink, so every triple has one, and a tournament in which every
  triple has a sink is transitive.
* `tournament_rank`: a transitive tournament is a linear order, and the in-degree is the rank.
* `ferrers`: a relation `F` on a set ranked by `e` with row sums given by a bijection `ρ` onto
  `{0, …, M-1}` and column sums `M - 1 - e y` is `F x y ↔ e y < ρ x`.
* `perm_shift`: a permutation `τ` with `ρ x ≤ e (τ x)` for all `x` satisfies `e (τ x) = ρ x`.
-/

namespace OpenProblems

namespace AlgLower

open Finset

/-! ### Arithmetic identities -/

theorem six_sum_sq (a : ℕ) :
    6 * ∑ i ∈ range (a + 1), i ^ 2 = (a + 1) * a * (2 * a + 1) := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    ring

theorem sum_choose_two (M : ℕ) : ∑ i ∈ range M, i.choose 2 = M.choose 3 := by
  induction M with
  | zero => simp
  | succ n ih =>
    have h3 : (n + 1).choose 3 = n.choose 2 + n.choose 3 := Nat.choose_succ_succ n 2
    rw [sum_range_succ, ih, h3]
    omega

theorem two_choose_two (d : ℕ) : 2 * d.choose 2 + d = d ^ 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h2 : (d + 1).choose 2 = d.choose 1 + d.choose 2 := Nat.choose_succ_succ d 1
    rw [h2, Nat.choose_one_right]
    have : (d + 1) ^ 2 = d ^ 2 + 2 * d + 1 := by ring
    omega

theorem sum_range_id' (M : ℕ) : ∑ i ∈ range M, i = M.choose 2 := by
  induction M with
  | zero => simp
  | succ n ih =>
    have h2 : (n + 1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ n 1
    rw [sum_range_succ, ih, h2, Nat.choose_one_right]
    omega

/-! ### Tournaments -/

section Tournament

open Classical

variable {V : Type} [Fintype V] (T : V → V → Prop)

/-- The in-neighbours of `x`. -/
noncomputable def inN (x : V) : Finset V := univ.filter (fun y => T y x)

variable {T}

theorem mem_inN {x y : V} : y ∈ inN T x ↔ T y x := by simp [inN]

theorem not_mem_inN_self (hasym : ∀ x y, T x y → ¬ T y x) (x : V) : x ∉ inN T x := by
  rw [mem_inN]; exact fun h => hasym x x h h

/-- **`∑ d_x = C(M, 2)`**: every pair of distinct vertices is counted once. -/
theorem sum_card_inN (hasym : ∀ x y, T x y → ¬ T y x) (htot : ∀ x y, x ≠ y → T x y ∨ T y x) :
    ∑ x, (inN T x).card = (Fintype.card V).choose 2 := by
  have h1 : ∑ x, (inN T x).card = (univ.filter (fun p : V × V => T p.1 p.2)).card := by
    rw [card_filter, ← univ_product_univ, sum_product_right]
    apply sum_congr rfl
    intro x _
    rw [inN, card_filter]
  rw [h1, ← card_univ, ← card_powersetCard]
  apply card_bij (fun p _ => ({p.1, p.2} : Finset V))
  · rintro ⟨a, b⟩ hp
    simp only [mem_filter, mem_univ, true_and] at hp
    have hab : a ≠ b := fun h => by subst h; exact hasym a a hp hp
    simp [mem_powersetCard, card_pair hab]
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' h
    simp only [mem_filter, mem_univ, true_and] at hp hp'
    have hab : a ≠ b := fun h => by subst h; exact hasym a a hp hp
    have ha : a ∈ ({a', b'} : Finset V) := h ▸ mem_insert_self a {b}
    have hb : b ∈ ({a', b'} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self b)
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact absurd hp' (hasym _ _ hp)
    · exact absurd rfl hab
  · intro s hs
    rw [mem_powersetCard] at hs
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hs.2
    rcases htot a b hab with h | h
    · exact ⟨(a, b), by simpa using h, rfl⟩
    · exact ⟨(b, a), by simpa using h, pair_comm b a⟩

/-- The triples with a sink, as pairs (sink, the two other vertices). -/
noncomputable def sinkTriples : Finset (Σ _ : V, Finset V) :=
  univ.sigma (fun x => (inN T x).powersetCard 2)

theorem card_sinkTriples : (sinkTriples (T := T)).card = ∑ x, ((inN T x).card).choose 2 := by
  rw [sinkTriples, card_sigma]
  simp [card_powersetCard]

theorem sink_injOn (hasym : ∀ x y, T x y → ¬ T y x) :
    Set.InjOn (fun p : Σ _ : V, Finset V => insert p.1 p.2) (sinkTriples (T := T) : Set _) := by
  rintro ⟨x, P⟩ hP ⟨x', P'⟩ hP' h
  simp only [sinkTriples, coe_sigma, Set.mem_sigma_iff, coe_univ, Set.mem_univ, mem_coe,
    mem_powersetCard, true_and] at hP hP' h
  have hxP : x ∉ P := fun hx => not_mem_inN_self hasym x (hP.1 hx)
  have hxP' : x' ∉ P' := fun hx => not_mem_inN_self hasym x' (hP'.1 hx)
  by_cases hxx : x = x'
  · subst hxx
    have : P = P' := by
      rw [← erase_insert hxP, ← erase_insert hxP', h]
    subst this
    rfl
  · exfalso
    have h1 : x ∈ insert x' P' := h ▸ mem_insert_self x P
    have h2 : x' ∈ insert x P := h ▸ mem_insert_self x' P'
    rw [mem_insert] at h1 h2
    have t1 : T x x' := mem_inN.mp (hP'.1 (h1.resolve_left hxx))
    have t2 : T x' x := mem_inN.mp (hP.1 (h2.resolve_left (Ne.symm hxx)))
    exact hasym _ _ t1 t2

theorem sink_mapsTo (hasym : ∀ x y, T x y → ¬ T y x) (p : Σ _ : V, Finset V)
    (hp : p ∈ sinkTriples (T := T)) :
    insert p.1 p.2 ∈ (univ : Finset V).powersetCard 3 := by
  obtain ⟨x, P⟩ := p
  simp only [sinkTriples, mem_sigma, mem_univ, mem_powersetCard, true_and] at hp
  have hxP : x ∉ P := fun hx => not_mem_inN_self hasym x (hp.1 hx)
  rw [mem_powersetCard]
  exact ⟨subset_univ _, by rw [card_insert_of_notMem hxP, hp.2]⟩

/-- **Equation (2) forces transitivity.** -/
theorem tournament_trans (hasym : ∀ x y, T x y → ¬ T y x)
    (htot : ∀ x y, x ≠ y → T x y ∨ T y x)
    (hsq : ∑ x, (inN T x).card ^ 2 = ∑ i ∈ range (Fintype.card V), i ^ 2) :
    ∀ x y z, T x y → T y z → T x z := by
  -- `∑ C(d_x, 2) = C(M, 3)`
  have hsum := sum_card_inN hasym htot
  have hc : ∑ x, ((inN T x).card).choose 2 = (Fintype.card V).choose 3 := by
    have e1 : ∀ x, 2 * ((inN T x).card).choose 2 + (inN T x).card = (inN T x).card ^ 2 :=
      fun x => two_choose_two _
    have e2 : 2 * ∑ x, ((inN T x).card).choose 2 + ∑ x, (inN T x).card =
        ∑ x, (inN T x).card ^ 2 := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => e1 x
    have e3 : 2 * ∑ i ∈ range (Fintype.card V), i.choose 2 + ∑ i ∈ range (Fintype.card V), i =
        ∑ i ∈ range (Fintype.card V), i ^ 2 := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => two_choose_two i
    rw [sum_choose_two] at e3
    rw [sum_range_id'] at e3
    omega
  -- every triple has a sink
  have himage : (sinkTriples (T := T)).image (fun p => insert p.1 p.2) =
      (univ : Finset V).powersetCard 3 := by
    apply eq_of_subset_of_card_le
    · intro s hs
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
      exact sink_mapsTo hasym p hp
    · rw [card_image_of_injOn (sink_injOn hasym), card_sinkTriples, hc, card_powersetCard,
        card_univ]
  intro x y z hxy hyz
  have hne1 : x ≠ y := fun h => by subst h; exact hasym x x hxy hxy
  have hne2 : y ≠ z := fun h => by subst h; exact hasym y y hyz hyz
  have hne3 : x ≠ z := fun h => by subst h; exact hasym x y hxy hyz
  have h3 : ({x, y, z} : Finset V) ∈ (univ : Finset V).powersetCard 3 := by
    rw [mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    rw [card_insert_of_notMem (by simp [hne1, hne3]), card_pair hne2]
  rw [← himage] at h3
  obtain ⟨⟨w, P⟩, hP, hwP⟩ := mem_image.mp h3
  simp only [sinkTriples, mem_sigma, mem_univ, mem_powersetCard, true_and] at hP
  have hwP' : ∀ a, a ∈ ({x, y, z} : Finset V) → a ≠ w → T a w := by
    intro a ha haw
    rw [← hwP, mem_insert] at ha
    exact mem_inN.mp (hP.1 (ha.resolve_left haw))
  have hw : w ∈ ({x, y, z} : Finset V) := hwP ▸ mem_insert_self w P
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact absurd (hwP' y (by simp) (Ne.symm hne1)) (hasym _ _ hxy)
  · exact absurd (hwP' z (by simp) (Ne.symm hne2)) (hasym _ _ hyz)
  · exact hwP' x (by simp) hne3

/-- **A transitive tournament is a linear order, ranked by the in-degree.** -/
theorem tournament_rank (hasym : ∀ x y, T x y → ¬ T y x)
    (htot : ∀ x y, x ≠ y → T x y ∨ T y x) (htrans : ∀ x y z, T x y → T y z → T x z) :
    ∃ e : V ≃ Fin (Fintype.card V),
      (∀ x, (e x : ℕ) = (inN T x).card) ∧ ∀ x y, T x y ↔ e x < e y := by
  have hlt : ∀ x y, T x y → (inN T x).card < (inN T y).card := by
    intro x y hxy
    apply card_lt_card
    refine ⟨fun a ha => mem_inN.mpr (htrans _ _ _ (mem_inN.mp ha) hxy), fun hsub => ?_⟩
    exact not_mem_inN_self hasym x (hsub (mem_inN.mpr hxy))
  have hbound : ∀ x, (inN T x).card < Fintype.card V := by
    intro x
    apply card_lt_card
    refine ⟨subset_univ _, fun hsub => not_mem_inN_self hasym x (hsub (mem_univ x))⟩
  let f : V → Fin (Fintype.card V) := fun x => ⟨(inN T x).card, hbound x⟩
  have hf : Function.Injective f := by
    intro x y h
    by_contra hxy
    rcases htot x y hxy with h' | h'
    · have := hlt x y h'
      simp only [f, Fin.mk.injEq] at h
      omega
    · have := hlt y x h'
      simp only [f, Fin.mk.injEq] at h
      omega
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hf, by simp⟩
  refine ⟨Equiv.ofBijective f hbij, fun x => rfl, fun x y => ?_⟩
  show T x y ↔ f x < f y
  constructor
  · intro h; exact hlt x y h
  · intro h
    have hxy : x ≠ y := fun e => by subst e; exact lt_irrefl _ h
    rcases htot x y hxy with h' | h'
    · exact h'
    · have := hlt y x h'
      exact absurd h (not_lt.mpr (le_of_lt this))

end Tournament

/-! ### Ferrers matrices and permutations -/

section Ferrers

open Classical

variable {V : Type} [Fintype V] {M : ℕ}

theorem card_val_lt (e : V ≃ Fin M) {c : ℕ} (hc : c ≤ M) :
    (univ.filter (fun y => (e y : ℕ) < c)).card = c := by
  have : (univ.filter (fun y => (e y : ℕ) < c)) =
      (univ.filter (fun i : Fin M => (i : ℕ) < c)).map e.symm.toEmbedding := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.symm_symm]
  rw [this, card_map, Fin.card_filter_val_lt, Nat.min_eq_right hc]

theorem card_val_gt (ρ : V ≃ Fin M) {n : ℕ} (hn : n < M) :
    (univ.filter (fun x => n < (ρ x : ℕ))).card = M - 1 - n := by
  have h1 := card_val_lt ρ (c := n + 1) (by omega)
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun x => (ρ x : ℕ) < n + 1)
  have h3 : (univ.filter (fun x => ¬ (ρ x : ℕ) < n + 1)) =
      univ.filter (fun x => n < (ρ x : ℕ)) := by
    ext x; simp only [mem_filter, mem_univ, true_and]; omega
  rw [h3, h1, card_univ, Fintype.card_congr ρ, Fintype.card_fin] at h2
  omega

/-- **The Ferrers matrix forced by its margins.** -/
theorem ferrers (e ρ : V ≃ Fin M) (F : V → V → Prop)
    (hrow : ∀ x, (univ.filter (F x)).card = ρ x)
    (hcol : ∀ y, (univ.filter (fun x => F x y)).card = M - 1 - e y) :
    ∀ x y, F x y ↔ (e y : ℕ) < ρ x := by
  suffices h : ∀ n, ∀ y, (e y : ℕ) = n → ∀ x, F x y ↔ n < ρ x by
    intro x y
    exact h _ y rfl x
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hy
  have hn : n < M := hy ▸ (e y).2
  have hsub : univ.filter (fun x => F x y) ⊆ univ.filter (fun x => n < (ρ x : ℕ)) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    by_contra hle
    replace hle : (ρ x : ℕ) ≤ n := by omega
    -- the row of `x` has at least `ρ x + 1` entries
    have hrowx : insert y (univ.filter (fun y' => (e y' : ℕ) < ρ x)) ⊆ univ.filter (F x) := by
      intro y' hy'
      rw [mem_insert] at hy'
      simp only [mem_filter, mem_univ, true_and] at hy' ⊢
      rcases hy' with rfl | hy'
      · exact hx
      · exact (ih (e y') (by omega) y' rfl x).mpr hy'
    have hy_not : y ∉ univ.filter (fun y' => (e y' : ℕ) < ρ x) := by
      simp only [mem_filter, mem_univ, true_and]; omega
    have := card_le_card hrowx
    rw [card_insert_of_notMem hy_not, card_val_lt e (by have := (ρ x).2; omega), hrow x] at this
    omega
  have heq := eq_of_subset_of_card_le hsub (by rw [card_val_gt ρ hn, hcol y, hy])
  intro x
  have := congrArg (fun s => x ∈ s) heq
  simpa using this

/-- **The permutation lemma**: a permutation `τ` of `V` with `ρ x ≤ e (τ x)` for all `x` has
`e (τ x) = ρ x`, since both sides run through the same ranks. -/
theorem perm_shift (e ρ : V ≃ Fin M) (τ : V ≃ V) (h : ∀ x, (ρ x : ℕ) ≤ e (τ x)) :
    ∀ x, (e (τ x) : ℕ) = ρ x := by
  have hs : ∑ x, (ρ x : ℕ) = ∑ x, (e (τ x) : ℕ) := by
    rw [Equiv.sum_comp τ (fun y => (e y : ℕ))]
    rw [Equiv.sum_comp ρ (fun i => (i : ℕ)), Equiv.sum_comp e (fun i => (i : ℕ))]
  have := (sum_eq_sum_iff_of_le (s := univ) (fun x _ => h x)).mp hs
  intro x
  exact (this x (mem_univ x)).symm

/-- The rotation `x ↦ (e x + δ) mod M` is a bijection onto the ranks. -/
theorem exists_rot (e : V ≃ Fin M) (hM : 0 < M) (δ : ℕ) :
    ∃ ρ : V ≃ Fin M, ∀ x, (ρ x : ℕ) = ((e x : ℕ) + δ) % M := by
  let f : V → Fin M := fun x => ⟨((e x : ℕ) + δ) % M, Nat.mod_lt _ hM⟩
  have hf : Function.Injective f := by
    intro x y h
    simp only [f, Fin.mk.injEq] at h
    have h1 := (e x).2
    have h2 := (e y).2
    have : (e x : ℕ) = e y := by
      have := Nat.ModEq.add_right_cancel' δ h
      rwa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    exact e.injective (Fin.ext this)
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hf, by rw [Fintype.card_congr e]⟩
  exact ⟨Equiv.ofBijective f hbij, fun x => rfl⟩

end Ferrers

end AlgLower

end OpenProblems
