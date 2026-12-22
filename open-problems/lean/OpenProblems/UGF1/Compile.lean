import OpenProblems.UGF1.PL
import Dissertation.UGF1.Dag

/-!
# 005: evaluating guarded sentences on two-element structures by circuits

This file proves the circuit compilation in the proof of Theorem `int:thm:reverse` of 005 and
the separation argument of Theorem `int:thm:reverse` and Corollary `int:cor:lowerconditional`,
for an arbitrary pair of sentences and family of two-element structures. The source of the
sentences, Lemma `int:lem:tableau`, is treated in `Tableau.lean` and `TableauSem.lean`.

**Symbolic structures** (`Sym2`). A symbolic structure assigns to each relation symbol `R` and
each tuple `t` over the two-element domain `Bool` a propositional formula `L R t` over the input
variables `ι`. A valuation `w` of the inputs gives the structure `L.at w`, in which `R(t)` holds
when `L R t` is true under `w`. In Lemma `int:lem:tableau` every `L R t` of a common symbol is a
leaf: a truth constant or an input variable.

**Compilation** (`cmp`, `eval_cmp`, `dag_cmp_le`). For a formula `θ` and an assignment `s`
of its variables in `Bool`, `cmp L θ s` is the propositional formula that computes the truth
value of `θ` under `s` in `L.at w`: atoms become `L R t` or a truth constant, Boolean
connectives stay, and a block `∃ȳ χ` becomes the disjunction over all assignments of `ȳ`. The
formula only depends on the values of the free variables (`cmp_congr`), so its distinct
subformulas are among the top parts of `cmp ψ s` for the subformulas `ψ` of `θ` and the
`2^|Free(ψ)|` assignments of their free variables (`subF_cmp_subset`). In a guarded sentence
every subformula has at most `a` free variables and every block at most `a` variables, where
`a ≥ 2` bounds the arities of the symbols (`card_fv_le_of_isGF`, `card_ys_le_of_isGF`); 005
states this in the proof of Theorem `int:thm:reverse`. Hence the DAG-size of the compiled
formula is at most `dag(θ) · 2^(2a + 1)` (`compile`), the bound `dag(θ) · 2^O(m)` of 005.

**Separation** (`separator`, `interp_dag_lower`). Let `θ` be a guarded sentence over symbols
in `cs` with `α ⊨ θ ⊨ ¬β`. If the structure `L.at w` on the symbols `cs` has an expansion
satisfying `α`, the compiled formula is true under `w`; if it has an expansion satisfying `β`,
it is false. So the compiled formula is a circuit separator of DAG-size at most
`dag(θ) · 2^(2a + 1)`, and a lower bound `S` on the DAG-size of all separators gives
`S ≤ dag(θ) · 2^(2a + 1)` for every such `θ`, in particular for every interpolant.

A circuit is represented by a propositional formula with sharing, and its size by the DAG-size
`PL.dag`.
-/

universe u

namespace OpenProblems

open Dissertation UGF Fml

namespace UGF1

open scoped Classical

variable {τ : Vocab} {ι : Type}

/-! ### Symbolic structures and compilation -/

/-- A symbolic structure on the domain `Bool`: each atom `R(t)` with `t` a tuple of `Bool` is
assigned a propositional formula over the inputs `ι`. -/
abbrev Sym2 (τ : Vocab) (ι : Type) := ∀ R : τ.Sym, (Fin (τ.arity R) → Bool) → PL ι

/-- The structure on `Bool` given by the valuation `w` of the inputs. -/
def Sym2.at (L : Sym2 τ ι) (w : ι → Prop) : τ.Interp Bool := fun R t => PL.eval w (L R t)

/-- The assignment that agrees with `β` on `ys` and with `s` elsewhere. -/
def updB (ys : Finset ℕ) (β : ys → Bool) (s : ℕ → Bool) : ℕ → Bool :=
  fun v => if h : v ∈ ys then β ⟨v, h⟩ else s v

/-- **Compilation.** `cmp L θ s` computes the truth value of `θ` under the assignment `s` in the
structures `L.at w`. A block becomes the disjunction over the assignments of its variables. -/
noncomputable def cmp (L : Sym2 τ ι) : Fml τ ℕ → (ℕ → Bool) → PL ι
  | rel R xs, s => L R (s ∘ xs)
  | eq x y, s => if s x = s y then PL.top else PL.bot
  | neg φ, s => PL.neg (cmp L φ s)
  | conj φ ψ, s => PL.conj (cmp L φ s) (cmp L ψ s)
  | ex ys φ, s => PL.disjL ((Finset.univ : Finset (ys → Bool)).toList.map
      fun β => cmp L φ (updB ys β s))

/-- The disjuncts of the compiled block `∃ȳ φ`. -/
noncomputable def exList (L : Sym2 τ ι) (ys : Finset ℕ) (φ : Fml τ ℕ) (s : ℕ → Bool) :
    List (PL ι) :=
  (Finset.univ : Finset (ys → Bool)).toList.map fun β => cmp L φ (updB ys β s)

theorem cmp_ex (L : Sym2 τ ι) (ys : Finset ℕ) (φ : Fml τ ℕ) (s : ℕ → Bool) :
    cmp L (ex ys φ) s = PL.disjL (exList L ys φ s) := rfl

theorem upd_eq_updB (ys : Finset ℕ) (t s : ℕ → Bool) :
    upd ys t s = updB ys (fun v => t v.1) s := by
  funext v
  by_cases h : v ∈ ys <;> simp [upd, updB, h]

theorem updB_eq_upd (ys : Finset ℕ) (β : ys → Bool) (s : ℕ → Bool) :
    updB ys β s = upd ys (fun v => if h : v ∈ ys then β ⟨v, h⟩ else false) s := by
  funext v
  by_cases h : v ∈ ys <;> simp [upd, updB, h]

/-- **Correctness of the compilation.** -/
theorem eval_cmp (L : Sym2 τ ι) (w : ι → Prop) :
    ∀ (φ : Fml τ ℕ) (s : ℕ → Bool), PL.eval w (cmp L φ s) ↔ Sat (L.at w) φ s
  | rel R xs, s => Iff.rfl
  | eq x y, s => by
    by_cases h : s x = s y <;> simp [cmp, h, PL.eval]
  | neg φ, s => by simp only [cmp, PL.eval, sat_neg, eval_cmp L w φ s]
  | conj φ ψ, s => by simp only [cmp, PL.eval, sat_conj, eval_cmp L w φ s, eval_cmp L w ψ s]
  | ex ys φ, s => by
    rw [cmp_ex, PL.eval_disjL, sat_ex]
    constructor
    · rintro ⟨F, hF, hFw⟩
      obtain ⟨β, -, rfl⟩ := List.mem_map.1 hF
      rw [eval_cmp L w φ, updB_eq_upd] at hFw
      exact ⟨_, hFw⟩
    · rintro ⟨t, ht⟩
      refine ⟨cmp L φ (updB ys (fun v => t v.1) s),
        List.mem_map.2 ⟨_, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩, ?_⟩
      rw [eval_cmp L w φ, ← upd_eq_updB]
      exact ht

/-- The compiled formula depends only on the values of the free variables. -/
theorem cmp_congr (L : Sym2 τ ι) :
    ∀ (φ : Fml τ ℕ) {s s' : ℕ → Bool}, (∀ v ∈ φ.freeVars, s v = s' v) → cmp L φ s = cmp L φ s'
  | rel R xs, s, s', h => by
    simp only [cmp]
    congr 1
    funext i
    exact h _ (by simp [freeVars])
  | eq x y, s, s', h => by
    simp only [cmp]
    rw [h x (by simp [freeVars]), h y (by simp [freeVars])]
  | neg φ, s, s', h => by
    simp only [cmp]
    rw [cmp_congr L φ h]
  | conj φ ψ, s, s', h => by
    simp only [cmp]
    rw [cmp_congr L φ fun v hv => h v (by simp [freeVars, hv]),
      cmp_congr L ψ fun v hv => h v (by simp [freeVars, hv])]
  | ex ys φ, s, s', h => by
    simp only [cmp]
    congr 1
    apply List.map_congr_left
    intro β _
    apply cmp_congr L φ
    intro v hv
    by_cases hy : v ∈ ys
    · simp [updB, hy]
    · simp only [updB, hy, dite_false]
      exact h v (by simp [freeVars, hv, hy])

theorem exList_congr (L : Sym2 τ ι) (ys : Finset ℕ) (φ : Fml τ ℕ) {s s' : ℕ → Bool}
    (h : ∀ v ∈ (ex ys φ).freeVars, s v = s' v) : exList L ys φ s = exList L ys φ s' := by
  apply List.map_congr_left
  intro β _
  apply cmp_congr L φ
  intro v hv
  by_cases hy : v ∈ ys
  · simp [updB, hy]
  · simp only [updB, hy, dite_false]
    exact h v (by simp [freeVars, hv, hy])

/-- The input variables of the compiled formula are inputs of atoms of the symbols of `φ`. -/
theorem vars_cmp (L : Sym2 τ ι) :
    ∀ (φ : Fml τ ℕ) (s : ℕ → Bool), ∀ i ∈ (cmp L φ s).vars, ∃ R ∈ φ.syms, ∃ t, i ∈ (L R t).vars
  | rel R xs, s, i, h => ⟨R, Set.mem_singleton R, _, h⟩
  | eq x y, s, i, h => by
    simp only [cmp] at h
    split_ifs at h <;> simp [PL.vars] at h
  | neg φ, s, i, h => vars_cmp L φ s i h
  | conj φ ψ, s, i, h => by
    rcases PL.mem_vars_conj.1 h with h | h
    · obtain ⟨R, hR, t, ht⟩ := vars_cmp L φ s i h
      exact ⟨R, Or.inl hR, t, ht⟩
    · obtain ⟨R, hR, t, ht⟩ := vars_cmp L ψ s i h
      exact ⟨R, Or.inr hR, t, ht⟩
  | ex ys φ, s, i, h => by
    rw [cmp_ex] at h
    obtain ⟨F, hF, hi⟩ := PL.vars_disjL _ i h
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 hF
    exact vars_cmp L φ _ i hi

/-! ### Counting the nodes -/

/-- The nodes of a disjunction of a list that are not nodes of its members. -/
noncomputable def spine : List (PL ι) → Finset (PL ι)
  | [] => {PL.bot}
  | F :: l => insert (PL.disj F (PL.disjL l)) (spine l)

theorem card_spine_le : ∀ l : List (PL ι), (spine l).card ≤ l.length + 1
  | [] => by simp [spine]
  | F :: l => by
    simp only [spine, List.length_cons]
    exact (Finset.card_insert_le _ _).trans (by have := card_spine_le l; omega)

theorem subF_disjL_subset :
    ∀ l : List (PL ι), (PL.disjL l).subF ⊆ spine l ∪ l.toFinset.biUnion PL.subF
  | [] => by simp [PL.disjL, PL.subF, spine]
  | F :: l => by
    intro G hG
    simp only [PL.disjL, PL.subF, Finset.mem_insert, Finset.mem_union] at hG
    rcases hG with rfl | hG | hG
    · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨F, by simp, hG⟩)
    · rcases Finset.mem_union.1 (subF_disjL_subset l hG) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h)
      · obtain ⟨F', hF', hG'⟩ := Finset.mem_biUnion.1 h
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨F', ?_, hG'⟩)
        rw [List.mem_toFinset] at hF' ⊢
        exact List.mem_cons_of_mem _ hF'

/-- The top part of the compiled formula: the nodes that are not nodes of the compiled
immediate subformulas. -/
noncomputable def topC (L : Sym2 τ ι) : Fml τ ℕ → (ℕ → Bool) → Finset (PL ι)
  | rel R xs, s => (L R (s ∘ xs)).subF
  | eq x y, s => {cmp L (eq x y) s}
  | neg φ, s => {cmp L (neg φ) s}
  | conj φ ψ, s => {cmp L (conj φ ψ) s}
  | ex ys φ, s => spine (exList L ys φ s)

theorem topC_congr (L : Sym2 τ ι) (φ : Fml τ ℕ) {s s' : ℕ → Bool}
    (h : ∀ v ∈ φ.freeVars, s v = s' v) : topC L φ s = topC L φ s' := by
  cases φ with
  | rel R xs =>
    have e := cmp_congr L (rel R xs) h
    simp only [cmp] at e
    simp only [topC, e]
  | eq x y => simp only [topC, cmp_congr L _ h]
  | neg φ => simp only [topC, cmp_congr L _ h]
  | conj φ ψ => simp only [topC, cmp_congr L _ h]
  | ex ys φ => simp only [topC, exList_congr L ys φ h]

/-- The assignment given by `β` on `X` and `false` elsewhere. -/
def extB (X : Finset ℕ) (β : X → Bool) : ℕ → Bool :=
  fun v => if h : v ∈ X then β ⟨v, h⟩ else false

/-- All nodes of compiled subformulas of `θ`: the top parts of `cmp ψ s` for the subformulas `ψ`
of `θ` and the assignments of their free variables. -/
noncomputable def nodesC (L : Sym2 τ ι) (θ : Fml τ ℕ) : Finset (PL ι) :=
  θ.subF.biUnion fun ψ =>
    (Finset.univ : Finset (ψ.freeVars → Bool)).biUnion fun β => topC L ψ (extB ψ.freeVars β)

theorem topC_subset_nodesC (L : Sym2 τ ι) {θ ψ : Fml τ ℕ} (hψ : ψ ∈ θ.subF) (s : ℕ → Bool) :
    topC L ψ s ⊆ nodesC L θ := by
  intro F hF
  refine Finset.mem_biUnion.2 ⟨ψ, hψ, Finset.mem_biUnion.2 ⟨fun v => s v.1,
    Finset.mem_univ _, ?_⟩⟩
  rw [topC_congr L ψ (s' := s) fun v hv => by simp [extB, hv]]
  exact hF

theorem nodesC_mono (L : Sym2 τ ι) {θ ψ : Fml τ ℕ} (hψ : ψ ∈ θ.subF) :
    nodesC L ψ ⊆ nodesC L θ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ (subF_subset_of_mem hψ)

theorem mem_subF_neg {φ : Fml τ ℕ} : φ ∈ (neg φ).subF := by
  simp [subF, self_mem_subF]

theorem mem_subF_conj_left {φ ψ : Fml τ ℕ} : φ ∈ (conj φ ψ).subF := by
  simp [subF, self_mem_subF]

theorem mem_subF_conj_right {φ ψ : Fml τ ℕ} : ψ ∈ (conj φ ψ).subF := by
  simp [subF, self_mem_subF]

theorem mem_subF_ex {ys : Finset ℕ} {φ : Fml τ ℕ} : φ ∈ (ex ys φ).subF := by
  simp [subF, self_mem_subF]

/-- Every node of the compiled formula is a node of a compiled subformula. -/
theorem subF_cmp_subset (L : Sym2 τ ι) :
    ∀ (φ : Fml τ ℕ) (s : ℕ → Bool), (cmp L φ s).subF ⊆ nodesC L φ
  | rel R xs, s => topC_subset_nodesC (θ := rel R xs) (ψ := rel R xs) L (self_mem_subF _) s
  | eq x y, s => by
    have e : (cmp L (eq x y) s).subF = topC L (eq x y) s := by
      simp only [topC, cmp]
      split_ifs <;> rfl
    rw [e]
    exact topC_subset_nodesC L (self_mem_subF _) s
  | neg φ, s => by
    intro F hF
    simp only [cmp, PL.subF, Finset.mem_insert] at hF
    rcases hF with rfl | hF
    · exact topC_subset_nodesC L (self_mem_subF _) s (by simp [topC, cmp])
    · exact nodesC_mono L mem_subF_neg (subF_cmp_subset L φ s hF)
  | conj φ ψ, s => by
    intro F hF
    simp only [cmp, PL.subF, Finset.mem_insert, Finset.mem_union] at hF
    rcases hF with rfl | hF | hF
    · exact topC_subset_nodesC L (self_mem_subF _) s (by simp [topC, cmp])
    · exact nodesC_mono L mem_subF_conj_left (subF_cmp_subset L φ s hF)
    · exact nodesC_mono L mem_subF_conj_right (subF_cmp_subset L ψ s hF)
  | ex ys φ, s => by
    intro F hF
    rw [cmp_ex] at hF
    rcases Finset.mem_union.1 (subF_disjL_subset _ hF) with h | h
    · exact topC_subset_nodesC L (self_mem_subF _) s h
    · obtain ⟨G, hG, hF'⟩ := Finset.mem_biUnion.1 h
      rw [List.mem_toFinset] at hG
      obtain ⟨β, -, rfl⟩ := List.mem_map.1 hG
      exact nodesC_mono L mem_subF_ex (subF_cmp_subset L φ _ hF')

theorem card_topC_le (L : Sym2 τ ι) {a : ℕ} {ψ : Fml τ ℕ}
    (hys : ∀ ys φ, ψ = ex ys φ → ys.card ≤ a)
    (hL : ∀ R xs, ψ = rel R xs → ∀ t, (L R t).Leaf) (s : ℕ → Bool) :
    (topC L ψ s).card ≤ 2 ^ a + 1 := by
  cases ψ with
  | rel R xs =>
    simp only [topC]
    rw [PL.subF_leaf (hL R xs rfl _)]
    simp
  | eq x y => simp [topC]
  | neg φ => simp [topC]
  | conj φ χ => simp [topC]
  | ex ys φ =>
    simp only [topC]
    refine (card_spine_le _).trans ?_
    have hl : (exList L ys φ s).length = 2 ^ ys.card := by
      simp [exList, Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe]
    rw [hl]
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (hys ys φ rfl)
    omega

theorem card_nodesC_le (L : Sym2 τ ι) {a : ℕ} {θ : Fml τ ℕ}
    (hfv : ∀ ψ ∈ θ.subF, ψ.freeVars.card ≤ a)
    (hys : ∀ ys φ, ex ys φ ∈ θ.subF → ys.card ≤ a)
    (hL : ∀ R xs, rel R xs ∈ θ.subF → ∀ t, (L R t).Leaf) :
    (nodesC L θ).card ≤ θ.subF.card * (2 ^ a * (2 ^ a + 1)) := by
  unfold nodesC
  refine Finset.card_biUnion_le.trans ?_
  have hψ' : ∀ ψ ∈ θ.subF, ((Finset.univ : Finset (ψ.freeVars → Bool)).biUnion
      fun β => topC L ψ (extB ψ.freeVars β)).card ≤ 2 ^ a * (2 ^ a + 1) := by
    intro ψ hψ
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ a + 1) fun β _ =>
      card_topC_le L (fun ys φ e => hys ys φ (e ▸ hψ)) (fun R xs e => hL R xs (e ▸ hψ))
        _).trans ?_
    simp only [Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (hfv ψ hψ))
  refine (Finset.sum_le_card_nsmul _ _ _ hψ').trans ?_
  simp only [Nat.nsmul_eq_mul]
  exact le_rfl

/-! ### Free variables of guarded formulas -/

theorem syms_of_mem_sub {R : τ.Sym} {xs : Fin (τ.arity R) → ℕ} :
    ∀ {φ : Fml τ ℕ}, rel R xs ∈ φ.sub → R ∈ φ.syms
  | rel R' xs', h => by
    simp only [sub, Set.mem_singleton_iff] at h
    cases h
    exact Set.mem_singleton R
  | eq x y, h => by simp [sub] at h
  | neg φ, h => by
    simp only [sub, Set.mem_insert_iff] at h
    rcases h with h | h
    · cases h
    · exact syms_of_mem_sub (φ := φ) h
  | conj φ ψ, h => by
    simp only [sub, Set.mem_insert_iff, Set.mem_union] at h
    rcases h with h | h | h
    · cases h
    · exact Or.inl (syms_of_mem_sub h)
    · exact Or.inr (syms_of_mem_sub h)
  | ex ys φ, h => by
    simp only [sub, Set.mem_insert_iff] at h
    rcases h with h | h
    · cases h
    · exact syms_of_mem_sub (φ := φ) h

/-- In a guarded formula, the free variables of a subformula are free in the formula or are
variables of an atomic subformula (a guard). -/
theorem fv_sub_of_isGF {φ : Fml τ ℕ} (hφ : φ.IsGF) :
    ∀ ψ ∈ φ.sub, ψ.freeVars ⊆ φ.freeVars ∨
      ∃ α ∈ φ.sub, α.IsAtomic ∧ ψ.freeVars ⊆ α.freeVars := by
  induction hφ with
  | rel R xs =>
    intro ψ hψ
    simp only [sub, Set.mem_singleton_iff] at hψ
    exact Or.inl (hψ ▸ le_rfl)
  | eq x y =>
    intro ψ hψ
    simp only [sub, Set.mem_singleton_iff] at hψ
    exact Or.inl (hψ ▸ le_rfl)
  | @neg φ _ ih =>
    intro ψ hψ
    simp only [sub, Set.mem_insert_iff] at hψ
    rcases hψ with rfl | hψ
    · exact Or.inl le_rfl
    · rcases ih ψ hψ with h | ⟨α, hα, hat, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨α, Set.mem_insert_of_mem _ hα, hat, h⟩
  | @conj φ₁ φ₂ _ _ ih₁ ih₂ =>
    intro ψ hψ
    simp only [sub, Set.mem_insert_iff, Set.mem_union] at hψ
    rcases hψ with rfl | hψ | hψ
    · exact Or.inl le_rfl
    · rcases ih₁ ψ hψ with h | ⟨α, hα, hat, h⟩
      · exact Or.inl (h.trans (by simp [freeVars]))
      · exact Or.inr ⟨α, Set.mem_insert_of_mem _ (Or.inl hα), hat, h⟩
    · rcases ih₂ ψ hψ with h | ⟨α, hα, hat, h⟩
      · exact Or.inl (h.trans (by simp [freeVars]))
      · exact Or.inr ⟨α, Set.mem_insert_of_mem _ (Or.inr hα), hat, h⟩
  | @ex ys α ψ' hα _ hfv _ ih =>
    have hαs : α ∈ (ex ys (conj α ψ')).sub := by
      simp only [sub, Set.mem_insert_iff, Set.mem_union]
      exact Or.inr (Or.inr (Or.inl (self_mem_sub α)))
    intro ψ hψ
    simp only [sub, Set.mem_insert_iff, Set.mem_union] at hψ
    rcases hψ with rfl | rfl | hψ | hψ
    · exact Or.inl le_rfl
    · exact Or.inr ⟨α, hαs, hα, by simp [freeVars, hfv]⟩
    · have : ψ = α := by
        cases α with
        | rel R xs => simpa [sub] using hψ
        | eq x y => simpa [sub] using hψ
        | _ => simp [IsAtomic] at hα
      subst this
      exact Or.inr ⟨ψ, hαs, hα, le_rfl⟩
    · rcases ih ψ hψ with h | ⟨β, hβ, hat, h⟩
      · exact Or.inr ⟨α, hαs, hα, h.trans hfv⟩
      · refine Or.inr ⟨β, ?_, hat, h⟩
        simp only [sub, Set.mem_insert_iff, Set.mem_union]
        exact Or.inr (Or.inr (Or.inr hβ))

theorem card_fv_atom_le {a : ℕ} (h2 : 2 ≤ a) {θ α : Fml τ ℕ} (ha : ∀ R ∈ θ.syms, τ.arity R ≤ a)
    (hα : α ∈ θ.sub) (hat : α.IsAtomic) : α.freeVars.card ≤ a := by
  cases α with
  | rel R xs =>
    simp only [freeVars]
    exact Finset.card_image_le.trans (by simpa using ha R (syms_of_mem_sub hα))
  | eq x y =>
    simp only [freeVars]
    exact (Finset.card_insert_le _ _).trans (by simp; omega)
  | _ => simp [IsAtomic] at hat

/-- In a guarded sentence whose symbols have arity at most `a ≥ 2`, every subformula has at
most `a` free variables. -/
theorem card_fv_le_of_isGF {a : ℕ} (h2 : 2 ≤ a) {θ : Fml τ ℕ} (hθ : θ.IsGF)
    (hs : θ.IsSentence) (ha : ∀ R ∈ θ.syms, τ.arity R ≤ a) :
    ∀ ψ ∈ θ.subF, ψ.freeVars.card ≤ a := by
  intro ψ hψ
  rcases fv_sub_of_isGF hθ ψ (mem_subF.1 hψ) with h | ⟨α, hα, hat, h⟩
  · rw [show θ.freeVars = ∅ from hs, Finset.subset_empty] at h
    simp [h]
  · exact (Finset.card_le_card h).trans (card_fv_atom_le h2 ha hα hat)

/-- In a guarded formula whose symbols have arity at most `a ≥ 2`, every block has at most `a`
variables. -/
theorem card_ys_le_of_isGF {a : ℕ} (h2 : 2 ≤ a) {θ : Fml τ ℕ} (hθ : θ.IsGF)
    (ha : ∀ R ∈ θ.syms, τ.arity R ≤ a) :
    ∀ ys φ, ex ys φ ∈ θ.subF → ys.card ≤ a := by
  intro ys φ h
  have hs := mem_subF.1 h
  have hgf := hθ.of_mem_sub hs
  cases hgf with
  | @ex _ α ψ hα _ _ hys =>
    have hαs : α ∈ θ.sub := sub_trans hs (by
      simp only [sub, Set.mem_insert_iff, Set.mem_union]
      exact Or.inr (Or.inr (Or.inl (self_mem_sub α))))
    exact (Finset.card_le_card hys).trans (card_fv_atom_le h2 ha hαs hα)

/-! ### The compilation theorem -/

/-- **Circuit compilation** (proof of Theorem `int:thm:reverse` of 005). Let `θ` be a guarded
sentence whose symbols have arity at most `a ≥ 2`, and let `L` be a symbolic structure whose
atoms of the symbols of `θ` are leaves. Then some propositional formula `E` of DAG-size at most
`dag(θ) · 2^(2a + 1)`, whose variables are input variables of such atoms, is true under `w`
exactly when `θ` holds in `L.at w`. -/
theorem compile (L : Sym2 τ ι) {θ : Fml τ ℕ} (hθ : θ.IsGF) (hs : θ.IsSentence) {a : ℕ}
    (h2 : 2 ≤ a) (ha : ∀ R ∈ θ.syms, τ.arity R ≤ a) (hL : ∀ R ∈ θ.syms, ∀ t, (L R t).Leaf) :
    ∃ E : PL ι, E.dag ≤ θ.dag * 2 ^ (2 * a + 1) ∧
      (∀ i ∈ E.vars, ∃ R ∈ θ.syms, ∃ t, i ∈ (L R t).vars) ∧
      ∀ w : ι → Prop, (PL.eval w E ↔ ∀ s : ℕ → Bool, Sat (L.at w) θ s) := by
  refine ⟨cmp L θ fun _ => false, ?_, vars_cmp L θ _, fun w => ?_⟩
  · have hsub := Finset.card_le_card (subF_cmp_subset L θ fun _ => false)
    have hcard := card_nodesC_le L (card_fv_le_of_isGF h2 hθ hs ha) (card_ys_le_of_isGF h2 hθ ha)
      (fun R xs h => hL R (syms_of_mem_sub (mem_subF.1 h)))
    have hdag : 2 * θ.subF.card ≤ θ.dag := by
      have := card_le_dagS θ.subF
      unfold Fml.dag
      omega
    have hp : 2 ^ a * (2 ^ a + 1) ≤ 2 ^ (2 * a + 1) := by
      have : 2 ^ (2 * a + 1) = 2 ^ a * 2 ^ a + 2 ^ a * 2 ^ a := by
        rw [pow_succ, ← pow_add]
        ring_nf
      have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      rw [this, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h1) _
    unfold PL.dag
    calc (cmp L θ fun _ => false).subF.card + (cmp L θ fun _ => false).subF.card
        ≤ 2 * (θ.subF.card * (2 ^ a * (2 ^ a + 1))) := by omega
      _ = (2 * θ.subF.card) * (2 ^ a * (2 ^ a + 1)) := by ring
      _ ≤ θ.dag * 2 ^ (2 * a + 1) := Nat.mul_le_mul hdag hp
  · rw [eval_cmp]
    exact ⟨fun h s => (sat_of_sentence hs _ s).1 h, fun h => h _⟩

/-! ### Separation -/

/-- The structure `C` on `Bool` has an expansion, agreeing with `C` on the symbols `cs`, that
satisfies `α`. -/
def Expands (cs : Set τ.Sym) (C : τ.Interp Bool) (α : Fml τ ℕ) : Prop :=
  ∃ I : τ.Interp Bool, (∀ R ∈ cs, I R = C R) ∧ ∃ s : ℕ → Bool, Sat I α s

/-- **Interpolants give circuit separators** (Theorem `int:thm:reverse` of 005, the argument
of its proof). Let `θ` be a guarded sentence over symbols in `cs` with `α ⊨ θ` and `θ ⊨ ¬β`,
whose symbols have arity at most `a ≥ 2`, and let the atoms of `L` of the symbols of `θ` be
leaves. Then a propositional formula `E` of DAG-size at most `dag(θ) · 2^(2a + 1)` is true
under every `w` for which `L.at w` has an expansion satisfying `α`, and false under every `w`
for which it has an expansion satisfying `β`. -/
theorem separator (L : Sym2 τ ι) {α β θ : Fml τ ℕ} {cs : Set τ.Sym} (hθ : θ.IsGF)
    (hs : θ.IsSentence) (hcs : θ.syms ⊆ cs) (h1 : Entails.{0} α θ) (h2 : Entails.{0} θ (neg β))
    {a : ℕ} (ha2 : 2 ≤ a) (ha : ∀ R ∈ θ.syms, τ.arity R ≤ a)
    (hL : ∀ R ∈ θ.syms, ∀ t, (L R t).Leaf) :
    ∃ E : PL ι, E.dag ≤ θ.dag * 2 ^ (2 * a + 1) ∧
      (∀ i ∈ E.vars, ∃ R ∈ θ.syms, ∃ t, i ∈ (L R t).vars) ∧
      (∀ w : ι → Prop, Expands cs (L.at w) α → PL.eval w E) ∧
      (∀ w : ι → Prop, Expands cs (L.at w) β → ¬ PL.eval w E) := by
  obtain ⟨E, hd, hv, he⟩ := compile L hθ hs ha2 ha hL
  refine ⟨E, hd, hv, ?_, ?_⟩
  · rintro w ⟨I, hI, s, hα⟩
    refine (he w).2 fun s' => (sat_of_sentence hs s s').1 ?_
    exact (sat_congr_syms θ (fun R hR => hI R (hcs hR)) s).1 (h1 Bool I s hα)
  · rintro w ⟨I, hI, s, hβ⟩ hE
    have hθI : Sat I θ s :=
      (sat_congr_syms θ (fun R hR => hI R (hcs hR)) s).2 ((he w).1 hE s)
    exact (sat_neg.1 (h2 Bool I s hθI)) hβ

/-- **Separator lower bounds give interpolant lower bounds** (Corollary
`int:cor:lowerconditional` of 005, the argument of its proof). If every propositional formula
that is true under all `w` for which `L.at w` has an expansion satisfying `α` and false under
all `w` for which it has an expansion satisfying `β` has DAG-size at least `S`, then every
guarded sentence `θ` over `cs` with `α ⊨ θ ⊨ ¬β` satisfies `S ≤ dag(θ) · 2^(2a + 1)`. -/
theorem interp_dag_lower (L : Sym2 τ ι) {α β θ : Fml τ ℕ} {cs : Set τ.Sym} (hθ : θ.IsGF)
    (hs : θ.IsSentence) (hcs : θ.syms ⊆ cs) (h1 : Entails.{0} α θ) (h2 : Entails.{0} θ (neg β))
    {a : ℕ} (ha2 : 2 ≤ a) (ha : ∀ R ∈ θ.syms, τ.arity R ≤ a)
    (hL : ∀ R ∈ θ.syms, ∀ t, (L R t).Leaf) {S : ℕ}
    (hS : ∀ E : PL ι, (∀ w : ι → Prop, Expands cs (L.at w) α → PL.eval w E) →
      (∀ w : ι → Prop, Expands cs (L.at w) β → ¬ PL.eval w E) → S ≤ E.dag) :
    S ≤ θ.dag * 2 ^ (2 * a + 1) := by
  obtain ⟨E, hd, -, hα, hβ⟩ := separator L hθ hs hcs h1 h2 ha2 ha hL
  exact (hS E hα hβ).trans hd

end UGF1

end OpenProblems
