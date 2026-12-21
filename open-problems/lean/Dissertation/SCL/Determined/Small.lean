import Dissertation.SCL.Determined.Construction
import Dissertation.SCL.Iso
import Dissertation.SCL.Sanity

/-!
# Manuscript 010: one-element structures

Paragraph "Small domains" of manuscript 010. With the two-register encoding of
`Construction.lean`, the guard `z ≠ o` of the simulation can be met on every structure with two
distinct elements, so the only small structures are the one-element ones. Over a finite
vocabulary a one-element structure is determined, up to isomorphism, by the set of symbols that
hold at its unique tuple. `delta φ` is the first-order sentence

  `∀x₀ ∀x₁ x₀ = x₁ ∧ ∃x₀ ⋁ {diagram of the one-element structure 𝔄_L : 𝔄_L ⊨ φ}`.

It is false on structures with two distinct elements (`delta_not_sat`) and, on one-element
structures, true exactly when `φ` holds (`delta_sat_iff`).

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace SCL

namespace Determined

open Formula Classical

variable {τ : Vocab}

/-! ### Finite conjunctions and disjunctions -/

theorem claimFree_conjList {tt : Formula τ ℕ} (htt : tt.ClaimFree) :
    ∀ ds : List (Formula τ ℕ), (∀ d ∈ ds, d.ClaimFree) → (conjList tt ds).ClaimFree
  | [], _ => htt
  | d :: ds, h => ⟨h d List.mem_cons_self,
      claimFree_conjList htt ds fun d' hd' => h d' (List.mem_cons_of_mem _ hd')⟩

theorem claimFree_disjList {ff : Formula τ ℕ} (hff : ff.ClaimFree) :
    ∀ ds : List (Formula τ ℕ), (∀ d ∈ ds, d.ClaimFree) → (disjList ff ds).ClaimFree
  | [], _ => hff
  | d :: ds, h => ⟨h d List.mem_cons_self,
      claimFree_disjList hff ds fun d' hd' => h d' (List.mem_cons_of_mem _ hd')⟩

theorem freeVars_conjList {tt : Formula τ ℕ} {X : Set ℕ} (htt : tt.freeVars ⊆ X) :
    ∀ ds : List (Formula τ ℕ), (∀ d ∈ ds, d.freeVars ⊆ X) → (conjList tt ds).freeVars ⊆ X
  | [], _ => htt
  | d :: ds, h => Set.union_subset (h d List.mem_cons_self)
      (freeVars_conjList htt ds fun d' hd' => h d' (List.mem_cons_of_mem _ hd'))

theorem sat_conjList {A : Type u} (I : τ.Interp A) (tt : Formula τ ℕ) (S : ℕ → A) :
    ∀ ds : List (Formula τ ℕ), (conjList tt ds).Sat I S ↔ tt.Sat I S ∧ ∀ d ∈ ds, d.Sat I S
  | [] => by simp [conjList]
  | d :: ds => by
    simp only [conjList, Formula.Sat, sat_conjList I tt S ds, List.forall_mem_cons]
    tauto

theorem sat_disjList {A : Type u} (I : τ.Interp A) (ff : Formula τ ℕ) (S : ℕ → A) :
    ∀ ds : List (Formula τ ℕ), (disjList ff ds).Sat I S ↔ ff.Sat I S ∨ ∃ d ∈ ds, d.Sat I S
  | [] => by simp [disjList]
  | d :: ds => by
    simp only [disjList, Formula.Sat, sat_disjList I ff S ds, List.mem_cons, exists_eq_or_imp]
    tauto

/-! ### Diagrams of one-element structures -/

variable [Fintype τ.Sym]

/-- All symbols. -/
noncomputable def syms : List τ.Sym := Finset.univ.toList

theorem mem_syms (R : τ.Sym) : R ∈ (syms : List τ.Sym) := Finset.mem_toList.2 (Finset.mem_univ R)

/-- The atom `R(x₀, …, x₀)`. -/
def diagAtom (R : τ.Sym) : Formula τ ℕ := rel R (fun _ => 0)

/-- The diagram, on `x₀`, of the one-element structure in which exactly the symbols in `L` hold. -/
noncomputable def diag (L : List τ.Sym) : Formula τ ℕ :=
  conjList (eq 0 0) ((syms : List τ.Sym).map fun R => if R ∈ L then diagAtom R else neg (diagAtom R))

/-- The one-element structure in which exactly the symbols in `L` hold. -/
def oneI (L : List τ.Sym) : τ.Interp Unit := fun R _ => R ∈ L

/-- The sets of symbols (as sublists of `syms`) whose one-element structure satisfies `φ`. -/
noncomputable def goodLists (φ : Formula τ ℕ) : List (List τ.Sym) :=
  (syms : List τ.Sym).sublists.filter fun L => decide (Holds (oneI L) φ (fun _ => ()))

/-- **The sentence for one-element structures.** -/
noncomputable def delta (φ : Formula τ ℕ) : Formula τ ℕ :=
  conj (all 0 (all 1 (eq 0 1))) (ex 0 (disjList (neg (eq 0 0)) ((goodLists φ).map diag)))

theorem delta_claimFree (φ : Formula τ ℕ) : (delta φ).ClaimFree := by
  refine ⟨trivial, claimFree_disjList (ff := neg (eq 0 0)) trivial _ fun d hd => ?_⟩
  obtain ⟨L, -, rfl⟩ := List.mem_map.1 hd
  refine claimFree_conjList (tt := eq 0 0) trivial _ fun d' hd' => ?_
  obtain ⟨R, -, rfl⟩ := List.mem_map.1 hd'
  split_ifs <;> trivial

theorem delta_isSentence (φ : Formula τ ℕ) : (delta φ).IsSentence := by
  have hD : (disjList (neg (eq 0 0)) ((goodLists φ).map diag) : Formula τ ℕ).freeVars ⊆ {0} := by
    refine freeVars_disjList (by simp [freeVars]) _ fun d hd => ?_
    obtain ⟨L, -, rfl⟩ := List.mem_map.1 hd
    refine freeVars_conjList (by simp [freeVars]) _ fun d' hd' => ?_
    obtain ⟨R, -, rfl⟩ := List.mem_map.1 hd'
    split_ifs <;> simp [diagAtom, freeVars]
  unfold IsSentence
  simp only [delta, freeVars]
  apply Set.eq_empty_of_forall_notMem
  intro y hy
  rcases hy with ⟨⟨hy, hy1⟩, hy0⟩ | ⟨hy, hy0⟩
  · rcases hy with rfl | rfl
    · exact hy0 rfl
    · exact hy1 rfl
  · exact hy0 (hD hy)

theorem sat_diag {A : Type u} (I : τ.Interp A) (L : List τ.Sym) (S : ℕ → A) :
    (diag L).Sat I S ↔ ∀ R, (I R (fun _ => S 0) ↔ R ∈ L) := by
  rw [diag, sat_conjList]
  simp only [List.forall_mem_map]
  constructor
  · rintro ⟨-, h⟩ R
    have := h R (mem_syms R)
    by_cases hR : R ∈ L
    · rw [if_pos hR] at this; exact iff_of_true this hR
    · rw [if_neg hR] at this; exact iff_of_false this hR
  · intro h
    refine ⟨rfl, fun R _ => ?_⟩
    by_cases hR : R ∈ L
    · rw [if_pos hR]; exact (h R).2 hR
    · rw [if_neg hR]; exact fun h' => hR ((h R).1 h')

/-- `δ` is false on structures with two distinct elements. -/
theorem delta_not_sat {A : Type u} (I : τ.Interp A) (φ : Formula τ ℕ) {a b : A} (hab : a ≠ b)
    (S : ℕ → A) : ¬ (delta φ).Sat I S := by
  intro h
  have := h.1 a b
  simp only [Formula.Sat] at this
  rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self,
    Function.update_self] at this
  exact hab this

/-- The bijection of a one-element domain with `Unit`. -/
def toUnit {A : Type u} [Subsingleton A] (a : A) : A ≃ Unit where
  toFun _ := ()
  invFun _ := a
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := rfl

/-- `δ` decides one-element structures. -/
theorem delta_sat_iff {A : Type u} [Nonempty A] (I : τ.Interp A) {φ : Formula τ ℕ}
    (hsub : ∀ a b : A, a = b) (S s : ℕ → A) :
    (delta φ).Sat I S ↔ Holds I φ s := by
  have : Subsingleton A := ⟨hsub⟩
  have key : ∀ (a : A) (L : List τ.Sym), (∀ R, (I R (fun _ => a) ↔ R ∈ L)) →
      (Holds I φ s ↔ Holds (oneI L) φ (fun _ => ())) := by
    intro a L hL
    have he : transport (toUnit a) I = oneI L := by
      funext R t
      apply propext
      have ht : (toUnit a).symm ∘ t = fun _ => a := funext fun _ => Subsingleton.elim _ _
      simp only [transport, oneI, ht]
      exact hL R
    -- an assignment into Unit is unique, so no appeal to sentencehood is needed
    rw [← holds_transport_iff (toUnit a) I φ s, he]
  constructor
  · rintro ⟨-, a, h⟩
    rw [sat_disjList] at h
    rcases h with h | ⟨d, hd, h⟩
    · exact (h rfl).elim
    · obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hd
      rw [sat_diag] at h
      simp only [Function.update_self] at h
      simp only [goodLists, List.mem_filter, decide_eq_true_eq] at hL
      exact (key a L h).2 hL.2
  · intro h
    obtain ⟨a⟩ := ‹Nonempty A›
    refine ⟨fun x y => hsub _ _, a, ?_⟩
    rw [sat_disjList]
    right
    have hL : ∀ R, (I R (fun _ => a) ↔
        R ∈ (syms : List τ.Sym).filter fun R => decide (I R (fun _ => a))) := by
      intro R
      simp [mem_syms]
    refine ⟨diag ((syms : List τ.Sym).filter fun R => decide (I R (fun _ => a))),
      List.mem_map.2 ⟨_, ?_, rfl⟩, ?_⟩
    · simp only [goodLists, List.mem_filter, List.mem_sublists, decide_eq_true_eq]
      exact ⟨List.filter_sublist, (key a _ hL).1 h⟩
    · rw [sat_diag]
      simpa using hL

end Determined

end SCL

end Dissertation
