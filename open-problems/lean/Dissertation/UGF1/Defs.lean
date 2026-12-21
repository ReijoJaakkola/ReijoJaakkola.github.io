import Dissertation.UGF.NormalForm.Shape

/-!
# UGF₁ (manuscript 005): definitions

Manuscript 005 (*Constructing interpolants in the uniform one-dimensional guarded fragment*) works
in `UGF₁` (Definition `int:def:ugf`): the formulas of GF that are uniform and one-dimensional.

* `Fml.OneDim`: every guarded block `∃ȳ χ` leaves at most one variable free.
* `Fml.IsUGF1 := IsUGF ∧ OneDim`. Uniformity is FoSSaCS Definition 3 (`Fml.IsUniform`), as
  formalized for 004. On GF formulas its relative atoms are 005's: a Boolean constituent of a
  subformula `θ` has its free variables inside `Free θ`, so the membership conditions of FoSSaCS
  Definition 2 hold automatically. FoSSaCS also admits blocks with an empty variable list, which
  005 deletes ("We delete vacuous quantifiers"); so `IsUGF1` contains 005's `UGF₁`.
* `Entails φ ψ`: every structure (in universe `u`) and assignment satisfying `φ` satisfy `ψ`.
* `Fml.qr`: quantifier rank, counting each variable of a block.
* Boolean helpers (`disj`, `exU` = `E x.`, `conjL`, `disjL`, `conjS`, `disjS`) and
  `isUGF1_of_boolComb`: a Boolean combination of *pieces* over `X` is in UGF₁. A piece is a UGF₁
  formula with free variables in `X` that has at most one free variable, is an equality, or is a
  relational atom on exactly the variables `X`.

**Not yet author-audited.**
-/

universe u v

namespace Dissertation

namespace UGF

open Fml

open scoped Classical

variable {τ : Vocab} {V : Type} [DecidableEq V]

/-! ### The fragment -/

/-- **005, Definition `int:def:ugf`.** A formula is one-dimensional if each guarded block leaves at
most one variable free. -/
def Fml.OneDim (φ : Fml τ V) : Prop :=
  ∀ ys χ, ex ys χ ∈ φ.sub → (ex ys χ).freeVars.card ≤ 1

/-- **005, Definition `int:def:ugf`.** `UGF₁`: the uniform, one-dimensional formulas of GF. -/
def Fml.IsUGF1 (φ : Fml τ V) : Prop := φ.IsUGF ∧ φ.OneDim

theorem Fml.OneDim.of_mem_sub {φ ψ : Fml τ V} (h : φ.OneDim) (hψ : ψ ∈ φ.sub) : ψ.OneDim :=
  fun ys χ hχ => h ys χ (sub_trans hψ hχ)

theorem Fml.IsUGF1.of_mem_sub {φ ψ : Fml τ V} (h : φ.IsUGF1) (hψ : ψ ∈ φ.sub) : ψ.IsUGF1 :=
  ⟨⟨h.1.1.of_mem_sub hψ, h.1.2.of_mem_sub hψ⟩, h.2.of_mem_sub hψ⟩

theorem fv_cases_of_card_le_one {X : Finset V} (h1 : X.card ≤ 1) :
    X = ∅ ∨ ∃ x ∈ X, X = {x} := by
  rcases X.eq_empty_or_nonempty with h0 | hne
  · exact Or.inl h0
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (le_antisymm h1 hne.card_pos)
    exact Or.inr ⟨x, by rw [hx]; exact Finset.mem_singleton_self x, hx⟩

/-- The negation of a UGF₁ sentence is a UGF₁ sentence. -/
theorem Fml.IsUGF1.neg {φ : Fml τ V} (h : φ.IsUGF1) (hs : φ.IsSentence) : (neg φ).IsUGF1 := by
  refine ⟨⟨.neg h.1.1, ?_⟩, ?_⟩
  · rw [isUniform_neg]
    exact ⟨.base ⟨.neg h.1.1, Or.inl hs⟩, h.1.2⟩
  · intro ys χ hχ
    rcases hχ with h' | h'
    · cases h'
    · exact h.2 ys χ h'

/-! ### Quantifier rank, subformulas and symbols as finite sets -/

/-- Quantifier rank: the nesting depth of quantifiers, each variable of a block counting once. -/
def Fml.qr : Fml τ V → ℕ
  | rel _ _ => 0
  | eq _ _ => 0
  | neg φ => φ.qr
  | conj φ ψ => max φ.qr ψ.qr
  | ex ys φ => ys.card + φ.qr

/-- The subformulas, as a finite set. -/
noncomputable def Fml.subF : Fml τ V → Finset (Fml τ V)
  | rel R xs => {rel R xs}
  | eq x y => {eq x y}
  | neg φ => insert (neg φ) φ.subF
  | conj φ ψ => insert (conj φ ψ) (φ.subF ∪ ψ.subF)
  | ex ys φ => insert (ex ys φ) φ.subF

theorem Fml.mem_subF {φ ψ : Fml τ V} : ψ ∈ φ.subF ↔ ψ ∈ φ.sub := by
  induction φ with
  | rel R xs => simp [subF, sub]
  | eq x y => simp [subF, sub]
  | neg φ ih => simp [subF, sub, ih]
  | conj φ₁ φ₂ ih₁ ih₂ => simp [subF, sub, ih₁, ih₂]
  | ex ys φ ih => simp [subF, sub, ih]

/-- The relation symbols occurring in a formula, as a finite set. -/
noncomputable def Fml.symsF : Fml τ V → Finset τ.Sym
  | rel R _ => {R}
  | eq _ _ => ∅
  | neg φ => φ.symsF
  | conj φ ψ => φ.symsF ∪ ψ.symsF
  | ex _ φ => φ.symsF

theorem Fml.mem_symsF {φ : Fml τ V} {R : τ.Sym} : R ∈ φ.symsF ↔ R ∈ φ.syms := by
  induction φ with
  | rel R' xs => simp [symsF, syms]
  | eq x y => simp [symsF, syms]
  | neg φ ih => exact ih
  | conj φ₁ φ₂ ih₁ ih₂ => simp [symsF, syms, ih₁, ih₂]
  | ex ys φ ih => exact ih

/-! ### Entailment -/

/-- `φ ⊨ ψ`: every structure in universe `u` and assignment satisfying `φ` satisfy `ψ`. On
sentences the assignment only records that the domain is non-empty. -/
def Entails (φ ψ : Fml τ V) : Prop :=
  ∀ (A : Type u) (I : τ.Interp A) (s : V → A), Sat I φ s → Sat I ψ s

/-- An interpretation lifted to `ULift A`. -/
def ulI {A : Type u} (I : τ.Interp A) : τ.Interp (ULift.{v} A) := fun R t => I R (ULift.down ∘ t)

theorem sat_ulI {A : Type u} (I : τ.Interp A) :
    ∀ (φ : Fml τ V) (s : V → A), Sat (ulI.{u, v} I) φ (ULift.up ∘ s) ↔ Sat I φ s
  | rel _ _, _ => Iff.rfl
  | eq x y, s => by simp [Function.comp_def]
  | neg φ, s => by simp only [sat_neg, sat_ulI I φ s]
  | conj φ ψ, s => by simp only [sat_conj, sat_ulI I φ s, sat_ulI I ψ s]
  | ex ys φ, s => by
    simp only [sat_ex]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨ULift.down ∘ t, ?_⟩
      rw [← sat_ulI I φ]
      have e : ULift.up ∘ upd ys (ULift.down ∘ t) s = upd ys t (ULift.up ∘ s) := by
        funext x
        by_cases h : x ∈ ys <;> simp [h]
      rw [e]
      exact ht
    · rintro ⟨t, ht⟩
      refine ⟨ULift.up ∘ t, ?_⟩
      have e : upd ys (ULift.up ∘ t) (ULift.up ∘ s) = ULift.up ∘ upd ys t s := by
        funext x
        by_cases h : x ∈ ys <;> simp [h]
      rw [e, sat_ulI I φ]
      exact ht

/-- Truth depends only on the interpretation of the symbols that occur. -/
theorem sat_congr_syms {A : Type u} {I I' : τ.Interp A} :
    ∀ (φ : Fml τ V), (∀ R ∈ φ.syms, I R = I' R) → ∀ s, (Sat I φ s ↔ Sat I' φ s)
  | rel R xs, h, s => by
    simp only [sat_rel]
    rw [h R (Set.mem_singleton R)]
  | eq _ _, _, _ => Iff.rfl
  | neg φ, h, s => by
    simp only [sat_neg]
    rw [sat_congr_syms φ h s]
  | conj φ ψ, h, s => by
    simp only [sat_conj]
    rw [sat_congr_syms φ (fun R hR => h R (Or.inl hR)) s,
      sat_congr_syms ψ (fun R hR => h R (Or.inr hR)) s]
  | ex ys φ, h, s => by
    simp only [sat_ex]
    exact exists_congr fun t => sat_congr_syms φ h _

/-! ### Boolean helpers -/

/-- Disjunction `φ ∨ ψ := ¬(¬φ ∧ ¬ψ)`. -/
def disj (φ ψ : Fml τ V) : Fml τ V := neg (conj (neg φ) (neg ψ))

/-- `E x. φ := ∃x(x = x ∧ φ)`. -/
def exU (x : V) (φ : Fml τ V) : Fml τ V := ex {x} (conj (eq x x) φ)

/-- The true sentence `E x. x = x`. -/
def topS (x : V) : Fml τ V := exU x (eq x x)

/-- The false sentence `¬ E x. x = x`. -/
def botS (x : V) : Fml τ V := neg (topS x)

/-- The conjunction of a list, with `e` for the empty list. -/
def bigConj (e : Fml τ V) : List (Fml τ V) → Fml τ V
  | [] => e
  | [φ] => φ
  | φ :: ψ :: l => conj φ (bigConj e (ψ :: l))

/-- The disjunction of a list, with `e` for the empty list. -/
def bigDisj (e : Fml τ V) : List (Fml τ V) → Fml τ V
  | [] => e
  | [φ] => φ
  | φ :: ψ :: l => disj φ (bigDisj e (ψ :: l))

/-- Conjunction of a list of formulas in the variable `x` (`x = x` if empty). -/
def conjL (x : V) : List (Fml τ V) → Fml τ V := bigConj (eq x x)

/-- Disjunction of a list of formulas in the variable `x` (`¬ x = x` if empty). -/
def disjL (x : V) : List (Fml τ V) → Fml τ V := bigDisj (neg (eq x x))

/-- Conjunction of a list of sentences (`E x. x = x` if empty). -/
def conjS (x : V) : List (Fml τ V) → Fml τ V := bigConj (topS x)

/-- Disjunction of a list of sentences (`¬ E x. x = x` if empty). -/
def disjS (x : V) : List (Fml τ V) → Fml τ V := bigDisj (botS x)

section Sem

variable {A : Type u} {I : τ.Interp A}

theorem sat_disj {φ ψ : Fml τ V} {s : V → A} : Sat I (disj φ ψ) s ↔ Sat I φ s ∨ Sat I ψ s := by
  simp only [disj, sat_neg, sat_conj]
  tauto

theorem sat_exU {x : V} {φ : Fml τ V} {s : V → A} :
    Sat I (exU x φ) s ↔ ∃ t : V → A, Sat I φ (upd {x} t s) := by
  simp only [exU, sat_ex, sat_conj, sat_eq, true_and]

theorem sat_topS {x : V} {s : V → A} : Sat I (topS x) s := sat_exU.2 ⟨s, rfl⟩

theorem not_sat_botS {x : V} {s : V → A} : ¬ Sat I (botS x) s := fun h => h sat_topS

theorem sat_bigConj {e : Fml τ V} {s : V → A} (he : Sat I e s) :
    ∀ l : List (Fml τ V), Sat I (bigConj e l) s ↔ ∀ φ ∈ l, Sat I φ s
  | [] => by simp [bigConj, he]
  | [φ] => by simp [bigConj]
  | φ :: ψ :: l => by
    rw [bigConj, sat_conj, sat_bigConj he (ψ :: l)]
    simp

theorem sat_bigDisj {e : Fml τ V} {s : V → A} (he : ¬ Sat I e s) :
    ∀ l : List (Fml τ V), Sat I (bigDisj e l) s ↔ ∃ φ ∈ l, Sat I φ s
  | [] => by simp [bigDisj, he]
  | [φ] => by simp [bigDisj]
  | φ :: ψ :: l => by
    rw [bigDisj, sat_disj, sat_bigDisj he (ψ :: l)]
    simp

theorem sat_conjL {x : V} {s : V → A} (l : List (Fml τ V)) :
    Sat I (conjL x l) s ↔ ∀ φ ∈ l, Sat I φ s :=
  sat_bigConj (e := eq x x) (show Sat I (eq x x) s from rfl) l

theorem sat_disjL {x : V} {s : V → A} (l : List (Fml τ V)) :
    Sat I (disjL x l) s ↔ ∃ φ ∈ l, Sat I φ s :=
  sat_bigDisj (e := neg (eq x x)) (fun h => (sat_neg.1 h) (show Sat I (eq x x) s from rfl)) l

theorem sat_conjS {x : V} {s : V → A} (l : List (Fml τ V)) :
    Sat I (conjS x l) s ↔ ∀ φ ∈ l, Sat I φ s := sat_bigConj sat_topS l

theorem sat_disjS {x : V} {s : V → A} (l : List (Fml τ V)) :
    Sat I (disjS x l) s ↔ ∃ φ ∈ l, Sat I φ s := sat_bigDisj not_sat_botS l

end Sem

/-! ### Free variables and symbols of the helpers -/

theorem freeVars_bigConj {e : Fml τ V} {X : Finset V} (he : e.freeVars ⊆ X) :
    ∀ l : List (Fml τ V), (∀ φ ∈ l, φ.freeVars ⊆ X) → (bigConj e l).freeVars ⊆ X
  | [], _ => he
  | [φ], h => h φ (List.mem_singleton_self φ)
  | φ :: ψ :: l, h => Finset.union_subset (h φ (List.mem_cons_self ..))
      (freeVars_bigConj he (ψ :: l) fun χ hχ => h χ (List.mem_cons_of_mem _ hχ))

theorem freeVars_bigDisj {e : Fml τ V} {X : Finset V} (he : e.freeVars ⊆ X) :
    ∀ l : List (Fml τ V), (∀ φ ∈ l, φ.freeVars ⊆ X) → (bigDisj e l).freeVars ⊆ X
  | [], _ => he
  | [φ], h => h φ (List.mem_singleton_self φ)
  | φ :: ψ :: l, h => Finset.union_subset (h φ (List.mem_cons_self ..))
      (freeVars_bigDisj he (ψ :: l) fun χ hχ => h χ (List.mem_cons_of_mem _ hχ))

theorem syms_bigConj {e : Fml τ V} {S : Set τ.Sym} (he : e.syms ⊆ S) :
    ∀ l : List (Fml τ V), (∀ φ ∈ l, φ.syms ⊆ S) → (bigConj e l).syms ⊆ S
  | [], _ => he
  | [φ], h => h φ (List.mem_singleton_self φ)
  | φ :: ψ :: l, h => Set.union_subset (h φ (List.mem_cons_self ..))
      (syms_bigConj he (ψ :: l) fun χ hχ => h χ (List.mem_cons_of_mem _ hχ))

theorem syms_bigDisj {e : Fml τ V} {S : Set τ.Sym} (he : e.syms ⊆ S) :
    ∀ l : List (Fml τ V), (∀ φ ∈ l, φ.syms ⊆ S) → (bigDisj e l).syms ⊆ S
  | [], _ => he
  | [φ], h => h φ (List.mem_singleton_self φ)
  | φ :: ψ :: l, h => Set.union_subset (h φ (List.mem_cons_self ..))
      (syms_bigDisj he (ψ :: l) fun χ hχ => h χ (List.mem_cons_of_mem _ hχ))

theorem freeVars_exU {x : V} {φ : Fml τ V} (h : φ.freeVars ⊆ {x}) : (exU x φ).freeVars = ∅ := by
  simp only [exU, freeVars, Finset.insert_eq_of_mem (Finset.mem_singleton_self x)]
  rw [Finset.union_eq_left.2 h, Finset.sdiff_self]

theorem freeVars_topS (x : V) : (topS x : Fml τ V).freeVars = ∅ :=
  freeVars_exU (by simp [freeVars])

theorem freeVars_botS (x : V) : (botS x : Fml τ V).freeVars = ∅ := freeVars_topS x

/-! ### Boolean combinations of pieces are in UGF₁ -/

/-- A piece of a Boolean combination over the variables `X`: a UGF₁ formula with free variables in
`X` which has at most one free variable, is an equality, or is a relational atom on exactly `X`. -/
def Piece (X : Finset V) (ψ : Fml τ V) : Prop :=
  ψ.IsUGF1 ∧ ψ.freeVars ⊆ X ∧
    (ψ.freeVars.card ≤ 1 ∨ (∃ x y, ψ = eq x y) ∨ ∃ R xs, ψ = rel R xs ∧ Finset.univ.image xs = X)

theorem Fml.BoolComb.freeVars_subset {X : Finset V} {χ : Fml τ V}
    (h : BoolComb (Piece X) χ) : χ.freeVars ⊆ X := by
  induction h with
  | base hp => exact hp.2.1
  | neg _ ih => exact ih
  | conj _ _ ih₁ ih₂ => exact Finset.union_subset ih₁ ih₂

/-- The constituents of a Boolean combination have their free variables inside its free
variables. -/
theorem Fml.BoolComb.fv_mono {P : Fml τ V → Prop} {χ : Fml τ V} (h : BoolComb P χ) :
    BoolComb (fun ψ => P ψ ∧ ψ.freeVars ⊆ χ.freeVars) χ := by
  induction h with
  | base hp => exact .base ⟨hp, le_rfl⟩
  | neg _ ih => exact .neg ih
  | conj _ _ ih₁ ih₂ =>
    exact .conj (BoolComb.mono (fun ψ hψ => ⟨hψ.1, hψ.2.trans Finset.subset_union_left⟩) ih₁)
      (BoolComb.mono (fun ψ hψ => ⟨hψ.1, hψ.2.trans Finset.subset_union_right⟩) ih₂)

theorem relAtom_of_piece {X Y : Finset V} {ψ : Fml τ V} (hp : Piece X ψ)
    (hψY : ψ.freeVars ⊆ Y) (hYX : Y ⊆ X) : RelAtom Y ψ := by
  obtain ⟨hu, -, h1 | ⟨x, y, rfl⟩ | ⟨R, xs, rfl, hxs⟩⟩ := hp
  · refine ⟨hu.1.1, ?_⟩
    rcases fv_cases_of_card_le_one h1 with h0 | ⟨x, hx, hx'⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨x, hψY hx, hx'⟩)
  · exact ⟨.eq x y, Or.inr (Or.inr (Or.inl ⟨x, y, hψY (by simp [freeVars]),
      hψY (by simp [freeVars]), rfl⟩))⟩
  · refine ⟨.rel R xs, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    show Finset.univ.image xs = Y
    apply Finset.Subset.antisymm hψY
    show Y ⊆ Finset.univ.image xs
    rw [hxs]
    exact hYX

theorem boolComb_relAtom_of_pieces {X : Finset V} {χ : Fml τ V} (h : BoolComb (Piece X) χ) :
    BoolComb (RelAtom χ.freeVars) χ :=
  BoolComb.mono (fun _ hψ => relAtom_of_piece hψ.1 hψ.2 h.freeVars_subset) h.fv_mono

/-- **Boolean combinations of pieces are in UGF₁.** -/
theorem isUGF1_of_boolComb {X : Finset V} {χ : Fml τ V} (h : BoolComb (Piece X) χ) :
    χ.IsUGF1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · induction h with
    | base hp => exact hp.1.1.1
    | neg _ ih => exact .neg ih
    | conj _ _ ih₁ ih₂ => exact .conj ih₁ ih₂
  · induction h with
    | base hp => exact hp.1.1.2
    | @neg ψ hψ ih =>
      rw [isUniform_neg]
      exact ⟨boolComb_relAtom_of_pieces (.neg hψ), ih⟩
    | @conj ψ₁ ψ₂ h₁ h₂ ih₁ ih₂ =>
      rw [isUniform_conj]
      exact ⟨boolComb_relAtom_of_pieces (.conj h₁ h₂), ih₁, ih₂⟩
  · induction h with
    | base hp => exact hp.1.2
    | neg _ ih =>
      intro ys χ' hχ'
      rcases hχ' with h' | h'
      · cases h'
      · exact ih ys χ' h'
    | conj _ _ ih₁ ih₂ =>
      intro ys χ' hχ'
      rcases hχ' with h' | h' | h'
      · cases h'
      · exact ih₁ ys χ' h'
      · exact ih₂ ys χ' h'

theorem piece_of_card_le_one {X : Finset V} {φ : Fml τ V} (hφ : φ.IsUGF1)
    (hX : φ.freeVars ⊆ X) (h1 : φ.freeVars.card ≤ 1) : Piece X φ := ⟨hφ, hX, Or.inl h1⟩

theorem isUGF1_atom {α : Fml τ V} (hα : α.IsAtomic) : α.IsUGF1 := by
  refine ⟨⟨hα.isGF, isUniform_atom hα⟩, ?_⟩
  intro ys χ h
  have e := hα.sub_eq h
  rw [← e] at hα
  exact absurd hα (by simp [IsAtomic])

theorem piece_atom {α : Fml τ V} (hα : α.IsAtomic) : Piece α.freeVars α := by
  refine ⟨isUGF1_atom hα, le_rfl, ?_⟩
  cases α with
  | rel R xs => exact Or.inr (Or.inr ⟨R, xs, rfl, rfl⟩)
  | eq x y => exact Or.inr (Or.inl ⟨x, y, rfl⟩)
  | _ => simp [IsAtomic] at hα

theorem piece_eq {X : Finset V} {x y : V} (hx : x ∈ X) (hy : y ∈ X) :
    Piece X (eq x y : Fml τ V) := by
  refine ⟨isUGF1_atom trivial, ?_, Or.inr (Or.inl ⟨x, y, rfl⟩)⟩
  intro z hz
  simp only [freeVars, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact hx
  · exact hy

/-- **Guarded blocks.** A block whose matrix is its guard and a Boolean combination of pieces over
the guard's variables, leaving at most one variable free, is in UGF₁. -/
theorem isUGF1_block {ys : Finset V} {α body : Fml τ V} (hα : α.IsAtomic)
    (hb : BoolComb (Piece α.freeVars) body) (hys : ys ⊆ α.freeVars)
    (h1 : (ex ys (conj α body)).freeVars.card ≤ 1) : (ex ys (conj α body)).IsUGF1 := by
  have hm : BoolComb (Piece α.freeVars) (conj α body) := .conj (.base (piece_atom hα)) hb
  have hmu := isUGF1_of_boolComb hm
  have hgf : (ex ys (conj α body)).IsGF :=
    .ex hα (isUGF1_of_boolComb hb).1.1 hb.freeVars_subset hys
  refine ⟨⟨hgf, ?_⟩, ?_⟩
  · rw [isUniform_ex]
    refine ⟨.base ⟨hgf, ?_⟩, hmu.1.2⟩
    rcases fv_cases_of_card_le_one h1 with h0 | ⟨x, hx, hx'⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨x, hx, hx'⟩)
  · intro zs χ hχ
    rcases hχ with h' | h'
    · cases h'
      exact h1
    · exact hmu.2 zs χ h'

theorem isUGF1_exU {x : V} {φ : Fml τ V} (hφ : φ.IsUGF1) (hfv : φ.freeVars ⊆ {x}) :
    (exU x φ).IsUGF1 := by
  have hc : φ.freeVars.card ≤ 1 := (Finset.card_le_card hfv).trans (by simp)
  have hX : (eq x x : Fml τ V).freeVars = {x} := by simp [freeVars]
  refine isUGF1_block (α := eq x x) trivial (.base (piece_of_card_le_one hφ (hX ▸ hfv) hc))
    (by rw [hX]) ?_
  rw [show (ex {x} (conj (eq x x) φ)).freeVars = ∅ from freeVars_exU hfv]
  simp

theorem isUGF1_topS (x : V) : (topS x : Fml τ V).IsUGF1 :=
  isUGF1_exU (isUGF1_atom trivial) (by simp [freeVars])

theorem isUGF1_botS (x : V) : (botS x : Fml τ V).IsUGF1 :=
  (isUGF1_topS x).neg (freeVars_topS x)

theorem boolComb_bigConj {P : Fml τ V → Prop} {e : Fml τ V} (he : BoolComb P e) :
    ∀ l : List (Fml τ V), (∀ φ ∈ l, BoolComb P φ) → BoolComb P (bigConj e l)
  | [], _ => he
  | [φ], h => h φ (List.mem_singleton_self φ)
  | φ :: ψ :: l, h => .conj (h φ (List.mem_cons_self ..))
      (boolComb_bigConj he (ψ :: l) fun χ hχ => h χ (List.mem_cons_of_mem _ hχ))

theorem boolComb_disj {P : Fml τ V → Prop} {φ ψ : Fml τ V} (hφ : BoolComb P φ)
    (hψ : BoolComb P ψ) : BoolComb P (disj φ ψ) := .neg (.conj (.neg hφ) (.neg hψ))

theorem boolComb_bigDisj {P : Fml τ V → Prop} {e : Fml τ V} (he : BoolComb P e) :
    ∀ l : List (Fml τ V), (∀ φ ∈ l, BoolComb P φ) → BoolComb P (bigDisj e l)
  | [], _ => he
  | [φ], h => h φ (List.mem_singleton_self φ)
  | φ :: ψ :: l, h => boolComb_disj (h φ (List.mem_cons_self ..))
      (boolComb_bigDisj he (ψ :: l) fun χ hχ => h χ (List.mem_cons_of_mem _ hχ))

/-- A sentence of UGF₁ is a piece over any set of variables. -/
theorem piece_of_sentence {X : Finset V} {φ : Fml τ V} (hφ : φ.IsUGF1) (hs : φ.IsSentence) :
    Piece X φ :=
  piece_of_card_le_one hφ (by rw [show φ.freeVars = ∅ from hs]; exact Finset.empty_subset _)
    (by rw [show φ.freeVars = ∅ from hs]; simp)

/-- Conjunctions and disjunctions of UGF₁ sentences are UGF₁ sentences. -/
theorem isUGF1_conjS {x : V} (l : List (Fml τ V)) (h : ∀ φ ∈ l, φ.IsUGF1 ∧ φ.IsSentence) :
    (conjS x l).IsUGF1 ∧ (conjS x l).IsSentence := by
  have hb : BoolComb (Piece (∅ : Finset V)) (conjS x l) :=
    boolComb_bigConj (.base (piece_of_sentence (isUGF1_topS x) (freeVars_topS x))) l
      fun φ hφ => .base (piece_of_sentence (h φ hφ).1 (h φ hφ).2)
  exact ⟨isUGF1_of_boolComb hb, Finset.subset_empty.1 hb.freeVars_subset⟩

theorem isUGF1_disjS {x : V} (l : List (Fml τ V)) (h : ∀ φ ∈ l, φ.IsUGF1 ∧ φ.IsSentence) :
    (disjS x l).IsUGF1 ∧ (disjS x l).IsSentence := by
  have hb : BoolComb (Piece (∅ : Finset V)) (disjS x l) :=
    boolComb_bigDisj (.base (piece_of_sentence (isUGF1_botS x) (freeVars_botS x))) l
      fun φ hφ => .base (piece_of_sentence (h φ hφ).1 (h φ hφ).2)
  exact ⟨isUGF1_of_boolComb hb, Finset.subset_empty.1 hb.freeVars_subset⟩

end UGF

end Dissertation
