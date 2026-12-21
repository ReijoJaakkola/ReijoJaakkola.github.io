import Dissertation.Logic.Vocab
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic

/-!
# The uniform guarded fragment: syntax and semantics

Definitions follow Jaakkola, *Uniform Guarded Fragments* (FoSSaCS 2022; arXiv 2110.03821v2),
§2.1–§2.3. Manuscript 004 refers to UGF "as defined in [Jaakkola22]".

* Vocabularies are relational. FoSSaCS also excludes nullary symbols; results that need this
  assume `∀ R, 0 < τ.arity R`.
* `Fml` is first-order syntax with equality, `¬`, `∧`, and block existential quantification
  `∃ȳ φ` (`ys` a finite set of variables).
* GF (§2.3): atoms, `¬`, `∧`, and `∃ȳ(α ∧ ψ)` where `α` is atomic, every free variable of `ψ`
  occurs in `α`, and `ȳ` is contained in the variables of `α`. ("`α(x̄)`" is read as: the free
  variables of `α` are `x̄`.)
* Relative `X`-atoms (Definition 2) and uniformity (Definition 3) are formalized literally: every
  subformula `ψ` is a Boolean combination (by `¬`, `∧`) of relative `Free(ψ)`-atoms.
* `size` counts symbols: an atom `R(x̄)` has size `ar(R) + 1`.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace UGF

/-- First-order formulas over a relational vocabulary, with block existential quantifiers. -/
inductive Fml (τ : Vocab) (V : Type) : Type
  | rel (R : τ.Sym) (xs : Fin (τ.arity R) → V)
  | eq (x y : V)
  | neg (φ : Fml τ V)
  | conj (φ ψ : Fml τ V)
  | ex (ys : Finset V) (φ : Fml τ V)

namespace Fml

variable {τ : Vocab} {V : Type}

/-- Quantifier-free formulas. -/
def IsQF : Fml τ V → Prop
  | rel _ _ => True
  | eq _ _ => True
  | neg φ => φ.IsQF
  | conj φ ψ => φ.IsQF ∧ ψ.IsQF
  | ex _ _ => False

/-- Atomic formulas (relational atoms and equalities). -/
def IsAtomic : Fml τ V → Prop
  | rel _ _ => True
  | eq _ _ => True
  | _ => False

theorem IsAtomic.isQF {φ : Fml τ V} (h : φ.IsAtomic) : φ.IsQF := by
  cases φ <;> simp_all [IsAtomic, IsQF]

/-- The length of a formula. -/
def size : Fml τ V → ℕ
  | rel R _ => τ.arity R + 1
  | eq _ _ => 3
  | neg φ => φ.size + 1
  | conj φ ψ => φ.size + ψ.size + 1
  | ex ys φ => ys.card + φ.size + 1

/-- The subformulas. For `∃ȳ(α ∧ ψ)` these are the formula itself and the subformulas of
`α ∧ ψ`, as in FoSSaCS §2.3. -/
def sub : Fml τ V → Set (Fml τ V)
  | rel R xs => {rel R xs}
  | eq x y => {eq x y}
  | neg φ => insert (neg φ) φ.sub
  | conj φ ψ => insert (conj φ ψ) (φ.sub ∪ ψ.sub)
  | ex ys φ => insert (ex ys φ) φ.sub

theorem self_mem_sub (φ : Fml τ V) : φ ∈ φ.sub := by
  cases φ <;> simp [sub]

/-- Boolean combinations (by `¬` and `∧`) of formulas satisfying `P`. -/
inductive BoolComb (P : Fml τ V → Prop) : Fml τ V → Prop
  | base {ψ : Fml τ V} : P ψ → BoolComb P ψ
  | neg {ψ : Fml τ V} : BoolComb P ψ → BoolComb P (neg ψ)
  | conj {ψ χ : Fml τ V} : BoolComb P ψ → BoolComb P χ → BoolComb P (conj ψ χ)

theorem BoolComb.mono {P Q : Fml τ V → Prop} (h : ∀ ψ, P ψ → Q ψ) {ψ : Fml τ V}
    (hψ : BoolComb P ψ) : BoolComb Q ψ := by
  induction hψ with
  | base hP => exact .base (h _ hP)
  | neg _ ih => exact .neg ih
  | conj _ _ ih₁ ih₂ => exact .conj ih₁ ih₂

/-- A Boolean combination of Boolean combinations is a Boolean combination. -/
theorem BoolComb.bind {P Q : Fml τ V → Prop} (h : ∀ ψ, P ψ → BoolComb Q ψ) {ψ : Fml τ V}
    (hψ : BoolComb P ψ) : BoolComb Q ψ := by
  induction hψ with
  | base hP => exact h _ hP
  | neg _ ih => exact .neg ih
  | conj _ _ ih₁ ih₂ => exact .conj ih₁ ih₂

variable [DecidableEq V]

/-- Free variables. -/
def freeVars : Fml τ V → Finset V
  | rel _ xs => Finset.univ.image xs
  | eq x y => {x, y}
  | neg φ => φ.freeVars
  | conj φ ψ => φ.freeVars ∪ ψ.freeVars
  | ex ys φ => φ.freeVars \ ys

/-- Sentences: formulas without free variables. -/
def IsSentence (φ : Fml τ V) : Prop := φ.freeVars = ∅

/-- **GF** (FoSSaCS §2.3). -/
inductive IsGF : Fml τ V → Prop
  | rel (R : τ.Sym) (xs : Fin (τ.arity R) → V) : IsGF (rel R xs)
  | eq (x y : V) : IsGF (eq x y)
  | neg {φ : Fml τ V} : IsGF φ → IsGF (neg φ)
  | conj {φ ψ : Fml τ V} : IsGF φ → IsGF ψ → IsGF (conj φ ψ)
  | ex {ys : Finset V} {α ψ : Fml τ V} : α.IsAtomic → IsGF ψ → ψ.freeVars ⊆ α.freeVars →
      ys ⊆ α.freeVars → IsGF (ex ys (conj α ψ))

/-- `ψ` is an `X`-atom: a relational atom whose set of variables is exactly `X`. -/
def IsXAtom (X : Finset V) : Fml τ V → Prop
  | rel _ xs => Finset.univ.image xs = X
  | _ => False

/-- **Definition 2** (FoSSaCS): relative `X`-atoms. -/
def RelAtom (X : Finset V) (ψ : Fml τ V) : Prop :=
  ψ.IsGF ∧
    (ψ.freeVars = ∅ ∨
      (∃ x ∈ X, ψ.freeVars = {x}) ∨
      (∃ x y, x ∈ X ∧ y ∈ X ∧ ψ = eq x y) ∨
      ψ.IsXAtom X ∨
      (∃ zs α χ, ψ = ex zs (conj α χ) ∧ ψ.freeVars = X))

/-- **Definition 3** (FoSSaCS): uniform formulas. -/
def IsUniform (φ : Fml τ V) : Prop :=
  ∀ ψ ∈ φ.sub, BoolComb (RelAtom ψ.freeVars) ψ

/-- **UGF**: uniform formulas of GF. -/
def IsUGF (φ : Fml τ V) : Prop := φ.IsGF ∧ φ.IsUniform

/-! ### Derived connectives -/

/-- Implication `φ → ψ := ¬(φ ∧ ¬ψ)`. -/
def imp (φ ψ : Fml τ V) : Fml τ V := neg (conj φ (neg ψ))

/-- Guarded universal quantification `∀x̄(α → φ) := ¬∃x̄(α ∧ ¬φ)`. -/
def gall (xs : Finset V) (α φ : Fml τ V) : Fml τ V := neg (ex xs (conj α (neg φ)))

/-! ### Semantics -/

/-- The assignment that agrees with `t` on `ys` and with `s` elsewhere. -/
def upd {A : Type u} (ys : Finset V) (t s : V → A) : V → A := fun v => if v ∈ ys then t v else s v

@[simp] theorem upd_of_mem {A : Type u} {ys : Finset V} {t s : V → A} {v : V} (h : v ∈ ys) :
    upd ys t s v = t v := if_pos h

@[simp] theorem upd_of_not_mem {A : Type u} {ys : Finset V} {t s : V → A} {v : V} (h : v ∉ ys) :
    upd ys t s v = s v := if_neg h

/-- Tarski truth. -/
def Sat {A : Type u} (I : τ.Interp A) : Fml τ V → (V → A) → Prop
  | rel R xs, s => I R (s ∘ xs)
  | eq x y, s => s x = s y
  | neg φ, s => ¬ Sat I φ s
  | conj φ ψ, s => Sat I φ s ∧ Sat I ψ s
  | ex ys φ, s => ∃ t : V → A, Sat I φ (upd ys t s)

variable {A : Type u} {I : τ.Interp A}

@[simp] theorem sat_rel {R : τ.Sym} {xs : Fin (τ.arity R) → V} {s : V → A} :
    Sat I (rel R xs) s ↔ I R (s ∘ xs) := Iff.rfl
@[simp] theorem sat_eq {x y : V} {s : V → A} : Sat I (eq x y) s ↔ s x = s y := Iff.rfl
@[simp] theorem sat_neg {φ : Fml τ V} {s : V → A} : Sat I (neg φ) s ↔ ¬ Sat I φ s := Iff.rfl
@[simp] theorem sat_conj {φ ψ : Fml τ V} {s : V → A} :
    Sat I (conj φ ψ) s ↔ Sat I φ s ∧ Sat I ψ s := Iff.rfl
@[simp] theorem sat_ex {ys : Finset V} {φ : Fml τ V} {s : V → A} :
    Sat I (ex ys φ) s ↔ ∃ t : V → A, Sat I φ (upd ys t s) := Iff.rfl

theorem sat_imp {φ ψ : Fml τ V} {s : V → A} : Sat I (imp φ ψ) s ↔ (Sat I φ s → Sat I ψ s) := by
  simp only [imp, sat_neg, sat_conj, not_and, not_not]

theorem sat_gall {xs : Finset V} {α φ : Fml τ V} {s : V → A} :
    Sat I (gall xs α φ) s ↔ ∀ t : V → A, Sat I α (upd xs t s) → Sat I φ (upd xs t s) := by
  simp only [gall, sat_neg, sat_ex, sat_conj, not_exists, not_and, not_not]

/-- Truth depends only on the values of the free variables. -/
theorem sat_congr (φ : Fml τ V) :
    ∀ {s s' : V → A}, (∀ v ∈ φ.freeVars, s v = s' v) → (Sat I φ s ↔ Sat I φ s') := by
  induction φ with
  | rel R xs =>
    intro s s' h
    have : s ∘ xs = s' ∘ xs := by
      funext i
      exact h _ (by simp [freeVars])
    simp [this]
  | eq x y =>
    intro s s' h
    simp only [sat_eq]
    rw [h x (by simp [freeVars]), h y (by simp [freeVars])]
  | neg φ ih =>
    intro s s' h
    simp only [sat_neg]
    rw [ih h]
  | conj φ ψ ih₁ ih₂ =>
    intro s s' h
    simp only [sat_conj]
    rw [ih₁ (fun v hv => h v (by simp [freeVars, hv])),
      ih₂ (fun v hv => h v (by simp [freeVars, hv]))]
  | ex ys φ ih =>
    intro s s' h
    simp only [sat_ex]
    refine exists_congr fun t => ih fun v hv => ?_
    by_cases hy : v ∈ ys
    · simp [hy]
    · simp only [upd_of_not_mem hy]
      exact h v (by simp [freeVars, hv, hy])

/-- A structure satisfies a sentence (on a non-empty domain the assignment is irrelevant). -/
def Holds (I : τ.Interp A) (φ : Fml τ V) : Prop := ∃ s : V → A, Sat I φ s

theorem sat_of_sentence {φ : Fml τ V} (hφ : φ.IsSentence) (s s' : V → A) :
    Sat I φ s ↔ Sat I φ s' :=
  sat_congr φ (fun v hv => by simp [IsSentence] at hφ; simp [hφ] at hv)

end Fml

end UGF

end Dissertation
