import Dissertation.Games.StrategyRank
import Dissertation.SCL.Sanity
import Dissertation.SCL.Gadgets
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Ordinal-bounded SCL and ordinal cuts: definitions (manuscript 012, Part I)

Manuscript `SCL-Separating-Ordinal` (012) answers Question 5 of the dissertation (p. 149): the
least countable ordinal `α` such that `αSCL ≰ SCL`. Part I (the part formalized, by the author's
decision of 2026-12-20) identifies it with the least `α` for which "well-order of type `< α`" is not
SCL-definable, and with the least such `α` for universal second-order logic.

* `HoldsLT α I φ s` is `𝔄, s ⊨_α φ`: the Verifier has a winning strategy in `𝒢∞(𝔄, s, φ)` of
  rank `< α` (slides 13–14 and 29 of `BoundednessInSCL.pdf`; dissertation §4.1.1). The rank of a
  strategy counts every move, and terminal positions have rank `0` (`Arena.RankLT`).
* `BoundedLE α` is `αSCL ≤ SCL`. For every finite vocabulary (the dissertation's convention) and
  every formula `φ`, some formula `ψ` over the same vocabulary holds exactly where `φ` holds with
  rank `< α`, in every structure under every assignment.
* `ordVocab` and `ordInterp r` are the vocabulary `{<}` and the structure of a relation `r`.
* `CutDefSCL α` says that `B_α` ("order type `< α`") is SCL-definable on non-empty well-orders.
  The defining formula may have free variables. It must define `B_α` under every assignment.
* `USO τ` and `USO.Sat` are universal second-order formulas `∀X₁ … ∀Xₙ θ`, where `θ` is
  first-order (no claims, no labels) over `τ ∪ {X₁, …, Xₙ}`, with full semantics. `CutDefUSO α`
  says that `B_α` is `∀SO`-definable on non-empty well-orders.
* `Part1` is the statement of Part I.

Domains are in `Type` and ordinals in `Ordinal.{0}` in `BoundedLE`, `CutDefSCL`, `CutDefUSO` and
`Part1`: all notions use one universe.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

open SCL SCL.Formula

/-! ### The vocabulary of orders -/

/-- The vocabulary `{<}`: one binary relation symbol. -/
abbrev ordVocab : Vocab where
  Sym := Unit
  arity := fun _ => 2

instance : Fintype ordVocab.Sym := inferInstanceAs (Fintype Unit)

/-- The `{<}`-structure of a relation `r`: `x < y` is `r x y`. -/
def ordInterp {A : Type u} (r : A → A → Prop) : ordVocab.Interp A := fun _ t => r (t 0) (t 1)

/-! ### Extra relation symbols -/

/-- `τ ∪ {X₁, …, Xₙ}`: the vocabulary `τ` with `n` extra relation symbols of arities `ar`. -/
abbrev Vocab.extN (τ : Vocab) {n : ℕ} (ar : Fin n → ℕ) : Vocab where
  Sym := τ.Sym ⊕ Fin n
  arity := Sum.elim τ.arity ar

/-- The expansion of `I` interpreting `Xᵢ` as `P i`. -/
def Vocab.Interp.extN {τ : Vocab} {A : Type u} (I : τ.Interp A) {n : ℕ} {ar : Fin n → ℕ}
    (P : ∀ i, (Fin (ar i) → A) → Prop) : (τ.extN ar).Interp A
  | .inl R => I R
  | .inr i => P i

namespace SCL

/-! ### Ordinal-bounded truth -/

/-- **`αSCL`** (manuscript 012; slides 13–14 and 29): `𝔄, s ⊨_α φ` iff the Verifier has a winning
strategy in `𝒢∞(𝔄, s, φ)` whose rank is `< α`. -/
def HoldsLT {τ : Vocab} {A : Type u} (α : Ordinal.{u}) (I : τ.Interp A) (φ : Formula τ ℕ)
    (s : ℕ → A) : Prop :=
  (arena I φ).RankLT .ver ⟨[], s, true⟩ α

/-- **`αSCL ≤ SCL`** (manuscript 012): every formula of a finite vocabulary, with the bounded
semantics, has an equivalent formula with the ordinary semantics, over the same vocabulary, in all
structures under all assignments. -/
def BoundedLE (α : Ordinal.{0}) : Prop :=
  ∀ (τ : Vocab) [Fintype τ.Sym] (φ : Formula τ ℕ), ∃ ψ : Formula τ ℕ,
    ∀ (A : Type) (I : τ.Interp A) (s : ℕ → A), HoldsLT α I φ s ↔ Holds I ψ s

/-- **`B_α` is SCL-definable on non-empty well-orders** (manuscript 012, "Reduction to ordinal
cuts"): some formula over `{<}` holds, under every assignment, exactly on the non-empty
well-orders of order type `< α`. -/
def CutDefSCL (α : Ordinal.{0}) : Prop :=
  ∃ φ : Formula ordVocab ℕ, ∀ (A : Type) [Nonempty A] (r : A → A → Prop) [IsWellOrder A r]
    (s : ℕ → A), Holds (ordInterp r) φ s ↔ Ordinal.type r < α

end SCL

/-! ### Universal second-order logic -/

/-- A **universal second-order formula** over `τ`: `∀X₁ … ∀Xₙ θ`, where `θ` is a first-order
formula (no claims, no labels) over `τ ∪ {X₁, …, Xₙ}` and `Xᵢ` has arity `ar i`. -/
structure USO (τ : Vocab) where
  n : ℕ
  ar : Fin n → ℕ
  θ : SCL.Formula (τ.extN ar) ℕ
  claimFree : θ.ClaimFree
  labelFree : θ.LabelFree

/-- Truth of `∀X̄ θ` (full semantics): `θ` holds under every interpretation of `X̄`. -/
def USO.Sat {τ : Vocab} (Ψ : USO τ) {A : Type u} (I : τ.Interp A) (s : ℕ → A) : Prop :=
  ∀ P : ∀ i, (Fin (Ψ.ar i) → A) → Prop, Ψ.θ.Sat (I.extN P) s

/-- **`B_α` is `∀SO`-definable on non-empty well-orders.** -/
def CutDefUSO (α : Ordinal.{0}) : Prop :=
  ∃ Ψ : USO ordVocab, ∀ (A : Type) [Nonempty A] (r : A → A → Prop) [IsWellOrder A r]
    (s : ℕ → A), Ψ.Sat (ordInterp r) s ↔ Ordinal.type r < α

/-! ### The statement of Part I -/

open Ordinal in
/-- **Manuscript 012, Part I.** There is an ordinal `δ` that is
* the least `α` with `αSCL ≰ SCL`,
* the least `α` such that `B_α` is not SCL-definable on non-empty well-orders (`δ_SCL`),
* the least `α` such that `B_α` is not `∀SO`-definable on non-empty well-orders (`δ_USO`),

and `δ` is countable, greater than `ω` and a limit ordinal. -/
def Part1 : Prop :=
  ∃ δ : Ordinal.{0}, IsLeast {α | ¬ SCL.BoundedLE α} δ ∧ IsLeast {α | ¬ SCL.CutDefSCL α} δ ∧
    IsLeast {α | ¬ CutDefUSO α} δ ∧ δ < ω₁ ∧ ω < δ ∧ Order.IsSuccLimit δ

end Dissertation
