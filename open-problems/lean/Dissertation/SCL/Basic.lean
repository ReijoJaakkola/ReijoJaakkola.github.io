import Dissertation.Games.Reachability
import Dissertation.Logic.Vocab
import Mathlib.Data.List.Infix
import Mathlib.Data.Set.Basic

/-!
# Static computation logic: syntax and evaluation games

Dissertation §4.2.1 (printed pp. 90–93), Definitions 4.6–4.9.

The syntax of SCL extends first-order logic (with `¬, ∧, ∨, ∃, ∀`) by claim symbols `C_L` and
labelled formulas `L φ`. The reference formula of an occurrence of `C_L` is the nearest strict
ancestor of the occurrence labelled `L` (pp. 91–92). Subformula *occurrences* are addressed by
paths in the syntax tree (`List Bool`, read from the root).

The evaluation game `𝒢∞(𝔄, s, φ)` has positions `(ψ, s, #)`; here `ψ` is the occurrence at a
path. Terminal positions are encoded as dead ends owned by the loser. A free claim (one without
reference formula) ends the play with neither player winning (Definition 4.8); it is encoded as a
self-loop, so neither player has a winning strategy through it.

`Holds I φ s` is Definition 4.9: the Verifier has a winning strategy from the initial position.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace SCL

/-- Formulas of SCL over the vocabulary `τ` with variables from `V` (p. 91). -/
inductive Formula (τ : Vocab) (V : Type) : Type
  | rel (R : τ.Sym) (xs : Fin (τ.arity R) → V)
  | eq (x y : V)
  | neg (φ : Formula τ V)
  | conj (φ ψ : Formula τ V)
  | disj (φ ψ : Formula τ V)
  | ex (x : V) (φ : Formula τ V)
  | all (x : V) (φ : Formula τ V)
  /-- The claim symbol `C_L`. -/
  | claim (L : ℕ)
  /-- The labelled formula `L φ`. -/
  | label (L : ℕ) (φ : Formula τ V)

namespace Formula

variable {τ : Vocab} {V : Type}

/-- The child of a node in the syntax tree. Unary nodes have their child at `false`; binary
nodes have the left child at `false` and the right child at `true`. -/
def child : Formula τ V → Bool → Option (Formula τ V)
  | neg φ, false => some φ
  | conj φ _, false => some φ
  | conj _ ψ, true => some ψ
  | disj φ _, false => some φ
  | disj _ ψ, true => some ψ
  | ex _ φ, false => some φ
  | all _ φ, false => some φ
  | label _ φ, false => some φ
  | _, _ => none

/-- The subformula occurrence at a path. -/
def subAt : Formula τ V → List Bool → Option (Formula τ V)
  | φ, [] => some φ
  | φ, b :: p => (φ.child b).bind fun ψ => ψ.subAt p

@[simp] theorem subAt_nil (φ : Formula τ V) : φ.subAt [] = some φ := rfl

theorem subAt_append (φ : Formula τ V) (p q : List Bool) :
    φ.subAt (p ++ q) = (φ.subAt p).bind fun ψ => ψ.subAt q := by
  induction p generalizing φ with
  | nil => simp [subAt]
  | cons b p ih =>
    simp only [List.cons_append, subAt]
    cases φ.child b <;> simp [ih]

theorem subAt_snoc (φ : Formula τ V) (p : List Bool) (b : Bool) :
    φ.subAt (p ++ [b]) = (φ.subAt p).bind fun ψ => ψ.child b := by
  rw [subAt_append]
  cases φ.subAt p with
  | none => rfl
  | some ψ => cases h : ψ.child b <;> simp [subAt, h]

theorem subAt_snoc_of_eq {φ ψ : Formula τ V} {p : List Bool} (h : φ.subAt p = some ψ) (b : Bool) :
    φ.subAt (p ++ [b]) = ψ.child b := by
  rw [subAt_snoc, h]
  rfl

/-- Is this node a label `L _`? -/
def isLabelOf (L : ℕ) : Formula τ V → Bool
  | label L' _ => decide (L' = L)
  | _ => false

theorem isLabelOf_eq_true {L : ℕ} {ψ : Formula τ V} :
    ψ.isLabelOf L = true ↔ ∃ χ, ψ = label L χ := by
  cases ψ <;> simp [isLabelOf]

/-- The number of symbols: atoms and claims count one. -/
def size : Formula τ V → ℕ
  | rel _ _ => 1
  | eq _ _ => 1
  | claim _ => 1
  | neg φ => φ.size + 1
  | ex _ φ => φ.size + 1
  | all _ φ => φ.size + 1
  | label _ φ => φ.size + 1
  | conj φ ψ => φ.size + ψ.size + 1
  | disj φ ψ => φ.size + ψ.size + 1

/-- Free variables (p. 92): as in first-order logic; claims have none and `L ψ` has those of `ψ`. -/
def freeVars : Formula τ V → Set V
  | rel _ xs => Set.range xs
  | eq x y => {x, y}
  | neg φ => φ.freeVars
  | conj φ ψ => φ.freeVars ∪ ψ.freeVars
  | disj φ ψ => φ.freeVars ∪ ψ.freeVars
  | ex x φ => φ.freeVars \ {x}
  | all x φ => φ.freeVars \ {x}
  | claim _ => ∅
  | label _ φ => φ.freeVars

/-- A sentence has no free variables. -/
def IsSentence (φ : Formula τ V) : Prop := φ.freeVars = ∅

/-- Strong negation normal form (p. 93): negation occurs only directly in front of FO-atoms. -/
def IsSNNF : Formula τ V → Prop
  | rel _ _ => True
  | eq _ _ => True
  | claim _ => True
  | neg (rel _ _) => True
  | neg (eq _ _) => True
  | neg _ => False
  | conj φ ψ => φ.IsSNNF ∧ ψ.IsSNNF
  | disj φ ψ => φ.IsSNNF ∧ ψ.IsSNNF
  | ex _ φ => φ.IsSNNF
  | all _ φ => φ.IsSNNF
  | label _ φ => φ.IsSNNF

end Formula

open Formula

variable {τ : Vocab} {V : Type}

/-- The reference formula `Rf(C_L)` (pp. 91–92) of a claim occurrence at path `p`: the longest
strict prefix of `p` at which the occurrence is a formula `L χ`. -/
def ref (φ : Formula τ V) (L : ℕ) (p : List Bool) : Option (List Bool) :=
  ((List.range p.length).reverse.map p.take).find? fun q =>
    ((φ.subAt q).map (isLabelOf L)).getD false

theorem ref_spec {φ : Formula τ V} {L : ℕ} {p q : List Bool} (h : ref φ L p = some q) :
    q <+: p ∧ q.length < p.length ∧ ∃ χ, φ.subAt q = some (label L χ) := by
  have hmem := List.mem_of_find?_eq_some h
  have hsat := List.find?_some h
  simp only [List.mem_map, List.mem_reverse, List.mem_range] at hmem
  obtain ⟨k, hk, rfl⟩ := hmem
  refine ⟨List.take_prefix k p, by simp [List.length_take, hk.le, hk], ?_⟩
  cases hs : φ.subAt (p.take k) with
  | none => simp [hs] at hsat
  | some ψ =>
    simp only [hs, Option.map_some, Option.getD_some] at hsat
    obtain ⟨χ, rfl⟩ := isLabelOf_eq_true.1 hsat
    exact ⟨χ, rfl⟩

/-- **Existentially looping** (p. 105): no universal quantifier lies on the path in the syntax
tree from a label occurrence to a claim it binds. (The definition also requires sentences in
strong negation normal form; see `IsExLoopSCL`.) -/
def ExLoop (φ : Formula τ V) : Prop :=
  ∀ (p : List Bool) (L : ℕ) (q : List Bool), φ.subAt p = some (claim L) → ref φ L p = some q →
    ∀ r, q <+: r → r <+: p → ∀ x χ, φ.subAt r ≠ some (all x χ)

/-- Existentially looping SCL (p. 105, for two variables take `V = Fin 2`): sentences in strong
negation normal form satisfying `ExLoop`. -/
def IsExLoopSCL (φ : Formula τ V) : Prop := φ.IsSentence ∧ φ.IsSNNF ∧ ExLoop φ

/-! ### The evaluation game -/

/-- A position `(ψ, s, #)` of the evaluation game: the path of the occurrence `ψ`, the
assignment `s`, and the polarity (`true` is `+`). -/
@[ext] structure Pos (V : Type) (A : Type u) where
  path : List Bool
  asg : V → A
  pol : Bool

variable {A : Type u}

open Classical in
/-- Who moves. Atom positions are dead ends owned by the player who loses there. -/
noncomputable def owner (I : τ.Interp A) (φ : Formula τ V) (c : Pos V A) : Player :=
  match φ.subAt c.path with
  | some (rel R xs) => if (I R (c.asg ∘ xs) ↔ c.pol = true) then .fal else .ver
  | some (eq x y) => if (c.asg x = c.asg y ↔ c.pol = true) then .fal else .ver
  | some (conj _ _) => if c.pol then .fal else .ver
  | some (disj _ _) => if c.pol then .ver else .fal
  | some (ex _ _) => if c.pol then .ver else .fal
  | some (all _ _) => if c.pol then .fal else .ver
  | _ => .ver

variable [DecidableEq V]

/-- The moves of `𝒢∞(𝔄, s, φ)` (Definitions 4.6 and 4.8). -/
def Move (φ : Formula τ V) (c d : Pos V A) : Prop :=
  match φ.subAt c.path with
  | some (rel _ _) => False
  | some (eq _ _) => False
  | some (neg _) => d = ⟨c.path ++ [false], c.asg, !c.pol⟩
  | some (conj _ _) => ∃ b, d = ⟨c.path ++ [b], c.asg, c.pol⟩
  | some (disj _ _) => ∃ b, d = ⟨c.path ++ [b], c.asg, c.pol⟩
  | some (ex x _) => ∃ a, d = ⟨c.path ++ [false], Function.update c.asg x a, c.pol⟩
  | some (all x _) => ∃ a, d = ⟨c.path ++ [false], Function.update c.asg x a, c.pol⟩
  | some (claim L) =>
    match ref φ L c.path with
    | some q => d = ⟨q, c.asg, c.pol⟩
    | none => d = c
  | some (label _ _) => d = ⟨c.path ++ [false], c.asg, c.pol⟩
  | none => d = c

/-- The evaluation game `𝒢∞(𝔄, ·, φ)` as an arena. -/
noncomputable def arena (I : τ.Interp A) (φ : Formula τ V) : Arena.{u} where
  Pos := Pos V A
  owner := owner I φ
  Move := Move φ

/-- **Definition 4.9.** `𝔄, s ⊨∞ φ`: the Verifier has a winning strategy in `𝒢∞(𝔄, s, φ)`. -/
def Holds (I : τ.Interp A) (φ : Formula τ V) (s : V → A) : Prop :=
  (arena I φ).Wins .ver ⟨[], s, true⟩

/-- The Falsifier has a winning strategy in `𝒢∞(𝔄, s, φ)`. -/
def FalsifierWins (I : τ.Interp A) (φ : Formula τ V) (s : V → A) : Prop :=
  (arena I φ).Wins .fal ⟨[], s, true⟩

theorem holds_iff_mem_attr (I : τ.Interp A) (φ : Formula τ V) (s : V → A) :
    Holds I φ s ↔ (⟨[], s, true⟩ : Pos V A) ∈ (arena I φ).attr .ver :=
  (arena I φ).wins_iff_mem_attr

end SCL

end Dissertation
