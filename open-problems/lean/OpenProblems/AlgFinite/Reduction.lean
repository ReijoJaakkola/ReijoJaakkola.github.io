import OpenProblems.AlgFinite.Bijections

/-!
# Theorem `alg:thm:main`: the reduction for finite satisfiability

001 (*Satisfiability of the ordered algebraic fragment*), Section "Undecidability of finite
satisfiability", the reduction in the proof of Theorem `alg:thm:main`.

**The source fragment.** A sentence is a conjunction of clauses

  `∀v₁v₂ α`,  `∀v₁∃v₂ β`,  `∀v₁(U(v₁) → ∃^{=50%}v₂ γ)`,

where `U` is a unary predicate or `⊤₁`, and the matrices `α`, `β`, `γ` are quantifier-free
formulas over unary and binary predicates in the variables `v₁, v₂` in which every binary atom
uses both variables (`Mat`: `P(v₁)`, `P(v₂)`, `R(v₁, v₂)`, `R(v₂, v₁)`, `v₁ = v₂`, `⊤`, `¬`, `∧`,
`∨`). In a finite structure, `∃^{=50%}v₂ γ` holds at `a` iff exactly half of the domain satisfies
`γ(a, ·)`, that is, `2 · |{b | γ(a, b)}| = |A|` (`Clause.Holds`).

**The translation.** The target vocabulary `voc` contains the source predicates, a binary right
lift `P⁺` of every unary `P`, and, for every half clause with guard `U` and matrix `γ`, a ternary
`B` and quaternary `B⁺` and `(sB)⁺`. A matrix `η` becomes a binary term `T_η` (`tr`) built with
Boolean operations, `s`, equality `E⊤₂` and the unary lifts `U₂ = sU⁺` and `sU₂` of Section
"Normalization and sections". The defining equations `∃U⁺ = U = ∀U⁺` of a lift are conjoined
once for every occurrence of a unary atom (`liftEq`). The clauses become

  `T_α = ⊤₂`,  `∃T_β = ⊤₁`,  and the sentence of Lemma `alg:lem:bijections` for
  `T_{U(v₁) ∧ γ}` and `T_{U(v₁) ∧ ¬γ}` (`halfT`),

and `red φ` is the conjunction of these nullary terms with `∩`. The full relations `⊤₂`, `⊤₁`
and the empty conjunction `⊤₀` are `top` of terms over the symbols `bi 0` and `un 0`.

**Results.**
* `red_correct`: a finite structure satisfies `φ` iff it has an expansion, on the same domain,
  satisfying `red φ`.
* `red_finSat`: `red φ` is finitely satisfiable iff `φ` is.
* `red_uses`, `red_arity`, `voc_arity_le`, `red_symsIn_arity_le`: `red φ` is a sentence of
  `GRA(s, E, ¬, C, ∩, ∃)`, and every predicate of `voc`, in particular every predicate occurring
  in `red φ`, has arity at most four.
* `red_size`: `|red φ| ≤ 100 |φ| + 9`.

The source of the reduction, the reduction from Hilbert's tenth problem in the proof of Theorem 6
of Bednarczyk, Orłowska, Pacanowska and Tan (FSTTCS 2021), is not formalized, and neither is the
membership of finite satisfiability in `Σ⁰₁`.

A symbol `B`, `B⁺` or `(sB)⁺` is indexed by the half clause itself (its guard and matrix). Two
equal half clauses therefore share these symbols, which is harmless since they impose the same
constraint.
-/

noncomputable section

namespace OpenProblems

open Dissertation

namespace AlgFinite

open GRA GRA.Term Alg

/-! ## The source fragment -/

/-- Quantifier-free formulas over unary and binary predicates in the variables `v₁, v₂` in which
every binary atom uses both variables. Predicates are numbered by `ℕ`. -/
inductive Mat : Type
  /-- `⊤`. -/
  | tru
  /-- `P(v₁)`. -/
  | un₁ (P : ℕ)
  /-- `P(v₂)`. -/
  | un₂ (P : ℕ)
  /-- `R(v₁, v₂)`. -/
  | bin (R : ℕ)
  /-- `R(v₂, v₁)`. -/
  | binRev (R : ℕ)
  /-- `v₁ = v₂`. -/
  | equal
  /-- Negation. -/
  | neg (φ : Mat)
  /-- Conjunction. -/
  | conj (φ ψ : Mat)
  /-- Disjunction. -/
  | disj (φ ψ : Mat)

/-- The clauses of the source fragment. -/
inductive Clause : Type
  /-- `∀v₁v₂ α`. -/
  | allAll (α : Mat)
  /-- `∀v₁∃v₂ β`. -/
  | allEx (β : Mat)
  /-- `∀v₁(U(v₁) → ∃^{=50%}v₂ γ)`. The guard `U` is the unary predicate `P` for `some P` and
  `⊤₁` for `none`. -/
  | half (U : Option ℕ) (γ : Mat)

/-- A sentence of the source fragment: the conjunction of a list of clauses. -/
abbrev Sent : Type := List Clause

/-- A structure for the source fragment: unary predicates `un P` and binary predicates `bi R`. -/
structure Struc (A : Type) where
  /-- The unary predicates. -/
  un : ℕ → A → Prop
  /-- The binary predicates. -/
  bi : ℕ → A → A → Prop

variable {A : Type}

/-- The value of a matrix at `(v₁, v₂) = (a, b)`. -/
def Mat.eval (M : Struc A) : Mat → A → A → Prop
  | .tru, _, _ => True
  | .un₁ P, a, _ => M.un P a
  | .un₂ P, _, b => M.un P b
  | .bin R, a, b => M.bi R a b
  | .binRev R, a, b => M.bi R b a
  | .equal, a, b => a = b
  | .neg φ, a, b => ¬ Mat.eval M φ a b
  | .conj φ ψ, a, b => Mat.eval M φ a b ∧ Mat.eval M ψ a b
  | .disj φ ψ, a, b => Mat.eval M φ a b ∨ Mat.eval M ψ a b

/-- The guard `U(v₁)` at `a`. -/
def guardHolds (M : Struc A) : Option ℕ → A → Prop
  | none, _ => True
  | some P, a => M.un P a

/-- Satisfaction of a clause in a finite structure. `∃^{=50%}v₂ γ` holds at `a` iff exactly half
of the domain satisfies `γ(a, ·)`. -/
def Clause.Holds (M : Struc A) : Clause → Prop
  | .allAll α => ∀ a b, α.eval M a b
  | .allEx β => ∀ a, ∃ b, β.eval M a b
  | .half U γ => ∀ a, guardHolds M U a → 2 * Nat.card {b // γ.eval M a b} = Nat.card A

/-- Satisfaction of a sentence in a finite structure: all its clauses hold. -/
def Sent.Holds (M : Struc A) (φ : Sent) : Prop := ∀ C ∈ φ, Clause.Holds M C

/-- Finite satisfiability of a sentence of the source fragment. -/
def Sent.FinSat (φ : Sent) : Prop :=
  ∃ (A : Type) (_ : Nonempty A) (_ : Finite A) (M : Struc A), Sent.Holds M φ

/-- The size of a matrix: atoms, `⊤` and connectives count one each. -/
def Mat.size : Mat → ℕ
  | .tru => 1
  | .un₁ _ => 1
  | .un₂ _ => 1
  | .bin _ => 1
  | .binRev _ => 1
  | .equal => 1
  | .neg φ => φ.size + 1
  | .conj φ ψ => φ.size + ψ.size + 1
  | .disj φ ψ => φ.size + ψ.size + 1

/-- The size of a clause: its matrix and two quantifiers, and for a half clause also the guard and
the implication. -/
def Clause.size : Clause → ℕ
  | .allAll α => α.size + 2
  | .allEx β => β.size + 2
  | .half _ γ => γ.size + 4

/-- The size of a sentence: the sum of the sizes of its clauses. -/
def Sent.size (φ : Sent) : ℕ := (φ.map Clause.size).sum

/-- The unary predicates of the unary atoms of a matrix, one entry per occurrence. -/
def Mat.unaries : Mat → List ℕ
  | .tru => []
  | .un₁ P => [P]
  | .un₂ P => [P]
  | .bin _ => []
  | .binRev _ => []
  | .equal => []
  | .neg φ => φ.unaries
  | .conj φ ψ => φ.unaries ++ ψ.unaries
  | .disj φ ψ => φ.unaries ++ ψ.unaries

/-- The unary predicates of the unary atoms of a clause, the guard included. -/
def Clause.unaries : Clause → List ℕ
  | .allAll α => α.unaries
  | .allEx β => β.unaries
  | .half U γ => U.toList ++ γ.unaries

/-! ## The target vocabulary and the translation -/

/-- The relation symbols of the target vocabulary. -/
inductive TSym : Type
  /-- The unary predicate `P` of the source. -/
  | un (P : ℕ)
  /-- The binary predicate `R` of the source. -/
  | bi (R : ℕ)
  /-- The right lift `P⁺` of the unary `P`; binary. -/
  | lift (P : ℕ)
  /-- The ternary `B` of Lemma `alg:lem:bijections` for the half clause with guard `U` and
  matrix `γ`. -/
  | bij (U : Option ℕ) (γ : Mat)
  /-- Its right lift `B⁺`; quaternary. -/
  | bijL (U : Option ℕ) (γ : Mat)
  /-- The right lift `(sB)⁺` of `sB`; quaternary. -/
  | bijR (U : Option ℕ) (γ : Mat)

/-- The arities of the target symbols. -/
def TSym.arity : TSym → ℕ
  | .un _ => 1
  | .bi _ => 2
  | .lift _ => 2
  | .bij _ _ => 3
  | .bijL _ _ => 4
  | .bijR _ _ => 4

/-- The target vocabulary. -/
abbrev voc : Vocab where
  Sym := TSym
  arity := TSym.arity

/-- Every predicate of the target vocabulary has arity at most four. -/
theorem voc_arity_le (c : voc.Sym) : voc.arity c ≤ 4 := by
  show TSym.arity c ≤ 4
  cases c <;> simp [TSym.arity]

/-- The source unary predicate `P`. -/
def uT (P : ℕ) : Term voc := atom (TSym.un P)

/-- The source binary predicate `R`. -/
def bT (R : ℕ) : Term voc := atom (TSym.bi R)

/-- The right lift `P⁺` of `P`. -/
def liftT (P : ℕ) : Term voc := atom (TSym.lift P)

/-- `⊤₂`. -/
def top₂ : Term voc := top (bT 0)

/-- `⊤₁`. -/
def top₁ : Term voc := top (uT 0)

/-- `⊤₀`, the empty conjunction. -/
def top₀ : Term voc := top (proj (uT 0))

/-- The unary lift `U₂ = sU⁺`: `U₂(a, b) ↔ U(b)`. -/
def lift₂ (P : ℕ) : Term voc := swap (liftT P)

/-- The translation `T_η` of a matrix into a binary term. -/
def tr : Mat → Term voc
  | .tru => top₂
  | .un₁ P => swap (lift₂ P)
  | .un₂ P => lift₂ P
  | .bin R => bT R
  | .binRev R => swap (bT R)
  | .equal => eq top₂
  | .neg φ => neg (tr φ)
  | .conj φ ψ => inter (tr φ) (tr ψ)
  | .disj φ ψ => union (tr φ) (tr ψ)

/-- The translation of the guard `U(v₁)`: `sU₂`, or `⊤₂` for `U = ⊤₁`. -/
def guardT : Option ℕ → Term voc
  | none => top₂
  | some P => swap (lift₂ P)

/-- The defining equations `∃P⁺ = P = ∀P⁺` of the lift of `P`. -/
def liftEq (P : ℕ) : Term voc := liftEqs (uT P) (liftT P)

/-- The conjunction of nullary terms with `∩`, ending with `⊤₀`. -/
def conjAll : List (Term voc) → Term voc
  | [] => top₀
  | T :: Ts => inter T (conjAll Ts)

/-- The half test: the sentence of Lemma `alg:lem:bijections` for `T_{U(v₁) ∧ γ}` and
`T_{U(v₁) ∧ ¬γ}`. -/
def halfT (U : Option ℕ) (γ : Mat) : Term voc :=
  bijSent (inter (guardT U) (tr γ)) (inter (guardT U) (neg (tr γ)))
    (TSym.bij U γ) (TSym.bijL U γ) (TSym.bijR U γ)

/-- The translation of a clause without its lift equations: `T_α = ⊤₂`, `∃T_β = ⊤₁`, or the half
test. -/
def Clause.core : Clause → Term voc
  | .allAll α => eqn (tr α) top₂
  | .allEx β => eqn (proj (tr β)) top₁
  | .half U γ => halfT U γ

/-- The translation of a clause, with the lift equations of its unary atoms. -/
def Clause.term (C : Clause) : Term voc := conjAll (C.core :: C.unaries.map liftEq)

/-- **The reduction of Theorem `alg:thm:main`.** -/
def red (φ : Sent) : Term voc := conjAll (φ.map Clause.term)

/-! ## Arities -/

theorem arity_top₂ : top₂.arity = 2 := arity_top _

theorem arity_top₁ : top₁.arity = 1 := arity_top _

theorem arity_top₀ : top₀.arity = 0 := arity_top _

theorem arity_tr (η : Mat) : (tr η).arity = 2 := by
  induction η with
  | tru => exact arity_top₂
  | un₁ P => rfl
  | un₂ P => rfl
  | bin R => rfl
  | binRev R => rfl
  | equal => exact arity_top₂
  | neg φ ih => exact ih
  | conj φ ψ ihφ ihψ => exact (arity_inter_of_eq (ihφ.trans ihψ.symm)).trans ihφ
  | disj φ ψ ihφ ihψ => exact (arity_union (ihφ.trans ihψ.symm)).trans ihφ

theorem arity_guardT (U : Option ℕ) : (guardT U).arity = 2 := by
  cases U with
  | none => exact arity_top₂
  | some P => rfl

theorem arity_rowPosT (U : Option ℕ) (γ : Mat) : (inter (guardT U) (tr γ)).arity = 2 :=
  (arity_inter_of_eq ((arity_guardT U).trans (arity_tr γ).symm)).trans (arity_guardT U)

theorem arity_rowNegT (U : Option ℕ) (γ : Mat) :
    (inter (guardT U) (neg (tr γ))).arity = 2 :=
  (arity_inter_of_eq (T := neg (tr γ)) ((arity_guardT U).trans (arity_tr γ).symm)).trans
    (arity_guardT U)

theorem arity_core (C : Clause) : C.core.arity = 0 := by
  cases C with
  | allAll α => exact arity_eqn _ _
  | allEx β => exact arity_eqn _ _
  | half U γ => exact arity_bijSent _ _ _ _ _

theorem arity_conjAll : ∀ Ts : List (Term voc), (∀ T ∈ Ts, T.arity = 0) → (conjAll Ts).arity = 0
  | [], _ => arity_top₀
  | T :: _, h => arity_inter_of_zero (h T (by simp))

theorem arity_term (C : Clause) : C.term.arity = 0 :=
  arity_inter_of_zero (arity_core C)

/-- `red φ` is a sentence: a nullary term. -/
theorem red_arity (φ : Sent) : (red φ).arity = 0 :=
  arity_conjAll _ (by simp [arity_term])

/-! ## Semantics of the translation -/

/-- The source structure of an interpretation of `voc`: its symbols `un P` and `bi R`. An
interpretation `J` of `voc` is an expansion of a source structure `M` iff `toStruc J = M`. -/
def toStruc (I : voc.Interp A) : Struc A where
  un P a := Holds I (uT P) [a]
  bi R a b := Holds I (bT R) [a, b]

/-- In `I`, the symbol `P⁺` is the right lift of the unary `P`. -/
def LiftOK (I : voc.Interp A) (P : ℕ) : Prop :=
  ∀ a b, Holds I (liftT P) [a, b] ↔ Holds I (uT P) [a]

theorem holds_liftEq {I : voc.Interp A} {P : ℕ} : Holds I (liftEq P) [] ↔ LiftOK I P := by
  have h1 : (uT P).arity = 1 := rfl
  rw [liftEq, holds_liftEqs (by rw [h1]) rfl, h1, forall_length_one]
  rfl

/-- Under correct lifts, `T_η` denotes the relation defined by `η`. -/
theorem holds_tr {I : voc.Interp A} (η : Mat) (hη : ∀ P ∈ η.unaries, LiftOK I P) (a b : A) :
    Holds I (tr η) [a, b] ↔ η.eval (toStruc I) a b := by
  induction η generalizing a b with
  | tru => exact iff_of_true (holds_top _ rfl) trivial
  | un₁ P =>
    have hP := hη P (by simp [Mat.unaries])
    show Holds I (swap (swap (liftT P))) [a, b] ↔ Holds I (uT P) [a]
    rw [holds_swap_two (T := swap (liftT P)) (le_refl 2),
      holds_swap_two (T := liftT P) (le_refl 2), hP]
  | un₂ P =>
    have hP := hη P (by simp [Mat.unaries])
    show Holds I (swap (liftT P)) [a, b] ↔ Holds I (uT P) [b]
    rw [holds_swap_two (T := liftT P) (le_refl 2), hP]
  | bin R => exact Iff.rfl
  | binRev R => exact holds_swap_two (T := bT R) (le_refl 2)
  | equal =>
    show Holds I (eq top₂) [a, b] ↔ a = b
    rw [holds_eq_two (by rw [arity_top₂])]
    exact and_iff_right (holds_top _ rfl)
  | neg φ ih =>
    show Holds I (neg (tr φ)) [a, b] ↔ ¬ φ.eval (toStruc I) a b
    rw [holds_neg_iff (by rw [arity_tr]; rfl), ih hη]
  | conj φ ψ ihφ ihψ =>
    show Holds I (inter (tr φ) (tr ψ)) [a, b] ↔ φ.eval (toStruc I) a b ∧ ψ.eval (toStruc I) a b
    rw [holds_inter_of_eq ((arity_tr φ).trans (arity_tr ψ).symm),
      ihφ (fun P hP => hη P (List.mem_append_left _ hP)),
      ihψ (fun P hP => hη P (List.mem_append_right _ hP))]
  | disj φ ψ ihφ ihψ =>
    show Holds I (union (tr φ) (tr ψ)) [a, b] ↔ φ.eval (toStruc I) a b ∨ ψ.eval (toStruc I) a b
    rw [holds_union ((arity_tr φ).trans (arity_tr ψ).symm) (by rw [arity_tr]; rfl),
      ihφ (fun P hP => hη P (List.mem_append_left _ hP)),
      ihψ (fun P hP => hη P (List.mem_append_right _ hP))]

theorem holds_guardT {I : voc.Interp A} (U : Option ℕ) (hU : ∀ P ∈ U.toList, LiftOK I P)
    (a b : A) : Holds I (guardT U) [a, b] ↔ guardHolds (toStruc I) U a := by
  cases U with
  | none => exact iff_of_true (holds_top _ rfl) trivial
  | some P =>
    have hP := hU P (by simp)
    show Holds I (swap (swap (liftT P))) [a, b] ↔ Holds I (uT P) [a]
    rw [holds_swap_two (T := swap (liftT P)) (le_refl 2),
      holds_swap_two (T := liftT P) (le_refl 2), hP]

/-- The rows of a half clause: `U(x) ∧ γ(x, y)`. -/
def rowPos (M : Struc A) (U : Option ℕ) (γ : Mat) (x y : A) : Prop :=
  guardHolds M U x ∧ γ.eval M x y

/-- The rows of a half clause: `U(x) ∧ ¬γ(x, y)`. -/
def rowNeg (M : Struc A) (U : Option ℕ) (γ : Mat) (x y : A) : Prop :=
  guardHolds M U x ∧ ¬ γ.eval M x y

theorem holds_rowPosT {I : voc.Interp A} {U : Option ℕ} {γ : Mat}
    (h : ∀ P ∈ U.toList ++ γ.unaries, LiftOK I P) (x y : A) :
    Holds I (inter (guardT U) (tr γ)) [x, y] ↔ rowPos (toStruc I) U γ x y := by
  rw [holds_inter_of_eq ((arity_guardT U).trans (arity_tr γ).symm),
    holds_guardT U (fun P hP => h P (List.mem_append_left _ hP)),
    holds_tr γ (fun P hP => h P (List.mem_append_right _ hP))]
  rfl

theorem holds_rowNegT {I : voc.Interp A} {U : Option ℕ} {γ : Mat}
    (h : ∀ P ∈ U.toList ++ γ.unaries, LiftOK I P) (x y : A) :
    Holds I (inter (guardT U) (neg (tr γ))) [x, y] ↔ rowNeg (toStruc I) U γ x y := by
  rw [holds_inter_of_eq (T := neg (tr γ)) ((arity_guardT U).trans (arity_tr γ).symm),
    holds_guardT U (fun P hP => h P (List.mem_append_left _ hP)),
    holds_neg_iff (by rw [arity_tr]; rfl),
    holds_tr γ (fun P hP => h P (List.mem_append_right _ hP))]
  rfl

/-- The core of `∀v₁v₂ α` expresses it, under correct lifts. -/
theorem holds_core_allAll {I : voc.Interp A} {α : Mat} (h : ∀ P ∈ α.unaries, LiftOK I P) :
    Holds I (Clause.allAll α).core [] ↔ ∀ a b, α.eval (toStruc I) a b := by
  show Holds I (eqn (tr α) top₂) [] ↔ _
  rw [holds_eqn ((arity_tr α).trans arity_top₂.symm), arity_tr, forall_length_two]
  refine forall_congr' fun a => forall_congr' fun b => ?_
  have ht : Holds I top₂ [a, b] := holds_top _ rfl
  rw [holds_tr α h]
  simp only [ht, iff_true]

/-- The core of `∀v₁∃v₂ β` expresses it, under correct lifts. -/
theorem holds_core_allEx {I : voc.Interp A} {β : Mat} (h : ∀ P ∈ β.unaries, LiftOK I P) :
    Holds I (Clause.allEx β).core [] ↔ ∀ a, ∃ b, β.eval (toStruc I) a b := by
  have hp : (proj (tr β)).arity = 1 := by
    show (tr β).arity - 1 = 1
    rw [arity_tr]
  show Holds I (eqn (proj (tr β)) top₁) [] ↔ _
  rw [holds_eqn (hp.trans arity_top₁.symm), hp, forall_length_one]
  refine forall_congr' fun a => ?_
  have ht : Holds I top₁ [a] := holds_top _ rfl
  rw [holds_proj_of_pos (by rw [arity_tr]; omega)]
  simp only [ht, iff_true]
  exact exists_congr fun b => holds_tr β h a b

/-- The half test says, under correct lifts: `B⁺` and `(sB)⁺` are the lifts of `B` and `sB`, and
`B(x, ·, ·)` is the graph of a bijection from `{y | U(x) ∧ γ(x, y)}` onto
`{y | U(x) ∧ ¬γ(x, y)}`. -/
theorem holds_core_half {I : voc.Interp A} {U : Option ℕ} {γ : Mat}
    (h : ∀ P ∈ (Clause.half U γ).unaries, LiftOK I P) :
    Holds I (Clause.half U γ).core [] ↔
      (∀ x y z w, Holds I (atom (TSym.bijL U γ)) [x, y, z, w] ↔
        Holds I (atom (TSym.bij U γ)) [x, y, z]) ∧
      (∀ x y z w, Holds I (atom (TSym.bijR U γ)) [x, y, z, w] ↔
        Holds I (atom (TSym.bij U γ)) [x, z, y]) ∧
      IsBij (rowPos (toStruc I) U γ) (rowNeg (toStruc I) U γ)
        (fun x y z => Holds I (atom (TSym.bij U γ)) [x, y, z]) := by
  show Holds I (halfT U γ) [] ↔ _
  rw [halfT, holds_bijSent_iff (b := TSym.bij U γ) (bp := TSym.bijL U γ) (sbp := TSym.bijR U γ)
    (arity_rowPosT U γ) (arity_rowNegT U γ) rfl rfl rfl]
  simp only [holds_rowPosT h, holds_rowNegT h]

theorem arity_liftEq (P : ℕ) : (liftEq P).arity = 0 := arity_liftEqs _ _

theorem holds_conjAll {I : voc.Interp A} :
    ∀ Ts : List (Term voc), (∀ T ∈ Ts, T.arity = 0) →
      (Holds I (conjAll Ts) [] ↔ ∀ T ∈ Ts, Holds I T [])
  | [], _ => iff_of_true (holds_top _ rfl) (by simp)
  | T :: Ts, h => by
    have hT : T.arity = 0 := h T (by simp)
    have hTs : ∀ T' ∈ Ts, T'.arity = 0 := fun T' hT' => h T' (by simp [hT'])
    rw [conjAll, holds_inter_nil hT (arity_conjAll Ts hTs), holds_conjAll Ts hTs]
    simp

theorem holds_term {I : voc.Interp A} (C : Clause) :
    Holds I C.term [] ↔ Holds I C.core [] ∧ ∀ P ∈ C.unaries, LiftOK I P := by
  have hz : ∀ T ∈ C.core :: C.unaries.map liftEq, T.arity = 0 := by
    intro T hT
    simp only [List.mem_cons, List.mem_map] at hT
    rcases hT with rfl | ⟨P, -, rfl⟩
    · exact arity_core C
    · exact arity_liftEq P
  rw [Clause.term, holds_conjAll _ hz]
  simp [holds_liftEq]

theorem holds_red {I : voc.Interp A} (φ : Sent) :
    Holds I (red φ) [] ↔ ∀ C ∈ φ, Holds I C.core [] ∧ ∀ P ∈ C.unaries, LiftOK I P := by
  rw [red, holds_conjAll _ (by simp [arity_term])]
  simp [holds_term]

/-! ## The expansion of a source structure -/

/-- The expansion of a source structure `M`: the lifts `P⁺(a, b) ↔ P(a)`, and for every half
clause a bijection graph `B` between the rows `U(x) ∧ γ(x, ·)` and `U(x) ∧ ¬γ(x, ·)` (empty if
the rows are not equinumerous), with its lifts. -/
def expandF (M : Struc A) : TSym → List A → Prop
  | .un P, l => ∃ a, l = [a] ∧ M.un P a
  | .bi R, l => ∃ a b, l = [a, b] ∧ M.bi R a b
  | .lift P, l => ∃ a b, l = [a, b] ∧ M.un P a
  | .bij U γ, l => ∃ x y z, l = [x, y, z] ∧ bijRel (rowPos M U γ) (rowNeg M U γ) x y z
  | .bijL U γ, l => ∃ x y z w, l = [x, y, z, w] ∧ bijRel (rowPos M U γ) (rowNeg M U γ) x y z
  | .bijR U γ, l => ∃ x y z w, l = [x, y, z, w] ∧ bijRel (rowPos M U γ) (rowNeg M U γ) x z y

/-- The expansion of a source structure, as an interpretation of `voc`. -/
def expand (M : Struc A) : voc.Interp A := ofListPred (τ := voc) (expandF M)

theorem toStruc_expand (M : Struc A) : toStruc (expand M) = M := by
  obtain ⟨un, bi⟩ := M
  show Struc.mk _ _ = Struc.mk un bi
  congr 1
  · funext P a
    apply propext
    rw [uT, expand, holds_ofListPred]
    simp [expandF, TSym.arity]
  · funext R a b
    apply propext
    rw [bT, expand, holds_ofListPred]
    simp [expandF, TSym.arity]

theorem liftOK_expand (M : Struc A) (P : ℕ) : LiftOK (expand M) P := by
  intro a b
  rw [liftT, uT, expand, holds_ofListPred, holds_ofListPred]
  simp [expandF, TSym.arity]

theorem holds_expand_bij (M : Struc A) (U : Option ℕ) (γ : Mat) (x y z : A) :
    Holds (expand M) (atom (TSym.bij U γ)) [x, y, z] ↔
      bijRel (rowPos M U γ) (rowNeg M U γ) x y z := by
  rw [expand, holds_ofListPred]
  simp [expandF, TSym.arity]

theorem holds_expand_bijL (M : Struc A) (U : Option ℕ) (γ : Mat) (x y z w : A) :
    Holds (expand M) (atom (TSym.bijL U γ)) [x, y, z, w] ↔
      bijRel (rowPos M U γ) (rowNeg M U γ) x y z := by
  rw [expand, holds_ofListPred]
  simp [expandF, TSym.arity]

theorem holds_expand_bijR (M : Struc A) (U : Option ℕ) (γ : Mat) (x y z w : A) :
    Holds (expand M) (atom (TSym.bijR U γ)) [x, y, z, w] ↔
      bijRel (rowPos M U γ) (rowNeg M U γ) x z y := by
  rw [expand, holds_ofListPred]
  simp [expandF, TSym.arity]

/-! ## Counting -/

/-- In a finite domain, `{b | p b}` and `{b | ¬p b}` are equinumerous iff `p` holds of exactly
half of the elements. -/
theorem nonempty_equiv_compl_iff [Finite A] (p : A → Prop) :
    Nonempty ({b // p b} ≃ {b // ¬ p b}) ↔ 2 * Nat.card {b // p b} = Nat.card A := by
  classical
  have hsum : Nat.card {b // p b} + Nat.card {b // ¬ p b} = Nat.card A := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl p)]
  rw [← Finite.card_eq]
  omega

/-- The rows of a half clause are equinumerous for every `x` iff the half clause holds. -/
theorem rows_iff [Finite A] (M : Struc A) (U : Option ℕ) (γ : Mat) :
    (∀ x, Nonempty ({y // rowPos M U γ x y} ≃ {y // rowNeg M U γ x y})) ↔
      Clause.Holds M (Clause.half U γ) := by
  refine forall_congr' fun x => ?_
  by_cases hg : guardHolds M U x
  · have e1 : {y // rowPos M U γ x y} ≃ {y // γ.eval M x y} :=
      Equiv.subtypeEquivRight fun y => and_iff_right hg
    have e2 : {y // rowNeg M U γ x y} ≃ {y // ¬ γ.eval M x y} :=
      Equiv.subtypeEquivRight fun y => and_iff_right hg
    rw [← nonempty_equiv_compl_iff]
    constructor
    · rintro ⟨e⟩ _
      exact ⟨(e1.symm.trans e).trans e2⟩
    · intro h
      obtain ⟨e⟩ := h hg
      exact ⟨(e1.trans e).trans e2.symm⟩
  · refine iff_of_true ⟨?_⟩ (fun h => absurd h hg)
    exact
      { toFun := fun y => absurd (y.2 : guardHolds M U x ∧ _).1 hg
        invFun := fun y => absurd (y.2 : guardHolds M U x ∧ _).1 hg
        left_inv := fun y => absurd (y.2 : guardHolds M U x ∧ _).1 hg
        right_inv := fun y => absurd (y.2 : guardHolds M U x ∧ _).1 hg }

/-! ## Correctness -/

/-- **Theorem `alg:thm:main`, correctness of the reduction.** A finite structure `M` satisfies the
source sentence `φ` iff some expansion of `M` to `voc` (an interpretation `J` on the same domain
with `toStruc J = M`) satisfies `red φ`. -/
theorem red_correct [Finite A] (M : Struc A) (φ : Sent) :
    Sent.Holds M φ ↔ ∃ J : voc.Interp A, toStruc J = M ∧ Holds J (red φ) [] := by
  constructor
  · intro hφ
    refine ⟨expand M, toStruc_expand M, ?_⟩
    rw [holds_red]
    intro C hC
    have hl : ∀ P, LiftOK (expand M) P := liftOK_expand M
    refine ⟨?_, fun P _ => hl P⟩
    have hCM := hφ C hC
    cases C with
    | allAll α =>
      rw [holds_core_allAll (fun P _ => hl P), toStruc_expand]
      exact hCM
    | allEx β =>
      rw [holds_core_allEx (fun P _ => hl P), toStruc_expand]
      exact hCM
    | half U γ =>
      rw [holds_core_half (fun P _ => hl P), toStruc_expand]
      refine ⟨fun x y z w => by rw [holds_expand_bijL, holds_expand_bij],
        fun x y z w => by rw [holds_expand_bijR, holds_expand_bij], ?_⟩
      simp only [holds_expand_bij]
      exact isBij_bijRel ((rows_iff M U γ).mpr hCM)
  · rintro ⟨J, rfl, hJ⟩
    rw [holds_red] at hJ
    intro C hC
    obtain ⟨hcore, hlift⟩ := hJ C hC
    cases C with
    | allAll α => exact (holds_core_allAll hlift).mp hcore
    | allEx β => exact (holds_core_allEx hlift).mp hcore
    | half U γ =>
      have hbij := ((holds_core_half hlift).mp hcore).2.2
      exact (rows_iff (toStruc J) U γ).mp ((exists_isBij_iff _ _).mp ⟨_, hbij⟩)

/-- **Theorem `alg:thm:main`, finite satisfiability is preserved in both directions.** -/
theorem red_finSat (φ : Sent) : FinSat (red φ) ↔ Sent.FinSat φ := by
  constructor
  · rintro ⟨A, hA, hfin, I, l, h⟩
    have hl : l = [] := List.length_eq_zero_iff.mp ((holds_length _ h).trans (red_arity φ))
    subst hl
    exact ⟨A, hA, hfin, toStruc I, (red_correct (toStruc I) φ).mpr ⟨I, rfl, h⟩⟩
  · rintro ⟨A, hA, hfin, M, hM⟩
    obtain ⟨J, -, hJ⟩ := (red_correct M φ).mp hM
    exact ⟨A, hA, hfin, J, [], hJ⟩

/-! ## The fragment -/

theorem uses_tr (η : Mat) : (tr η).Uses algOps := by
  induction η with
  | tru => exact uses_top trivial
  | un₁ P => exact ⟨algOps_s, algOps_s, trivial⟩
  | un₂ P => exact ⟨algOps_s, trivial⟩
  | bin R => trivial
  | binRev R => exact ⟨algOps_s, trivial⟩
  | equal => exact ⟨algOps_E, uses_top trivial⟩
  | neg φ ih => exact ⟨algOps_neg, ih⟩
  | conj φ ψ ihφ ihψ => exact ⟨algOps_inter, ihφ, ihψ⟩
  | disj φ ψ ihφ ihψ => exact uses_union algOps_neg algOps_inter ihφ ihψ

theorem uses_guardT (U : Option ℕ) : (guardT U).Uses algOps := by
  cases U with
  | none => exact uses_top trivial
  | some P => exact ⟨algOps_s, algOps_s, trivial⟩

theorem uses_core (C : Clause) : C.core.Uses algOps := by
  cases C with
  | allAll α => exact uses_eqn' (uses_tr α) (uses_top trivial)
  | allEx β => exact uses_eqn' ⟨algOps_ex, uses_tr β⟩ (uses_top trivial)
  | half U γ =>
    exact uses_bijSent (R := inter (guardT U) (tr γ)) (S := inter (guardT U) (neg (tr γ)))
      ⟨algOps_inter, uses_guardT U, uses_tr γ⟩ ⟨algOps_inter, uses_guardT U, algOps_neg, uses_tr γ⟩
      _ _ _

theorem uses_conjAll : ∀ Ts : List (Term voc), (∀ T ∈ Ts, T.Uses algOps) →
    (conjAll Ts).Uses algOps
  | [], _ => uses_top (X := proj (uT 0)) ⟨algOps_ex, trivial⟩
  | T :: Ts, h => ⟨algOps_inter, h T (by simp), uses_conjAll Ts fun T' hT' => h T' (by simp [hT'])⟩

/-- **Theorem `alg:thm:main`: the reduction produces sentences of `GRA(s, E, ¬, C, ∩, ∃)`.** -/
theorem red_uses (φ : Sent) : (red φ).Uses algOps := by
  refine uses_conjAll _ ?_
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  intro C _
  refine uses_conjAll _ ?_
  simp only [List.mem_cons, List.mem_map]
  rintro T (rfl | ⟨P, -, rfl⟩)
  · exact uses_core C
  · exact uses_liftEqs trivial trivial

/-- **Theorem `alg:thm:main`: maximum predicate arity four.** Every predicate occurring in
`red φ` has arity at most four. -/
theorem red_symsIn_arity_le (φ : Sent) : SymsIn (fun c => voc.arity c ≤ 4) (red φ) :=
  symsIn_of_forall voc_arity_le _

/-! ## Size -/

theorem size_tr (η : Mat) : (tr η).size ≤ 8 * η.size := by
  induction η with
  | tru => simp [tr, top₂, size_top, bT, size, Mat.size]
  | un₁ P => simp [tr, lift₂, liftT, size, Mat.size]
  | un₂ P => simp [tr, lift₂, liftT, size, Mat.size]
  | bin R => simp [tr, bT, size, Mat.size]
  | binRev R => simp [tr, bT, size, Mat.size]
  | equal => simp [tr, top₂, size_top, bT, size, Mat.size]
  | neg φ ih =>
    simp only [tr, size, Mat.size]
    omega
  | conj φ ψ ihφ ihψ =>
    simp only [tr, size, Mat.size]
    omega
  | disj φ ψ ihφ ihψ =>
    simp only [tr, size_union, Mat.size]
    omega

theorem length_unaries_le (η : Mat) : η.unaries.length ≤ η.size := by
  induction η with
  | neg φ ih =>
    simp only [Mat.unaries, Mat.size]
    omega
  | conj φ ψ ihφ ihψ =>
    simp only [Mat.unaries, Mat.size, List.length_append]
    omega
  | disj φ ψ ihφ ihψ =>
    simp only [Mat.unaries, Mat.size, List.length_append]
    omega
  | _ => simp [Mat.unaries, Mat.size]

theorem size_guardT (U : Option ℕ) : (guardT U).size ≤ 7 := by
  cases U with
  | none => simp [guardT, top₂, size_top, bT, size]
  | some P => simp [guardT, lift₂, liftT, size]

theorem size_liftEq (P : ℕ) : (liftEq P).size = 39 := by
  rw [liftEq, size_liftEqs]
  rfl

theorem size_conjAll : ∀ Ts : List (Term voc),
    (conjAll Ts).size = (Ts.map fun T => T.size + 1).sum + 9
  | [] => by simp [conjAll, top₀, size_top, uT, size]
  | T :: Ts => by
    rw [conjAll, size, size_conjAll Ts, List.map_cons, List.sum_cons]
    omega

theorem size_lifts : ∀ L : List ℕ, ((L.map liftEq).map fun T => T.size + 1).sum = 40 * L.length
  | [] => rfl
  | P :: L => by
    rw [List.map_cons, List.map_cons, List.sum_cons, size_lifts L, size_liftEq, List.length_cons]
    omega

theorem size_term_le (C : Clause) : C.term.size + 1 ≤ 100 * C.size := by
  rw [Clause.term, size_conjAll, List.map_cons, List.sum_cons, size_lifts]
  cases C with
  | allAll α =>
    have h1 := size_tr α
    have h2 := length_unaries_le α
    simp only [Clause.core, Clause.unaries, Clause.size, size_eqn, arity_tr, top₂, size_top, bT,
      size] at h2 ⊢
    omega
  | allEx β =>
    have h1 := size_tr β
    have h2 := length_unaries_le β
    have hp : (proj (tr β)).arity = 1 := by
      show (tr β).arity - 1 = 1
      rw [arity_tr]
    simp only [Clause.core, Clause.unaries, Clause.size, size_eqn, hp, top₁, size_top, uT,
      size] at h2 ⊢
    omega
  | half U γ =>
    have h1 := size_tr γ
    have h2 := length_unaries_le γ
    have h3 := size_guardT U
    have h4 : U.toList.length ≤ 1 := by cases U <;> simp
    simp only [Clause.core, Clause.unaries, Clause.size, halfT, List.length_append] at h2 ⊢
    rw [size_bijSent (τ := voc) (b := TSym.bij U γ) (bp := TSym.bijL U γ) (sbp := TSym.bijR U γ)
      (inter (guardT U) (tr γ)) (inter (guardT U) (neg (tr γ))) rfl rfl rfl]
    simp only [size]
    omega

/-- **Theorem `alg:thm:main`: the size of the reduction is linear.** -/
theorem red_size (φ : Sent) : (red φ).size ≤ 100 * Sent.size φ + 9 := by
  induction φ with
  | nil => simp [red, conjAll, top₀, size_top, uT, size, Sent.size]
  | cons C φ ih =>
    have h := size_term_le C
    simp only [red, List.map_cons, conjAll, size, Sent.size, List.sum_cons] at ih ⊢
    omega

end AlgFinite

end OpenProblems
