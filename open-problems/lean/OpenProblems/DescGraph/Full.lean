import OpenProblems.DescGraph.Circuit

/-!
# 014: the size measure of the manuscripts

The other files of this directory measure formulas of negation normal form (`Fml` of
`OpenProblems.FO.Basic`) with unit cost for each literal, binary connective and quantifier.
*Description complexity beyond graphs* cites this measure from earlier work and remarks, before
Theorem `new:polycomp`, that one may instead charge every variable and predicate occurrence as a
unit symbol, the two measures agreeing up to constant factors after pushing negations to atoms.
*Graph description complexity* counts atoms, connectives and quantifiers at unit cost. Neither
manuscript lists its connectives; here they are `¬`, `∧`, `∨` and `→`. This file relates the
measures.

`FFml τ` is first-order logic with the atoms `R(x̄)` and `x = y`, the connectives `¬`, `∧`, `∨`,
`→` and the quantifiers `∃`, `∀`; each atom, connective and quantifier has size one.

* `nnf`: pushing negations inward gives an equivalent formula of negation normal form with the
  same free variables and at most the same size (`holds_nnf`, `free_nnf`, `size_nnf_le`).
* `embed`: a formula of negation normal form is a formula of `FFml` once `¬` is written in front
  of the negated atoms; this at most doubles the size (`holds_embed`, `free_embed`,
  `size_embed_le`).

Write `fdescAll`, `fdescCard`, `fdescGraph` for the description complexities measured in `FFml`.
For structures on `Fin n` (`n ≥ 1` for the last two),
`descAll ≤ fdescAll ≤ 2 descAll`, `descCard ≤ fdescCard ≤ 2 descCard` and
`descGraph ≤ fdescGraph ≤ 2 descGraph` (`fdescAll_sandwich`, `fdescCard_sandwich`,
`fdescGraph_sandwich`). So every lower bound of this directory holds unchanged in the measure of
the manuscripts, and every upper bound holds with its constant doubled. The main statements are
restated in that measure: `polycomp_upper_full`, `polycomp_max_full`, `polycomp_avg_labeled_full`,
`polycomp_avg_classes_full`, `polycomp_biased_full`, `graph_upper_full`,
`graph_almost_all_labeled_full`, `graph_almost_all_unlabeled_full`, `circuit_upper_full` and
`circuit_lower_family_full`.

If a biconditional `↔` of size one were also allowed, pushing negations inward could increase the
size exponentially, so the lower bounds would not follow from those for negation normal form by
this translation. Lower bounds for such a syntax are not formalized here; the counting argument of
`Count.lean` would have to be repeated for it.

For the symbol count of *Description complexity beyond graphs* (`symSize`: every predicate
symbol, variable occurrence, negation sign, connective and quantifier counts one) and all arities
at most `r ≥ 2`,
`size ≤ symSize ≤ (r + 2) size` (`size_le_symSize`, `symSize_le`), hence
`descAll ≤ symDescAll ≤ (r + 2) descAll` and the same among the structures on `Fin n`
(`symDescAll_sandwich`, `symDescCard_sandwich`).
-/

universe u

namespace OpenProblems

open Dissertation FO

namespace DescGraph

variable {τ : Vocab}

/-- First-order formulas with negation: atoms `R(x̄)` and `x = y`, `¬`, `∧`, `∨`, `→`, `∃`, `∀`. -/
inductive FFml (τ : Vocab) : Type
  | rel (R : τ.Sym) (xs : Fin (τ.arity R) → ℕ)
  | eq (x y : ℕ)
  | not (φ : FFml τ)
  | and (φ ψ : FFml τ)
  | or (φ ψ : FFml τ)
  | imp (φ ψ : FFml τ)
  | ex (x : ℕ) (φ : FFml τ)
  | all (x : ℕ) (φ : FFml τ)

namespace FFml

/-- Size: every atom, connective and quantifier counts one. -/
def size : FFml τ → ℕ
  | rel _ _ => 1
  | eq _ _ => 1
  | not φ => φ.size + 1
  | and φ ψ => φ.size + ψ.size + 1
  | or φ ψ => φ.size + ψ.size + 1
  | imp φ ψ => φ.size + ψ.size + 1
  | ex _ φ => φ.size + 1
  | all _ φ => φ.size + 1

/-- `z` occurs free. -/
def Free : FFml τ → ℕ → Prop
  | rel _ xs, z => ∃ i, xs i = z
  | eq x y, z => x = z ∨ y = z
  | not φ, z => φ.Free z
  | and φ ψ, z => φ.Free z ∨ ψ.Free z
  | or φ ψ, z => φ.Free z ∨ ψ.Free z
  | imp φ ψ, z => φ.Free z ∨ ψ.Free z
  | ex x φ, z => z ≠ x ∧ φ.Free z
  | all x φ, z => z ≠ x ∧ φ.Free z

/-- No variable occurs free. -/
def IsSentence (φ : FFml τ) : Prop := ∀ z, ¬ φ.Free z

/-- Satisfaction under an assignment. -/
def Holds {A : Type u} (I : τ.Interp A) : FFml τ → (ℕ → A) → Prop
  | rel R xs, s => I R (s ∘ xs)
  | eq x y, s => s x = s y
  | not φ, s => ¬ φ.Holds I s
  | and φ ψ, s => φ.Holds I s ∧ ψ.Holds I s
  | or φ ψ, s => φ.Holds I s ∨ ψ.Holds I s
  | imp φ ψ, s => φ.Holds I s → ψ.Holds I s
  | ex x φ, s => ∃ a, φ.Holds I (Function.update s x a)
  | all x φ, s => ∀ a, φ.Holds I (Function.update s x a)

/-- Truth under every assignment. -/
def Models {A : Type u} (I : τ.Interp A) (φ : FFml τ) : Prop := ∀ s : ℕ → A, φ.Holds I s

/-- `φ` defines `(A, I)` up to isomorphism among all structures with a non-empty domain. -/
def DefinesAmongAll (φ : FFml τ) {A : Type} (I : τ.Interp A) : Prop :=
  φ.IsSentence ∧ ∀ (B : Type) (_ : Nonempty B) (J : τ.Interp B), Models J φ ↔ Nonempty (Iso J I)

/-- `φ` defines `(A, I)` up to isomorphism among the structures on `Fin n`. -/
def DefinesAmongCard (φ : FFml τ) (n : ℕ) {A : Type} (I : τ.Interp A) : Prop :=
  φ.IsSentence ∧ ∀ J : τ.Interp (Fin n), Models J φ ↔ Nonempty (Iso J I)

/-- `φ` defines `G` up to isomorphism among the simple graphs on `Fin n`. -/
def DefinesAmongGraphs (φ : FFml graphVoc) (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  φ.IsSentence ∧ ∀ H : SimpleGraph (Fin n), Models (gInterp H) φ ↔ Nonempty (H ≃g G)

/-! ### Negation normal form -/

/-- `nnf true φ` is the negation normal form of `φ` and `nnf false φ` that of `¬φ`. -/
def nnf : Bool → FFml τ → Fml τ
  | true, rel R xs => .rel R xs
  | false, rel R xs => .nrel R xs
  | true, eq x y => .eq x y
  | false, eq x y => .neq x y
  | b, not φ => nnf (!b) φ
  | true, and φ ψ => .and (nnf true φ) (nnf true ψ)
  | false, and φ ψ => .or (nnf false φ) (nnf false ψ)
  | true, or φ ψ => .or (nnf true φ) (nnf true ψ)
  | false, or φ ψ => .and (nnf false φ) (nnf false ψ)
  | true, imp φ ψ => .or (nnf false φ) (nnf true ψ)
  | false, imp φ ψ => .and (nnf true φ) (nnf false ψ)
  | true, ex x φ => .ex x (nnf true φ)
  | false, ex x φ => .all x (nnf false φ)
  | true, all x φ => .all x (nnf true φ)
  | false, all x φ => .ex x (nnf false φ)

theorem holds_nnf {A : Type u} (I : τ.Interp A) (φ : FFml τ) :
    ∀ s : ℕ → A, ((nnf true φ).Holds I s ↔ φ.Holds I s) ∧
      ((nnf false φ).Holds I s ↔ ¬ φ.Holds I s) := by
  induction φ with
  | rel R xs => intro s; simp [nnf, Holds, Fml.Holds]
  | eq x y => intro s; simp [nnf, Holds, Fml.Holds]
  | not φ ih =>
    intro s
    have h := ih s
    simp only [nnf, Holds, Bool.not_true, Bool.not_false]
    exact ⟨h.2, by rw [h.1, not_not]⟩
  | and φ ψ ih1 ih2 =>
    intro s
    have h1 := ih1 s
    have h2 := ih2 s
    constructor
    · simp only [nnf, Holds, Fml.Holds, h1.1, h2.1]
    · simp only [nnf, Holds, Fml.Holds, h1.2, h2.2]
      tauto
  | or φ ψ ih1 ih2 =>
    intro s
    have h1 := ih1 s
    have h2 := ih2 s
    constructor
    · simp only [nnf, Holds, Fml.Holds, h1.1, h2.1]
    · simp only [nnf, Holds, Fml.Holds, h1.2, h2.2]
      tauto
  | imp φ ψ ih1 ih2 =>
    intro s
    have h1 := ih1 s
    have h2 := ih2 s
    simp only [nnf, Holds, Fml.Holds, h1.1, h1.2, h2.1, h2.2]
    exact ⟨by tauto, by tauto⟩
  | ex x φ ih =>
    intro s
    simp only [nnf, Holds, Fml.Holds]
    exact ⟨exists_congr fun a => (ih _).1,
      by rw [not_exists]; exact forall_congr' fun a => (ih _).2⟩
  | all x φ ih =>
    intro s
    simp only [nnf, Holds, Fml.Holds]
    exact ⟨forall_congr' fun a => (ih _).1,
      by rw [not_forall]; exact exists_congr fun a => (ih _).2⟩

theorem size_nnf_le (φ : FFml τ) : ∀ b : Bool, (nnf b φ).size ≤ φ.size := by
  induction φ with
  | rel R xs => intro b; cases b <;> simp [nnf, size, Fml.size]
  | eq x y => intro b; cases b <;> simp [nnf, size, Fml.size]
  | not φ ih => intro b; have := ih (!b); simp only [nnf, size]; omega
  | and φ ψ ih1 ih2 =>
    intro b
    have := ih1 true; have := ih1 false; have := ih2 true; have := ih2 false
    cases b <;> simp only [nnf, size, Fml.size] <;> omega
  | or φ ψ ih1 ih2 =>
    intro b
    have := ih1 true; have := ih1 false; have := ih2 true; have := ih2 false
    cases b <;> simp only [nnf, size, Fml.size] <;> omega
  | imp φ ψ ih1 ih2 =>
    intro b
    have := ih1 true; have := ih1 false; have := ih2 true; have := ih2 false
    cases b <;> simp only [nnf, size, Fml.size] <;> omega
  | ex x φ ih =>
    intro b
    have := ih true; have := ih false
    cases b <;> simp only [nnf, size, Fml.size] <;> omega
  | all x φ ih =>
    intro b
    have := ih true; have := ih false
    cases b <;> simp only [nnf, size, Fml.size] <;> omega

theorem free_nnf (φ : FFml τ) (z : ℕ) : ∀ b : Bool, (nnf b φ).Free z ↔ φ.Free z := by
  induction φ with
  | rel R xs => intro b; cases b <;> simp [nnf, Free, Fml.Free]
  | eq x y => intro b; cases b <;> simp [nnf, Free, Fml.Free]
  | not φ ih => intro b; simp only [nnf, Free]; exact ih _
  | and φ ψ ih1 ih2 => intro b; cases b <;> simp only [nnf, Free, Fml.Free, ih1, ih2]
  | or φ ψ ih1 ih2 => intro b; cases b <;> simp only [nnf, Free, Fml.Free, ih1, ih2]
  | imp φ ψ ih1 ih2 => intro b; cases b <;> simp only [nnf, Free, Fml.Free, ih1, ih2]
  | ex x φ ih => intro b; cases b <;> simp only [nnf, Free, Fml.Free, ih]
  | all x φ ih => intro b; cases b <;> simp only [nnf, Free, Fml.Free, ih]

/-! ### Negation normal form inside `FFml` -/

/-- A formula of negation normal form as a formula of `FFml`. -/
def embed : Fml τ → FFml τ
  | .rel R xs => rel R xs
  | .nrel R xs => not (rel R xs)
  | .eq x y => eq x y
  | .neq x y => not (eq x y)
  | .and φ ψ => and (embed φ) (embed ψ)
  | .or φ ψ => or (embed φ) (embed ψ)
  | .ex x φ => ex x (embed φ)
  | .all x φ => all x (embed φ)

theorem holds_embed {A : Type u} (I : τ.Interp A) (φ : Fml τ) :
    ∀ s : ℕ → A, (embed φ).Holds I s ↔ φ.Holds I s := by
  induction φ with
  | rel R xs => intro s; rfl
  | nrel R xs => intro s; rfl
  | eq x y => intro s; rfl
  | neq x y => intro s; rfl
  | and φ ψ ih1 ih2 => intro s; simp only [embed, Holds, Fml.Holds, ih1, ih2]
  | or φ ψ ih1 ih2 => intro s; simp only [embed, Holds, Fml.Holds, ih1, ih2]
  | ex x φ ih => intro s; simp only [embed, Holds, Fml.Holds, ih]
  | all x φ ih => intro s; simp only [embed, Holds, Fml.Holds, ih]

theorem size_embed_le (φ : Fml τ) : (embed φ).size ≤ 2 * φ.size := by
  induction φ with
  | rel R xs => simp [embed, size, Fml.size]
  | nrel R xs => simp [embed, size, Fml.size]
  | eq x y => simp [embed, size, Fml.size]
  | neq x y => simp [embed, size, Fml.size]
  | and φ ψ ih1 ih2 => simp only [embed, size, Fml.size]; omega
  | or φ ψ ih1 ih2 => simp only [embed, size, Fml.size]; omega
  | ex x φ ih => simp only [embed, size, Fml.size]; omega
  | all x φ ih => simp only [embed, size, Fml.size]; omega

theorem free_embed (φ : Fml τ) (z : ℕ) : (embed φ).Free z ↔ φ.Free z := by
  induction φ with
  | rel R xs => rfl
  | nrel R xs => rfl
  | eq x y => rfl
  | neq x y => rfl
  | and φ ψ ih1 ih2 => simp only [embed, Free, Fml.Free, ih1, ih2]
  | or φ ψ ih1 ih2 => simp only [embed, Free, Fml.Free, ih1, ih2]
  | ex x φ ih => simp only [embed, Free, Fml.Free, ih]
  | all x φ ih => simp only [embed, Free, Fml.Free, ih]

theorem models_nnf {A : Type u} (I : τ.Interp A) (φ : FFml τ) :
    FO.Models I (nnf true φ) ↔ Models I φ :=
  forall_congr' fun s => (holds_nnf I φ s).1

theorem models_embed {A : Type u} (I : τ.Interp A) (φ : Fml τ) :
    Models I (embed φ) ↔ FO.Models I φ :=
  forall_congr' fun s => holds_embed I φ s

theorem isSentence_nnf {φ : FFml τ} (h : φ.IsSentence) : (nnf true φ).IsSentence :=
  fun z hz => h z ((free_nnf φ z true).1 hz)

theorem isSentence_embed {φ : Fml τ} (h : φ.IsSentence) : (embed φ).IsSentence :=
  fun z hz => h z ((free_embed φ z).1 hz)

theorem DefinesAmongAll.nnf {φ : FFml τ} {A : Type} {I : τ.Interp A}
    (h : φ.DefinesAmongAll I) : FO.DefinesAmongAll (nnf true φ) I :=
  ⟨isSentence_nnf h.1, fun B hB J => (models_nnf J φ).trans (h.2 B hB J)⟩

theorem DefinesAmongCard.nnf {φ : FFml τ} {n : ℕ} {A : Type} {I : τ.Interp A}
    (h : φ.DefinesAmongCard n I) : FO.DefinesAmongCard (nnf true φ) n I :=
  ⟨isSentence_nnf h.1, fun J => (models_nnf J φ).trans (h.2 J)⟩

theorem DefinesAmongGraphs.nnf {φ : FFml graphVoc} {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : φ.DefinesAmongGraphs n G) : DescGraph.DefinesAmongGraphs (nnf true φ) n G :=
  ⟨isSentence_nnf h.1, fun H => (models_nnf (gInterp H) φ).trans (h.2 H)⟩

theorem definesAmongAll_embed {φ : Fml τ} {A : Type} {I : τ.Interp A}
    (h : FO.DefinesAmongAll φ I) : (embed φ).DefinesAmongAll I :=
  ⟨isSentence_embed h.1, fun B hB J => (models_embed J φ).trans (h.2 B hB J)⟩

theorem definesAmongCard_embed {φ : Fml τ} {n : ℕ} {A : Type} {I : τ.Interp A}
    (h : FO.DefinesAmongCard φ n I) : (embed φ).DefinesAmongCard n I :=
  ⟨isSentence_embed h.1, fun J => (models_embed J φ).trans (h.2 J)⟩

theorem definesAmongGraphs_embed {φ : Fml graphVoc} {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : DescGraph.DefinesAmongGraphs φ n G) : (embed φ).DefinesAmongGraphs n G :=
  ⟨isSentence_embed h.1, fun H => (models_embed (gInterp H) φ).trans (h.2 H)⟩

theorem DefinesAmongAll.amongCard {φ : FFml τ} {A : Type} {I : τ.Interp A} {n : ℕ} (hn : 0 < n)
    (h : φ.DefinesAmongAll I) : φ.DefinesAmongCard n I :=
  ⟨h.1, fun J => h.2 (Fin n) ⟨⟨0, hn⟩⟩ J⟩

theorem DefinesAmongCard.amongGraphs {φ : FFml graphVoc} {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : φ.DefinesAmongCard n (gInterp G)) : φ.DefinesAmongGraphs n G :=
  ⟨h.1, fun H => (h.2 (gInterp H)).trans (nonempty_iso_gInterp_iff H G)⟩

end FFml

/-! ### Description complexity in the measure of the manuscripts -/

open FFml

/-- The least size of an `FFml` sentence defining `(A, I)` among all structures with a non-empty
domain. -/
noncomputable def fdescAll {A : Type} (I : τ.Interp A) : ℕ :=
  sInf {k | ∃ φ : FFml τ, φ.DefinesAmongAll I ∧ φ.size = k}

/-- The least size of an `FFml` sentence defining `(A, I)` among the structures on `Fin n`. -/
noncomputable def fdescCard (n : ℕ) {A : Type} (I : τ.Interp A) : ℕ :=
  sInf {k | ∃ φ : FFml τ, φ.DefinesAmongCard n I ∧ φ.size = k}

/-- The least size of an `FFml` sentence defining `G` among the simple graphs on `Fin n`. -/
noncomputable def fdescGraph (n : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ φ : FFml graphVoc, φ.DefinesAmongGraphs n G ∧ φ.size = k}

/-- `descAll I ≤ fdescAll I ≤ 2 descAll I`. -/
theorem fdescAll_sandwich [Fintype τ.Sym] {n : ℕ} (I : τ.Interp (Fin n)) :
    descAll I ≤ fdescAll I ∧ fdescAll I ≤ 2 * descAll I := by
  obtain ⟨φ, hφ, hs⟩ := exists_descAll ⟨_, descSentence_defines I⟩
  have hE : (embed φ).DefinesAmongAll I := definesAmongAll_embed hφ
  obtain ⟨ψ, hψ, hψs⟩ := Nat.sInf_mem (s := {k | ∃ φ : FFml τ, φ.DefinesAmongAll I ∧ φ.size = k})
    ⟨_, embed φ, hE, rfl⟩
  refine ⟨?_, ?_⟩
  · calc descAll I ≤ (nnf true ψ).size := descAll_le hψ.nnf
      _ ≤ ψ.size := size_nnf_le ψ true
      _ = fdescAll I := hψs
  · calc fdescAll I ≤ (embed φ).size := Nat.sInf_le ⟨embed φ, hE, rfl⟩
      _ ≤ 2 * φ.size := size_embed_le φ
      _ = 2 * descAll I := by rw [hs]

/-- `descCard n I ≤ fdescCard n I ≤ 2 descCard n I` for `n ≥ 1`. -/
theorem fdescCard_sandwich [Fintype τ.Sym] {n : ℕ} (hn : 0 < n) (I : τ.Interp (Fin n)) :
    descCard n I ≤ fdescCard n I ∧ fdescCard n I ≤ 2 * descCard n I := by
  obtain ⟨φ, hφ, hs⟩ := exists_descCard (exists_definesAmongCard hn I)
  have hE : (embed φ).DefinesAmongCard n I := definesAmongCard_embed hφ
  obtain ⟨ψ, hψ, hψs⟩ := Nat.sInf_mem
    (s := {k | ∃ φ : FFml τ, φ.DefinesAmongCard n I ∧ φ.size = k}) ⟨_, embed φ, hE, rfl⟩
  refine ⟨?_, ?_⟩
  · calc descCard n I ≤ (nnf true ψ).size := descCard_le hψ.nnf
      _ ≤ ψ.size := size_nnf_le ψ true
      _ = fdescCard n I := hψs
  · calc fdescCard n I ≤ (embed φ).size := Nat.sInf_le ⟨embed φ, hE, rfl⟩
      _ ≤ 2 * φ.size := size_embed_le φ
      _ = 2 * descCard n I := by rw [hs]

/-- `descGraph n G ≤ fdescGraph n G ≤ 2 descGraph n G` for `n ≥ 1`. -/
theorem fdescGraph_sandwich {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    descGraph n G ≤ fdescGraph n G ∧ fdescGraph n G ≤ 2 * descGraph n G := by
  obtain ⟨φ, hφ, hs⟩ := exists_definesAmongGraphs hn G
  have hE : (embed φ).DefinesAmongGraphs n G := definesAmongGraphs_embed hφ
  obtain ⟨ψ, hψ, hψs⟩ := Nat.sInf_mem
    (s := {k | ∃ φ : FFml graphVoc, φ.DefinesAmongGraphs n G ∧ φ.size = k}) ⟨_, embed φ, hE, rfl⟩
  refine ⟨?_, ?_⟩
  · calc descGraph n G ≤ (nnf true ψ).size := Nat.sInf_le ⟨_, hψ.nnf, rfl⟩
      _ ≤ ψ.size := size_nnf_le ψ true
      _ = fdescGraph n G := hψs
  · calc fdescGraph n G ≤ (embed φ).size := Nat.sInf_le ⟨embed φ, hE, rfl⟩
      _ ≤ 2 * φ.size := size_embed_le φ
      _ = 2 * descGraph n G := by rw [hs]

/-- `fdescCard n I ≤ fdescAll I` for `n ≥ 1`. -/
theorem fdescCard_le_fdescAll [Fintype τ.Sym] {n : ℕ} (hn : 0 < n) (I : τ.Interp (Fin n)) :
    fdescCard n I ≤ fdescAll I := by
  obtain ⟨φ, hφ, -⟩ := exists_descAll ⟨_, descSentence_defines I⟩
  obtain ⟨ψ, hψ, hψs⟩ := Nat.sInf_mem (s := {k | ∃ φ : FFml τ, φ.DefinesAmongAll I ∧ φ.size = k})
    ⟨_, embed φ, definesAmongAll_embed hφ, rfl⟩
  calc fdescCard n I ≤ ψ.size := Nat.sInf_le ⟨ψ, hψ.amongCard hn, rfl⟩
    _ = fdescAll I := hψs

/-- `fdescGraph n G ≤ fdescCard n (gInterp G)` for `n ≥ 1`. -/
theorem fdescGraph_le_fdescCard {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    fdescGraph n G ≤ fdescCard n (gInterp G) := by
  obtain ⟨φ, hφ, -⟩ := exists_descCard (exists_definesAmongCard hn (gInterp G))
  obtain ⟨ψ, hψ, hψs⟩ := Nat.sInf_mem
    (s := {k | ∃ φ : FFml graphVoc, φ.DefinesAmongCard n (gInterp G) ∧ φ.size = k})
    ⟨_, embed φ, definesAmongCard_embed hφ, rfl⟩
  calc fdescGraph n G ≤ ψ.size := Nat.sInf_le ⟨ψ, hψ.amongGraphs, rfl⟩
    _ = fdescCard n (gInterp G) := hψs

theorem fdescCard_congr {n : ℕ} {A A' : Type} {I : τ.Interp A} {I' : τ.Interp A'}
    (e : Iso I I') : fdescCard n I = fdescCard n I' := by
  have : {k | ∃ φ : FFml τ, φ.DefinesAmongCard n I ∧ φ.size = k} =
      {k | ∃ φ : FFml τ, φ.DefinesAmongCard n I' ∧ φ.size = k} := by
    ext k
    refine exists_congr fun φ => and_congr ?_ Iff.rfl
    refine and_congr Iff.rfl (forall_congr' fun J => iff_congr Iff.rfl ?_)
    constructor
    · rintro ⟨f⟩; exact ⟨isoTrans f e⟩
    · rintro ⟨f⟩; exact ⟨isoTrans f (isoSymm e)⟩
  unfold fdescCard
  rw [this]

theorem fdescAll_congr {A A' : Type} {I : τ.Interp A} {I' : τ.Interp A'} (e : Iso I I') :
    fdescAll I = fdescAll I' := by
  have : {k | ∃ φ : FFml τ, φ.DefinesAmongAll I ∧ φ.size = k} =
      {k | ∃ φ : FFml τ, φ.DefinesAmongAll I' ∧ φ.size = k} := by
    ext k
    refine exists_congr fun φ => and_congr ?_ Iff.rfl
    refine and_congr Iff.rfl (forall_congr' fun B => forall_congr' fun _ =>
      forall_congr' fun J => iff_congr Iff.rfl ?_)
    constructor
    · rintro ⟨f⟩; exact ⟨isoTrans f e⟩
    · rintro ⟨f⟩; exact ⟨isoTrans f (isoSymm e)⟩
  unfold fdescAll
  rw [this]

theorem fdescGraph_congr {n : ℕ} {G G' : SimpleGraph (Fin n)} (e : G ≃g G') :
    fdescGraph n G = fdescGraph n G' := by
  have : {k | ∃ φ : FFml graphVoc, φ.DefinesAmongGraphs n G ∧ φ.size = k} =
      {k | ∃ φ : FFml graphVoc, φ.DefinesAmongGraphs n G' ∧ φ.size = k} := by
    ext k
    refine exists_congr fun φ => and_congr ?_ Iff.rfl
    refine and_congr Iff.rfl (forall_congr' fun H => iff_congr Iff.rfl ?_)
    constructor
    · rintro ⟨f⟩; exact ⟨f.trans e⟩
    · rintro ⟨f⟩; exact ⟨f.trans e.symm⟩
  unfold fdescGraph
  rw [this]

/-! ### Counting symbols -/

/-- The size in symbols of a formula of negation normal form: every predicate symbol (equality
included), variable occurrence, negation sign, connective and quantifier counts one. -/
def symSize : Fml τ → ℕ
  | .rel R _ => τ.arity R + 1
  | .nrel R _ => τ.arity R + 2
  | .eq _ _ => 3
  | .neq _ _ => 4
  | .and φ ψ => symSize φ + symSize ψ + 1
  | .or φ ψ => symSize φ + symSize ψ + 1
  | .ex _ φ => symSize φ + 2
  | .all _ φ => symSize φ + 2

theorem size_le_symSize (φ : Fml τ) : φ.size ≤ symSize φ := by
  induction φ with
  | rel R xs => simp [symSize, Fml.size]
  | nrel R xs => simp [symSize, Fml.size]
  | eq x y => simp [symSize, Fml.size]
  | neq x y => simp [symSize, Fml.size]
  | and φ ψ ih1 ih2 => simp only [symSize, Fml.size]; omega
  | or φ ψ ih1 ih2 => simp only [symSize, Fml.size]; omega
  | ex x φ ih => simp only [symSize, Fml.size]; omega
  | all x φ ih => simp only [symSize, Fml.size]; omega

theorem symSize_le {r : ℕ} (hr : 2 ≤ r) (har : ∀ R, τ.arity R ≤ r) (φ : Fml τ) :
    symSize φ ≤ (r + 2) * φ.size := by
  induction φ with
  | rel R xs => have := har R; simp only [symSize, Fml.size]; omega
  | nrel R xs => have := har R; simp only [symSize, Fml.size]; omega
  | eq x y => simp only [symSize, Fml.size]; omega
  | neq x y => simp only [symSize, Fml.size]; omega
  | and φ ψ ih1 ih2 => simp only [symSize, Fml.size]; nlinarith
  | or φ ψ ih1 ih2 => simp only [symSize, Fml.size]; nlinarith
  | ex x φ ih => simp only [symSize, Fml.size]; nlinarith
  | all x φ ih => simp only [symSize, Fml.size]; nlinarith

/-- The description complexity counted in symbols. -/
noncomputable def symDescAll {A : Type} (I : τ.Interp A) : ℕ :=
  sInf {k | ∃ φ : Fml τ, FO.DefinesAmongAll φ I ∧ symSize φ = k}

/-- The description complexity among the structures on `Fin n`, counted in symbols. -/
noncomputable def symDescCard (n : ℕ) {A : Type} (I : τ.Interp A) : ℕ :=
  sInf {k | ∃ φ : Fml τ, FO.DefinesAmongCard φ n I ∧ symSize φ = k}

/-- `descAll I ≤ symDescAll I ≤ (r + 2) descAll I`. -/
theorem symDescAll_sandwich [Fintype τ.Sym] {r : ℕ} (hr : 2 ≤ r) (har : ∀ R, τ.arity R ≤ r)
    {n : ℕ} (I : τ.Interp (Fin n)) :
    descAll I ≤ symDescAll I ∧ symDescAll I ≤ (r + 2) * descAll I := by
  obtain ⟨φ, hφ, hs⟩ := exists_descAll ⟨_, descSentence_defines I⟩
  obtain ⟨ψ, hψ, hψs⟩ := Nat.sInf_mem
    (s := {k | ∃ φ : Fml τ, FO.DefinesAmongAll φ I ∧ symSize φ = k}) ⟨_, φ, hφ, rfl⟩
  refine ⟨?_, ?_⟩
  · calc descAll I ≤ ψ.size := descAll_le hψ
      _ ≤ symSize ψ := size_le_symSize ψ
      _ = symDescAll I := hψs
  · calc symDescAll I ≤ symSize φ := Nat.sInf_le ⟨φ, hφ, rfl⟩
      _ ≤ (r + 2) * φ.size := symSize_le hr har φ
      _ = (r + 2) * descAll I := by rw [hs]

/-- `descCard n I ≤ symDescCard n I ≤ (r + 2) descCard n I` for `n ≥ 1`. -/
theorem symDescCard_sandwich [Fintype τ.Sym] {r : ℕ} (hr : 2 ≤ r) (har : ∀ R, τ.arity R ≤ r)
    {n : ℕ} (hn : 0 < n) (I : τ.Interp (Fin n)) :
    descCard n I ≤ symDescCard n I ∧ symDescCard n I ≤ (r + 2) * descCard n I := by
  obtain ⟨φ, hφ, hs⟩ := exists_descCard (exists_definesAmongCard hn I)
  obtain ⟨ψ, hψ, hψs⟩ := Nat.sInf_mem
    (s := {k | ∃ φ : Fml τ, FO.DefinesAmongCard φ n I ∧ symSize φ = k}) ⟨_, φ, hφ, rfl⟩
  refine ⟨?_, ?_⟩
  · calc descCard n I ≤ ψ.size := descCard_le hψ
      _ ≤ symSize ψ := size_le_symSize ψ
      _ = symDescCard n I := hψs
  · calc symDescCard n I ≤ symSize φ := Nat.sInf_le ⟨φ, hφ, rfl⟩
      _ ≤ (r + 2) * φ.size := symSize_le hr har φ
      _ = (r + 2) * descCard n I := by rw [hs]

/-! ### The main statements in the measure of the manuscripts -/

/-- **`new:polycomp`, upper bound, in the measure of the manuscripts.** -/
theorem polycomp_upper_full [Fintype τ.Sym] {r : ℕ} (hr : 2 ≤ r) (har : ∀ R, τ.arity R ≤ r)
    {n : ℕ} (hn : 2 ≤ n) (I : τ.Interp (Fin n)) :
    ∃ φ : FFml τ, φ.DefinesAmongAll I ∧
      φ.size * (Nat.log 2 n + 1) ≤ 2 * upperConst τ r * n ^ r := by
  obtain ⟨φ, hφ, hs⟩ := polycomp_upper hr har hn I
  refine ⟨embed φ, definesAmongAll_embed hφ, ?_⟩
  calc (embed φ).size * (Nat.log 2 n + 1) ≤ 2 * φ.size * (Nat.log 2 n + 1) :=
        Nat.mul_le_mul_right _ (size_embed_le φ)
    _ = 2 * (φ.size * (Nat.log 2 n + 1)) := by ring
    _ ≤ 2 * (upperConst τ r * n ^ r) := Nat.mul_le_mul_left _ hs
    _ = 2 * upperConst τ r * n ^ r := by ring

theorem fdesc_upper [Fintype τ.Sym] {r n : ℕ} (hr : 2 ≤ r) (har : ∀ R, τ.arity R ≤ r)
    (hn : 2 ≤ n) (I : τ.Interp (Fin n)) :
    fdescCard n I ≤ fdescAll I ∧ fdescAll I * (Nat.log 2 n + 1) ≤ 2 * upperConst τ r * n ^ r := by
  refine ⟨fdescCard_le_fdescAll (by omega) I, ?_⟩
  have h1 := (fdescAll_sandwich I).2
  have h2 := (desc_upper hr har hn I).2
  calc fdescAll I * (Nat.log 2 n + 1) ≤ 2 * descAll I * (Nat.log 2 n + 1) :=
        Nat.mul_le_mul_right _ h1
    _ = 2 * (descAll I * (Nat.log 2 n + 1)) := by ring
    _ ≤ 2 * (upperConst τ r * n ^ r) := Nat.mul_le_mul_left _ h2
    _ = 2 * upperConst τ r * n ^ r := by ring

section Lower

variable [Fintype τ.Sym] [DecidableEq τ.Sym]

/-- **`new:polycomp`, maximum, in the measure of the manuscripts.** -/
theorem polycomp_max_full {r n : ℕ} (R₀ : τ.Sym) (hR₀ : τ.arity R₀ = r) (hr : 2 ≤ r)
    (har : ∀ R, τ.arity R ≤ r) (hn : 64 ≤ n) :
    (∃ I : τ.Interp (Fin n), n ^ r ≤ lowConst τ r 1 * Nat.log 2 n * fdescCard n I) ∧
      ∀ I : τ.Interp (Fin n), fdescCard n I ≤ fdescAll I ∧
        fdescAll I * (Nat.log 2 n + 1) ≤ 2 * upperConst τ r * n ^ r := by
  obtain ⟨⟨I, hI⟩, -⟩ := polycomp_max R₀ hR₀ hr har hn
  refine ⟨⟨I, hI.trans (Nat.mul_le_mul_left _ (fdescCard_sandwich (by omega) I).1)⟩,
    fun I => fdesc_upper hr har (by omega) I⟩

/-- **`new:polycomp`, uniform labeled structures, in the measure of the manuscripts.** -/
theorem polycomp_avg_labeled_full {r n : ℕ} (R₀ : τ.Sym) (hR₀ : τ.arity R₀ = r) (hr : 2 ≤ r)
    (har : ∀ R, τ.arity R ≤ r) (hn : 64 ≤ n) :
    Fintype.card (τ.Interp (Fin n)) * n ^ r ≤
        2 * (lowConst τ r 1 * Nat.log 2 n) * ∑ I : τ.Interp (Fin n), fdescCard n I ∧
      (∑ I : τ.Interp (Fin n), fdescAll I) * (Nat.log 2 n + 1) ≤
        Fintype.card (τ.Interp (Fin n)) * (2 * upperConst τ r * n ^ r) := by
  constructor
  · refine (polycomp_avg_labeled R₀ hR₀ hr har hn).1.trans (Nat.mul_le_mul_left _ ?_)
    exact Finset.sum_le_sum fun I _ => (fdescCard_sandwich (by omega) I).1
  · rw [Finset.sum_mul]
    calc ∑ I : τ.Interp (Fin n), fdescAll I * (Nat.log 2 n + 1)
        ≤ ∑ _I : τ.Interp (Fin n), 2 * upperConst τ r * n ^ r :=
          Finset.sum_le_sum fun I _ => (fdesc_upper hr har (by omega) I).2
      _ = Fintype.card (τ.Interp (Fin n)) * (2 * upperConst τ r * n ^ r) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- `fdescCard` of a class. -/
noncomputable def fclassDescCard {n : ℕ} : IsoClass τ n → ℕ :=
  Quotient.lift (fun I => fdescCard n I) fun _ _ ⟨e⟩ => fdescCard_congr e

/-- `fdescAll` of a class. -/
noncomputable def fclassDescAll {n : ℕ} : IsoClass τ n → ℕ :=
  Quotient.lift (fun I => fdescAll I) fun _ _ ⟨e⟩ => fdescAll_congr e

/-- **`new:polycomp`, uniform isomorphism classes, in the measure of the manuscripts.** -/
theorem polycomp_avg_classes_full {r n : ℕ} (R₀ : τ.Sym) (hR₀ : τ.arity R₀ = r) (hr : 2 ≤ r)
    (har : ∀ R, τ.arity R ≤ r) (hn : 64 ≤ n) :
    Fintype.card (IsoClass τ n) * n ^ r ≤
        2 * (lowConst τ r 1 * Nat.log 2 n) * ∑ C : IsoClass τ n, fclassDescCard C ∧
      (∑ C : IsoClass τ n, fclassDescAll C) * (Nat.log 2 n + 1) ≤
        Fintype.card (IsoClass τ n) * (2 * upperConst τ r * n ^ r) := by
  constructor
  · refine (polycomp_avg_classes R₀ hR₀ hr har hn).1.trans (Nat.mul_le_mul_left _ ?_)
    refine Finset.sum_le_sum fun C _ => ?_
    induction C using Quotient.inductionOn with
    | h I => exact (fdescCard_sandwich (by omega) I).1
  · rw [Finset.sum_mul]
    calc ∑ C : IsoClass τ n, fclassDescAll C * (Nat.log 2 n + 1)
        ≤ ∑ _C : IsoClass τ n, 2 * upperConst τ r * n ^ r := by
          refine Finset.sum_le_sum fun C _ => ?_
          induction C using Quotient.inductionOn with
          | h I => exact (fdesc_upper hr har (by omega) I).2
      _ = Fintype.card (IsoClass τ n) * (2 * upperConst τ r * n ^ r) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **`new:polycomp`, biased relation, in the measure of the manuscripts.** -/
theorem polycomp_biased_full {r n : ℕ} {p : ℝ} (R₀ : τ.Sym) (hR₀ : τ.arity R₀ = r)
    (hr : 2 ≤ r) (har : ∀ R, τ.arity R ≤ r) (hp0 : 0 < p) (hp1 : p < 1)
    {μ : τ.Interp (Fin n) → ℝ} (hμ : IsBiasedLaw μ R₀ p) (hn : 64 * biasM p ^ 2 ≤ n) :
    (n : ℝ) ^ r ≤
        2 * (lowConst τ r (biasM p) : ℝ) * (Nat.log 2 n : ℝ) * ∑ I, μ I * (fdescCard n I : ℝ) ∧
      (∑ I, μ I * (fdescCard n I : ℝ)) ≤ ∑ I, μ I * (fdescAll I : ℝ) ∧
      (∑ I, μ I * (fdescAll I : ℝ)) * ((Nat.log 2 n : ℝ) + 1) ≤
        2 * (upperConst τ r : ℝ) * (n : ℝ) ^ r := by
  obtain ⟨hm, -, -⟩ := biasM_spec hp0 hp1
  have hn2 : 2 ≤ n := by nlinarith
  obtain ⟨h1, -, -⟩ := polycomp_biased R₀ hR₀ hr har hp0 hp1 hμ hn
  refine ⟨?_, ?_, ?_⟩
  · refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left ?_ (hμ.1 I)
    exact_mod_cast (fdescCard_sandwich (by omega) I).1
  · refine Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left ?_ (hμ.1 I)
    exact_mod_cast fdescCard_le_fdescAll (by omega) I
  · rw [Finset.sum_mul]
    calc ∑ I, μ I * (fdescAll I : ℝ) * ((Nat.log 2 n : ℝ) + 1)
        ≤ ∑ I, μ I * (2 * (upperConst τ r : ℝ) * (n : ℝ) ^ r) := by
          refine Finset.sum_le_sum fun I _ => ?_
          have h := (fdesc_upper hr har hn2 I).2
          have h' : (fdescAll I : ℝ) * ((Nat.log 2 n : ℝ) + 1) ≤
              2 * (upperConst τ r : ℝ) * (n : ℝ) ^ r := by exact_mod_cast h
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h' (hμ.1 I)
      _ = 2 * (upperConst τ r : ℝ) * (n : ℝ) ^ r := by
          rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]

end Lower

/-- **Graph theorem, upper bound, in the measure of the manuscripts.** -/
theorem graph_upper_full {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    ∃ φ : FFml graphVoc, φ.DefinesAmongAll (gInterp G) ∧
      φ.size * (Nat.log 2 n + 1) ≤ 568 * n ^ 2 := by
  have h := polycomp_upper_full (τ := graphVoc) (r := 2) le_rfl (fun _ => le_rfl) hn (gInterp G)
  rwa [upperConst_graphVoc] at h

/-- **Graph theorem, almost all labeled graphs, in the measure of the manuscripts.** -/
theorem graph_almost_all_labeled_full {n : ℕ} (hn : 1024 ≤ n) :
    (Finset.univ.filter fun G : SimpleGraph (Fin n) =>
        ¬ n ^ 2 ≤ 192 * Nat.log 2 n * fdescGraph n G).card * 2 ^ (n ^ 2 / 8) ≤
        Fintype.card (SimpleGraph (Fin n)) ∧
      ∀ G : SimpleGraph (Fin n), fdescGraph n G ≤ fdescCard n (gInterp G) ∧
        fdescCard n (gInterp G) ≤ fdescAll (gInterp G) ∧
        fdescAll (gInterp G) * (Nat.log 2 n + 1) ≤ 568 * n ^ 2 := by
  have hn0 : 0 < n := by omega
  refine ⟨le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
    (graph_almost_all_labeled hn).1, fun G => ?_⟩
  · intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
    intro h
    exact hG (h.trans (Nat.mul_le_mul_left _ (fdescGraph_sandwich hn0 G).1))
  · have h := fdesc_upper (τ := graphVoc) (r := 2) le_rfl (fun _ => le_rfl) (by omega) (gInterp G)
    rw [upperConst_graphVoc] at h
    exact ⟨fdescGraph_le_fdescCard hn0 G, h.1, h.2⟩

/-- `fdescGraph` of a class of graphs. -/
noncomputable def fclassDescGraph {n : ℕ} : GraphClass n → ℕ :=
  Quotient.lift (fdescGraph n) fun _ _ ⟨e⟩ => fdescGraph_congr e

/-- **Graph theorem, almost all unlabeled graphs, in the measure of the manuscripts.** -/
theorem graph_almost_all_unlabeled_full {n : ℕ} (hn : 1024 ≤ n) :
    (Finset.univ.filter fun C : GraphClass n =>
        ¬ n ^ 2 ≤ 192 * Nat.log 2 n * fclassDescGraph C).card * 2 ^ (n ^ 2 / 8) ≤
      Fintype.card (GraphClass n) := by
  have hn0 : 0 < n := by omega
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
    (graph_almost_all_unlabeled hn)
  intro C hC
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
  induction C using Quotient.inductionOn with
  | h G =>
    intro h
    exact hC (h.trans (Nat.mul_le_mul_left _ (fdescGraph_sandwich hn0 G).1))

/-- **`graph:thm:circuit` in the measure of the manuscripts.** -/
theorem circuit_upper_full {D s n m : ℕ} (hn : 2 ≤ n) (E : Fin n → Fin n → Prop)
    (C : Circuit (2 * m) D s) (hC : ∀ i i' : Fin n, C.eval (pairInput m i i') = true ↔ E i i') :
    (embed (circSentence n m C)).DefinesAmongAll (binInterp E) ∧
      (embed (circSentence n m C)).size ≤
        2 * ((Nat.log 2 n + 1) * (2 * n + 7) + 2 * m * (8 * n + 30) + 3 * n + 31 +
          circConst D * s) := by
  obtain ⟨h1, h2⟩ := circuit_upper hn E C hC
  exact ⟨definesAmongAll_embed h1, (size_embed_le _).trans (Nat.mul_le_mul_left _ h2)⟩

/-- **The consequence of `graph:thm:circuit` in the measure of the manuscripts.** If
`c · 4^k ≤ d · k · fdescAll (G_k)` for `k ≥ k₁` and `c ≥ 1`, then circuits with `2k` inputs and
fan-in `D` computing the adjacency functions of `G_k` have
`c · 4^k ≤ 4 d · circConst D · k · s_k` for all `k ≥ max(k₁, 952 d + 10)`. -/
theorem circuit_lower_family_full {D c d k₁ : ℕ} (hc : 0 < c)
    (G : ∀ k, SimpleGraph (Fin (2 ^ k)))
    (hG : ∀ k, k₁ ≤ k → c * 4 ^ k ≤ d * k * fdescAll (gInterp (G k))) (s : ℕ → ℕ)
    (C : ∀ k, Circuit (2 * k) D (s k))
    (hC : ∀ k (i i' : Fin (2 ^ k)), (C k).eval (pairInput k i i') = true ↔ (G k).Adj i i') :
    ∀ k, max k₁ (952 * d + 10) ≤ k → c * 4 ^ k ≤ 4 * d * circConst D * k * s k := by
  have hG' : ∀ k, k₁ ≤ k → c * 4 ^ k ≤ (2 * d) * k * descAll (gInterp (G k)) := by
    intro k hk
    have h := (fdescAll_sandwich (gInterp (G k))).2
    calc c * 4 ^ k ≤ d * k * fdescAll (gInterp (G k)) := hG k hk
      _ ≤ d * k * (2 * descAll (gInterp (G k))) := Nat.mul_le_mul_left _ h
      _ = (2 * d) * k * descAll (gInterp (G k)) := by ring
  intro k hk
  have h := circuit_lower_family hc G hG' s C hC k (by
    have := le_of_max_le_left hk
    have := le_of_max_le_right hk
    exact max_le (by omega) (by omega))
  calc c * 4 ^ k ≤ 2 * (2 * d) * circConst D * k * s k := h
    _ = 4 * d * circConst D * k * s k := by ring

end DescGraph

end OpenProblems
