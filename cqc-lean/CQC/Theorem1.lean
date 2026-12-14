import CQC.Reduction
import CQC.Main
import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce

/-!
# Theorem 1: undecidability and co-r.e.-completeness of containment

`machine_spec`: for every machine `M` (and every injective coding of the observations),
`M` halts iff `Q₁(M) ⊄ Q₂(M)` under bag semantics, iff `Q₁(M) ⊄ Q₂(M)` under bag-set semantics.
This combines Theorem 2 with Proposition 5; it assumes Lemma 3 (the only assumption).

For the computability statements, machines are given by codes `MCode` (natural numbers and lists),
queries by lists of atoms with relation names and variables in `ℕ` (`NCQ`), and `reduce` maps a
machine code to the pair `(Q₁, Q₂)`. The following facts are **assumed** (as hypotheses of the
theorems, never as axioms):

* `Lemma3All`: Lemma 3 of the paper (Ahlswede–Körner extension), via `Lemma3`;
* `HaltingComplete`: halting of coded machines on the blank tape is r.e.-complete (Turing
  completeness of the machine model); `haltingUndecidable_of_complete` derives the
  undecidability of halting from it and Mathlib's halting theorem;
* `Computable reduce`: the reduction is computable;
* noncontainment is r.e. (enumerate finite databases, evaluate exactly).

From these, `theorem1_undecidable` and `theorem1` (co-r.e.-completeness under computable
many-one reductions, for bag and for bag-set semantics) are proved.
-/

open Finset

namespace CQC

open Machine Reduction Prop5 LForm

/-! ### The reduction for one machine -/

section Spec

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] [Fintype Q] [Fintype Γ]

/-- **Theorem 1 for one machine** (assuming Lemma 3): `M` halts iff `Q₁(M) ⊄ Q₂(M)`, for bag
semantics and for bag-set semantics. -/
theorem machine_spec (M : Machine Q Γ) {code : Obs (Sym Q Γ) → ℕ}
    (hcode : Function.Injective code) (hL3 : Lemma3 (Obs (Sym Q Γ))) :
    (M.Halts ↔ ¬ BagContained (redQ1 code (form4 M.ruleSystem)) (redQ2 code (form4 M.ruleSystem)))
      ∧ (M.Halts ↔
        ¬ SetContained (redQ1 code (form4 M.ruleSystem)) (redQ2 code (form4 M.ruleSystem))) := by
  have hiff : ∀ h, Ineq4 M.ruleSystem h ↔
      (((form4 M.ruleSystem).neg).map h).sum ≤ (((form4 M.ruleSystem).pos).map h).sum :=
    ineq4_iff M.ruleSystem
  generalize form4 M.ruleSystem = L at hiff ⊢
  have hpos : ¬ M.Halts → BagContained (redQ1 code L) (redQ2 code L) := by
    intro hM
    apply prop5_pos
    apply valid14_of_entropy hcode
    intro X
    exact (hiff X.entropy).mp (theorem2_nonhalting_entropy M hM hL3 X)
  have hneg : M.Halts → ¬ SetContained (redQ1 code L) (redQ2 code L) := by
    intro hM
    obtain ⟨N, m, hm, -, -, -, h4⟩ := theorem2_halting M hM
    have := mt (hiff _).mpr h4
    rw [not_le] at this
    exact not_setContained_of_linear hcode L M.row this
  constructor
  · constructor
    · exact fun hM h => hneg hM h.setContained
    · intro h
      by_contra hM
      exact h (hpos hM)
  · constructor
    · exact hneg
    · intro h
      by_contra hM
      exact h (hpos hM).setContained

theorem spec_perm_aux (M : Machine Q Γ) {code : Obs (Sym Q Γ) → ℕ}
    (hcode : Function.Injective code) (hL3 : Lemma3 (Obs (Sym Q Γ))) (L : LForm (Obs (Sym Q Γ)))
    (hiff : ∀ h, Ineq4 M.ruleSystem h ↔ ((L.neg).map h).sum ≤ ((L.pos).map h).sum)
    (S' T' : List (Finset (Fin (nC code L)))) (hS' : S'.Perm (Slist code L))
    (hT' : T'.Perm (Tlist code L)) :
    M.Halts ↔ ¬ BagContained (Q1 S' T') (Q2 S' T') := by
  constructor
  · intro hM h
    obtain ⟨N, m, hm, -, -, -, h4⟩ := theorem2_halting M hM
    have := mt (hiff _).mpr h4
    rw [not_le] at this
    exact not_setContained_of_linear_perm hcode L M.row this S' T' hS' hT' h.setContained
  · intro h
    by_contra hM
    apply h
    apply prop5_pos
    refine valid14_perm ?_ hS' hT'
    apply valid14_of_entropy hcode
    intro X
    exact (hiff X.entropy).mp (theorem2_nonhalting_entropy M hM hL3 X)

/-- **Theorem 1 for one machine, for any order of the lists** `S_ℓ` and `T_j` (assuming
Lemma 3). -/
theorem machine_spec_perm (M : Machine Q Γ) {code : Obs (Sym Q Γ) → ℕ}
    (hcode : Function.Injective code) (hL3 : Lemma3 (Obs (Sym Q Γ)))
    (S' T' : List (Finset (Fin (nC code (form4 M.ruleSystem)))))
    (hS' : S'.Perm (Slist code (form4 M.ruleSystem)))
    (hT' : T'.Perm (Tlist code (form4 M.ruleSystem))) :
    M.Halts ↔ ¬ BagContained (Q1 S' T') (Q2 S' T') :=
  spec_perm_aux M hcode hL3 _ (ineq4_iff M.ruleSystem) S' T' hS' hT'

end Spec

/-! ### Machine codes -/

/-- Codes of machines: `(q, g, b, s, hl, dl)` describes a machine with states `Fin (q + 1)`
(start `s mod (q+1)`), letters `Fin (g + 1)` (blank `b mod (g+1)`), halting flags `hl` (missing
entries: not halting) and transition table `dl`, where entry `q' * (g + 1) + a` is
`(new state, new letter, move)` with moves `0 ↦ L`, `1 ↦ N`, otherwise `R` (missing entries:
`(0, 0, 1)`). -/
abbrev MCode := ℕ × ℕ × ℕ × ℕ × List Bool × List (ℕ × ℕ × ℕ)

/-- Decoding of moves. -/
def moveOf : ℕ → Move
  | 0 => .L
  | 1 => .N
  | _ => .R

/-- The machine with a given code. -/
def MCode.decode (c : MCode) : Machine (Fin (c.1 + 1)) (Fin (c.2.1 + 1)) where
  blank := ⟨c.2.2.1 % (c.2.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  start := ⟨c.2.2.2.1 % (c.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  halting q := c.2.2.2.2.1.getD q.1 false
  delta q a :=
    let t := c.2.2.2.2.2.getD (q.1 * (c.2.1 + 1) + a.1) (0, 0, 1)
    (⟨t.1 % (c.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
      ⟨t.2.1 % (c.2.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩, moveOf t.2.2)

/-- The halting problem for coded machines (on the blank tape). -/
def haltsCode (c : MCode) : Prop := c.decode.Halts

/-! ### Codings of observations -/

theorem boolToNat_injective : Function.Injective Bool.toNat := by
  intro x y h
  cases x <;> cases y <;> simp_all

/-- Coding of indices. -/
def idxCode (i : Idx) : ℕ := Nat.pair i.1.toNat i.2.val

theorem idxCode_injective : Function.Injective idxCode := by
  intro i j h
  simp only [idxCode, Nat.pair_eq_pair] at h
  obtain ⟨h1, h2⟩ := h
  exact Prod.ext (boolToNat_injective h1) (ZMod.val_injective _ h2)

/-- Coding of row symbols of a machine with states `Fin a` and letters `Fin b`. -/
def symCode {a b : ℕ} (s : Sym (Fin a) (Fin b)) : ℕ :=
  Nat.pair s.letter.1 (Nat.pair (match s.head with | none => 0 | some q => q.1 + 1)
    (Nat.pair s.lf.toNat (Nat.pair s.rf.toNat s.phase.1)))

theorem symCode_injective {a b : ℕ} : Function.Injective (symCode (a := a) (b := b)) := by
  rintro ⟨l, h, x, y, p⟩ ⟨l', h', x', y', p'⟩ e
  simp only [symCode, Nat.pair_eq_pair] at e
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  have hh : h = h' := by
    rcases h with _ | q <;> rcases h' with _ | q'
    · rfl
    · simp at e2
    · simp at e2
    · simp only [add_left_inj] at e2
      rw [Fin.ext e2]
  rw [Fin.ext e1, hh, boolToNat_injective e3, boolToNat_injective e4, Fin.ext e5]

/-- Coding of observations, given a coding of symbols. -/
def obsCode {Sym : Type} (sc : Sym → ℕ) : Obs Sym → ℕ
  | .X i => Nat.pair 0 (idxCode i)
  | .W i => Nat.pair 1 (idxCode i)
  | .E i j => Nat.pair 2 (Nat.pair (idxCode i) (idxCode j))
  | .Z i j => Nat.pair 3 (Nat.pair (idxCode i) (idxCode j))
  | .D i a r => Nat.pair 4 (Nat.pair (idxCode i) (Nat.pair (sc a) r))

theorem obsCode_injective {Sym : Type} {sc : Sym → ℕ} (hsc : Function.Injective sc) :
    Function.Injective (obsCode sc) := by
  intro o o' h
  cases o <;> cases o' <;> simp only [obsCode, Nat.pair_eq_pair] at h <;>
    (try omega) <;>
    first
    | (obtain ⟨-, h1⟩ := h; rw [idxCode_injective h1])
    | (obtain ⟨-, h1, h2⟩ := h; rw [idxCode_injective h1, idxCode_injective h2])
    | (obtain ⟨-, h1, h2, h3⟩ := h; rw [idxCode_injective h1, hsc h2, h3])

/-! ### Concrete queries -/

/-- Concrete Boolean conjunctive queries: atoms with relation names and variables in `ℕ`. -/
abbrev NCQ := CQ ℕ ℕ

/-- Bag containment of a pair of concrete queries. -/
def bagCont (p : NCQ × NCQ) : Prop := BagContained p.1 p.2

/-- Bag-set containment of a pair of concrete queries. -/
def setCont (p : NCQ × NCQ) : Prop := SetContained p.1 p.2

/-- Variables of `Q₁` as natural numbers. -/
def enc1 {q n : ℕ} (v : Fin q × Fin n) : ℕ := Nat.pair v.1 v.2

theorem enc1_injective {q n : ℕ} : Function.Injective (enc1 (q := q) (n := n)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [enc1, Nat.pair_eq_pair] at h
  rw [Fin.ext h.1, Fin.ext h.2]

/-- Variables of `Q₂` as natural numbers. -/
def enc2 {n : ℕ} (S T : List (Finset (Fin n))) : W2 S T → ℕ
  | Sum.inl v => 2 * Nat.pair v.1 v.2
  | Sum.inr ⟨ℓ, i⟩ => 2 * Nat.pair ℓ i + 1

theorem enc2_injective {n : ℕ} (S T : List (Finset (Fin n))) : Function.Injective (enc2 S T) := by
  rintro (⟨a, b⟩ | ⟨ℓ, i⟩) (⟨c, d⟩ | ⟨ℓ', i'⟩) h <;> simp only [enc2] at h
  · have := Nat.pair_eq_pair.mp (by omega : Nat.pair a b = Nat.pair c d)
    rw [Fin.ext this.1, Fin.ext this.2]
  · omega
  · omega
  · have := Nat.pair_eq_pair.mp (by omega : Nat.pair ℓ i = Nat.pair ℓ' i')
    have h1 : ℓ = ℓ' := Fin.ext this.1
    subst h1
    rw [Fin.ext this.2]

/-- The concrete queries `(Q₁, Q₂)` for a linear form `L` and a coding of its indices. -/
def reduceL {α : Type} [DecidableEq α] (code : α → ℕ) (L : LForm α) : NCQ × NCQ :=
  ((redQ1 code L).rename enc1, (redQ2 code L).rename (enc2 _ _))

/-- **The reduction**: a machine code to the pair of concrete queries `(Q₁, Q₂)`. -/
def reduce (c : MCode) : NCQ × NCQ := reduceL (obsCode symCode) (form4 c.decode.ruleSystem)

/-- Lemma 3 for every index type. -/
def Lemma3All : Prop := ∀ (α : Type) [DecidableEq α], Lemma3 α

/-- **Correctness of the reduction** (assuming Lemma 3). -/
theorem reduce_spec (hL3 : Lemma3All) (c : MCode) :
    (haltsCode c ↔ ¬ bagCont (reduce c)) ∧ (haltsCode c ↔ ¬ setCont (reduce c)) := by
  have h := machine_spec c.decode (obsCode_injective symCode_injective) (hL3 _)
  unfold haltsCode bagCont setCont reduce reduceL
  simp only
  rw [bagContained_rename_iff enc1_injective (enc2_injective _ _),
    setContained_rename_iff enc1_injective (enc2_injective _ _)]
  exact h

/-! ### Computability -/

/-- **Assumption:** halting of coded machines is r.e.-complete: every r.e. predicate many-one
reduces to it (Turing completeness of the machine model). -/
def HaltingComplete : Prop :=
  ∀ {α : Type} [Primcodable α] (p : α → Prop), REPred p → ManyOneReducible p haltsCode

/-- Undecidability of halting follows from completeness and the undecidability of the halting
problem for partial recursive codes (proved in Mathlib). -/
theorem haltingUndecidable_of_complete (hH : HaltingComplete) : ¬ ComputablePred haltsCode := by
  intro hc
  have hred := hH (fun c : Nat.Partrec.Code => (c.eval 0).Dom)
    (ComputablePred.halting_problem_re 0)
  exact ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible hred hc)

/-- **Theorem 1, undecidability** (bag and bag-set semantics), assuming Lemma 3, the
undecidability of halting and the computability of the reduction. -/
theorem theorem1_undecidable (hL3 : Lemma3All) (hH : ¬ ComputablePred haltsCode)
    (hF : Computable reduce) : ¬ ComputablePred bagCont ∧ ¬ ComputablePred setCont := by
  constructor
  · intro hb
    apply hH
    have h1 : ComputablePred fun c => bagCont (reduce c) :=
      ComputablePred.computable_of_manyOneReducible (ManyOneReducible.mk bagCont hF) hb
    have h2 := h1.not
    have e : (fun c => ¬ bagCont (reduce c)) = haltsCode := by
      funext c; exact propext (reduce_spec hL3 c).1.symm
    rwa [e] at h2
  · intro hs
    apply hH
    have h1 : ComputablePred fun c => setCont (reduce c) :=
      ComputablePred.computable_of_manyOneReducible (ManyOneReducible.mk setCont hF) hs
    have h2 := h1.not
    have e : (fun c => ¬ setCont (reduce c)) = haltsCode := by
      funext c; exact propext (reduce_spec hL3 c).2.symm
    rwa [e] at h2

/-- Co-r.e.-completeness under computable many-one reductions: the complement is r.e., and every
predicate with r.e. complement reduces to it. -/
def CoREComplete {β : Type} [Primcodable β] (q : β → Prop) : Prop :=
  REPred (fun b => ¬ q b) ∧
    ∀ {α : Type} [Primcodable α] (p : α → Prop), REPred (fun a => ¬ p a) → ManyOneReducible p q

/-- **Theorem 1** (co-r.e.-completeness for bag and for bag-set semantics), assuming Lemma 3,
r.e.-completeness of halting, computability of the reduction, and r.e.-ness of noncontainment. -/
theorem theorem1 (hL3 : Lemma3All) (hH : HaltingComplete) (hF : Computable reduce)
    (hREb : REPred fun p => ¬ bagCont p) (hREs : REPred fun p => ¬ setCont p) :
    CoREComplete bagCont ∧ CoREComplete setCont := by
  refine ⟨⟨hREb, fun p hp => ?_⟩, ⟨hREs, fun p hp => ?_⟩⟩
  · obtain ⟨g, hg, hpg⟩ := hH _ hp
    refine ⟨fun a => reduce (g a), hF.comp hg, fun a => ?_⟩
    have h1 : ¬ p a ↔ haltsCode (g a) := hpg a
    exact not_iff_not.mp (h1.trans (reduce_spec hL3 (g a)).1)
  · obtain ⟨g, hg, hpg⟩ := hH _ hp
    refine ⟨fun a => reduce (g a), hF.comp hg, fun a => ?_⟩
    have h1 : ¬ p a ↔ haltsCode (g a) := hpg a
    exact not_iff_not.mp (h1.trans (reduce_spec hL3 (g a)).2)

end CQC
