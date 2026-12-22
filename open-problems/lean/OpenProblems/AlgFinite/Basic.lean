import OpenProblems.Alg.Basic
import OpenProblems.GRA.Tuples

/-!
# 001, finite satisfiability: auxiliary lemmas

Auxiliary material for Lemma `alg:lem:bijections` (`OpenProblems.AlgFinite.Bijections`) and for
the reduction in the proof of Theorem `alg:thm:main` (`OpenProblems.AlgFinite.Reduction`) of the
manuscript *Satisfiability of the ordered algebraic fragment* (001):

* the operations `s`, `E` and `∩` on tuples of length two to four;
* `SymsIn P T`: every relation symbol occurring in `T` satisfies `P`. The relation that `T` denotes
  depends only on the interpretation of these symbols (`holds_congr`);
* structures given by list predicates (`ofListPred`), and the change of the interpretation of one
  symbol (`setSym`);
* the right lift `T⁺` of Section "Normalization and sections" of the manuscript: a `(k+1)`-ary
  predicate constrained by `∃T⁺ = T = ∀T⁺`. These two equations (`liftEqs`) hold exactly when
  `T⁺(ā, b) ↔ T(ā)` (`holds_liftEqs`);
* the sizes of the abbreviations `∀ᵏ`, `∪`, `⊤`, `⊥` and of equations.
-/

namespace OpenProblems

open Dissertation

namespace AlgFinite

open GRA GRA.Term Alg

variable {τ : Vocab} {A : Type}

/-! ### The operations on explicit tuples -/

section Tuples

variable {I : τ.Interp A}

theorem holds_swap_two {T : Term τ} (h : 2 ≤ T.arity) {a b : A} :
    Holds I (swap T) [a, b] ↔ Holds I T [b, a] :=
  holds_swap_snoc (l := []) (a := a) (b := b) h

theorem holds_swap_three {T : Term τ} (h : 2 ≤ T.arity) {x a b : A} :
    Holds I (swap T) [x, a, b] ↔ Holds I T [x, b, a] :=
  holds_swap_snoc (l := [x]) (a := a) (b := b) h

theorem holds_swap_four {T : Term τ} (h : 2 ≤ T.arity) {x y a b : A} :
    Holds I (swap T) [x, y, a, b] ↔ Holds I T [x, y, b, a] :=
  holds_swap_snoc (l := [x, y]) (a := a) (b := b) h

theorem holds_eq_two {T : Term τ} (h : 2 ≤ T.arity) {a b : A} :
    Holds I (eq T) [a, b] ↔ Holds I T [a, b] ∧ a = b :=
  holds_eq_snoc (l := []) (a := a) (b := b) h

theorem holds_eq_four {T : Term τ} (h : 2 ≤ T.arity) {x y a b : A} :
    Holds I (eq T) [x, y, a, b] ↔ Holds I T [x, y, a, b] ∧ a = b :=
  holds_eq_snoc (l := [x, y]) (a := a) (b := b) h

theorem holds_inter_of_eq {S T : Term τ} (h : S.arity = T.arity) {l : List A} :
    Holds I (inter S T) l ↔ Holds I S l ∧ Holds I T l :=
  ⟨fun hh => hh.2, fun hh => ⟨h, hh⟩⟩

theorem arity_inter_of_eq {S T : Term τ} (h : S.arity = T.arity) :
    (inter S T).arity = S.arity := by
  simp [arity, h]

theorem arity_inter_of_zero {S T : Term τ} (h : S.arity = 0) : (inter S T).arity = 0 := by
  show (if S.arity = T.arity then S.arity else 0) = 0
  split_ifs <;> simp [h]

/-- On nullary relations, `∩` is conjunction. -/
theorem holds_inter_nil {S T : Term τ} (hS : S.arity = 0) (hT : T.arity = 0) :
    Holds I (inter S T) ([] : List A) ↔ Holds I S [] ∧ Holds I T [] :=
  holds_inter_of_eq (hS.trans hT.symm)

theorem forall_length_one {P : List A → Prop} :
    (∀ l : List A, l.length = 1 → P l) ↔ ∀ a, P [a] :=
  ⟨fun h a => h [a] rfl, fun h l hl => by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
    exact h a⟩

theorem forall_length_two {P : List A → Prop} :
    (∀ l : List A, l.length = 2 → P l) ↔ ∀ a b, P [a, b] :=
  ⟨fun h a b => h [a, b] rfl, fun h l hl => by
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
    exact h a b⟩

theorem forall_length_three {P : List A → Prop} :
    (∀ l : List A, l.length = 3 → P l) ↔ ∀ a b c, P [a, b, c] :=
  ⟨fun h a b c => h [a, b, c] rfl, fun h l hl => by
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hl
    exact h a b c⟩

end Tuples

/-! ### The symbols of a term -/

/-- `SymsIn P T`: every relation symbol occurring in `T` satisfies `P`. -/
def SymsIn (P : τ.Sym → Prop) : Term τ → Prop
  | .atom R => P R
  | .diag => True
  | .swap T => SymsIn P T
  | .eq T => SymsIn P T
  | .subst T => SymsIn P T
  | .neg T => SymsIn P T
  | .join S T => SymsIn P S ∧ SymsIn P T
  | .proj T => SymsIn P T
  | .cyl T U => SymsIn P T ∧ SymsIn P U
  | .inter S T => SymsIn P S ∧ SymsIn P T
  | .test T Q => SymsIn P T ∧ SymsIn P Q

/-- The relation that a term denotes depends only on the interpretation of its symbols. -/
theorem holds_congr {P : τ.Sym → Prop} {I J : τ.Interp A} (hIJ : ∀ R, P R → I R = J R) :
    ∀ T : Term τ, SymsIn P T → ∀ l : List A, (Holds I T l ↔ Holds J T l) := by
  intro T
  induction T with
  | atom R =>
    intro h l
    simp only [Holds, hIJ R h]
  | diag => intro _ l; exact Iff.rfl
  | swap T ih => intro h l; simp only [Holds, ih h]
  | eq T ih => intro h l; simp only [Holds, ih h]
  | subst T ih => intro h l; simp only [Holds, ih h]
  | neg T ih => intro h l; simp only [Holds, ih h]
  | join S T ihS ihT => intro h l; simp only [Holds, ihS h.1, ihT h.2]
  | proj T ih => intro h l; simp only [Holds, ih h]
  | cyl T U ihT ihU => intro h l; simp only [Holds, ihT h.1, ihU h.2]
  | inter S T ihS ihT => intro h l; simp only [Holds, ihS h.1, ihT h.2]
  | test T Q ihT ihQ => intro h l; simp only [Holds, ihT h.1, ihQ h.2]

theorem symsIn_of_forall {P : τ.Sym → Prop} (h : ∀ c, P c) (T : Term τ) : SymsIn P T := by
  induction T with
  | atom R => exact h R
  | diag => trivial
  | swap T ih => exact ih
  | eq T ih => exact ih
  | subst T ih => exact ih
  | neg T ih => exact ih
  | join S T ihS ihT => exact ⟨ihS, ihT⟩
  | proj T ih => exact ih
  | cyl T U ihT ihU => exact ⟨ihT, ihU⟩
  | inter S T ihS ihT => exact ⟨ihS, ihT⟩
  | test T Q ihT ihQ => exact ⟨ihT, ihQ⟩

theorem holds_atom_congr {I J : τ.Interp A} {c : τ.Sym} (h : I c = J c) {l : List A} :
    Holds I (atom c) l ↔ Holds J (atom c) l := by
  simp only [Holds, h]

/-! ### Structures from list predicates -/

/-- The structure in which the symbol `c` holds of the tuple `l` iff `F c l`. -/
def ofListPred (F : τ.Sym → List A → Prop) : τ.Interp A := fun c v => F c (List.ofFn v)

theorem holds_ofListPred {F : τ.Sym → List A → Prop} {c : τ.Sym} {l : List A} :
    Holds (ofListPred F) (atom c) l ↔ l.length = τ.arity c ∧ F c l := by
  constructor
  · rintro ⟨h, hF⟩
    have hF' : F c (List.ofFn fun i => l.get (Fin.cast h.symm i)) := hF
    rw [ofFn_get_cast h] at hF'
    exact ⟨h, hF'⟩
  · rintro ⟨h, hF⟩
    refine ⟨h, ?_⟩
    show F c (List.ofFn fun i => l.get (Fin.cast h.symm i))
    rw [ofFn_get_cast h]
    exact hF

/-- The structure `I` with the symbol `c` reinterpreted by the list predicate `f`. -/
def setSym (I : τ.Interp A) (c : τ.Sym) (f : List A → Prop) : τ.Interp A :=
  fun R v => (R = c → f (List.ofFn v)) ∧ (R ≠ c → I R v)

theorem setSym_of_ne {I : τ.Interp A} {c R : τ.Sym} {f : List A → Prop} (h : R ≠ c) :
    setSym I c f R = I R := by
  funext v
  simp [setSym, h]

theorem holds_setSym_self {I : τ.Interp A} {c : τ.Sym} {f : List A → Prop} {l : List A} :
    Holds (setSym I c f) (atom c) l ↔ l.length = τ.arity c ∧ f l := by
  constructor
  · rintro ⟨h, h1, -⟩
    have hf : f (List.ofFn fun i => l.get (Fin.cast h.symm i)) := h1 rfl
    rw [ofFn_get_cast h] at hf
    exact ⟨h, hf⟩
  · rintro ⟨h, hf⟩
    refine ⟨h, fun _ => ?_, fun hc => absurd rfl hc⟩
    rw [ofFn_get_cast h]
    exact hf

/-! ### Right lifts -/

/-- The defining equations `∃T⁺ = T` and `T = ∀T⁺` of a right lift `Tp = T⁺` of `T` (Section
"Normalization and sections"), conjoined with `∩`. -/
def liftEqs (T Tp : Term τ) : Term τ := inter (eqn (proj Tp) T) (eqn T (all Tp))

theorem arity_liftEqs (T Tp : Term τ) : (liftEqs T Tp).arity = 0 :=
  arity_inter_of_zero (arity_eqn _ _)

/-- `∃T⁺ = T = ∀T⁺` holds iff `T⁺(ā, b) ↔ T(ā)` for all `ā, b`. -/
theorem holds_liftEqs {I : τ.Interp A} {T Tp : Term τ} (hT : 1 ≤ T.arity)
    (hTp : Tp.arity = T.arity + 1) :
    Holds I (liftEqs T Tp) [] ↔
      ∀ l : List A, l.length = T.arity → ∀ a, (Holds I Tp (l ++ [a]) ↔ Holds I T l) := by
  have hp : (proj Tp).arity = T.arity := by
    show Tp.arity - 1 = T.arity
    omega
  have ha : (all Tp).arity = T.arity := by
    rw [arity_all]
    omega
  have h1 : 1 ≤ Tp.arity := by omega
  rw [liftEqs, holds_inter_nil (arity_eqn _ _) (arity_eqn _ _), holds_eqn hp, holds_eqn ha.symm,
    hp]
  constructor
  · rintro ⟨hA, hB⟩ l hl a
    have e1 := hA l hl
    have e2 := hB l hl
    rw [holds_proj_of_pos h1] at e1
    rw [holds_all h1 (by omega)] at e2
    exact ⟨fun h => e1.mp ⟨a, h⟩, fun h => e2.mp h a⟩
  · intro h
    refine ⟨fun l hl => ?_, fun l hl => ?_⟩
    · rw [holds_proj_of_pos h1]
      constructor
      · rintro ⟨a, ha⟩
        exact (h l hl a).mp ha
      · intro hT'
        obtain ⟨x, -⟩ := List.exists_mem_of_length_pos (l := l) (by omega)
        exact ⟨x, (h l hl x).mpr hT'⟩
    · rw [holds_all h1 (by omega)]
      constructor
      · intro hT' a
        exact (h l hl a).mpr hT'
      · intro hall
        obtain ⟨x, -⟩ := List.exists_mem_of_length_pos (l := l) (by omega)
        exact (h l hl x).mp (hall x)

/-! ### Sizes -/

theorem size_allN (n : ℕ) (T : Term τ) : (allN n T).size = T.size + 3 * n := by
  induction n with
  | zero => simp [allN]
  | succ n ih =>
    show (Term.all^[n + 1] T).size = _
    rw [Function.iterate_succ_apply']
    change (allN n T).size + 1 + 1 + 1 = _
    rw [ih]
    omega

theorem size_union (T P : Term τ) : (union T P).size = T.size + P.size + 4 := by
  simp only [union, size]
  omega

theorem size_top (X : Term τ) : (top X).size = 2 * X.size + 5 := by
  rw [top, size_union]
  simp only [size]
  omega

theorem size_bot (X : Term τ) : (bot X).size = 2 * X.size + 2 := by
  simp only [bot, size]
  omega

theorem size_eqn (T S : Term τ) : (eqn T S).size = 2 * T.size + 2 * S.size + 3 * T.arity + 8 := by
  rw [eqn, size_allN, size_union]
  simp only [size]
  omega

end AlgFinite

end OpenProblems
