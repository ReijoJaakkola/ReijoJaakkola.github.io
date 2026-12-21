import Dissertation.LFP1.ToSCL
import Dissertation.SCL.Determined.Small
import Dissertation.SCL.Control
import Mathlib.Tactic.Ring

/-!
# `SCL ≤ LFP₁` with a quadratic translation (Theorem 4.21, second half)

Dissertation p. 101: the Verifier's winning positions of the evaluation game are the least fixed
point of one first-order formula; a position is a subformula occurrence, a polarity and the values
of the variables. For a polynomial translation the proof uses two auxiliary elements `z ≠ o`, and
handles structures with one element by a separate sentence `Θ`.

Here, for a fixed finite vocabulary:
* the *registers* `v̄` are the variables of `φ`; the *nodes* are the pairs `(p, #)` of a path of `φ`
  and a polarity;
* a position `(p, s, #)` is encoded by the tuple `(t̄, s(v̄))`, where `t̄` has one entry per node: `o`
  at the node `(p, #)` and `z` at every other node (`enc`);
* the body of the fixed point is `⋁_nodes (t_{(p,#)} = o ∧ step(p, #))`, where `step(p, #)` says that
  the position is a controllable predecessor of positions in the fixed point (`sat_step`);
* the least fixed point contains exactly the encodings of winning positions
  (`mem_attr_iff_lfpRel`);
* `tr φ = Θ ∨ ∃z∃o(z ≠ o ∧ [LFP_{X,t̄v̄} body](tag(root), v̄))` with `Θ = delta φ`
  (`SCL/Determined/Small.lean`) for one-element structures (`sat_tr`).

The length of `tr φ` is at most `c (|φ| + 1)²` (`len_tr`), where `c` depends only on the vocabulary:
`Θ` is a disjunction over the at most `2^|τ|` one-element structures. This gives
`scl_le_lfp1`, and with `lfp1_le_scl` (`LFP1/ToSCL.lean`), **Theorem 4.21** (`scl_equiv_lfp1`).

**Not yet author-audited.**
-/

universe u

namespace Dissertation

open SCL SCL.Formula

@[simp] theorem Vocab.ext_arity_some (τ : Vocab) (n : ℕ) (R : τ.Sym) :
    (τ.ext n).arity (some R) = τ.arity R := rfl

namespace SCL.Formula

variable {τ : Vocab}

/-- The variable occurrences of a formula. -/
def varList : Formula τ ℕ → List ℕ
  | rel _ ys => List.ofFn ys
  | eq x y => [x, y]
  | neg φ => φ.varList
  | conj φ ψ => φ.varList ++ ψ.varList
  | disj φ ψ => φ.varList ++ ψ.varList
  | ex x φ => x :: φ.varList
  | all x φ => x :: φ.varList
  | claim _ => []
  | label _ φ => φ.varList

theorem varList_child {ψ χ : Formula τ ℕ} {b : Bool} (h : ψ.child b = some χ) :
    ∀ v ∈ χ.varList, v ∈ ψ.varList := by
  intro v hv
  cases ψ <;> cases b <;> simp only [child, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [varList, hv]

theorem varList_subAt : ∀ {φ ψ : Formula τ ℕ} {p : List Bool}, φ.subAt p = some ψ →
    ∀ v ∈ ψ.varList, v ∈ φ.varList
  | φ, ψ, [], h => by
    simp only [subAt_nil, Option.some.injEq] at h
    subst h
    exact fun v hv => hv
  | φ, ψ, b :: p, h => by
    simp only [subAt] at h
    cases hc : φ.child b with
    | none => simp [hc] at h
    | some χ =>
      simp only [hc] at h
      exact fun v hv => varList_child hc v (varList_subAt h v hv)

theorem len_child {ψ χ : Formula τ ℕ} {b : Bool} (h : ψ.child b = some χ) : χ.len ≤ ψ.len := by
  cases ψ <;> cases b <;> simp only [child, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [len] <;> omega

theorem len_subAt : ∀ {φ ψ : Formula τ ℕ} {p : List Bool}, φ.subAt p = some ψ → ψ.len ≤ φ.len
  | φ, ψ, [], h => by
    simp only [subAt_nil, Option.some.injEq] at h
    subst h
    exact le_rfl
  | φ, ψ, b :: p, h => by
    simp only [subAt] at h
    cases hc : φ.child b with
    | none => simp [hc] at h
    | some χ =>
      simp only [hc] at h
      exact (len_subAt h).trans (len_child hc)

theorem length_varList_le : ∀ φ : Formula τ ℕ, φ.varList.length ≤ φ.len
  | rel _ ys => by simp [varList, len]
  | eq _ _ => by simp [varList, len]
  | neg φ => by
    have := length_varList_le φ
    simp only [varList, len]
    omega
  | conj φ ψ => by
    have := length_varList_le φ
    have := length_varList_le ψ
    simp only [varList, len, List.length_append]
    omega
  | disj φ ψ => by
    have := length_varList_le φ
    have := length_varList_le ψ
    simp only [varList, len, List.length_append]
    omega
  | ex _ φ => by
    have := length_varList_le φ
    simp only [varList, len, List.length_cons]
    omega
  | all _ φ => by
    have := length_varList_le φ
    simp only [varList, len, List.length_cons]
    omega
  | claim _ => by simp [varList, len]
  | label _ φ => by
    have := length_varList_le φ
    simp only [varList, len]
    omega

theorem XPol_disjList {n : ℕ} {ff : Formula (τ.ext n) ℕ} {b : Bool} (hff : ff.XPol b) :
    ∀ ds : List (Formula (τ.ext n) ℕ), (∀ d ∈ ds, d.XPol b) → (disjList ff ds).XPol b
  | [], _ => hff
  | d :: ds, h => ⟨h d List.mem_cons_self,
      XPol_disjList hff ds fun d' hd' => h d' (List.mem_cons_of_mem _ hd')⟩

theorem labelFree_conjList {tt : Formula τ ℕ} (htt : tt.LabelFree) :
    ∀ ds : List (Formula τ ℕ), (∀ d ∈ ds, d.LabelFree) → (conjList tt ds).LabelFree
  | [], _ => htt
  | d :: ds, h => ⟨h d List.mem_cons_self,
      labelFree_conjList htt ds fun d' hd' => h d' (List.mem_cons_of_mem _ hd')⟩

theorem len_disjList_le {ff : Formula τ ℕ} {B : ℕ} :
    ∀ ds : List (Formula τ ℕ), (∀ d ∈ ds, d.len + 1 ≤ B) →
      (disjList ff ds).len ≤ ff.len + ds.length * B
  | [], _ => by simp [disjList]
  | d :: ds, h => by
    have h1 := h d List.mem_cons_self
    have h2 := len_disjList_le (ff := ff) (B := B) ds fun d' hd' => h d' (List.mem_cons_of_mem _ hd')
    have h3 : (ds.length + 1) * B = ds.length * B + B := by ring
    simp only [disjList, len, List.length_cons]
    omega

theorem len_conjList_le {tt : Formula τ ℕ} {B : ℕ} :
    ∀ ds : List (Formula τ ℕ), (∀ d ∈ ds, d.len + 1 ≤ B) →
      (conjList tt ds).len ≤ tt.len + ds.length * B
  | [], _ => by simp [conjList]
  | d :: ds, h => by
    have h1 := h d List.mem_cons_self
    have h2 := len_conjList_le (tt := tt) (B := B) ds fun d' hd' => h d' (List.mem_cons_of_mem _ hd')
    have h3 : (ds.length + 1) * B = ds.length * B + B := by ring
    simp only [conjList, len, List.length_cons]
    omega

end SCL.Formula

namespace ToLFP1

open SCL.Determined

variable {τ : Vocab} (φ : Formula τ ℕ)

/-! ### The translation -/

/-- The registers: the variables of `φ`, without repetitions. -/
def regs : List ℕ := φ.varList.dedup

/-- A bound above all variables of `φ`. -/
def base : ℕ := φ.varList.sum + 1

/-- The auxiliary variables `z` and `o`, and the tag variables. -/
def zV : ℕ := base φ
def oV : ℕ := base φ + 1
def cV (j : ℕ) : ℕ := base φ + 2 + j

/-- The nodes: pairs of a path of `φ` and a polarity. -/
def nodes : List (List Bool × Bool) :=
  φ.paths.map (fun p => (p, true)) ++ φ.paths.map (fun p => (p, false))

/-- The number of tag entries. -/
abbrev nT : ℕ := (nodes φ).length

/-- The number of registers. -/
abbrev nR : ℕ := (regs φ).length

/-- The arity of the fixed point. -/
abbrev nA : ℕ := nT φ + nR φ

def node (j : Fin (nT φ)) : List Bool × Bool := (nodes φ)[j.1]'j.2

def regsF (i : Fin (nR φ)) : ℕ := (regs φ)[i.1]'i.2

/-- The tag of a node: `o` at that node, `z` at the others. -/
def tagF (nd : List Bool × Bool) (j : Fin (nT φ)) : ℕ := if node φ j = nd then oV φ else zV φ

/-- The fixed-point variables: the tag variables, then the registers. -/
def xs : Fin (nA φ) → ℕ := Fin.append (fun j : Fin (nT φ) => cV φ j) (regsF φ)

/-- `X(tag(q, b), v̄)`: the position at `(q, b)` with the current values of the registers. -/
def nxt (q : List Bool) (b : Bool) : Formula (τ.ext (nA φ)) ℕ :=
  .rel none (Fin.append (tagF φ (q, b)) (regsF φ))

/-- The step at a node whose occurrence is `ψ`. -/
def stepAt (p : List Bool) : Formula τ ℕ → Bool → Formula (τ.ext (nA φ)) ℕ
  | .rel R ys, true => .rel (some R) ys
  | .rel R ys, false => .neg (.rel (some R) ys)
  | .eq x y, true => .eq x y
  | .eq x y, false => .neg (.eq x y)
  | .neg _, pol => nxt φ (p ++ [false]) (!pol)
  | .conj _ _, true => .conj (nxt φ (p ++ [false]) true) (nxt φ (p ++ [true]) true)
  | .conj _ _, false => .disj (nxt φ (p ++ [false]) false) (nxt φ (p ++ [true]) false)
  | .disj _ _, true => .disj (nxt φ (p ++ [false]) true) (nxt φ (p ++ [true]) true)
  | .disj _ _, false => .conj (nxt φ (p ++ [false]) false) (nxt φ (p ++ [true]) false)
  | .ex x _, true => .ex x (nxt φ (p ++ [false]) true)
  | .ex x _, false => .all x (nxt φ (p ++ [false]) false)
  | .all x _, true => .all x (nxt φ (p ++ [false]) true)
  | .all x _, false => .ex x (nxt φ (p ++ [false]) false)
  | .claim L, pol => nxt φ ((ref φ L p).getD p) pol
  | .label _ _, pol => nxt φ (p ++ [false]) pol

/-- The step at the node `(p, #)`. -/
def step (p : List Bool) (pol : Bool) : Formula (τ.ext (nA φ)) ℕ :=
  match φ.subAt p with
  | some ψ => stepAt φ p ψ pol
  | none => nxt φ p pol

/-- The body of the fixed point. -/
def body : Formula (τ.ext (nA φ)) ℕ :=
  disjList (.neg (.eq (oV φ) (oV φ)))
    ((List.finRange (nT φ)).map fun j : Fin (nT φ) =>
      .conj (.eq (cV φ j) (oV φ)) (step φ (node φ j).1 (node φ j).2))

/-- The root: the tag of `([], +)`, and the registers. -/
def us : Fin (nA φ) → ℕ := Fin.append (tagF φ ([], true)) (regsF φ)

/-- **The `LFP₁` formula of an SCL formula.** -/
noncomputable def tr [Fintype τ.Sym] : LFP1 τ :=
  .disj (.fo (delta φ)) (.ex (zV φ) (.ex (oV φ)
    (.conj (.fo (.neg (.eq (zV φ) (oV φ)))) (.lfp (nA φ) (xs φ) (body φ) (us φ)))))

/-! ### Fresh variables, nodes, registers -/

theorem lt_base {v : ℕ} (hv : v ∈ φ.varList) : v < base φ := by
  have := PF.le_sum_of_mem' hv
  unfold base
  omega

theorem regsF_mem (i : Fin (nR φ)) : regsF φ i ∈ φ.varList :=
  List.mem_dedup.1 (List.getElem_mem i.2)

theorem regsF_lt (i : Fin (nR φ)) : regsF φ i < base φ := lt_base φ (regsF_mem φ i)

theorem exists_regsF {v : ℕ} (hv : v ∈ φ.varList) : ∃ i, regsF φ i = v := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem (List.mem_dedup.2 hv)
  exact ⟨⟨i, hi⟩, he⟩

theorem regsF_injective : Function.Injective (regsF φ) := fun i j h =>
  Fin.ext ((List.Nodup.getElem_inj_iff (List.nodup_dedup φ.varList)).1 h)

theorem xs_injective : Function.Injective (xs φ) := by
  intro i i' h
  induction i using Fin.addCases with
  | left j =>
    induction i' using Fin.addCases with
    | left j' =>
      have h' : cV φ j = cV φ j' := by simpa [xs] using h
      unfold cV at h'
      have : j = j' := Fin.ext (by omega)
      rw [this]
    | right r' =>
      have h' : cV φ j = regsF φ r' := by simpa [xs] using h
      have := regsF_lt φ r'
      unfold cV at h'
      exfalso
      omega
  | right r =>
    induction i' using Fin.addCases with
    | left j' =>
      have h' : regsF φ r = cV φ j' := by simpa [xs] using h
      have := regsF_lt φ r
      unfold cV at h'
      exfalso
      omega
    | right r' =>
      have h' : regsF φ r = regsF φ r' := by simpa [xs] using h
      rw [regsF_injective φ h']

theorem zV_not_mem : zV φ ∉ Set.range (xs φ) := by
  rintro ⟨i, hi⟩
  induction i using Fin.addCases with
  | left j =>
    have h' : cV φ j = zV φ := by simpa [xs] using hi
    unfold cV zV at h'
    omega
  | right r =>
    have h' : regsF φ r = zV φ := by simpa [xs] using hi
    have := regsF_lt φ r
    unfold zV at h'
    omega

theorem oV_not_mem : oV φ ∉ Set.range (xs φ) := by
  rintro ⟨i, hi⟩
  induction i using Fin.addCases with
  | left j =>
    have h' : cV φ j = oV φ := by simpa [xs] using hi
    unfold cV oV at h'
    omega
  | right r =>
    have h' : regsF φ r = oV φ := by simpa [xs] using hi
    have := regsF_lt φ r
    unfold oV at h'
    omega

theorem zV_ne_oV : zV φ ≠ oV φ := by
  unfold zV oV
  omega

theorem mem_nodes {p : List Bool} {pol : Bool} : (p, pol) ∈ nodes φ ↔ p ∈ φ.paths := by
  cases pol <;> simp [nodes]

theorem exists_node {nd : List Bool × Bool} (h : nd ∈ nodes φ) : ∃ j, node φ j = nd := by
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem h
  exact ⟨⟨j, hj⟩, he⟩

theorem nil_mem_paths : ([] : List Bool) ∈ φ.paths := mem_paths_iff.2 (by simp)

theorem upd_zV {A : Type u} (s : ℕ → A) (zv ov : A) :
    Function.update (Function.update s (zV φ) zv) (oV φ) ov (zV φ) = zv := by
  rw [Function.update_of_ne (zV_ne_oV φ), Function.update_self]

theorem upd_oV {A : Type u} (s : ℕ → A) (zv ov : A) :
    Function.update (Function.update s (zV φ) zv) (oV φ) ov (oV φ) = ov :=
  Function.update_self _ _ _

theorem upd_reg {A : Type u} (s : ℕ → A) (zv ov : A) {v : ℕ} (hv : v ∈ φ.varList) :
    Function.update (Function.update s (zV φ) zv) (oV φ) ov v = s v := by
  have h := lt_base φ hv
  have h1 : v ≠ oV φ := by
    unfold oV
    omega
  have h2 : v ≠ zV φ := by
    unfold zV
    omega
  rw [Function.update_of_ne h1, Function.update_of_ne h2]

theorem step_eq {p : List Bool} {ψ : Formula τ ℕ} (h : φ.subAt p = some ψ) (pol : Bool) :
    step φ p pol = stepAt φ p ψ pol := by
  simp only [step, h]

/-! ### Positivity -/

theorem nxt_XPol (q : List Bool) (b : Bool) : (nxt φ q b).XPol true := by
  simp [nxt, XPol]

theorem stepAt_XPol (p : List Bool) (ψ : Formula τ ℕ) (pol : Bool) :
    (stepAt φ p ψ pol).XPol true := by
  cases ψ <;> cases pol <;> simp only [stepAt, XPol, nxt_XPol] <;> trivial

theorem step_XPol (p : List Bool) (pol : Bool) : (step φ p pol).XPol true := by
  cases h : φ.subAt p with
  | none =>
    simp only [step, h]
    exact nxt_XPol φ p pol
  | some ψ =>
    rw [step_eq φ h]
    exact stepAt_XPol φ p ψ pol

theorem body_XPol : (body φ).XPol true := by
  refine XPol_disjList (by trivial) _ fun d hd => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hd
  exact ⟨trivial, step_XPol φ _ _⟩

/-! ### The game -/

section Game

variable {A : Type u} (I : τ.Interp A)

theorem mem_cpre_iff {θ : Formula τ ℕ} {c : Pos ℕ A} {S : Set (Pos ℕ A)} :
    c ∈ (arena I θ).cpre .ver S ↔ (owner I θ c = .ver ∧ ∃ w, Move θ c w ∧ w ∈ S) ∨
      (owner I θ c ≠ .ver ∧ ∀ w, Move θ c w → w ∈ S) := Iff.rfl

theorem cpre_congr {θ : Formula τ ℕ} {c : Pos ℕ A} {S S' : Set (Pos ℕ A)}
    (h : ∀ w, Move θ c w → (w ∈ S ↔ w ∈ S')) :
    c ∈ (arena I θ).cpre .ver S ↔ c ∈ (arena I θ).cpre .ver S' := by
  rw [mem_cpre_iff, mem_cpre_iff]
  constructor
  · rintro (⟨ho, w, hw, hS⟩ | ⟨ho, hall⟩)
    · exact Or.inl ⟨ho, w, hw, (h w hw).1 hS⟩
    · exact Or.inr ⟨ho, fun w hw => (h w hw).1 (hall w hw)⟩
  · rintro (⟨ho, w, hw, hS⟩ | ⟨ho, hall⟩)
    · exact Or.inl ⟨ho, w, hw, (h w hw).2 hS⟩
    · exact Or.inr ⟨ho, fun w hw => (h w hw).2 (hall w hw)⟩

theorem cpre_unique {θ : Formula τ ℕ} {c c' : Pos ℕ A} {S : Set (Pos ℕ A)}
    (h : ∀ w, Move θ c w ↔ w = c') : c ∈ (arena I θ).cpre .ver S ↔ c' ∈ S := by
  rw [mem_cpre_iff]
  constructor
  · rintro (⟨_, w, hw, hS⟩ | ⟨_, hall⟩)
    · rw [(h w).1 hw] at hS
      exact hS
    · exact hall c' ((h c').2 rfl)
  · intro hc'
    by_cases ho : owner I θ c = .ver
    · exact Or.inl ⟨ho, c', (h c').2 rfl, hc'⟩
    · refine Or.inr ⟨ho, fun w hw => ?_⟩
      rw [(h w).1 hw]
      exact hc'

theorem cpre_deadEnd {θ : Formula τ ℕ} {c : Pos ℕ A} {S : Set (Pos ℕ A)}
    (h : ∀ w, ¬ Move θ c w) : c ∈ (arena I θ).cpre .ver S ↔ owner I θ c ≠ .ver := by
  rw [mem_cpre_iff]
  constructor
  · rintro (⟨_, w, hw, _⟩ | ⟨ho, _⟩)
    · exact (h w hw).elim
    · exact ho
  · intro ho
    exact Or.inr ⟨ho, fun w hw => (h w hw).elim⟩

theorem cpre_or {θ : Formula τ ℕ} {c c₁ c₂ : Pos ℕ A} {S : Set (Pos ℕ A)}
    (ho : owner I θ c = .ver) (h : ∀ w, Move θ c w ↔ w = c₁ ∨ w = c₂) :
    c ∈ (arena I θ).cpre .ver S ↔ c₁ ∈ S ∨ c₂ ∈ S := by
  rw [mem_cpre_iff]
  constructor
  · rintro (⟨_, w, hw, hS⟩ | ⟨ho', _⟩)
    · rcases (h w).1 hw with rfl | rfl
      · exact Or.inl hS
      · exact Or.inr hS
    · exact absurd ho ho'
  · rintro (h₁ | h₂)
    · exact Or.inl ⟨ho, c₁, (h c₁).2 (Or.inl rfl), h₁⟩
    · exact Or.inl ⟨ho, c₂, (h c₂).2 (Or.inr rfl), h₂⟩

theorem cpre_and {θ : Formula τ ℕ} {c c₁ c₂ : Pos ℕ A} {S : Set (Pos ℕ A)}
    (ho : owner I θ c ≠ .ver) (h : ∀ w, Move θ c w ↔ w = c₁ ∨ w = c₂) :
    c ∈ (arena I θ).cpre .ver S ↔ c₁ ∈ S ∧ c₂ ∈ S := by
  rw [mem_cpre_iff]
  constructor
  · rintro (⟨ho', _⟩ | ⟨_, hall⟩)
    · exact absurd ho' ho
    · exact ⟨hall c₁ ((h c₁).2 (Or.inl rfl)), hall c₂ ((h c₂).2 (Or.inr rfl))⟩
  · rintro ⟨h₁, h₂⟩
    refine Or.inr ⟨ho, fun w hw => ?_⟩
    rcases (h w).1 hw with rfl | rfl
    · exact h₁
    · exact h₂

theorem cpre_exists {θ : Formula τ ℕ} {c : Pos ℕ A} {f : A → Pos ℕ A} {S : Set (Pos ℕ A)}
    (ho : owner I θ c = .ver) (h : ∀ w, Move θ c w ↔ ∃ a, w = f a) :
    c ∈ (arena I θ).cpre .ver S ↔ ∃ a, f a ∈ S := by
  rw [mem_cpre_iff]
  constructor
  · rintro (⟨_, w, hw, hS⟩ | ⟨ho', _⟩)
    · obtain ⟨a, rfl⟩ := (h w).1 hw
      exact ⟨a, hS⟩
    · exact absurd ho ho'
  · rintro ⟨a, ha⟩
    exact Or.inl ⟨ho, f a, (h _).2 ⟨a, rfl⟩, ha⟩

theorem cpre_forall {θ : Formula τ ℕ} {c : Pos ℕ A} {f : A → Pos ℕ A} {S : Set (Pos ℕ A)}
    (ho : owner I θ c ≠ .ver) (h : ∀ w, Move θ c w ↔ ∃ a, w = f a) :
    c ∈ (arena I θ).cpre .ver S ↔ ∀ a, f a ∈ S := by
  rw [mem_cpre_iff]
  constructor
  · rintro (⟨ho', _⟩ | ⟨_, hall⟩)
    · exact absurd ho' ho
    · exact fun a => hall _ ((h _).2 ⟨a, rfl⟩)
  · intro hS
    refine Or.inr ⟨ho, fun w hw => ?_⟩
    obtain ⟨a, rfl⟩ := (h w).1 hw
    exact hS a

/-- Moves from a position on a path of `φ` lead to positions on paths of `φ`. -/
theorem move_valid {c w : Pos ℕ A} (hc : c.path ∈ φ.paths) (hm : Move φ c w) :
    w.path ∈ φ.paths := by
  obtain ⟨ψ, hψ⟩ := Option.isSome_iff_exists.1 (mem_paths_iff.1 hc)
  have hchild : ∀ b χ, ψ.child b = some χ → c.path ++ [b] ∈ φ.paths := fun b χ h =>
    mem_paths_iff.2 (by simp [subAt_snoc_of_eq hψ, h])
  cases ψ with
  | rel R ys => simp [Move, hψ] at hm
  | eq x y => simp [Move, hψ] at hm
  | neg χ =>
    simp only [Move, hψ] at hm
    subst hm
    exact hchild false χ rfl
  | conj χ₁ χ₂ =>
    simp only [Move, hψ] at hm
    obtain ⟨b, rfl⟩ := hm
    cases b
    · exact hchild false χ₁ rfl
    · exact hchild true χ₂ rfl
  | disj χ₁ χ₂ =>
    simp only [Move, hψ] at hm
    obtain ⟨b, rfl⟩ := hm
    cases b
    · exact hchild false χ₁ rfl
    · exact hchild true χ₂ rfl
  | ex x χ =>
    simp only [Move, hψ] at hm
    obtain ⟨a, rfl⟩ := hm
    exact hchild false χ rfl
  | all x χ =>
    simp only [Move, hψ] at hm
    obtain ⟨a, rfl⟩ := hm
    exact hchild false χ rfl
  | claim L =>
    cases hr : ref φ L c.path with
    | none =>
      simp only [Move, hψ, hr] at hm
      subst hm
      exact hc
    | some q =>
      simp only [Move, hψ, hr] at hm
      subst hm
      obtain ⟨-, -, χ, hq⟩ := ref_spec hr
      exact mem_paths_iff.2 (by simp [hq])
  | label L χ =>
    simp only [Move, hψ] at hm
    subst hm
    exact hchild false χ rfl

end Game

/-! ### The encoding -/

section Sem

variable {A : Type u} (I : τ.Interp A) (zv ov : A)

/-- The encoding of a position: one-hot tag of its node, then the values of the registers. -/
def enc (c : Pos ℕ A) : Fin (nA φ) → A :=
  Fin.append (fun j : Fin (nT φ) => if node φ j = (c.path, c.pol) then ov else zv)
    (fun i : Fin (nR φ) => c.asg (regsF φ i))

theorem sat_nxt (R : (Fin (nA φ) → A) → Prop) {σ s' : ℕ → A} (hz : σ (zV φ) = zv)
    (ho : σ (oV φ) = ov) (hreg : ∀ v ∈ φ.varList, σ v = s' v) (q : List Bool) (b : Bool) :
    (nxt φ q b).Sat (I.ext R) σ ↔ R (enc φ zv ov ⟨q, s', b⟩) := by
  show R (σ ∘ Fin.append (tagF φ (q, b)) (regsF φ)) ↔ _
  have : σ ∘ Fin.append (tagF φ (q, b)) (regsF φ) = enc φ zv ov ⟨q, s', b⟩ := by
    funext i
    induction i using Fin.addCases with
    | left j =>
      simp only [Function.comp_apply, Fin.append_left, enc, tagF]
      split_ifs
      · exact ho
      · exact hz
    | right i =>
      simp only [Function.comp_apply, Fin.append_right, enc]
      exact hreg _ (regsF_mem φ i)
  rw [this]

/-- **The step formula says "controllable predecessor".** -/
theorem sat_step (R : (Fin (nA φ) → A) → Prop) {σ : ℕ → A} (hz : σ (zV φ) = zv)
    (ho : σ (oV φ) = ov) {p : List Bool} {s : ℕ → A} {pol : Bool}
    (hreg : ∀ v ∈ φ.varList, σ v = s v) (hp : p ∈ φ.paths) :
    (step φ p pol).Sat (I.ext R) σ ↔
      (⟨p, s, pol⟩ : Pos ℕ A) ∈ (arena I φ).cpre .ver {c' | R (enc φ zv ov c')} := by
  obtain ⟨ψ, hψ⟩ := Option.isSome_iff_exists.1 (mem_paths_iff.1 hp)
  rw [step_eq φ hψ]
  have hv : ∀ v ∈ ψ.varList, σ v = s v := fun v hv => hreg v (varList_subAt hψ v hv)
  have hnxt : ∀ (σ' s' : ℕ → A), σ' (zV φ) = zv → σ' (oV φ) = ov →
      (∀ v ∈ φ.varList, σ' v = s' v) → ∀ q b,
        ((nxt φ q b).Sat (I.ext R) σ' ↔ R (enc φ zv ov ⟨q, s', b⟩)) :=
    fun σ' s' hz' ho' hreg' => sat_nxt φ I zv ov R hz' ho' hreg'
  have hupd : ∀ x ∈ ψ.varList, ∀ a : A,
      ((nxt φ (p ++ [false]) pol).Sat (I.ext R) (Function.update σ x a) ↔
        R (enc φ zv ov ⟨p ++ [false], Function.update s x a, pol⟩)) := by
    intro x hx a
    have hxb := lt_base φ (varList_subAt hψ x hx)
    have hzx : zV φ ≠ x := by
      unfold zV
      omega
    have hox : oV φ ≠ x := by
      unfold oV
      omega
    refine hnxt _ _ ?_ ?_ ?_ _ _
    · rw [Function.update_of_ne hzx]
      exact hz
    · rw [Function.update_of_ne hox]
      exact ho
    · intro v hv'
      by_cases hvx : v = x
      · subst hvx
        simp
      · rw [Function.update_of_ne hvx, Function.update_of_ne hvx]
        exact hreg v hv'
  cases ψ with
  | rel R' ys =>
    have hmv : ∀ w, ¬ Move φ (⟨p, s, pol⟩ : Pos ℕ A) w := fun w h => by simp [Move, hψ] at h
    have hys : σ ∘ ys = s ∘ ys := funext fun i => hv _ (by simp [varList])
    have ho' : owner I φ (⟨p, s, pol⟩ : Pos ℕ A) ≠ .ver ↔ (I R' (s ∘ ys) ↔ pol = true) := by
      simp only [owner, hψ]
      split_ifs with h <;> simp [h]
    refine Iff.trans ?_ ((cpre_deadEnd I hmv).trans ho').symm
    cases pol
    · show ¬ I R' (σ ∘ ys) ↔ _
      rw [hys]
      simp
    · show I R' (σ ∘ ys) ↔ _
      rw [hys]
      simp
  | eq x y =>
    have hmv : ∀ w, ¬ Move φ (⟨p, s, pol⟩ : Pos ℕ A) w := fun w h => by simp [Move, hψ] at h
    have hx : σ x = s x := hv x (by simp [varList])
    have hy : σ y = s y := hv y (by simp [varList])
    have ho' : owner I φ (⟨p, s, pol⟩ : Pos ℕ A) ≠ .ver ↔ (s x = s y ↔ pol = true) := by
      simp only [owner, hψ]
      split_ifs with h <;> simp [h]
    refine Iff.trans ?_ ((cpre_deadEnd I hmv).trans ho').symm
    cases pol
    · show ¬ σ x = σ y ↔ _
      rw [hx, hy]
      simp
    · show σ x = σ y ↔ _
      rw [hx, hy]
      simp
  | neg χ =>
    have hmv : ∀ w, Move φ (⟨p, s, pol⟩ : Pos ℕ A) w ↔ w = ⟨p ++ [false], s, !pol⟩ :=
      fun w => by simp [Move, hψ]
    refine Iff.trans ?_ (cpre_unique I hmv).symm
    exact hnxt σ s hz ho hreg (p ++ [false]) (!pol)
  | conj χ₁ χ₂ =>
    have hmv : ∀ w, Move φ (⟨p, s, pol⟩ : Pos ℕ A) w ↔
        w = ⟨p ++ [false], s, pol⟩ ∨ w = ⟨p ++ [true], s, pol⟩ :=
      fun w => by simp [Move, hψ, Bool.exists_bool]
    cases pol
    · have hown : owner I φ (⟨p, s, false⟩ : Pos ℕ A) = .ver := by simp [owner, hψ]
      refine Iff.trans ?_ (cpre_or I hown hmv).symm
      show (nxt φ (p ++ [false]) false).Sat (I.ext R) σ ∨
        (nxt φ (p ++ [true]) false).Sat (I.ext R) σ ↔ _
      exact or_congr (hnxt σ s hz ho hreg _ _) (hnxt σ s hz ho hreg _ _)
    · have hown : owner I φ (⟨p, s, true⟩ : Pos ℕ A) ≠ .ver := by simp [owner, hψ]
      refine Iff.trans ?_ (cpre_and I hown hmv).symm
      show (nxt φ (p ++ [false]) true).Sat (I.ext R) σ ∧
        (nxt φ (p ++ [true]) true).Sat (I.ext R) σ ↔ _
      exact and_congr (hnxt σ s hz ho hreg _ _) (hnxt σ s hz ho hreg _ _)
  | disj χ₁ χ₂ =>
    have hmv : ∀ w, Move φ (⟨p, s, pol⟩ : Pos ℕ A) w ↔
        w = ⟨p ++ [false], s, pol⟩ ∨ w = ⟨p ++ [true], s, pol⟩ :=
      fun w => by simp [Move, hψ, Bool.exists_bool]
    cases pol
    · have hown : owner I φ (⟨p, s, false⟩ : Pos ℕ A) ≠ .ver := by simp [owner, hψ]
      refine Iff.trans ?_ (cpre_and I hown hmv).symm
      show (nxt φ (p ++ [false]) false).Sat (I.ext R) σ ∧
        (nxt φ (p ++ [true]) false).Sat (I.ext R) σ ↔ _
      exact and_congr (hnxt σ s hz ho hreg _ _) (hnxt σ s hz ho hreg _ _)
    · have hown : owner I φ (⟨p, s, true⟩ : Pos ℕ A) = .ver := by simp [owner, hψ]
      refine Iff.trans ?_ (cpre_or I hown hmv).symm
      show (nxt φ (p ++ [false]) true).Sat (I.ext R) σ ∨
        (nxt φ (p ++ [true]) true).Sat (I.ext R) σ ↔ _
      exact or_congr (hnxt σ s hz ho hreg _ _) (hnxt σ s hz ho hreg _ _)
  | ex x χ =>
    have hx : x ∈ (Formula.ex x χ : Formula τ ℕ).varList := List.mem_cons_self
    have hmv : ∀ w, Move φ (⟨p, s, pol⟩ : Pos ℕ A) w ↔
        ∃ a, w = ⟨p ++ [false], Function.update s x a, pol⟩ := fun w => by simp [Move, hψ]
    cases pol
    · have hown : owner I φ (⟨p, s, false⟩ : Pos ℕ A) ≠ .ver := by simp [owner, hψ]
      refine Iff.trans ?_
        (cpre_forall I (f := fun a => ⟨p ++ [false], Function.update s x a, false⟩) hown hmv).symm
      show (∀ a, (nxt φ (p ++ [false]) false).Sat (I.ext R) (Function.update σ x a)) ↔ _
      exact forall_congr' fun a => hupd x hx a
    · have hown : owner I φ (⟨p, s, true⟩ : Pos ℕ A) = .ver := by simp [owner, hψ]
      refine Iff.trans ?_
        (cpre_exists I (f := fun a => ⟨p ++ [false], Function.update s x a, true⟩) hown hmv).symm
      show (∃ a, (nxt φ (p ++ [false]) true).Sat (I.ext R) (Function.update σ x a)) ↔ _
      exact exists_congr fun a => hupd x hx a
  | all x χ =>
    have hx : x ∈ (Formula.all x χ : Formula τ ℕ).varList := List.mem_cons_self
    have hmv : ∀ w, Move φ (⟨p, s, pol⟩ : Pos ℕ A) w ↔
        ∃ a, w = ⟨p ++ [false], Function.update s x a, pol⟩ := fun w => by simp [Move, hψ]
    cases pol
    · have hown : owner I φ (⟨p, s, false⟩ : Pos ℕ A) = .ver := by simp [owner, hψ]
      refine Iff.trans ?_
        (cpre_exists I (f := fun a => ⟨p ++ [false], Function.update s x a, false⟩) hown hmv).symm
      show (∃ a, (nxt φ (p ++ [false]) false).Sat (I.ext R) (Function.update σ x a)) ↔ _
      exact exists_congr fun a => hupd x hx a
    · have hown : owner I φ (⟨p, s, true⟩ : Pos ℕ A) ≠ .ver := by simp [owner, hψ]
      refine Iff.trans ?_
        (cpre_forall I (f := fun a => ⟨p ++ [false], Function.update s x a, true⟩) hown hmv).symm
      show (∀ a, (nxt φ (p ++ [false]) true).Sat (I.ext R) (Function.update σ x a)) ↔ _
      exact forall_congr' fun a => hupd x hx a
  | claim L =>
    have hmv : ∀ w, Move φ (⟨p, s, pol⟩ : Pos ℕ A) w ↔ w = ⟨(ref φ L p).getD p, s, pol⟩ := by
      intro w
      cases hr : ref φ L p <;> simp [Move, hψ, hr]
    refine Iff.trans ?_ (cpre_unique I hmv).symm
    exact hnxt σ s hz ho hreg ((ref φ L p).getD p) pol
  | label L χ =>
    have hmv : ∀ w, Move φ (⟨p, s, pol⟩ : Pos ℕ A) w ↔ w = ⟨p ++ [false], s, pol⟩ :=
      fun w => by simp [Move, hψ]
    refine Iff.trans ?_ (cpre_unique I hmv).symm
    exact hnxt σ s hz ho hreg (p ++ [false]) pol

/-- At an encoded position, the body of the fixed point is the step of its node. -/
theorem sat_body (hzo : zv ≠ ov) (R : (Fin (nA φ) → A) → Prop) {σ : ℕ → A}
    (ho : σ (oV φ) = ov) {c : Pos ℕ A}
    (htag : ∀ j : Fin (nT φ), σ (cV φ j) = if node φ j = (c.path, c.pol) then ov else zv)
    (hc : c.path ∈ φ.paths) :
    (body φ).Sat (I.ext R) σ ↔ (step φ c.path c.pol).Sat (I.ext R) σ := by
  rw [body, sat_disjList]
  constructor
  · rintro (h | ⟨d, hd, h⟩)
    · exact absurd rfl h
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hd
      obtain ⟨hg, hs⟩ := h
      have hg' : σ (cV φ j) = σ (oV φ) := hg
      rw [htag j, ho] at hg'
      by_cases hj : node φ j = (c.path, c.pol)
      · rw [hj] at hs
        exact hs
      · simp only [hj, ↓reduceIte] at hg'
        exact absurd hg' hzo
  · intro h
    obtain ⟨j, hj⟩ := exists_node φ ((mem_nodes φ (pol := c.pol)).2 hc)
    refine Or.inr ⟨_, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩, ?_, ?_⟩
    · show σ (cV φ j) = σ (oV φ)
      rw [htag j, ho]
      simp [hj]
    · show (step φ (node φ j).1 (node φ j).2).Sat (I.ext R) σ
      rw [hj]
      exact h

theorem updAll_enc_reg (σ : ℕ → A) (c : Pos ℕ A) {v : ℕ} (hv : v ∈ φ.varList) :
    updAll σ (xs φ) (enc φ zv ov c) v = c.asg v := by
  obtain ⟨i, rfl⟩ := exists_regsF φ hv
  have hx : xs φ (Fin.natAdd (nT φ) i) = regsF φ i := Fin.append_right _ _ _
  calc updAll σ (xs φ) (enc φ zv ov c) (regsF φ i)
      = updAll σ (xs φ) (enc φ zv ov c) (xs φ (Fin.natAdd (nT φ) i)) := by rw [hx]
    _ = enc φ zv ov c (Fin.natAdd (nT φ) i) := updAll_apply σ (xs_injective φ) _ _
    _ = c.asg (regsF φ i) := by simp only [enc, Fin.append_right]

theorem updAll_enc_tag (σ : ℕ → A) (c : Pos ℕ A) (j : Fin (nT φ)) :
    updAll σ (xs φ) (enc φ zv ov c) (cV φ j) = if node φ j = (c.path, c.pol) then ov else zv := by
  have hx : xs φ (Fin.castAdd (nR φ) j) = cV φ j := Fin.append_left _ _ _
  calc updAll σ (xs φ) (enc φ zv ov c) (cV φ j)
      = updAll σ (xs φ) (enc φ zv ov c) (xs φ (Fin.castAdd (nR φ) j)) := by rw [hx]
    _ = enc φ zv ov c (Fin.castAdd (nR φ) j) := updAll_apply σ (xs_injective φ) _ _
    _ = _ := by simp only [enc, Fin.append_left]

/-- **The least fixed point is the set of encoded winning positions.** -/
theorem mem_attr_iff_lfpRel (hzo : zv ≠ ov) (σ : ℕ → A) (hz : σ (zV φ) = zv)
    (ho : σ (oV φ) = ov) {c : Pos ℕ A} (hc : c.path ∈ φ.paths) :
    c ∈ (arena I φ).attr .ver ↔ LFP1.lfpRel I (body φ) (xs φ) σ (enc φ zv ov c) := by
  have key : ∀ (P : (Fin (nA φ) → A) → Prop) (c : Pos ℕ A), c.path ∈ φ.paths →
      (LFP1.op I (body φ) (xs φ) σ P (enc φ zv ov c) ↔
        c ∈ (arena I φ).cpre .ver {c' | P (enc φ zv ov c')}) := by
    intro P c hc
    have hz' : updAll σ (xs φ) (enc φ zv ov c) (zV φ) = zv :=
      (updAll_of_not_mem σ (xs φ) _ _ (zV_not_mem φ)).trans hz
    have ho' : updAll σ (xs φ) (enc φ zv ov c) (oV φ) = ov :=
      (updAll_of_not_mem σ (xs φ) _ _ (oV_not_mem φ)).trans ho
    show (body φ).Sat (I.ext P) (updAll σ (xs φ) (enc φ zv ov c)) ↔ _
    rw [sat_body φ I zv ov hzo P ho' (fun j => updAll_enc_tag φ zv ov σ c j) hc]
    exact sat_step φ I zv ov P hz' ho' (fun v hv => updAll_enc_reg φ zv ov σ c hv) hc
  constructor
  · intro hmem
    have hsub : (arena I φ).attr .ver ⊆
        {c | c.path ∈ φ.paths → LFP1.lfpRel I (body φ) (xs φ) σ (enc φ zv ov c)} := by
      apply (arena I φ).attr_subset_of_cpre_subset
      intro c hcp hc
      apply ((LFP1.lfp_isLeast (I := I) (xs φ) σ (body_XPol φ)).1 (enc φ zv ov c)).1
      rw [key _ c hc]
      refine (cpre_congr I (fun w hw => ?_)).1 hcp
      exact ⟨fun h => h (move_valid φ hc hw), fun h _ => h⟩
    exact hsub hmem hc
  · intro hl
    let P : (Fin (nA φ) → A) → Prop := fun t =>
      ∀ c : Pos ℕ A, c.path ∈ φ.paths → t = enc φ zv ov c → c ∈ (arena I φ).attr .ver
    have hP : ∀ t, LFP1.op I (body φ) (xs φ) σ P t → P t := by
      intro t ht c hc htc
      subst htc
      rw [key P c hc] at ht
      apply ((arena I φ).mem_attr_iff).2
      have h1 : c ∈ (arena I φ).cpre .ver {c' | c'.path ∈ φ.paths ∧ P (enc φ zv ov c')} := by
        refine (cpre_congr I (fun w hw => ?_)).1 ht
        exact ⟨fun h => ⟨move_valid φ hc hw, h⟩, fun h => h.2⟩
      refine (arena I φ).cpre_mono .ver ?_ h1
      intro c' hc'
      exact hc'.2 c' hc'.1 rfl
    exact hl P hP c hc rfl

/-- The fixed-point atom, under `z := zv`, `o := ov` with `zv ≠ ov`, says that `φ` holds. -/
theorem sat_lfp_holds (hzo : zv ≠ ov) (s : ℕ → A) :
    (LFP1.lfp (nA φ) (xs φ) (body φ) (us φ)).Sat I
      (Function.update (Function.update s (zV φ) zv) (oV φ) ov) ↔ Holds I φ s := by
  have hgen : ∀ σ : ℕ → A, σ (zV φ) = zv → σ (oV φ) = ov → (∀ v ∈ φ.varList, σ v = s v) →
      σ ∘ us φ = enc φ zv ov ⟨[], s, true⟩ := by
    intro σ hz ho hreg
    funext i
    induction i using Fin.addCases with
    | left j =>
      simp only [Function.comp_apply, us, Fin.append_left, tagF, enc]
      split_ifs
      · exact ho
      · exact hz
    | right i =>
      simp only [Function.comp_apply, us, Fin.append_right, enc]
      exact hreg _ (regsF_mem φ i)
  have hroot := hgen _ (upd_zV φ s zv ov) (upd_oV φ s zv ov) (fun v hv => upd_reg φ s zv ov hv)
  rw [LFP1.sat_lfp_iff, hroot, holds_iff_mem_attr]
  exact (mem_attr_iff_lfpRel φ I zv ov hzo _ (upd_zV φ s zv ov) (upd_oV φ s zv ov)
    (c := ⟨[], s, true⟩) (nil_mem_paths φ)).symm

end Sem

/-! ### Correctness -/

theorem delta_labelFree [Fintype τ.Sym] : (delta φ).LabelFree := by
  refine ⟨trivial, labelFree_disjList (ff := neg (eq 0 0)) trivial _ fun d hd => ?_⟩
  obtain ⟨L, -, rfl⟩ := List.mem_map.1 hd
  refine labelFree_conjList (tt := eq 0 0) trivial _ fun d' hd' => ?_
  obtain ⟨R, -, rfl⟩ := List.mem_map.1 hd'
  split_ifs <;> trivial

theorem wf_tr [Fintype τ.Sym] : (tr φ).WF :=
  ⟨⟨delta_claimFree φ, delta_labelFree φ⟩, ⟨trivial, trivial⟩, xs_injective φ, body_XPol φ⟩

/-- **Correctness of the translation.** -/
theorem sat_tr [Fintype τ.Sym] {A : Type u} (I : τ.Interp A) (s : ℕ → A) :
    (tr φ).Sat I s ↔ Holds I φ s := by
  have hne : ∀ zv ov : A, (Formula.neg (Formula.eq (zV φ) (oV φ)) : Formula τ ℕ).Sat I
      (Function.update (Function.update s (zV φ) zv) (oV φ) ov) ↔ ¬ zv = ov := by
    intro zv ov
    show ¬ (_ = _) ↔ _
    rw [upd_zV, upd_oV]
  by_cases h2 : ∃ a b : A, a ≠ b
  · obtain ⟨a, b, hab⟩ := h2
    constructor
    · rintro (h | ⟨zv, ov, h1, hl⟩)
      · exact absurd h (delta_not_sat I φ hab s)
      · exact (sat_lfp_holds φ I zv ov ((hne zv ov).1 h1) s).1 hl
    · intro h
      exact Or.inr ⟨a, b, (hne a b).2 hab, (sat_lfp_holds φ I a b hab s).2 h⟩
  · have hsub : ∀ a b : A, a = b := fun a b => by
      by_contra hab
      exact h2 ⟨a, b, hab⟩
    haveI : Nonempty A := ⟨s 0⟩
    constructor
    · rintro (h | ⟨zv, ov, h1, -⟩)
      · exact (delta_sat_iff I hsub s s).1 h
      · exact absurd (hsub zv ov) ((hne zv ov).1 h1)
    · intro h
      exact Or.inl ((delta_sat_iff I hsub s s).2 h)

/-! ### Length -/

/-- The sum of the arities of the vocabulary. -/
noncomputable def arSum (τ : Vocab) [Fintype τ.Sym] : ℕ := ((syms : List τ.Sym).map τ.arity).sum

/-- A bound on the length of the diagram of a one-element structure. -/
noncomputable def diagBound (τ : Vocab) [Fintype τ.Sym] : ℕ :=
  3 + (syms : List τ.Sym).length * (arSum τ + 3)

/-- A bound on the length of `Θ`. It depends only on the vocabulary. -/
noncomputable def deltaBound (τ : Vocab) [Fintype τ.Sym] : ℕ :=
  14 + 2 ^ (syms : List τ.Sym).length * (diagBound τ + 1)

omit φ in
theorem len_diag_le [Fintype τ.Sym] (L : List τ.Sym) : (diag L).len ≤ diagBound τ := by
  unfold diag diagBound
  refine (len_conjList_le (B := arSum τ + 3) _ fun d hd => ?_).trans (le_of_eq ?_)
  · obtain ⟨R, -, rfl⟩ := List.mem_map.1 hd
    have : τ.arity R ≤ arSum τ := PF.le_sum_of_mem' (List.mem_map.2 ⟨R, mem_syms R, rfl⟩)
    split_ifs <;> simp only [diagAtom, len] <;> omega
  · simp only [List.length_map, len]

theorem len_delta_le [Fintype τ.Sym] : (delta φ).len ≤ deltaBound τ := by
  have hg : (goodLists φ).length ≤ 2 ^ (syms : List τ.Sym).length := by
    unfold goodLists
    exact (List.length_filter_le _ _).trans (List.length_sublists _).le
  have hd := len_disjList_le (ff := (neg (eq 0 0) : Formula τ ℕ)) (B := diagBound τ + 1)
    ((goodLists φ).map diag) (fun d hd => by
      obtain ⟨L, -, rfl⟩ := List.mem_map.1 hd
      have := len_diag_le L
      omega)
  have hm : ((goodLists φ).map diag).length * (diagBound τ + 1) ≤
      2 ^ (syms : List τ.Sym).length * (diagBound τ + 1) := by
    rw [List.length_map]
    exact Nat.mul_le_mul_right _ hg
  unfold delta deltaBound
  simp only [len] at hd ⊢
  omega

theorem len_nxt (q : List Bool) (b : Bool) : (nxt φ q b).len = nA φ + 1 := rfl

theorem len_stepAt_le (p : List Bool) (ψ : Formula τ ℕ) (pol : Bool) :
    (stepAt φ p ψ pol).len ≤ 2 * nA φ + ψ.len + 5 := by
  have hR : ∀ R : τ.Sym, (τ.ext (nA φ)).arity (some R) = τ.arity R := fun _ => rfl
  cases ψ <;> cases pol <;> simp only [stepAt, len, len_nxt, hR] <;> omega

theorem len_step_le (p : List Bool) (pol : Bool) :
    (step φ p pol).len ≤ 2 * nA φ + φ.len + 5 := by
  cases h : φ.subAt p with
  | none => simp only [step, h, len_nxt] <;> omega
  | some ψ =>
    rw [step_eq φ h]
    have h1 := len_stepAt_le φ p ψ pol
    have h2 := len_subAt h
    omega

theorem len_body_le : (body φ).len ≤ 4 + nT φ * (2 * nA φ + φ.len + 10) := by
  unfold body
  refine (len_disjList_le (B := 2 * nA φ + φ.len + 10) _ fun d hd => ?_).trans (le_of_eq ?_)
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hd
    have := len_step_le φ (node φ j).1 (node φ j).2
    simp only [len]
    omega
  · simp only [List.length_map, List.length_finRange, len] <;> omega

theorem nT_le : nT φ ≤ 2 * φ.len := by
  have h1 : nT φ = φ.paths.length + φ.paths.length := by
    simp only [nT, nodes, List.length_append, List.length_map]
  have h2 := length_paths φ
  have h3 := size_le_len φ
  omega

theorem nR_le : nR φ ≤ φ.len :=
  (List.dedup_sublist φ.varList).length_le.trans (length_varList_le φ)

/-- **The translation is quadratic.** -/
theorem len_tr [Fintype τ.Sym] : (tr φ).len ≤ (deltaBound τ + 26) * (φ.len + 1) ^ 2 := by
  have hD := len_delta_le φ
  have hB := len_body_le φ
  have hT := nT_le φ
  have hR := nR_le φ
  have hA : nA φ = nT φ + nR φ := rfl
  have hlen : (tr φ).len = (delta φ).len + (body φ).len + 2 * nA φ + 11 := by
    simp only [tr, LFP1.len, len]
    omega
  have h1 : nT φ * (2 * nA φ + φ.len + 10) ≤ 2 * φ.len * (7 * φ.len + 10) :=
    Nat.mul_le_mul hT (by omega)
  have h2 : 2 * φ.len * (7 * φ.len + 10) = 14 * (φ.len * φ.len) + 20 * φ.len := by ring
  have h3 : (deltaBound τ + 26) * (φ.len + 1) ^ 2 = deltaBound τ * (φ.len * φ.len) +
      2 * (deltaBound τ * φ.len) + deltaBound τ + 26 * (φ.len * φ.len) + 52 * φ.len + 26 := by
    ring
  rw [hlen, h3]
  omega

end ToLFP1

/-- **Theorem 4.21, `SCL ≤ LFP₁`** (dissertation p. 101), with a quadratic translation, for a
finite vocabulary. -/
theorem scl_le_lfp1 (τ : Vocab) [Fintype τ.Sym] :
    ∃ c : ℕ, ∀ φ : SCL.Formula τ ℕ, ∃ ψ : LFP1 τ, ψ.WF ∧ ψ.len ≤ c * (φ.len + 1) ^ 2 ∧
      ∀ (A : Type u) (I : τ.Interp A) (s : ℕ → A), SCL.Holds I φ s ↔ ψ.Sat I s :=
  ⟨ToLFP1.deltaBound τ + 26, fun φ => ⟨ToLFP1.tr φ, ToLFP1.wf_tr φ, ToLFP1.len_tr φ,
    fun _ I s => (ToLFP1.sat_tr φ I s).symm⟩⟩

/-- **Theorem 4.21** (dissertation pp. 99–101): `SCL ≡ LFP₁`, with polynomial translations in both
directions (quadratic from SCL to `LFP₁`, linear back), for every finite vocabulary. -/
theorem scl_equiv_lfp1 (τ : Vocab) [Fintype τ.Sym] : SCLEquivLFP1.{u} τ :=
  ⟨scl_le_lfp1 τ, lfp1_le_scl τ⟩

end Dissertation
