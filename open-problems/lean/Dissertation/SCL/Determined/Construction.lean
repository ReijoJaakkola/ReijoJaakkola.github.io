import Dissertation.SCL.Gadgets
import Dissertation.SCL.Control

/-!
# Manuscript 010: the sentence that simulates the race

The sentence `θ` of manuscript 010 (paragraphs "Finite control" and "Realizing the joint control
in SCL"). Given sentences `φ` and `ψ`, `theta φ ψ δ` simulates the race of their evaluation games
(`Games/Race.lean`) below a single label `0`; `δ` is the disjunct for small structures.

A *joint control state* records, for each component, its control state (path and polarity) or
that it is inactive, and which component is scheduled. The dispatch formula `D` is a disjunction,
over all joint control states `q`, of `(guard for q) ∧ F q`, where `F q` performs one step of the
scheduled component and then jumps back to the label with the new control state.

**Reorganization.** The manuscript stores the control state in one register `pc`, compared with
`K` pairwise distinct markers `c₁, …, c_K`, and handles structures with fewer than `K` elements by
a disjunction of their diagrams. Here the control state is stored in `K` bit registers, each equal
to one of two distinct elements `z ≠ o`, one-hot. The dissertation makes the same remark about its
own translation (p. 101: "it suffices to use two auxiliary variables. With this translation a
'sufficiently large' structure is one which has at least two distinct elements"). Only
one-element structures are small. The theorem proved is the manuscript's.

Registers: `zr = 0` and `orr = 1` hold `z` and `o`; `bit j = j + 2` for `j < K`; variable `x` of
component `k` is held in `reg K k x = K + 2 + 2x + k`.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace SCL

namespace Determined

open Formula

variable {τ : Vocab}

/-! ### Registers -/

/-- The register holding `z`. -/
def zr : ℕ := 0
/-- The register holding `o`. -/
def orr : ℕ := 1
/-- The `j`-th control bit. -/
def bit (j : ℕ) : ℕ := j + 2
/-- The register of variable `x` of component `k`, above `K` control bits. -/
def reg (K : ℕ) (k : Bool) (x : ℕ) : ℕ := K + 2 + 2 * x + (if k then 1 else 0)

theorem bit_ne_zr (j : ℕ) : bit j ≠ zr := by simp [bit, zr]
theorem bit_ne_orr (j : ℕ) : bit j ≠ orr := by simp [bit, orr]
theorem bit_injective : Function.Injective bit := fun a b h => by simpa [bit] using h
theorem reg_ne_zr (K : ℕ) (k : Bool) (x : ℕ) : reg K k x ≠ zr := by unfold reg zr; split_ifs <;> omega
theorem reg_ne_orr (K : ℕ) (k : Bool) (x : ℕ) : reg K k x ≠ orr := by unfold reg orr; split_ifs <;> omega
theorem reg_ne_bit {K j : ℕ} (hj : j < K) (k : Bool) (x : ℕ) : reg K k x ≠ bit j := by
  unfold reg bit; split_ifs <;> omega
theorem reg_injective (K : ℕ) (k : Bool) : Function.Injective (reg K k) := by
  intro a b h; unfold reg at h; split_ifs at h <;> omega
theorem reg_ne_reg (K : ℕ) {k k' : Bool} (hk : k ≠ k') (x x' : ℕ) : reg K k x ≠ reg K k' x' := by
  unfold reg; cases k <;> cases k' <;> simp_all <;> omega

/-! ### Control states -/

/-- An optional control state of `χ` whose path is the path of an occurrence. -/
def OptValid (χ : Formula τ ℕ) (c : Option Ctrl) : Prop := ∀ cc, c = some cc → (χ.subAt cc.1).isSome

/-- All valid optional control states of `χ`. -/
def optCtrls (χ : Formula τ ℕ) : List (Option Ctrl) :=
  none :: χ.paths.flatMap fun p => [some (p, false), some (p, true)]

theorem mem_optCtrls {χ : Formula τ ℕ} {c : Option Ctrl} : c ∈ optCtrls χ ↔ OptValid χ c := by
  cases c with
  | none => simp [optCtrls, OptValid]
  | some cc =>
    obtain ⟨p, pol⟩ := cc
    simp only [optCtrls, List.mem_cons, reduceCtorEq, false_or, List.mem_flatMap, OptValid,
      Option.some.injEq, forall_eq', List.not_mem_nil, or_false]
    constructor
    · rintro ⟨p', hp', h⟩
      rw [mem_paths_iff] at hp'
      cases pol <;> simp_all
    · intro h
      exact ⟨p, mem_paths_iff.2 h, by cases pol <;> simp⟩

/-- Joint control states: the control state of each component (`none` if inactive) and the
scheduled component. -/
abbrev JCtrl := (Bool → Option Ctrl) × Bool

/-- The two formulas as a family: component `false` is `φ`, component `true` is `ψ`. -/
def fam (φ ψ : Formula τ ℕ) (k : Bool) : Formula τ ℕ := cond k ψ φ

/-- All valid joint control states. -/
def ctrlList (φ ψ : Formula τ ℕ) : List JCtrl :=
  (optCtrls φ).flatMap fun a => (optCtrls ψ).flatMap fun b =>
    [(fun k => cond k b a, false), (fun k => cond k b a, true)]

theorem mem_ctrlList {φ ψ : Formula τ ℕ} {q : JCtrl} :
    q ∈ ctrlList φ ψ ↔ ∀ k, OptValid (fam φ ψ k) (q.1 k) := by
  constructor
  · intro h
    simp only [ctrlList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨a, ha, b, hb, hq⟩ := h
    intro k
    rcases hq with rfl | rfl <;> cases k
    · exact mem_optCtrls.1 ha
    · exact mem_optCtrls.1 hb
    · exact mem_optCtrls.1 ha
    · exact mem_optCtrls.1 hb
  · intro h
    simp only [ctrlList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨q.1 false, mem_optCtrls.2 (h false), q.1 true, mem_optCtrls.2 (h true), ?_⟩
    obtain ⟨f, t⟩ := q
    have hf : f = fun k => cond k (f true) (f false) := funext fun k => by cases k <;> rfl
    rw [← hf]
    cases t <;> simp

variable (φ ψ : Formula τ ℕ)

/-- The number `K` of joint control states (and of control bits). -/
def nK : ℕ := (ctrlList φ ψ).length

/-! ### The formulas -/

/-- `Jump(q)`: set the control bits to the code of `q` and jump to the label `0`. -/
def jump (q : JCtrl) : Formula τ ℕ :=
  setBits bit zr orr ((ctrlList φ ψ).idxOf q) (List.range (nK φ ψ)) (claim 0)

/-- The result of a Verifier-winning terminal of component `k`: a true atom (the new Verifier
wins) for `k = false` and a false formula (the new Falsifier wins) for `k = true`. -/
def win : Bool → Formula τ ℕ
  | false => eq zr zr
  | true => neg (eq zr zr)

/-- One step of a component at the control state `(p, pol)` of the formula `χ`, whose variable `x`
is held in register `rg x`. The roles are swapped if `flip`. `J c` jumps to the new control state
`c` of the component (`none`: the component is deactivated). -/
def stepF (χ : Formula τ ℕ) (rg : ℕ → ℕ) (flip : Bool) (Win : Formula τ ℕ)
    (J : Option Ctrl → Formula τ ℕ) (p : List Bool) (pol : Bool) : Formula τ ℕ :=
  match χ.subAt p with
  | some (rel R xs) =>
    litTest (rel R (rg ∘ xs)) (if pol then Win else J none) (if pol then J none else Win)
  | some (eq x y) =>
    litTest (eq (rg x) (rg y)) (if pol then Win else J none) (if pol then J none else Win)
  | some (neg _) => J (some (p ++ [false], !pol))
  | some (conj _ _) => binop (Player.flipIf flip (if pol then .fal else .ver))
      (J (some (p ++ [false], pol))) (J (some (p ++ [true], pol)))
  | some (disj _ _) => binop (Player.flipIf flip (if pol then .ver else .fal))
      (J (some (p ++ [false], pol))) (J (some (p ++ [true], pol)))
  | some (ex x _) => quant (Player.flipIf flip (if pol then .ver else .fal)) (rg x)
      (J (some (p ++ [false], pol)))
  | some (all x _) => quant (Player.flipIf flip (if pol then .fal else .ver)) (rg x)
      (J (some (p ++ [false], pol)))
  | some (claim L) => J (some ((ref χ L p).getD p, pol))
  | some (label _ _) => J (some (p ++ [false], pol))
  | none => J (some (p, pol))

/-- The transition `F q` of the joint control state `q`. -/
def F (q : JCtrl) : Formula τ ℕ :=
  match q.1 q.2 with
  | none => jump φ ψ (q.1, !q.2)
  | some c => stepF (fam φ ψ q.2) (reg (nK φ ψ) q.2) q.2 (win q.2)
      (fun c' => jump φ ψ (Function.update q.1 q.2 c', !q.2)) c.1 c.2

/-- The disjuncts of the dispatch: `bit_j = o ∧ F q_j` for the `j`-th joint control state `q_j`. -/
def disjuncts : List (Formula τ ℕ) :=
  (ctrlList φ ψ).mapIdx fun j q => conj (eq (bit j) orr) (F φ ψ q)

/-- The dispatch: `⋁_q (bit_(index of q) = o ∧ F q)`. -/
def D : Formula τ ℕ := disjList (neg (eq zr zr)) (disjuncts φ ψ)

theorem length_disjuncts : (disjuncts φ ψ).length = nK φ ψ := List.length_mapIdx

theorem getElem_disjuncts (j : ℕ) (hj : j < (disjuncts φ ψ).length) :
    (disjuncts φ ψ)[j] = conj (eq (bit j) orr)
      (F φ ψ ((ctrlList φ ψ)[j]'(lt_of_lt_of_eq hj (length_disjuncts φ ψ)))) := by
  simp only [disjuncts, List.getElem_mapIdx]
  rfl

theorem F_of_none {q : JCtrl} (h : q.1 q.2 = none) : F φ ψ q = jump φ ψ (q.1, !q.2) := by
  simp only [F, h]

theorem F_of_some {q : JCtrl} {p : List Bool} {pol : Bool} (h : q.1 q.2 = some (p, pol)) :
    F φ ψ q = stepF (fam φ ψ q.2) (reg (nK φ ψ) q.2) q.2 (win q.2)
      (fun c' => jump φ ψ (Function.update q.1 q.2 c', !q.2)) p pol := by
  simp only [F, h]

/-- The initial joint control state: both components at the root with polarity `+`, component
`φ` scheduled. -/
def q0 : JCtrl := (fun _ => some ([], true), false)

/-- Set the control bits to the initial state and enter the label. -/
def init : Formula τ ℕ :=
  setBits bit zr orr ((ctrlList φ ψ).idxOf (q0 : JCtrl)) (List.range (nK φ ψ)) (label 0 (D φ ψ))

/-- The variables occurring in atoms. -/
def atomVars : Formula τ ℕ → List ℕ
  | rel _ xs => List.ofFn xs
  | eq x y => [x, y]
  | neg φ => atomVars φ
  | conj φ ψ => atomVars φ ++ atomVars ψ
  | disj φ ψ => atomVars φ ++ atomVars ψ
  | ex _ φ => atomVars φ
  | all _ φ => atomVars φ
  | claim _ => []
  | label _ φ => atomVars φ

/-- The registers read by atoms of the simulation. -/
def regList : List ℕ :=
  (atomVars φ).map (reg (nK φ ψ) false) ++ (atomVars ψ).map (reg (nK φ ψ) true)

/-- `∃z ∃o ∃(registers) (z ≠ o ∧ init)`. -/
def big : Formula τ ℕ := exList (zr :: orr :: regList φ ψ) (conj (neg (eq zr orr)) (init φ ψ))

/-- **The sentence `θ = δ ∨ big`.** -/
def theta (δ : Formula τ ℕ) : Formula τ ℕ := disj δ (big φ ψ)

/-! ### Paths -/

/-- The path of `z ≠ o ∧ init`. -/
def pConj : List Bool := [true] ++ List.replicate ((regList φ ψ).length + 2) false

/-- The path of the label `0`. -/
def pL : List Bool := pConj φ ψ ++ [true] ++ sbPath (nK φ ψ)

variable {φ ψ}

theorem theta_subAt_pConj (δ : Formula τ ℕ) :
    (theta φ ψ δ).subAt (pConj φ ψ) = some (conj (neg (eq zr orr)) (init φ ψ)) := by
  have h := subAt_exList (θ := theta φ ψ δ) (zr :: orr :: regList φ ψ) [true] rfl
  simpa [pConj] using h

theorem theta_subAt_init (δ : Formula τ ℕ) :
    (theta φ ψ δ).subAt (pConj φ ψ ++ [true]) = some (init φ ψ) :=
  subAt_child (theta_subAt_pConj δ) rfl

theorem theta_subAt_pL (δ : Formula τ ℕ) :
    (theta φ ψ δ).subAt (pL φ ψ) = some (label 0 (D φ ψ)) := by
  have h := subAt_setBits (List.range (nK φ ψ)) _ (theta_subAt_init δ)
  simpa [pL] using h

/-! ### No labels below the label -/

theorem labelFree_setBits {bit : ℕ → ℕ} {z o k : ℕ} {χ : Formula τ ℕ} (h : χ.LabelFree) :
    ∀ js : List ℕ, (setBits bit z o k js χ).LabelFree
  | [] => h
  | j :: js => ⟨trivial, labelFree_setBits h js⟩

theorem labelFree_jump (q : JCtrl) : (jump φ ψ q).LabelFree :=
  labelFree_setBits (by trivial) _

theorem labelFree_win (k : Bool) : (win k : Formula τ ℕ).LabelFree := by
  cases k <;> trivial

theorem labelFree_binop {o : Player} {a b : Formula τ ℕ} (ha : a.LabelFree) (hb : b.LabelFree) :
    (binop o a b).LabelFree := by
  cases o <;> exact ⟨ha, hb⟩

theorem labelFree_quant {o : Player} {x : ℕ} {a : Formula τ ℕ} (ha : a.LabelFree) :
    (quant o x a).LabelFree := by
  cases o <;> exact ha

theorem labelFree_stepF {χ : Formula τ ℕ} {rg : ℕ → ℕ} {flip : Bool} {Win : Formula τ ℕ}
    {J : Option Ctrl → Formula τ ℕ} (hW : Win.LabelFree) (hJ : ∀ c, (J c).LabelFree)
    (p : List Bool) (pol : Bool) : (stepF χ rg flip Win J p pol).LabelFree := by
  unfold stepF
  split
  · exact ⟨⟨trivial, by split <;> simp_all⟩, ⟨trivial, by split <;> simp_all⟩⟩
  · exact ⟨⟨trivial, by split <;> simp_all⟩, ⟨trivial, by split <;> simp_all⟩⟩
  · exact hJ _
  · exact labelFree_binop (hJ _) (hJ _)
  · exact labelFree_binop (hJ _) (hJ _)
  · exact labelFree_quant (hJ _)
  · exact labelFree_quant (hJ _)
  · exact hJ _
  · exact hJ _
  · exact hJ _

theorem labelFree_F (q : JCtrl) : (F φ ψ q).LabelFree := by
  unfold F
  split
  · exact labelFree_jump _
  · exact labelFree_stepF (labelFree_win _) (fun _ => labelFree_jump _) _ _

theorem labelFree_disjList {ff : Formula τ ℕ} (hff : ff.LabelFree) :
    ∀ ds : List (Formula τ ℕ), (∀ d ∈ ds, d.LabelFree) → (disjList ff ds).LabelFree
  | [], _ => hff
  | d :: ds, h => ⟨h d List.mem_cons_self,
      labelFree_disjList hff ds fun d' hd' => h d' (List.mem_cons_of_mem _ hd')⟩

theorem labelFree_D : (D φ ψ).LabelFree := by
  refine labelFree_disjList (ff := neg (eq zr zr)) trivial _ fun d hd => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hd
  rw [getElem_disjuncts]
  exact ⟨trivial, labelFree_F _⟩

/-! ### `θ` is a sentence -/

theorem atomVars_child {ψ' χ : Formula τ ℕ} {b : Bool} (h : ψ'.child b = some χ) :
    ∀ y ∈ atomVars χ, y ∈ atomVars ψ' := by
  intro y hy
  cases ψ' <;> cases b <;> simp only [Formula.child, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> simp_all [atomVars]

theorem atomVars_subAt {χ ν : Formula τ ℕ} {p : List Bool} (h : χ.subAt p = some ν) :
    ∀ y ∈ atomVars ν, y ∈ atomVars χ := by
  induction p generalizing χ with
  | nil => simp only [subAt_nil, Option.some.injEq] at h; subst h; exact fun y hy => hy
  | cons b p ih =>
    simp only [Formula.subAt] at h
    cases hc : χ.child b with
    | none => simp [hc] at h
    | some θ =>
      simp only [hc, Option.bind_some] at h
      exact fun y hy => atomVars_child hc y (ih h y hy)

theorem freeVars_setBits {X : Set ℕ} {k : ℕ} (hz : zr ∈ X) (ho : orr ∈ X) :
    ∀ (js : List ℕ) (χ : Formula τ ℕ), χ.freeVars ⊆ X ∪ {y | ∃ j ∈ js, y = bit j} →
      (setBits bit zr orr k js χ).freeVars ⊆ X := by
  intro js
  induction js generalizing X with
  | nil => intro χ h; simpa [setBits] using h
  | cons j js ih =>
    intro χ h
    have IH := ih (X := X ∪ {bit j}) (Or.inl hz) (Or.inl ho) χ (by
      intro y hy
      rcases h hy with hy | ⟨j', hj', rfl⟩
      · exact Or.inl (Or.inl hy)
      · rcases List.mem_cons.1 hj' with rfl | hj'
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨j', hj', rfl⟩)
    intro y hy
    simp only [setBits, freeVars, Set.mem_diff, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    obtain ⟨(hy | hy) | hy, hne⟩ := hy
    · exact absurd hy hne
    · split_ifs at hy <;> subst hy <;> assumption
    · rcases IH hy with hy | hy
      · exact hy
      · exact absurd hy hne

theorem freeVars_jump (q : JCtrl) : (jump φ ψ q).freeVars ⊆ {zr, orr} :=
  freeVars_setBits (by simp) (by simp) _ _ (by simp [freeVars])

theorem freeVars_win (k : Bool) : (win k : Formula τ ℕ).freeVars ⊆ {zr, orr} := by
  cases k <;> simp [win, freeVars]

theorem freeVars_binop {o : Player} {a b : Formula τ ℕ} :
    (binop o a b).freeVars = a.freeVars ∪ b.freeVars := by
  cases o <;> rfl

theorem freeVars_quant {o : Player} {x : ℕ} {a : Formula τ ℕ} :
    (quant o x a).freeVars = a.freeVars \ {x} := by
  cases o <;> rfl

theorem freeVars_stepF {χ : Formula τ ℕ} {rg : ℕ → ℕ} {flip : Bool} {Win : Formula τ ℕ}
    {J : Option Ctrl → Formula τ ℕ} {X : Set ℕ} (hW : Win.freeVars ⊆ X)
    (hJ : ∀ c, (J c).freeVars ⊆ X) (hrg : ∀ y ∈ atomVars χ, rg y ∈ X) (p : List Bool)
    (pol : Bool) : (stepF χ rg flip Win J p pol).freeVars ⊆ X := by
  have hif : ∀ (b : Bool) (a c : Formula τ ℕ), a.freeVars ⊆ X → c.freeVars ⊆ X →
      (if b then a else c).freeVars ⊆ X := by
    intro b a c ha hc; cases b <;> simpa
  unfold stepF
  split
  next R xs h =>
    have hv := atomVars_subAt h
    simp only [litTest, freeVars, Set.union_subset_iff]
    refine ⟨⟨?_, hif _ _ _ hW (hJ _)⟩, ⟨?_, hif _ _ _ (hJ _) hW⟩⟩ <;>
    · rintro y ⟨i, rfl⟩
      exact hrg _ (hv _ (by simp [atomVars, List.mem_ofFn]))
  next x y h =>
    have hv := atomVars_subAt h
    simp only [litTest, freeVars, Set.union_subset_iff]
    have hxy : ({rg x, rg y} : Set ℕ) ⊆ X := by
      intro z hz
      rcases hz with rfl | rfl
      · exact hrg _ (hv _ (by simp [atomVars]))
      · exact hrg _ (hv _ (by simp [atomVars]))
    exact ⟨⟨hxy, hif _ _ _ hW (hJ _)⟩, ⟨hxy, hif _ _ _ (hJ _) hW⟩⟩
  · exact hJ _
  · rw [freeVars_binop]; exact Set.union_subset (hJ _) (hJ _)
  · rw [freeVars_binop]; exact Set.union_subset (hJ _) (hJ _)
  · rw [freeVars_quant]; exact Set.diff_subset.trans (hJ _)
  · rw [freeVars_quant]; exact Set.diff_subset.trans (hJ _)
  · exact hJ _
  · exact hJ _
  · exact hJ _

theorem freeVars_F (q : JCtrl) :
    (F φ ψ q).freeVars ⊆ {zr, orr} ∪ {y | y ∈ regList φ ψ} := by
  unfold F
  split
  · exact (freeVars_jump _).trans Set.subset_union_left
  · refine freeVars_stepF ((freeVars_win _).trans Set.subset_union_left)
      (fun _ => (freeVars_jump _).trans Set.subset_union_left) ?_ _ _
    intro y hy
    right
    change reg (nK φ ψ) q.2 y ∈ regList φ ψ
    simp only [regList, List.mem_append, List.mem_map]
    cases hq : q.2
    · rw [hq] at hy; exact Or.inl ⟨y, hy, rfl⟩
    · rw [hq] at hy; exact Or.inr ⟨y, hy, rfl⟩

theorem freeVars_disjList {ff : Formula τ ℕ} {X : Set ℕ} (hff : ff.freeVars ⊆ X) :
    ∀ ds : List (Formula τ ℕ), (∀ d ∈ ds, d.freeVars ⊆ X) → (disjList ff ds).freeVars ⊆ X
  | [], _ => hff
  | d :: ds, h => Set.union_subset (h d List.mem_cons_self)
      (freeVars_disjList hff ds fun d' hd' => h d' (List.mem_cons_of_mem _ hd'))

theorem freeVars_D : (D φ ψ).freeVars ⊆
    ({zr, orr} ∪ {y | y ∈ regList φ ψ}) ∪ {y | ∃ j ∈ List.range (nK φ ψ), y = bit j} := by
  refine freeVars_disjList (by simp [freeVars]) _ fun d hd => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hd
  have hj' : j < nK φ ψ := lt_of_lt_of_eq hj (length_disjuncts φ ψ)
  rw [getElem_disjuncts]
  simp only [freeVars, Set.union_subset_iff]
  refine ⟨?_, (freeVars_F _).trans Set.subset_union_left⟩
  intro y hy
  rcases hy with rfl | rfl
  · exact Or.inr ⟨j, List.mem_range.2 hj', rfl⟩
  · simp

theorem freeVars_init : (init φ ψ).freeVars ⊆ {zr, orr} ∪ {y | y ∈ regList φ ψ} :=
  freeVars_setBits (by simp) (by simp) _ _ freeVars_D

theorem freeVars_exList {X : Set ℕ} :
    ∀ (xs : List ℕ) (χ : Formula τ ℕ), χ.freeVars ⊆ X ∪ {y | y ∈ xs} → (exList xs χ).freeVars ⊆ X
  | [], χ, h => by simpa [exList] using h
  | x :: xs, χ, h => by
    intro y hy
    simp only [exList, freeVars, Set.mem_diff, Set.mem_singleton_iff] at hy
    rcases freeVars_exList (X := X ∪ {x}) xs χ (by
      intro z hz
      rcases h hz with hz | hz
      · exact Or.inl (Or.inl hz)
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr hz) hy.1 with h' | h'
    · exact h'
    · exact absurd h' hy.2

theorem big_isSentence : (big φ ψ).IsSentence := by
  unfold IsSentence
  refine Set.subset_empty_iff.1 (freeVars_exList _ _ ?_)
  simp only [freeVars, Set.union_subset_iff]
  refine ⟨?_, freeVars_init.trans ?_⟩
  · intro y hy
    rcases hy with rfl | rfl <;> simp
  · intro y hy
    rcases hy with (rfl | rfl) | hy <;> simp_all

theorem theta_isSentence {δ : Formula τ ℕ} (hδ : δ.IsSentence) : (theta φ ψ δ).IsSentence := by
  unfold IsSentence at hδ ⊢
  simp only [theta, freeVars, hδ, Set.empty_union]
  exact big_isSentence

end Determined

end SCL

end Dissertation
