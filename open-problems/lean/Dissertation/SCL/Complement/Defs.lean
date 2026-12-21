import Dissertation.SCL.Complement.Race

/-!
# Manuscript 010, complementing verifiability: the complement sentence

The sentence `psi φ` that holds on a finite non-empty structure exactly when the sentence `φ`
does not. It replaces the manuscript's route through LFP (Theorem 4.21 and Immerman's normal
form) by a direct stage comparison in SCL (Moschovakis's stage comparison, played as a race,
`raceF`):

    psi φ = deltaC φ ∨ (two ∧ psiBig φ)
    psiBig φ = noAcc ∨ ⋁_c ∃b̄₀ [closedF c ∧ raceF(c, root, true, b̄₀, b̄₀)]
    closedF c = ⋀_{c'} ∀b̄₁ [raceF(c', c, false, b̄₁, b̄₀) ∨ third c c']

Read with `x` the position at control state `c` (assignment through the block `b̄₀`), `r` its
stage: `closedF c` says `cpre S_r ⊆ S_r`, so the winning region is `S_r`; the race against the
root says that the root is not in `S_r`. `third c c'` says that the position at `c'` (through
`b̄₁`) is not in `cpre S_r`; `noAcc` says the Verifier wins nowhere. `deltaC` handles one-element
structures, where the races cannot be played.

This file has the definitions, the layout of variables and the proof that `psi φ` is a sentence.

**Not yet author-audited** (all definitions).
-/

universe u

namespace Dissertation

namespace SCL

namespace Complement

open Formula Determined

variable {τ : Vocab}

/-! ### Variables -/

section Vars

variable (φ : Formula τ ℕ)

/-- A strict upper bound of the variables of atoms. -/
def vb : ℕ := (atomVars φ).sum + 1

/-- The first variable above all variables bound inside a race formula. -/
def base : ℕ := nK φ φ + 2 + 2 * vb φ + 2

/-- Block `0`: the position `x`. -/
def b0 (v : ℕ) : ℕ := base φ + v

/-- Block `1`: the position `y`. -/
def b1 (v : ℕ) : ℕ := base φ + vb φ + v

/-- The spare variable for the successors of a quantifier node. -/
def sp : ℕ := base φ + 2 * vb φ

/-- The variables of block `0`. -/
def b0vars : List ℕ := (atomVars φ).map (b0 φ)

/-- The variables of block `1`. -/
def b1vars : List ℕ := (atomVars φ).map (b1 φ)

variable {φ}

theorem le_sum_of_mem' : ∀ {l : List ℕ} {v : ℕ}, v ∈ l → v ≤ l.sum
  | _ :: l, v, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := le_sum_of_mem' h
      omega

theorem lt_vb {v : ℕ} (hv : v ∈ atomVars φ) : v < vb φ :=
  Nat.lt_succ_of_le (le_sum_of_mem' hv)

theorem lt_base_of_inner {y : ℕ} (hy : y ∈ zr :: orr :: regList φ φ) : y < base φ := by
  simp only [List.mem_cons, regList, List.mem_append, List.mem_map] at hy
  rcases hy with rfl | rfl | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · simp [zr, base]
  · simp [orr, base]
  · have := lt_vb hv
    unfold reg base
    split_ifs <;> omega
  · have := lt_vb hv
    unfold reg base
    split_ifs <;> omega

theorem not_inner_of_base_le {y : ℕ} (hy : base φ ≤ y) : y ∉ zr :: orr :: regList φ φ :=
  fun h => absurd (lt_base_of_inner h) (not_lt.2 hy)

theorem b0_not_inner (v : ℕ) : b0 φ v ∉ zr :: orr :: regList φ φ :=
  not_inner_of_base_le (by unfold b0; omega)

theorem b1_not_inner (v : ℕ) : b1 φ v ∉ zr :: orr :: regList φ φ :=
  not_inner_of_base_le (by unfold b1; omega)

theorem sp_not_inner : sp φ ∉ zr :: orr :: regList φ φ :=
  not_inner_of_base_le (by unfold sp; omega)

theorem upd_not_inner (x v : ℕ) :
    Function.update (b1 φ) x (sp φ) v ∉ zr :: orr :: regList φ φ := by
  by_cases h : v = x
  · subst h; rw [Function.update_self]; exact sp_not_inner
  · rw [Function.update_of_ne h]; exact b1_not_inner v

theorem b0_injective : Function.Injective (b0 φ) := fun a b h => by unfold b0 at h; omega

theorem b1_injective : Function.Injective (b1 φ) := fun a b h => by unfold b1 at h; omega

theorem b0_ne_b1 {v : ℕ} (hv : v ∈ atomVars φ) (w : ℕ) : b0 φ v ≠ b1 φ w := by
  have := lt_vb hv; unfold b0 b1; omega

theorem b0_ne_sp {v : ℕ} (hv : v ∈ atomVars φ) : b0 φ v ≠ sp φ := by
  have := lt_vb hv; unfold b0 sp; omega

theorem b1_ne_sp {v : ℕ} (hv : v ∈ atomVars φ) : b1 φ v ≠ sp φ := by
  have := lt_vb hv; unfold b1 sp; omega

theorem b0_not_mem_b1vars {v : ℕ} (hv : v ∈ atomVars φ) : b0 φ v ∉ b1vars φ := by
  simp only [b1vars, List.mem_map, not_exists, not_and]
  intro w _ h
  exact b0_ne_b1 hv w h.symm

end Vars

/-! ### Load a block with an assignment -/

theorem exists_load {A : Type u} {β : ℕ → ℕ} (hβ : Function.Injective β) (vs : List ℕ)
    (S s : ℕ → A) :
    ∃ S' : ℕ → A, (∀ w, w ∉ vs.map β → S' w = S w) ∧ ∀ v ∈ vs, S' (β v) = s v := by
  classical
  refine ⟨fun w => if h : ∃ v ∈ vs, β v = w then s h.choose else S w, fun w hw => ?_,
    fun v hv => ?_⟩
  · have h : ¬ ∃ v ∈ vs, β v = w := fun ⟨v, hv, hvw⟩ => hw (List.mem_map.2 ⟨v, hv, hvw⟩)
    simp only [dite_eq_right h]
  · have h : ∃ w ∈ vs, β w = β v := ⟨v, hv, rfl⟩
    simp only [dite_eq_left h]
    rw [hβ h.choose_spec.2]

/-! ### The formulas -/

section Formulas

variable (φ : Formula τ ℕ)

/-- `∀x₀ x₀ = x₀`. -/
def trueF : Formula τ ℕ := all 0 (eq 0 0)

/-- `¬∀x₀ x₀ = x₀`. -/
def falseF : Formula τ ℕ := neg (trueF)

/-- `∃x₀ ∃x₁ ¬x₀ = x₁`. -/
def two : Formula τ ℕ := ex 0 (ex 1 (neg (eq 0 1)))

/-- The valid control states. -/
def ctrlsL : List Ctrl := φ.paths.flatMap fun p => [(p, false), (p, true)]

/-- At an atom node: the literal is not won by the Verifier (assignment read through `β`). -/
def notAcc (β : ℕ → ℕ) (c' : Ctrl) : Formula τ ℕ :=
  match φ.subAt c'.1 with
  | some (rel R xs) => if c'.2 then neg (rel R (β ∘ xs)) else rel R (β ∘ xs)
  | some (eq x y) => if c'.2 then neg (eq (β x) (β y)) else eq (β x) (β y)
  | _ => trueF

/-- **`third c c'`**: the position at `c'` (through `b̄₁`) is not in `cpre S_r`, for the stage `r`
of the position at `c` (through `b̄₀`). A Verifier node: every successor comes strictly later
than `x`; a Falsifier node: some successor does; an atom: its literal is not won by the
Verifier. -/
def third (c c' : Ctrl) : Formula τ ℕ :=
  match φ.subAt c'.1 with
  | some (rel _ _) => notAcc φ (b1 φ) c'
  | some (eq _ _) => notAcc φ (b1 φ) c'
  | some (neg _) => raceF φ c (c'.1 ++ [false], !c'.2) true (b0 φ) (b1 φ)
  | some (conj _ _) => binop (if c'.2 then .ver else .fal)
      (raceF φ c (c'.1 ++ [false], c'.2) true (b0 φ) (b1 φ))
      (raceF φ c (c'.1 ++ [true], c'.2) true (b0 φ) (b1 φ))
  | some (disj _ _) => binop (if c'.2 then .fal else .ver)
      (raceF φ c (c'.1 ++ [false], c'.2) true (b0 φ) (b1 φ))
      (raceF φ c (c'.1 ++ [true], c'.2) true (b0 φ) (b1 φ))
  | some (ex x _) => quant (if c'.2 then .fal else .ver) (sp φ)
      (raceF φ c (c'.1 ++ [false], c'.2) true (b0 φ) (Function.update (b1 φ) x (sp φ)))
  | some (all x _) => quant (if c'.2 then .ver else .fal) (sp φ)
      (raceF φ c (c'.1 ++ [false], c'.2) true (b0 φ) (Function.update (b1 φ) x (sp φ)))
  | some (claim L) => raceF φ c ((ref φ L c'.1).getD c'.1, c'.2) true (b0 φ) (b1 φ)
  | some (label _ _) => raceF φ c (c'.1 ++ [false], c'.2) true (b0 φ) (b1 φ)
  | none => trueF

/-- **`closedF c`**: `cpre S_r ⊆ S_r` for the stage `r` of the position at `c` (through `b̄₀`). -/
def closedF (c : Ctrl) : Formula τ ℕ :=
  conjList trueF ((ctrlsL φ).map fun c' =>
    allList (b1vars φ) (disj (raceF φ c' c false (b1 φ) (b0 φ)) (third φ c c')))

/-- **`noAcc`**: no atom position is won by the Verifier, so the Verifier wins nowhere. -/
def noAcc : Formula τ ℕ :=
  conjList trueF ((ctrlsL φ).map fun c' => allList (b1vars φ) (notAcc φ (b1 φ) c'))

/-- **The complement on structures with two distinct elements.** -/
def psiBig : Formula τ ℕ :=
  disj (noAcc φ) (disjList falseF ((ctrlsL φ).map fun c =>
    exList (b0vars φ) (conj (closedF φ c) (raceF φ c ([], true) true (b0 φ) (b0 φ)))))

end Formulas

/-! ### One-element structures -/

section Small

open Classical

variable [Fintype τ.Sym]

/-- The sets of symbols whose one-element structure does not satisfy `φ`. -/
noncomputable def badLists (φ : Formula τ ℕ) : List (List τ.Sym) :=
  (syms : List τ.Sym).sublists.filter fun L => decide (¬ Holds (oneI L) φ (fun _ => ()))

/-- **The complement on one-element structures.** -/
noncomputable def deltaC (φ : Formula τ ℕ) : Formula τ ℕ :=
  conj (all 0 (all 1 (eq 0 1))) (ex 0 (disjList (neg (eq 0 0)) ((badLists φ).map diag)))

/-- **The complement.** -/
noncomputable def psi (φ : Formula τ ℕ) : Formula τ ℕ := disj (deltaC φ) (conj two (psiBig φ))

theorem deltaC_claimFree (φ : Formula τ ℕ) : (deltaC φ).ClaimFree := by
  refine ⟨trivial, claimFree_disjList (ff := neg (eq 0 0)) trivial _ fun d hd => ?_⟩
  obtain ⟨L, -, rfl⟩ := List.mem_map.1 hd
  refine claimFree_conjList (tt := eq 0 0) trivial _ fun d' hd' => ?_
  obtain ⟨R, -, rfl⟩ := List.mem_map.1 hd'
  split_ifs <;> trivial

theorem deltaC_isSentence (φ : Formula τ ℕ) : (deltaC φ).IsSentence := by
  have hD : (disjList (neg (eq 0 0)) ((badLists φ).map diag) : Formula τ ℕ).freeVars ⊆ {0} := by
    refine freeVars_disjList (by simp [freeVars]) _ fun d hd => ?_
    obtain ⟨L, -, rfl⟩ := List.mem_map.1 hd
    refine freeVars_conjList (by simp [freeVars]) _ fun d' hd' => ?_
    obtain ⟨R, -, rfl⟩ := List.mem_map.1 hd'
    split_ifs <;> simp [diagAtom, freeVars]
  unfold IsSentence
  simp only [deltaC, freeVars]
  apply Set.eq_empty_of_forall_notMem
  intro y hy
  rcases hy with ⟨⟨hy, hy1⟩, hy0⟩ | ⟨hy, hy0⟩
  · rcases hy with rfl | rfl
    · exact hy0 rfl
    · exact hy1 rfl
  · exact hy0 (hD hy)

/-- `deltaC` is false on structures with two distinct elements. -/
theorem deltaC_not_sat {A : Type u} (I : τ.Interp A) (φ : Formula τ ℕ) {a b : A} (hab : a ≠ b)
    (S : ℕ → A) : ¬ (deltaC φ).Sat I S := by
  intro h
  have := h.1 a b
  simp only [Formula.Sat] at this
  rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self,
    Function.update_self] at this
  exact hab this

/-- `deltaC` decides the complement on one-element structures. -/
theorem deltaC_sat_iff {A : Type u} [Nonempty A] (I : τ.Interp A) {φ : Formula τ ℕ}
    (hsub : ∀ a b : A, a = b) (S s : ℕ → A) :
    (deltaC φ).Sat I S ↔ ¬ Holds I φ s := by
  have : Subsingleton A := ⟨hsub⟩
  have key : ∀ (a : A) (L : List τ.Sym), (∀ R, (I R (fun _ => a) ↔ R ∈ L)) →
      (Holds I φ s ↔ Holds (oneI L) φ (fun _ => ())) := by
    intro a L hL
    have he : transport (toUnit a) I = oneI L := by
      funext R t
      apply propext
      have ht : (toUnit a).symm ∘ t = fun _ => a := funext fun _ => Subsingleton.elim _ _
      simp only [transport, oneI, ht]
      exact hL R
    rw [← holds_transport_iff (toUnit a) I φ s, he]
  constructor
  · rintro ⟨-, a, h⟩
    rw [sat_disjList] at h
    rcases h with h | ⟨d, hd, h⟩
    · exact (h rfl).elim
    · obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hd
      rw [sat_diag] at h
      simp only [Function.update_self] at h
      simp only [badLists, List.mem_filter, decide_eq_true_eq] at hL
      exact fun h' => hL.2 ((key a L h).1 h')
  · intro h
    obtain ⟨a⟩ := ‹Nonempty A›
    refine ⟨fun x y => hsub _ _, a, ?_⟩
    rw [sat_disjList]
    right
    have hL : ∀ R, (I R (fun _ => a) ↔
        R ∈ (syms : List τ.Sym).filter fun R => decide (I R (fun _ => a))) := by
      intro R
      simp [mem_syms]
    refine ⟨diag ((syms : List τ.Sym).filter fun R => decide (I R (fun _ => a))),
      List.mem_map.2 ⟨_, ?_, rfl⟩, ?_⟩
    · simp only [badLists, List.mem_filter, List.mem_sublists, decide_eq_true_eq]
      exact ⟨List.filter_sublist, fun h' => h ((key a _ hL).2 h')⟩
    · rw [sat_diag]
      simpa using hL

end Small

/-! ### Label-closedness -/

section Closed

variable {φ : Formula τ ℕ}

theorem labelClosed_binop {o : Player} {a b : Formula τ ℕ} (ha : a.LabelClosed)
    (hb : b.LabelClosed) : (binop o a b).LabelClosed := by
  cases o <;> exact ⟨ha, hb⟩

theorem labelClosed_quant {o : Player} {x : ℕ} {a : Formula τ ℕ} (ha : a.LabelClosed) :
    (quant o x a).LabelClosed := by
  cases o <;> exact ha

theorem trueF_claimFree : (trueF : Formula τ ℕ).ClaimFree := trivial

theorem notAcc_claimFree (β : ℕ → ℕ) (c' : Ctrl) : (notAcc φ β c').ClaimFree := by
  unfold notAcc
  split
  · split <;> trivial
  · split <;> trivial
  · trivial

theorem labelClosed_third (c c' : Ctrl) : (third φ c c').LabelClosed := by
  unfold third
  split
  · exact labelClosed_of_claimFree (notAcc_claimFree _ _)
  · exact labelClosed_of_claimFree (notAcc_claimFree _ _)
  · exact labelClosed_raceF
  · exact labelClosed_binop labelClosed_raceF labelClosed_raceF
  · exact labelClosed_binop labelClosed_raceF labelClosed_raceF
  · exact labelClosed_quant labelClosed_raceF
  · exact labelClosed_quant labelClosed_raceF
  · exact labelClosed_raceF
  · exact labelClosed_raceF
  · exact labelClosed_of_claimFree trueF_claimFree

theorem labelClosed_closedF (c : Ctrl) : (closedF φ c).LabelClosed := by
  refine labelClosed_conjList (labelClosed_of_claimFree trueF_claimFree) _ fun d hd => ?_
  obtain ⟨c', -, rfl⟩ := List.mem_map.1 hd
  exact labelClosed_allList (labelClosed_disj labelClosed_raceF (labelClosed_third c c')) _

theorem noAcc_claimFree : (noAcc φ).ClaimFree := by
  refine claimFree_conjList trueF_claimFree _ fun d hd => ?_
  obtain ⟨c', -, rfl⟩ := List.mem_map.1 hd
  have h : ∀ xs : List ℕ, (allList xs (notAcc φ (b1 φ) c')).ClaimFree := by
    intro xs
    induction xs with
    | nil => exact notAcc_claimFree _ _
    | cons x xs ih => exact ih
  exact h _

theorem labelClosed_psiBig : (psiBig φ).LabelClosed := by
  refine labelClosed_disj (labelClosed_of_claimFree noAcc_claimFree)
    (labelClosed_disjList (labelClosed_of_claimFree (φ := (falseF : Formula τ ℕ))
      (trueF_claimFree (τ := τ))) _ fun d hd => ?_)
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hd
  exact labelClosed_exList (labelClosed_conj (labelClosed_closedF c) labelClosed_raceF) _

end Closed

/-! ### `psi φ` is a sentence -/

section Sentence

variable {φ : Formula τ ℕ}

theorem freeVars_allList {X : Set ℕ} :
    ∀ (xs : List ℕ) (χ : Formula τ ℕ), χ.freeVars ⊆ X ∪ {y | y ∈ xs} → (allList xs χ).freeVars ⊆ X
  | [], χ, h => by simpa [allList] using h
  | x :: xs, χ, h => by
    intro y hy
    simp only [allList, freeVars, Set.mem_sdiff, Set.mem_singleton_iff] at hy
    rcases freeVars_allList (X := X ∪ {x}) xs χ (by
      intro z hz
      rcases h hz with hz | hz
      · exact Or.inl (Or.inl hz)
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr hz) hy.1 with h' | h'
    · exact h'
    · exact absurd h' hy.2

theorem freeVars_trueF : (trueF : Formula τ ℕ).freeVars = ∅ := by
  simp [trueF, freeVars]

/-- The free variables of a race formula are among the loaded variables. -/
theorem freeVars_raceF (c₁ c₂ : Ctrl) (t : Bool) (β₁ β₂ : ℕ → ℕ) :
    (raceF φ c₁ c₂ t β₁ β₂).freeVars ⊆ {y | ∃ v ∈ atomVars φ, y = β₁ v ∨ y = β₂ v} := by
  set X : Set ℕ := {y | ∃ v ∈ atomVars φ, y = β₁ v ∨ y = β₂ v} with hX
  have hin : ∀ y, y ∈ zr :: orr :: regList φ φ → y ∈ X ∪ {y | y ∈ zr :: orr :: regList φ φ} :=
    fun y hy => Or.inr hy
  refine freeVars_exList _ _ ?_
  simp only [freeVars, Set.union_subset_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro y hy
    rcases hy with rfl | rfl
    · exact hin _ (by simp)
    · exact hin _ (by simp)
  · refine freeVars_conjList (by intro y hy; rcases hy with rfl | rfl <;> exact hin _ (by simp))
      _ fun d hd => ?_
    simp only [List.mem_append, List.mem_map] at hd
    rcases hd with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · intro y hy
      rcases hy with rfl | rfl
      · exact hin _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append.2 (Or.inl (List.mem_map.2 ⟨v, hv, rfl⟩)))))
      · exact Or.inl ⟨v, hv, Or.inl rfl⟩
    · intro y hy
      rcases hy with rfl | rfl
      · exact hin _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨v, hv, rfl⟩)))))
      · exact Or.inl ⟨v, hv, Or.inr rfl⟩
  · refine freeVars_setBits (hin _ (by simp)) (hin _ (by simp)) _ _ ?_
    refine (freeVars_D (φ := φ) (ψ := φ)).trans ?_
    intro y hy
    rcases hy with ((rfl | rfl) | hy) | hy
    · exact Or.inl (hin _ (by simp))
    · exact Or.inl (hin _ (by simp))
    · exact Or.inl (hin _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)))
    · exact Or.inr hy

theorem freeVars_notAcc (β : ℕ → ℕ) (c' : Ctrl) :
    (notAcc φ β c').freeVars ⊆ {y | ∃ v ∈ atomVars φ, y = β v} := by
  unfold notAcc
  split
  next R xs hs =>
    have hv := atomVars_subAt hs
    have h : (rel R (β ∘ xs) : Formula τ ℕ).freeVars ⊆ {y | ∃ v ∈ atomVars φ, y = β v} := by
      rintro y ⟨i, rfl⟩
      exact ⟨xs i, hv _ (by simp [atomVars, List.mem_ofFn]), rfl⟩
    split
    · exact h
    · exact h
  next x y hs =>
    have hv := atomVars_subAt hs
    have h : (eq (β x) (β y) : Formula τ ℕ).freeVars ⊆ {y | ∃ v ∈ atomVars φ, y = β v} := by
      intro z hz
      rcases hz with rfl | rfl
      · exact ⟨x, hv _ (by simp [atomVars]), rfl⟩
      · exact ⟨y, hv _ (by simp [atomVars]), rfl⟩
    split
    · exact h
    · exact h
  · rw [freeVars_trueF]; exact Set.empty_subset _

theorem freeVars_third (c c' : Ctrl) :
    (third φ c c').freeVars ⊆ {y | ∃ v ∈ atomVars φ, y = b0 φ v ∨ y = b1 φ v} := by
  have hR : ∀ d, (raceF φ c d true (b0 φ) (b1 φ)).freeVars ⊆
      {y | ∃ v ∈ atomVars φ, y = b0 φ v ∨ y = b1 φ v} := fun d => freeVars_raceF _ _ _ _ _
  have hQ : ∀ d x, (raceF φ c d true (b0 φ) (Function.update (b1 φ) x (sp φ))).freeVars \
      {sp φ} ⊆ {y | ∃ v ∈ atomVars φ, y = b0 φ v ∨ y = b1 φ v} := by
    intro d x y ⟨hy, hne⟩
    obtain ⟨v, hv, hy⟩ := freeVars_raceF _ _ _ _ _ hy
    refine ⟨v, hv, ?_⟩
    rcases hy with rfl | rfl
    · exact Or.inl rfl
    · by_cases hvx : v = x
      · subst hvx; simp at hne
      · rw [Function.update_of_ne hvx]; exact Or.inr rfl
  unfold third
  split
  · exact (freeVars_notAcc _ _).trans fun y ⟨v, hv, h⟩ => ⟨v, hv, Or.inr h⟩
  · exact (freeVars_notAcc _ _).trans fun y ⟨v, hv, h⟩ => ⟨v, hv, Or.inr h⟩
  · exact hR _
  · rw [freeVars_binop]; exact Set.union_subset (hR _) (hR _)
  · rw [freeVars_binop]; exact Set.union_subset (hR _) (hR _)
  · rw [freeVars_quant]; exact hQ _ _
  · rw [freeVars_quant]; exact hQ _ _
  · exact hR _
  · exact hR _
  · rw [freeVars_trueF]; exact Set.empty_subset _

theorem freeVars_closedF (c : Ctrl) :
    (closedF φ c).freeVars ⊆ {y | ∃ v ∈ atomVars φ, y = b0 φ v} := by
  refine freeVars_conjList (by rw [freeVars_trueF]; exact Set.empty_subset _) _ fun d hd => ?_
  obtain ⟨c', -, rfl⟩ := List.mem_map.1 hd
  refine freeVars_allList _ _ ?_
  have hb1 : ∀ v ∈ atomVars φ, b1 φ v ∈ b1vars φ := fun v hv => List.mem_map.2 ⟨v, hv, rfl⟩
  simp only [freeVars, Set.union_subset_iff]
  constructor
  · intro y hy
    obtain ⟨v, hv, rfl | rfl⟩ := freeVars_raceF _ _ _ _ _ hy
    · exact Or.inr (hb1 v hv)
    · exact Or.inl ⟨v, hv, rfl⟩
  · intro y hy
    obtain ⟨v, hv, rfl | rfl⟩ := freeVars_third c c' hy
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr (hb1 v hv)

theorem psiBig_isSentence : (psiBig φ).IsSentence := by
  unfold IsSentence
  apply Set.subset_empty_iff.1
  simp only [psiBig, freeVars, Set.union_subset_iff]
  constructor
  · refine freeVars_conjList (by rw [freeVars_trueF]) _ fun d hd => ?_
    obtain ⟨c', -, rfl⟩ := List.mem_map.1 hd
    refine freeVars_allList _ _ ((freeVars_notAcc _ _).trans ?_)
    rintro y ⟨v, hv, rfl⟩
    exact Or.inr (List.mem_map.2 ⟨v, hv, rfl⟩)
  · refine freeVars_disjList (by simp [falseF, trueF, freeVars]) _ fun d hd => ?_
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hd
    refine freeVars_exList _ _ ?_
    have hb0 : ∀ v ∈ atomVars φ, b0 φ v ∈ b0vars φ := fun v hv => List.mem_map.2 ⟨v, hv, rfl⟩
    simp only [freeVars, Set.union_subset_iff]
    constructor
    · intro y hy
      obtain ⟨v, hv, rfl⟩ := freeVars_closedF c hy
      exact Or.inr (hb0 v hv)
    · intro y hy
      obtain ⟨v, hv, rfl | rfl⟩ := freeVars_raceF _ _ _ _ _ hy <;> exact Or.inr (hb0 v hv)

/-- **`psi φ` is a sentence.** -/
theorem psi_isSentence [Fintype τ.Sym] (φ : Formula τ ℕ) : (psi φ).IsSentence := by
  have h1 := deltaC_isSentence φ
  have h2 := psiBig_isSentence (φ := φ)
  unfold IsSentence at h1 h2 ⊢
  have h3 : (two : Formula τ ℕ).freeVars = ∅ := by
    ext y
    simp only [two, freeVars, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    omega
  simp only [psi, freeVars, h1, h2, h3, Set.union_empty]

end Sentence

end Complement

end SCL

end Dissertation
