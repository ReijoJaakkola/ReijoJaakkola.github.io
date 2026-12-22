import OpenProblems.GRA.Tuples
import OpenProblems.GRA.Lemmas
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Induction

/-!
# 002: chains and chain definitions

002 (`GRA-Without-Cyclic-Permutation`), Section "Eliminating products". A *chain* is a sequence of
operations on one initial relation. The steps are `s`, `I`, `¬`, `∃`, conjunction with a named
nullary predicate (`conj P`), and the append step `ap U₀ U₁` for named unary predicates `U₀`, `U₁`:

  `ap_{U₀,U₁}(H)(x̄, y) = U_{H(x̄)}(y)`,

where `H(x̄)` is read as `0` or `1`. A chain starts with an input symbol, the equality constant `e`,
or the empty or full relation of a given arity.

A list of *chain definitions* defines the name `i` (a natural number) as the relation of the `i`-th
chain. Its well-formedness (`WF`) says that each chain refers only to earlier names, that names used
in `conj` steps are nullary and names used in `ap` steps are unary, and that every defined name is
unary or nullary.

The semantics is relational: a relation is a predicate on tuples (lists, last coordinate last), and
`Step.rel` follows the operator conventions of `OpenProblems.GRA.Basic`. The start `e` is read
through a binary relation `E`; with `E` equality it is the equality constant. Reading `e` as another
relation is used in Lemma `rot:lem:eq`, where `e` is replaced by a relation `∼`.
-/

namespace OpenProblems

open Dissertation GRA

namespace NoCyclic

open Term

/-- The operators of `GRA(e, s, I, ¬, J, ∃)`, the fragment of general relation algebra without
cyclic permutation (002, Theorem `rot:thm`). -/
def rotOps (o : Op) : Prop :=
  o = .e ∨ o = .s ∨ o = .I ∨ o = .neg ∨ o = .J ∨ o = .ex

/-- A chain step: swap, substitution, complement, projection, conjunction with the nullary name
`P`, and the append step `ap U₀ U₁` with unary names `U₀` and `U₁`. -/
inductive Step : Type
  | s
  | I
  | neg
  | ex
  | conj (P : ℕ)
  | ap (U₀ U₁ : ℕ)
  deriving DecidableEq

namespace Step

/-- The arity after the step, from arity `k`. -/
def ar : Step → ℕ → ℕ
  | s, k => k
  | I, k => if 2 ≤ k then k - 1 else k
  | neg, k => k
  | ex, k => k - 1
  | conj _, k => k
  | ap _ _, k => k + 1

/-- The names a step refers to. -/
def names : Step → List ℕ
  | conj P => [P]
  | ap U₀ U₁ => [U₀, U₁]
  | _ => []

variable {A : Type}

/-- The step on relations of arity `k`. A relation is a predicate on tuples; `ν` gives the named
relations (a unary name at one-element tuples, a nullary name at the empty tuple). -/
def rel (ν : ℕ → List A → Prop) : Step → ℕ → (List A → Prop) → List A → Prop
  | s, k, H, l => if 2 ≤ k then ∃ l' a b, l = l' ++ [a, b] ∧ H (l' ++ [b, a]) else H l
  | I, k, H, l => if 2 ≤ k then ∃ l' a, l = l' ++ [a] ∧ H (l' ++ [a, a]) else H l
  | neg, k, H, l => l.length = k ∧ ¬ H l
  | ex, k, H, l => if 1 ≤ k then ∃ a, H (l ++ [a]) else H l
  | conj P, _, H, l => H l ∧ ν P []
  | ap U₀ U₁, k, H, l =>
      ∃ l' a, l = l' ++ [a] ∧ l'.length = k ∧ (H l' ∧ ν U₁ [a] ∨ ¬ H l' ∧ ν U₀ [a])

theorem le_ar_add_one (st : Step) (k : ℕ) : k ≤ st.ar k + 1 := by
  cases st <;> simp only [ar] <;> (try split_ifs) <;> omega

theorem ar_le_add_one (st : Step) (k : ℕ) : st.ar k ≤ k + 1 := by
  cases st <;> simp only [ar] <;> (try split_ifs) <;> omega

/-- A step depends only on the names it refers to. -/
theorem rel_congr {ν ν' : ℕ → List A → Prop} (st : Step) (h : ∀ x ∈ st.names, ν x = ν' x)
    (k : ℕ) (H : List A → Prop) : st.rel ν k H = st.rel ν' k H := by
  cases st with
  | conj P =>
    have hP := h P (by simp [names])
    funext l
    simp only [rel, hP]
  | ap U₀ U₁ =>
    have h0 := h U₀ (by simp [names])
    have h1 := h U₁ (by simp [names])
    funext l
    simp only [rel, h0, h1]
  | _ => rfl

end Step

variable {A : Type}

/-- `H` holds only at tuples of length `k`. -/
def IsRel (k : ℕ) (H : List A → Prop) : Prop := ∀ l, H l → l.length = k

theorem Step.isRel_rel (ν : ℕ → List A → Prop) (st : Step) {k : ℕ} {H : List A → Prop}
    (hH : IsRel k H) : IsRel (st.ar k) (st.rel ν k H) := by
  intro l hl
  cases st with
  | s =>
    simp only [Step.rel, Step.ar] at hl ⊢
    split_ifs at hl with h2
    · obtain ⟨l', a, b, rfl, h⟩ := hl
      have := hH _ h
      simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
      omega
    · exact hH _ hl
  | I =>
    simp only [Step.rel, Step.ar] at hl ⊢
    split_ifs at hl ⊢ with h2
    · obtain ⟨l', a, rfl, h⟩ := hl
      have := hH _ h
      simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
      omega
    · exact hH _ hl
  | neg => exact hl.1
  | ex =>
    simp only [Step.rel, Step.ar] at hl ⊢
    split_ifs at hl with h1
    · obtain ⟨a, h⟩ := hl
      have := hH _ h
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    · have := hH _ hl
      omega
  | conj P => exact hH _ hl.1
  | ap U₀ U₁ =>
    obtain ⟨l', a, rfl, hl', -⟩ := hl
    simp [Step.ar, hl']

/-- The arity after a sequence of steps. -/
def runAr : List Step → ℕ → ℕ
  | [], k => k
  | st :: σ, k => runAr σ (st.ar k)

/-- A sequence of steps, the first step first, applied to a relation of arity `k`. -/
def run (ν : ℕ → List A → Prop) : List Step → ℕ → (List A → Prop) → List A → Prop
  | [], _, H => H
  | st :: σ, k, H => run ν σ (st.ar k) (st.rel ν k H)

theorem runAr_append (σ τ : List Step) (k : ℕ) : runAr (σ ++ τ) k = runAr τ (runAr σ k) := by
  induction σ generalizing k with
  | nil => rfl
  | cons st σ ih => exact ih _

theorem run_append (ν : ℕ → List A → Prop) (σ τ : List Step) (k : ℕ) (H : List A → Prop) :
    run ν (σ ++ τ) k H = run ν τ (runAr σ k) (run ν σ k H) := by
  induction σ generalizing k H with
  | nil => rfl
  | cons st σ ih => exact ih _ _

theorem isRel_run (ν : ℕ → List A → Prop) (σ : List Step) {k : ℕ} {H : List A → Prop}
    (hH : IsRel k H) : IsRel (runAr σ k) (run ν σ k H) := by
  induction σ generalizing k H with
  | nil => exact hH
  | cons st σ ih => exact ih (st.isRel_rel ν hH)

theorem run_congr {ν ν' : ℕ → List A → Prop} (σ : List Step)
    (h : ∀ st ∈ σ, ∀ x ∈ st.names, ν x = ν' x) (k : ℕ) (H : List A → Prop) :
    run ν σ k H = run ν' σ k H := by
  induction σ generalizing k H with
  | nil => rfl
  | cons st σ ih =>
    show run ν σ (st.ar k) (st.rel ν k H) = run ν' σ (st.ar k) (st.rel ν' k H)
    rw [st.rel_congr (h st (by simp)), ih (fun st' h' => h st' (by simp [h']))]

/-- How a chain starts: an input symbol, the equality constant `e`, or the empty or full relation
of arity `k`. -/
inductive Start (τ : Vocab) : Type
  | sym (R : τ.Sym)
  | diag
  | empty (k : ℕ)
  | full (k : ℕ)

variable {τ : Vocab}

namespace Start

/-- The arity of the initial relation. -/
def ar : Start τ → ℕ
  | sym R => τ.arity R
  | diag => 2
  | empty k => k
  | full k => k

/-- The initial relation; `e` is read through the binary relation `E`. -/
def rel (I : τ.Interp A) (E : A → A → Prop) : Start τ → List A → Prop
  | sym R, l => Holds I (atom R) l
  | diag, l => ∃ a b, l = [a, b] ∧ E a b
  | empty _, _ => False
  | full k, l => l.length = k

theorem isRel_rel (I : τ.Interp A) (E : A → A → Prop) (st : Start τ) :
    IsRel st.ar (st.rel I E) := by
  intro l hl
  cases st with
  | sym R => exact holds_length _ hl
  | diag => obtain ⟨a, b, rfl, -⟩ := hl; rfl
  | empty k => exact hl.elim
  | full k => exact hl

/-- With equality for `E`, the start `e` is the equality constant. -/
theorem rel_diag_eq (I : τ.Interp A) :
    (diag : Start τ).rel I Eq = Holds I (Term.diag : Term τ) := by
  funext l
  apply propext
  simp only [rel, Holds]
  constructor
  · rintro ⟨a, b, rfl, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, a, rfl, rfl⟩

end Start

/-- A chain: an initial relation followed by steps. -/
structure Chain (τ : Vocab) : Type where
  /-- The initial relation. -/
  start : Start τ
  /-- The steps, the first step first. -/
  steps : List Step

instance : Inhabited (Chain τ) := ⟨⟨.empty 0, []⟩⟩

namespace Chain

/-- The arity of the relation defined by the chain. -/
def ar (c : Chain τ) : ℕ := runAr c.steps c.start.ar

/-- The relation defined by the chain. -/
def rel (I : τ.Interp A) (E : A → A → Prop) (ν : ℕ → List A → Prop) (c : Chain τ) :
    List A → Prop :=
  run ν c.steps c.start.ar (c.start.rel I E)

/-- The arity after the first `j` steps. -/
def arAt (c : Chain τ) (j : ℕ) : ℕ := runAr (c.steps.take j) c.start.ar

/-- The relation after the first `j` steps. -/
def relAt (I : τ.Interp A) (E : A → A → Prop) (ν : ℕ → List A → Prop) (c : Chain τ) (j : ℕ) :
    List A → Prop :=
  run ν (c.steps.take j) c.start.ar (c.start.rel I E)

theorem arAt_zero (c : Chain τ) : c.arAt 0 = c.start.ar := rfl

theorem relAt_zero (I : τ.Interp A) (E : A → A → Prop) (ν : ℕ → List A → Prop) (c : Chain τ) :
    c.relAt I E ν 0 = c.start.rel I E := rfl

theorem arAt_succ (c : Chain τ) {j : ℕ} (hj : j < c.steps.length) :
    c.arAt (j + 1) = c.steps[j].ar (c.arAt j) := by
  simp only [arAt]
  rw [List.take_succ_eq_append_getElem hj, runAr_append]
  rfl

theorem relAt_succ (I : τ.Interp A) (E : A → A → Prop) (ν : ℕ → List A → Prop) (c : Chain τ)
    {j : ℕ} (hj : j < c.steps.length) :
    c.relAt I E ν (j + 1) = c.steps[j].rel ν (c.arAt j) (c.relAt I E ν j) := by
  simp only [relAt, arAt]
  rw [List.take_succ_eq_append_getElem hj, run_append]
  rfl

theorem arAt_length (c : Chain τ) : c.arAt c.steps.length = c.ar := by
  simp [arAt, ar]

theorem relAt_length (I : τ.Interp A) (E : A → A → Prop) (ν : ℕ → List A → Prop)
    (c : Chain τ) : c.relAt I E ν c.steps.length = c.rel I E ν := by
  simp [relAt, rel]

theorem isRel_relAt (I : τ.Interp A) (E : A → A → Prop) (ν : ℕ → List A → Prop) (c : Chain τ)
    (j : ℕ) : IsRel (c.arAt j) (c.relAt I E ν j) :=
  isRel_run ν _ (c.start.isRel_rel I E)

theorem isRel_rel (I : τ.Interp A) (E : A → A → Prop) (ν : ℕ → List A → Prop) (c : Chain τ) :
    IsRel c.ar (c.rel I E ν) :=
  isRel_run ν _ (c.start.isRel_rel I E)

end Chain

/-! ### Chain definitions -/

/-- The arity of the name `i` in the chain definitions `d`. -/
def outAr (d : List (Chain τ)) (i : ℕ) : ℕ := (d.getD i default).ar

/-- The step is admissible in the definition of the name `i`: it refers to earlier names, nullary
ones in a conjunction and unary ones in an append step. -/
def StepOK (d : List (Chain τ)) (i : ℕ) : Step → Prop
  | .conj P => P < i ∧ outAr d P = 0
  | .ap U₀ U₁ => U₀ < i ∧ U₁ < i ∧ outAr d U₀ = 1 ∧ outAr d U₁ = 1
  | _ => True

/-- The `i`-th chain definition is well formed: it defines a unary or nullary name from earlier
names. -/
def ChainOK (d : List (Chain τ)) (i : ℕ) : Prop :=
  ∃ h : i < d.length, d[i].ar ≤ 1 ∧ ∀ st ∈ d[i].steps, StepOK d i st

/-- Well-formed chain definitions. -/
def WF (d : List (Chain τ)) : Prop := ∀ i < d.length, ChainOK d i

/-- The valuation `ν` of the names satisfies the chain definitions `d` in the structure `I`, with
`e` read as `E`. -/
def Sats (I : τ.Interp A) (E : A → A → Prop) (ν : ℕ → List A → Prop) (d : List (Chain τ)) :
    Prop :=
  ∀ i (h : i < d.length), ν i = d[i].rel I E ν

theorem outAr_append {d : List (Chain τ)} (f : List (Chain τ)) {i : ℕ} (h : i < d.length) :
    outAr (d ++ f) i = outAr d i := by
  simp only [outAr, List.getD_append _ _ _ _ h]

theorem StepOK.append {d : List (Chain τ)} (f : List (Chain τ)) {i : ℕ} (hi : i ≤ d.length)
    {st : Step} (h : StepOK d i st) : StepOK (d ++ f) i st := by
  cases st with
  | conj P =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨h1, by rw [outAr_append f (by omega)]; exact h2⟩
  | ap U₀ U₁ =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, h2, by rw [outAr_append f (by omega)]; exact h3,
      by rw [outAr_append f (by omega)]; exact h4⟩
  | _ => trivial

theorem StepOK.mono {d : List (Chain τ)} {i i' : ℕ} (hi : i ≤ i') {st : Step}
    (h : StepOK d i st) : StepOK d i' st := by
  cases st with
  | conj P => exact ⟨by have := h.1; omega, h.2⟩
  | ap U₀ U₁ => exact ⟨by have := h.1; omega, by have := h.2.1; omega, h.2.2⟩
  | _ => trivial

theorem StepOK.names_lt {d : List (Chain τ)} {i : ℕ} {st : Step} (h : StepOK d i st) :
    ∀ x ∈ st.names, x < i := by
  cases st with
  | conj P => intro x hx; simp only [Step.names, List.mem_singleton] at hx; subst hx; exact h.1
  | ap U₀ U₁ =>
    intro x hx
    simp only [Step.names, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h.1
    · exact h.2.1
  | s => intro x hx; simp [Step.names] at hx
  | I => intro x hx; simp [Step.names] at hx
  | neg => intro x hx; simp [Step.names] at hx
  | ex => intro x hx; simp [Step.names] at hx

theorem ChainOK.append {d : List (Chain τ)} (f : List (Chain τ)) {i : ℕ} (h : ChainOK d i) :
    ChainOK (d ++ f) i := by
  obtain ⟨hi, har, hst⟩ := h
  refine ⟨by simp; omega, ?_, ?_⟩
  · rw [List.getElem_append_left hi]
    exact har
  · rw [List.getElem_append_left hi]
    intro st hst'
    exact (hst st hst').append f (Nat.le_of_lt hi)

theorem Sats.of_append {I : τ.Interp A} {E : A → A → Prop} {ν : ℕ → List A → Prop}
    {d f : List (Chain τ)} (h : Sats I E ν (d ++ f)) : Sats I E ν d := by
  intro i hi
  have := h i (by simp; omega)
  rwa [List.getElem_append_left hi] at this

/-- Chain definitions that refer only to earlier names have a satisfying valuation in every
structure. -/
theorem exists_sats (I : τ.Interp A) (E : A → A → Prop) :
    ∀ d : List (Chain τ), (∀ i (h : i < d.length), ∀ st ∈ d[i].steps, ∀ x ∈ st.names, x < i) →
      ∃ ν : ℕ → List A → Prop, Sats I E ν d := by
  intro d
  induction d using List.reverseRecOn with
  | nil => intro _; exact ⟨fun _ _ => False, fun i h => by simp at h⟩
  | append_singleton d c ih =>
    intro hd
    obtain ⟨ν, hν⟩ := ih (fun i h st hst x hx => by
      have := hd i (by simp; omega) st (by rw [List.getElem_append_left h]; exact hst) x hx
      exact this)
    refine ⟨Function.update ν d.length (c.rel I E ν), ?_⟩
    intro i hi
    have hcongr : ∀ (c' : Chain τ), (∀ st ∈ c'.steps, ∀ x ∈ st.names, x < d.length) →
        c'.rel I E (Function.update ν d.length (c.rel I E ν)) = c'.rel I E ν := by
      intro c' hc'
      unfold Chain.rel
      apply run_congr
      intro st hst x hx
      have := hc' st hst x hx
      simp [Function.update, Nat.ne_of_lt this]
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · rw [List.getElem_append_left hlt, hcongr _ (fun st hst x hx => by
        have := hd i (by simp; omega) st (by rw [List.getElem_append_left hlt]; exact hst) x hx
        omega)]
      simp only [Function.update, Nat.ne_of_lt hlt, dite_false]
      exact hν i hlt
    · subst heq
      rw [List.getElem_append_right (by simp)]
      simp only [Nat.sub_self, List.getElem_cons_zero, Function.update_self]
      rw [hcongr c (fun st hst x hx => by
        have := hd d.length (by simp) st (by rw [List.getElem_append_right (by simp)]; simpa using hst) x hx
        exact this)]

theorem WF.names_lt {d : List (Chain τ)} (h : WF d) :
    ∀ i (hi : i < d.length), ∀ st ∈ d[i].steps, ∀ x ∈ st.names, x < i := by
  intro i hi st hst x hx
  obtain ⟨_, _, hst'⟩ := h i hi
  exact (hst' st hst).names_lt x hx

end NoCyclic

end OpenProblems
