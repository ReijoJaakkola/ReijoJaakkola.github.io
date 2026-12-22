import OpenProblems.NoCyclic.Chains
import OpenProblems.Ord.SmallModel

/-!
# 002: Lemma `rot:lem:prod`, eliminating products

002 (`GRA-Without-Cyclic-Permutation`), Section "Eliminating products". For a fixed left tuple
`x̄`, the right-hand slice of `J(S, T)` is either `T` or the empty relation. Steps that act on at
least two coordinates to the right of `x̄` act on the slice alone (`Step.rel_slice`, `run_slice`);
this includes complementation, which complements each slice.

`compile V σ d` writes a term `V` followed by the chain steps `σ` as chain definitions, appended to
the definitions `d`; the last new definition gives the relation `σ(V)`. The outer unary operators
of `V` are read into `σ`. A leaf gives a complete chain. At a product `J(S, T)`:
* a nullary operand is defined separately and used as a conjunct on the other operand;
* if `S` and `T` have arities `m, k > 0`, let `F` be the shortest initial segment of `σ` that leaves
  arity `m + 1` (`splitAt`). Then `T` followed by `F` defines a unary name `U₁`, the empty `k`-ary
  relation followed by `F` a unary name `U₀`, and by the slice identity
  `F(J(S, T))(x̄, y) = U_{S(x̄)}(y)` (`run_join`) the compilation continues on `S` with the append
  step `ap U₀ U₁` and the rest of `σ`.

`lemma_prod` is Lemma `rot:lem:prod` for a closed term `T` of `GRA(e, s, I, ¬, J, ∃)`: the chain
definitions `defsOf T` are well formed, and in every structure the last name has the truth value
of `T`. Their size is polynomial: at most `2|T|` chains, each with at most `|T|` steps, and every
intermediate relation has arity at most the largest arity of a subterm of `T`. The running time is
not formalized.
-/

namespace OpenProblems

open Dissertation GRA

namespace NoCyclic

open Term

variable {A : Type} {τ : Vocab}

/-! ### Steps acting on a suffix -/

/-- Every step of `σ`, applied from arity `k` on, is applied at arity at least `b`. -/
def Above (b : ℕ) : List Step → ℕ → Prop
  | [], _ => True
  | st :: σ, k => b ≤ k ∧ Above b σ (st.ar k)

theorem Step.ar_add (st : Step) (m : ℕ) {j : ℕ} (hj : 2 ≤ j) : st.ar (m + j) = m + st.ar j := by
  cases st <;> simp only [Step.ar] <;> (try split_ifs) <;> omega

theorem runAr_add (m : ℕ) :
    ∀ (σ : List Step) (j : ℕ), Above (m + 2) σ (m + j) → runAr σ (m + j) = m + runAr σ j
  | [], _, _ => rfl
  | st :: σ, j, h => by
      have hj : 2 ≤ j := by have := h.1; omega
      show runAr σ (st.ar (m + j)) = m + runAr σ (st.ar j)
      have e := st.ar_add m hj
      rw [e]
      exact runAr_add m σ (st.ar j) (by rw [← e]; exact h.2)

/-- A step acting on at least two coordinates to the right of `x` acts on the slice at `x`. -/
theorem Step.rel_slice (ν : ℕ → List A → Prop) (st : Step) {m j : ℕ} (hj : 2 ≤ j)
    {H : List A → Prop} (hH : IsRel (m + j) H) {x : List A} (hx : x.length = m) (y : List A) :
    st.rel ν (m + j) H (x ++ y) ↔ st.rel ν j (fun y' => H (x ++ y')) y := by
  have h2 : 2 ≤ m + j := by omega
  cases st with
  | s =>
    simp only [Step.rel, h2, hj, ↓reduceIte]
    constructor
    · rintro ⟨l', a, b, he, hH'⟩
      have hl := hH _ hH'
      have hy : 2 ≤ y.length := by
        have := congrArg List.length he
        simp only [List.length_append, List.length_cons, List.length_nil] at this hl
        omega
      obtain ⟨y', a', b', rfl⟩ := exists_append_pair hy
      have he' : (x ++ y') ++ [a', b'] = l' ++ [a, b] := by simpa using he
      obtain ⟨rfl, h3⟩ := List.append_inj' he' rfl
      simp only [List.cons.injEq, and_true] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact ⟨y', a', b', rfl, by simpa using hH'⟩
    · rintro ⟨y', a, b, rfl, hH'⟩
      exact ⟨x ++ y', a, b, by simp, by simpa using hH'⟩
  | I =>
    simp only [Step.rel, h2, hj, ↓reduceIte]
    constructor
    · rintro ⟨l', a, he, hH'⟩
      have hl := hH _ hH'
      obtain ⟨y', a', rfl⟩ : ∃ y' a', y = y' ++ [a'] := by
        rcases eq_nil_or_snoc y with rfl | h
        · simp only [List.append_nil] at he
          have := congrArg List.length he
          simp only [List.length_append, List.length_cons, List.length_nil] at this hl
          omega
        · exact h
      have he' : (x ++ y') ++ [a'] = l' ++ [a] := by simpa using he
      obtain ⟨rfl, h3⟩ := List.append_inj' he' rfl
      simp only [List.cons.injEq, and_true] at h3
      subst h3
      exact ⟨y', a', rfl, by simpa using hH'⟩
    · rintro ⟨y', a, rfl, hH'⟩
      exact ⟨x ++ y', a, by simp, by simpa using hH'⟩
  | neg =>
    simp only [Step.rel, List.length_append, hx]
    constructor
    · rintro ⟨h1, h3⟩; exact ⟨by omega, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨by omega, h3⟩
  | ex =>
    have h1 : 1 ≤ m + j := by omega
    have h1' : 1 ≤ j := by omega
    simp only [Step.rel, h1, h1', ↓reduceIte, List.append_assoc]
  | conj P => exact Iff.rfl
  | ap U₀ U₁ =>
    simp only [Step.rel]
    constructor
    · rintro ⟨l', a, he, hl', hc⟩
      obtain ⟨y', a', rfl⟩ : ∃ y' a', y = y' ++ [a'] := by
        rcases eq_nil_or_snoc y with rfl | h
        · simp only [List.append_nil] at he
          have := congrArg List.length he
          simp only [List.length_append, List.length_cons, List.length_nil] at this
          omega
        · exact h
      have he' : (x ++ y') ++ [a'] = l' ++ [a] := by simpa using he
      obtain ⟨rfl, h3⟩ := List.append_inj' he' rfl
      simp only [List.cons.injEq, and_true] at h3
      subst h3
      refine ⟨y', a', rfl, ?_, hc⟩
      simp only [List.length_append] at hl'
      omega
    · rintro ⟨y', a, rfl, hy', hc⟩
      exact ⟨x ++ y', a, by simp, by simp [hx, hy'], hc⟩

/-- Steps acting on at least two coordinates to the right of `x` act on the slice at `x`. -/
theorem run_slice (ν : ℕ → List A → Prop) {m : ℕ} :
    ∀ (σ : List Step) {j : ℕ} {H : List A → Prop}, Above (m + 2) σ (m + j) → IsRel (m + j) H →
      ∀ {x : List A}, x.length = m →
        ∀ y, run ν σ (m + j) H (x ++ y) ↔ run ν σ j (fun y' => H (x ++ y')) y
  | [], _, _, _, _, _, _, _ => Iff.rfl
  | st :: σ, j, H, hσ, hH, x, hx, y => by
      have hj : 2 ≤ j := by have := hσ.1; omega
      have hfun : (fun y' => st.rel ν (m + j) H (x ++ y')) =
          st.rel ν j (fun y' => H (x ++ y')) := by
        funext y'
        exact propext (st.rel_slice ν hj hH hx y')
      show run ν σ (st.ar (m + j)) (st.rel ν (m + j) H) (x ++ y) ↔
        run ν σ (st.ar j) (st.rel ν j (fun y' => H (x ++ y'))) y
      have e := st.ar_add m hj
      have hσ' : Above (m + 2) σ (m + st.ar j) := by rw [← e]; exact hσ.2
      have hH' : IsRel (m + st.ar j) (st.rel ν (m + j) H) := by
        rw [← e]; exact st.isRel_rel ν hH
      rw [e, run_slice ν σ hσ' hH' hx y, hfun]

/-- **The slice identity.** If the steps `F` keep at least two coordinates to the right of the
first `m = S.arity` and end at arity `m + 1`, then `F(J(S, T))(x̄, y) = U_{S(x̄)}(y)`, where
`U₁ = F(T)` and `U₀` is `F` applied to the empty relation. -/
theorem run_join (ν : ℕ → List A → Prop) {S T : Term τ} {I : τ.Interp A} {F : List Step}
    (hF : Above (S.arity + 2) F (S.arity + T.arity)) (hF1 : runAr F T.arity = 1) {U₀ U₁ : ℕ}
    (h₁ : ν U₁ = run ν F T.arity (Holds I T)) (h₀ : ν U₀ = run ν F T.arity (fun _ => False)) :
    run ν F (S.arity + T.arity) (Holds I (join S T)) =
      (Step.ap U₀ U₁).rel ν S.arity (Holds I S) := by
  have hrel : IsRel (S.arity + T.arity) (Holds I (join S T)) := fun l h => holds_length _ h
  have hslice : ∀ x : List A, x.length = S.arity → ∀ y,
      run ν F (S.arity + T.arity) (Holds I (join S T)) (x ++ y) ↔
        run ν F T.arity (fun y' => Holds I S x ∧ Holds I T y') y := by
    intro x hx y
    rw [run_slice ν F hF hrel hx y]
    have : (fun y' => Holds I (join S T) (x ++ y')) = (fun y' => Holds I S x ∧ Holds I T y') := by
      funext y'
      exact propext (holds_join hx)
    rw [this]
  funext l
  apply propext
  constructor
  · intro h
    have hl := isRel_run ν F hrel l h
    rw [runAr_add S.arity F T.arity hF, hF1] at hl
    obtain ⟨x, a, rfl⟩ : ∃ x a, l = x ++ [a] := by
      rcases eq_nil_or_snoc l with rfl | h'
      · simp at hl
      · exact h'
    have hx : x.length = S.arity := by simp at hl; omega
    rw [hslice x hx [a]] at h
    refine ⟨x, a, rfl, hx, ?_⟩
    by_cases hS : Holds I S x
    · left
      refine ⟨hS, ?_⟩
      rw [h₁]
      simp only [hS, true_and] at h
      exact h
    · right
      refine ⟨hS, ?_⟩
      rw [h₀]
      simp only [hS, false_and] at h
      exact h
  · rintro ⟨x, a, rfl, hx, hc⟩
    rw [hslice x hx [a]]
    rcases hc with ⟨hS, hU⟩ | ⟨hS, hU⟩
    · rw [h₁] at hU
      simp only [hS, true_and]
      exact hU
    · rw [h₀] at hU
      simp only [hS, false_and]
      exact hU

/-! ### The compilation -/

/-- The shortest initial segment of `σ` after which the arity, starting from `k`, is `t`, and the
rest of `σ`. -/
def splitAt (t : ℕ) : ℕ → List Step → List Step × List Step
  | _, [] => ([], [])
  | k, st :: σ =>
      if k = t then ([], st :: σ)
      else (st :: (splitAt t (st.ar k) σ).1, (splitAt t (st.ar k) σ).2)

theorem splitAt_append (t : ℕ) : ∀ k σ, (splitAt t k σ).1 ++ (splitAt t k σ).2 = σ
  | _, [] => rfl
  | k, st :: σ => by
      simp only [splitAt]
      split_ifs
      · rfl
      · simp [splitAt_append t (st.ar k) σ]

theorem splitAt_spec (t : ℕ) : ∀ σ k, t ≤ k → runAr σ k < t →
    runAr (splitAt t k σ).1 k = t ∧ Above (t + 1) (splitAt t k σ).1 k
  | [], k, h1, h2 => by simp only [runAr] at h2; omega
  | st :: σ, k, h1, h2 => by
      simp only [splitAt]
      split_ifs with hk
      · exact ⟨hk, trivial⟩
      · have h3 : t ≤ st.ar k := by have := st.le_ar_add_one k; omega
        obtain ⟨e1, e2⟩ := splitAt_spec t σ (st.ar k) h3 h2
        exact ⟨e1, by omega, e2⟩

/-- The chain definitions of `V` followed by `σ`, appended to `d`. -/
def compile : Term τ → List Step → List (Chain τ) → List (Chain τ)
  | .atom R, σ, d => d ++ [⟨.sym R, σ⟩]
  | .diag, σ, d => d ++ [⟨.diag, σ⟩]
  | .swap V, σ, d => compile V (.s :: σ) d
  | .subst V, σ, d => compile V (.I :: σ) d
  | .neg V, σ, d => compile V (.neg :: σ) d
  | .proj V, σ, d => compile V (.ex :: σ) d
  | .join S T, σ, d =>
      if S.arity = 0 then
        let d₁ := compile S [] d
        compile T (.conj (d₁.length - 1) :: σ) d₁
      else if T.arity = 0 then
        let d₁ := compile T [] d
        compile S (.conj (d₁.length - 1) :: σ) d₁
      else
        let p := splitAt (S.arity + 1) (S.arity + T.arity) σ
        let d₁ := compile T p.1 d
        compile S (.ap d₁.length (d₁.length - 1) :: p.2) (d₁ ++ [⟨.empty T.arity, p.1⟩])
  | .eq _, _, d => d
  | .cyl _ _, _, d => d
  | .inter _ _, _, d => d
  | .test _ _, _, d => d

/-- The largest arity along a run of steps from arity `k`. -/
def maxRun : List Step → ℕ → ℕ
  | [], k => k
  | st :: σ, k => max k (maxRun σ (st.ar k))

theorem le_maxRun : ∀ (σ : List Step) (k : ℕ), k ≤ maxRun σ k
  | [], _ => le_rfl
  | _ :: _, _ => le_max_left _ _

theorem runAr_take_le_maxRun : ∀ (σ : List Step) (k j : ℕ), runAr (σ.take j) k ≤ maxRun σ k
  | [], k, j => by simp [runAr, maxRun]
  | st :: σ, k, 0 => by simp only [List.take_zero, runAr]; exact le_maxRun _ _
  | st :: σ, k, j + 1 => by
      simp only [List.take_succ_cons, runAr, maxRun]
      exact le_trans (runAr_take_le_maxRun σ (st.ar k) j) (le_max_right _ _)

theorem maxRun_append : ∀ (σ τ : List Step) (k : ℕ),
    maxRun (σ ++ τ) k = max (maxRun σ k) (maxRun τ (runAr σ k))
  | [], τ, k => by
      simp only [List.nil_append, maxRun, runAr]
      exact (max_eq_right (le_maxRun τ k)).symm
  | st :: σ, τ, k => by
      simp only [List.cons_append, maxRun, runAr]
      rw [maxRun_append σ τ (st.ar k), max_assoc]

theorem maxRun_add (m : ℕ) :
    ∀ (σ : List Step) (j : ℕ), Above (m + 2) σ (m + j) → maxRun σ (m + j) = m + maxRun σ j
  | [], _, _ => rfl
  | st :: σ, j, h => by
      have hj : 2 ≤ j := by have := h.1; omega
      show max (m + j) (maxRun σ (st.ar (m + j))) = m + max j (maxRun σ (st.ar j))
      have e := st.ar_add m hj
      rw [e, maxRun_add m σ (st.ar j) (by rw [← e]; exact h.2)]
      omega

theorem foldr_max_le_iff {l : List ℕ} {M : ℕ} : l.foldr max 0 ≤ M ↔ ∀ x ∈ l, x ≤ M := by
  induction l with
  | nil => simp
  | cons y l ih => simp [ih]

theorem maxAr_le_of_sub {V W : Term τ} (h : ∀ ψ ∈ Ord.subterms V, ψ ∈ Ord.subterms W) :
    Ord.maxAr V ≤ Ord.maxAr W := by
  unfold Ord.maxAr
  rw [foldr_max_le_iff]
  intro x hx
  obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hx
  exact Ord.arity_le_maxAr (h ψ hψ)

theorem arity_le_maxAr_self (V : Term τ) : V.arity ≤ Ord.maxAr V :=
  Ord.arity_le_maxAr (Ord.mem_subterms_self V)

/-- What `compile V σ d = d ++ e` provides. -/
structure CompileOK (V : Term τ) (σ : List Step) (d e : List (Chain τ)) : Prop where
  ne : e ≠ []
  ok : ∀ i, d.length ≤ i → i < (d ++ e).length → ChainOK (d ++ e) i
  last : outAr (d ++ e) ((d ++ e).length - 1) = runAr σ V.arity
  sem : ∀ {A : Type} (I : τ.Interp A) (ν : ℕ → List A → Prop), Sats I Eq ν (d ++ e) →
    ν ((d ++ e).length - 1) = run ν σ V.arity (Holds I V)
  len : e.length ≤ 2 * V.size
  steps : ∀ c ∈ e, c.steps.length ≤ σ.length + V.size
  arity : ∀ c ∈ e, ∀ j, c.arAt j ≤ max (Ord.maxAr V) (maxRun σ V.arity)

theorem compileOK_single (V : Term τ) (σ : List Step) (d : List (Chain τ)) (c : Chain τ)
    (hst : c.steps = σ) (har : c.start.ar = V.arity) (hσ1 : runAr σ V.arity ≤ 1)
    (hσ : ∀ st ∈ σ, StepOK d d.length st)
    (hsem : ∀ {A : Type} (I : τ.Interp A), c.start.rel I Eq = Holds I V) (hsize : 1 ≤ V.size) :
    CompileOK V σ d [c] := by
  have hget : (d ++ [c])[d.length]'(by simp) = c := by simp
  have hlast : (d ++ [c]).length - 1 = d.length := by simp
  refine ⟨by simp, ?_, ?_, ?_, by simp; omega, ?_, ?_⟩
  · intro i hi1 hi2
    have hi : i = d.length := by simp at hi2; omega
    subst hi
    refine ⟨by simp, ?_, ?_⟩
    · rw [hget, Chain.ar, hst, har]; exact hσ1
    · rw [hget, hst]
      intro st hst'
      exact (hσ st hst').append [c] le_rfl
  · rw [hlast, outAr, List.getD_eq_getElem _ _ (by simp), hget, Chain.ar, hst, har]
  · intro A I ν hs
    rw [hlast, hs d.length (by simp), hget, Chain.rel, hst, har, hsem]
  · intro c' hc'
    simp only [List.mem_singleton] at hc'
    subst hc'
    rw [hst]
    omega
  · intro c' hc' j
    simp only [List.mem_singleton] at hc'
    subst hc'
    simp only [Chain.arAt, hst, har]
    exact le_trans (runAr_take_le_maxRun σ _ j) (le_max_right _ _)

theorem compileOK_unary {V W : Term τ} {st : Step} {σ : List Step} {d e : List (Chain τ)}
    (har : W.arity = st.ar V.arity)
    (hrel : ∀ {A : Type} (I : τ.Interp A) (ν : ℕ → List A → Prop),
      st.rel ν V.arity (Holds I V) = Holds I W)
    (hsize : W.size = V.size + 1) (hsub : ∀ ψ ∈ Ord.subterms V, ψ ∈ Ord.subterms W)
    (h : CompileOK V (st :: σ) d e) : CompileOK W σ d e := by
  have hmax : Ord.maxAr V ≤ Ord.maxAr W := maxAr_le_of_sub hsub
  have hV : V.arity ≤ Ord.maxAr W := le_trans (arity_le_maxAr_self V) hmax
  refine ⟨h.ne, h.ok, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.last, har]; rfl
  · intro A I ν hs
    rw [h.sem I ν hs, har]
    show run ν σ (st.ar V.arity) (st.rel ν V.arity (Holds I V)) = _
    rw [hrel]
  · have := h.len; rw [hsize]; omega
  · intro c hc
    have := h.steps c hc
    simp only [List.length_cons] at this
    rw [hsize]; omega
  · intro c hc j
    have := h.arity c hc j
    simp only [maxRun] at this
    rw [har]
    refine le_trans this ?_
    apply max_le
    · exact le_trans hmax (le_max_left _ _)
    · apply max_le
      · exact le_trans hV (le_max_left _ _)
      · exact le_max_right _ _

theorem holds_join_left_nullary {I : τ.Interp A} {S T : Term τ} (h : S.arity = 0) :
    Holds I (join S T) = fun l => Holds I T l ∧ Holds I S [] := by
  funext l
  apply propext
  have := holds_join (I := I) (S := S) (T := T) (l₁ := []) (l₂ := l) (by simp [h])
  simp only [List.nil_append] at this
  rw [this]
  exact And.comm

theorem holds_join_right_nullary {I : τ.Interp A} {S T : Term τ} (h : T.arity = 0) :
    Holds I (join S T) = fun l => Holds I S l ∧ Holds I T [] := by
  funext l
  apply propext
  constructor
  · rintro ⟨l₁, l₂, rfl, h1, h2⟩
    have : l₂ = [] := List.length_eq_zero_iff.mp ((holds_length T h2).trans h)
    subst this
    simp only [List.append_nil]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨l, [], by simp, h1, h2⟩

theorem sub_join_left (S T : Term τ) : ∀ ψ ∈ Ord.subterms S, ψ ∈ Ord.subterms (join S T) := by
  intro ψ h; simp [Ord.subterms, h]

theorem sub_join_right (S T : Term τ) : ∀ ψ ∈ Ord.subterms T, ψ ∈ Ord.subterms (join S T) := by
  intro ψ h; simp [Ord.subterms, h]

theorem stepOK_lift {d e : List (Chain τ)} {σ : List Step} (hσ : ∀ st ∈ σ, StepOK d d.length st)
    {n : ℕ} (hn : d.length ≤ n) : ∀ st ∈ σ, StepOK (d ++ e) n st :=
  fun st h => ((hσ st h).append e le_rfl).mono hn

/-- The compilation of a nullary operand `X` used as a conjunct on the other operand `Y`. -/
theorem compileOK_nullary {X Y W : Term τ} {σ : List Step} {d e₁ e₂ : List (Chain τ)}
    (hX0 : X.arity = 0) (hWar : W.arity = Y.arity)
    (hW : ∀ {A : Type} (I : τ.Interp A), Holds I W = fun l => Holds I Y l ∧ Holds I X [])
    (hsize : W.size = X.size + Y.size + 1)
    (hsubX : ∀ ψ ∈ Ord.subterms X, ψ ∈ Ord.subterms W)
    (hsubY : ∀ ψ ∈ Ord.subterms Y, ψ ∈ Ord.subterms W)
    (h₁ : CompileOK X [] d e₁)
    (h₂ : CompileOK Y (.conj ((d ++ e₁).length - 1) :: σ) (d ++ e₁) e₂) :
    CompileOK W σ d (e₁ ++ e₂) := by
  have hmaxX : Ord.maxAr X ≤ Ord.maxAr W := maxAr_le_of_sub hsubX
  have hmaxY : Ord.maxAr Y ≤ Ord.maxAr W := maxAr_le_of_sub hsubY
  have hY : Y.arity ≤ Ord.maxAr W := le_trans (arity_le_maxAr_self Y) hmaxY
  have hassoc : d ++ (e₁ ++ e₂) = (d ++ e₁) ++ e₂ := (List.append_assoc _ _ _).symm
  refine ⟨by simp [h₂.ne], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi1 hi2
    rw [hassoc] at hi2 ⊢
    by_cases hi : i < (d ++ e₁).length
    · exact (h₁.ok i hi1 hi).append e₂
    · exact h₂.ok i (by omega) hi2
  · rw [hassoc, h₂.last, hWar]; rfl
  · intro A I ν hs
    rw [hassoc] at hs ⊢
    have hP := h₁.sem I ν hs.of_append
    rw [h₂.sem I ν hs, hW, hWar]
    show run ν σ (Step.ar (.conj _) Y.arity) ((Step.conj _).rel ν Y.arity (Holds I Y)) = _
    congr 1
    funext l
    simp only [Step.rel, hP, run]
  · have := h₁.len; have := h₂.len; simp only [List.length_append]; rw [hsize]; omega
  · intro c hc
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · have := h₁.steps c hc; simp only [List.length_nil] at this; rw [hsize]; omega
    · have := h₂.steps c hc; simp only [List.length_cons] at this; rw [hsize]; omega
  · intro c hc j
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · have := h₁.arity c hc j
      simp only [maxRun, hX0] at this
      refine le_trans this (max_le (le_trans hmaxX (le_max_left _ _)) (Nat.zero_le _))
    · have := h₂.arity c hc j
      simp only [maxRun] at this
      refine le_trans this (max_le (le_trans hmaxY (le_max_left _ _)) (max_le ?_ ?_))
      · exact le_trans hY (le_max_left _ _)
      · rw [hWar]; exact le_max_right _ _

/-- **Compilation.** `compile V σ d` appends to `d` well-formed chain definitions, the last of
which defines `σ(V)` in every structure, provided `σ` leaves arity at most one and refers to names
defined in `d`. -/
theorem compile_spec : ∀ (V : Term τ), V.Uses rotOps → ∀ (σ : List Step) (d : List (Chain τ)),
    runAr σ V.arity ≤ 1 → (∀ st ∈ σ, StepOK d d.length st) →
      ∃ e, compile V σ d = d ++ e ∧ CompileOK V σ d e := by
  intro V
  induction V with
  | atom R =>
    intro _ σ d h1 hσ
    exact ⟨_, rfl, compileOK_single (atom R) σ d ⟨.sym R, σ⟩ rfl rfl h1 hσ (fun I => rfl) le_rfl⟩
  | diag =>
    intro _ σ d h1 hσ
    exact ⟨_, rfl, compileOK_single diag σ d ⟨.diag, σ⟩ rfl rfl h1 hσ
      (fun I => Start.rel_diag_eq I) le_rfl⟩
  | swap V ih =>
    intro hu σ d h1 hσ
    obtain ⟨e, he, hok⟩ := ih hu.2 (.s :: σ) d h1 (by
      intro st hst
      simp only [List.mem_cons] at hst
      rcases hst with rfl | hst
      · trivial
      · exact hσ st hst)
    exact ⟨e, he, compileOK_unary rfl (fun I ν => rfl) rfl
      (fun ψ h => by simp [Ord.subterms, h]) hok⟩
  | subst V ih =>
    intro hu σ d h1 hσ
    obtain ⟨e, he, hok⟩ := ih hu.2 (.I :: σ) d h1 (by
      intro st hst
      simp only [List.mem_cons] at hst
      rcases hst with rfl | hst
      · trivial
      · exact hσ st hst)
    exact ⟨e, he, compileOK_unary rfl (fun I ν => rfl) rfl
      (fun ψ h => by simp [Ord.subterms, h]) hok⟩
  | neg V ih =>
    intro hu σ d h1 hσ
    obtain ⟨e, he, hok⟩ := ih hu.2 (.neg :: σ) d h1 (by
      intro st hst
      simp only [List.mem_cons] at hst
      rcases hst with rfl | hst
      · trivial
      · exact hσ st hst)
    exact ⟨e, he, compileOK_unary rfl (fun I ν => rfl) rfl
      (fun ψ h => by simp [Ord.subterms, h]) hok⟩
  | proj V ih =>
    intro hu σ d h1 hσ
    obtain ⟨e, he, hok⟩ := ih hu.2 (.ex :: σ) d h1 (by
      intro st hst
      simp only [List.mem_cons] at hst
      rcases hst with rfl | hst
      · trivial
      · exact hσ st hst)
    exact ⟨e, he, compileOK_unary rfl (fun I ν => rfl) rfl
      (fun ψ h => by simp [Ord.subterms, h]) hok⟩
  | join S T ihS ihT =>
    intro hu σ d h1 hσ
    have huS : S.Uses rotOps := hu.2.1
    have huT : T.Uses rotOps := hu.2.2
    by_cases hS0 : S.arity = 0
    · -- `S` nullary: define it separately, conjoin on `T`.
      have hJar : (join S T).arity = T.arity := by simp [Term.arity, hS0]
      obtain ⟨e₁, he₁, h₁⟩ := ihS huS [] d (by simp [runAr, hS0]) (by simp)
      have hσ' : ∀ st ∈ (Step.conj ((d ++ e₁).length - 1) :: σ),
          StepOK (d ++ e₁) (d ++ e₁).length st := by
        intro st hst
        simp only [List.mem_cons] at hst
        rcases hst with rfl | hst
        · refine ⟨?_, ?_⟩
          · have := h₁.ne
            have : 0 < e₁.length := List.length_pos_iff.mpr this
            simp only [List.length_append]; omega
          · rw [h₁.last]; simp [runAr, hS0]
        · exact stepOK_lift hσ (by simp) st hst
      obtain ⟨e₂, he₂, h₂⟩ := ihT huT _ (d ++ e₁) (by
        show runAr σ (Step.ar (.conj _) T.arity) ≤ 1
        simp only [Step.ar]; rw [← hJar]; exact h1) hσ'
      refine ⟨e₁ ++ e₂, ?_, compileOK_nullary hS0 hJar
        (fun I => holds_join_left_nullary hS0) rfl (sub_join_left S T) (sub_join_right S T) h₁ h₂⟩
      simp only [compile, hS0, ↓reduceIte, he₁, he₂, List.append_assoc]
    · by_cases hT0 : T.arity = 0
      · -- `T` nullary: define it separately, conjoin on `S`.
        have hJar : (join S T).arity = S.arity := by simp [Term.arity, hT0]
        obtain ⟨e₁, he₁, h₁⟩ := ihT huT [] d (by simp [runAr, hT0]) (by simp)
        have hσ' : ∀ st ∈ (Step.conj ((d ++ e₁).length - 1) :: σ),
            StepOK (d ++ e₁) (d ++ e₁).length st := by
          intro st hst
          simp only [List.mem_cons] at hst
          rcases hst with rfl | hst
          · refine ⟨?_, ?_⟩
            · have := h₁.ne
              have : 0 < e₁.length := List.length_pos_iff.mpr this
              simp only [List.length_append]; omega
            · rw [h₁.last]; simp [runAr, hT0]
          · exact stepOK_lift hσ (by simp) st hst
        obtain ⟨e₂, he₂, h₂⟩ := ihS huS _ (d ++ e₁) (by
          show runAr σ (Step.ar (.conj _) S.arity) ≤ 1
          simp only [Step.ar]; rw [← hJar]; exact h1) hσ'
        refine ⟨e₁ ++ e₂, ?_, compileOK_nullary hT0 hJar
          (fun I => holds_join_right_nullary hT0) (by simp [Term.size]; omega)
          (sub_join_right S T) (sub_join_left S T) h₁ h₂⟩
        simp only [compile, hS0, hT0, ↓reduceIte, he₁, he₂, List.append_assoc]
      · -- `S` and `T` of positive arity: split the steps.
        set m := S.arity with hm
        set k := T.arity with hk
        have hJar : (join S T).arity = m + k := rfl
        set p := splitAt (m + 1) (m + k) σ with hp
        have hsplit := splitAt_append (m + 1) (m + k) σ
        rw [← hp] at hsplit
        obtain ⟨hF1', hFab⟩ := splitAt_spec (m + 1) σ (m + k) (by omega) (by
          rw [← hJar]; omega)
        rw [← hp] at hF1' hFab
        have hFab' : Above (m + 2) p.1 (m + k) := hFab
        have hF1 : runAr p.1 k = 1 := by
          have := runAr_add m p.1 k hFab'
          omega
        have hσF : ∀ st ∈ p.1, StepOK d d.length st :=
          fun st h => hσ st (by rw [← hsplit]; exact List.mem_append_left _ h)
        have hσR : ∀ st ∈ p.2, StepOK d d.length st :=
          fun st h => hσ st (by rw [← hsplit]; exact List.mem_append_right _ h)
        obtain ⟨e₁, he₁, h₁⟩ := ihT huT p.1 d (by rw [hF1]) hσF
        set d₁ := d ++ e₁ with hd₁
        have hd₁pos : 0 < e₁.length := List.length_pos_iff.mpr h₁.ne
        have hd₁len : d₁.length = d.length + e₁.length := by simp [hd₁]
        let c₀ : Chain τ := ⟨.empty k, p.1⟩
        have hc₀ar : c₀.ar = 1 := hF1
        have hR1 : runAr p.2 (m + 1) ≤ 1 := by
          have := runAr_append p.1 p.2 (m + k)
          rw [hsplit, hF1'] at this
          rw [← this, ← hJar]; exact h1
        have hσ' : ∀ st ∈ (Step.ap d₁.length (d₁.length - 1) :: p.2),
            StepOK (d₁ ++ [c₀]) (d₁ ++ [c₀]).length st := by
          intro st hst
          simp only [List.mem_cons] at hst
          rcases hst with rfl | hst
          · refine ⟨by simp, by simp; omega, ?_, ?_⟩
            · simp only [outAr]
              rw [List.getD_append_right _ _ _ _ le_rfl]
              simpa using hc₀ar
            · rw [outAr_append (d := d₁) [c₀] (i := d₁.length - 1) (by omega), h₁.last, hF1]
          · have := stepOK_lift (e := e₁ ++ [c₀]) hσR (n := (d₁ ++ [c₀]).length)
              (by simp only [List.length_append, List.length_singleton]; omega) st hst
            rwa [← List.append_assoc] at this
        obtain ⟨e₂, he₂, h₂⟩ := ihS huS _ (d₁ ++ [c₀]) (by
          show runAr p.2 (Step.ar (.ap _ _) m) ≤ 1
          exact hR1) hσ'
        have hassoc : d ++ (e₁ ++ [c₀] ++ e₂) = (d₁ ++ [c₀]) ++ e₂ := by
          simp [hd₁, List.append_assoc]
        refine ⟨e₁ ++ [c₀] ++ e₂, ?_, ?_⟩
        · simp only [compile]
          rw [← hm, ← hk, ← hp]
          simp only [hS0, hT0, ↓reduceIte]
          rw [he₁, he₂, hassoc]
        have hmaxS : Ord.maxAr S ≤ Ord.maxAr (join S T) := maxAr_le_of_sub (sub_join_left S T)
        have hmaxT : Ord.maxAr T ≤ Ord.maxAr (join S T) := maxAr_le_of_sub (sub_join_right S T)
        have hmS : m ≤ Ord.maxAr S := arity_le_maxAr_self S
        have hmaxF : maxRun p.1 k ≤ maxRun σ (m + k) := by
          have e1 := maxRun_add m p.1 k hFab'
          have e2 := maxRun_append p.1 p.2 (m + k)
          rw [hsplit] at e2
          have : maxRun p.1 (m + k) ≤ maxRun σ (m + k) := by rw [e2]; exact le_max_left _ _
          omega
        have hmaxR : maxRun p.2 (m + 1) ≤ maxRun σ (m + k) := by
          have e2 := maxRun_append p.1 p.2 (m + k)
          rw [hsplit, hF1'] at e2
          rw [e2]; exact le_max_right _ _
        have hlenF : p.1.length ≤ σ.length := by
          rw [← hsplit, List.length_append]; omega
        have hlenR : p.2.length ≤ σ.length := by
          rw [← hsplit, List.length_append]; omega
        refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi1 hi2
          rw [hassoc] at hi2 ⊢
          by_cases hi : i < d₁.length
          · exact ((h₁.ok i hi1 hi).append [c₀]).append e₂
          · by_cases hi' : i = d₁.length
            · subst hi'
              apply ChainOK.append
              refine ⟨by simp, ?_, ?_⟩
              · simp only [List.getElem_append_right le_rfl, Nat.sub_self,
                  List.getElem_cons_zero]
                omega
              · simp only [List.getElem_append_right le_rfl, Nat.sub_self,
                  List.getElem_cons_zero]
                intro st hst
                have := stepOK_lift (e := e₁ ++ [c₀]) hσF (n := d₁.length) (by simp [hd₁]) st hst
                rwa [← List.append_assoc] at this
            · exact h₂.ok i (by simp; omega) hi2
        · rw [hassoc, h₂.last, hJar]
          show runAr p.2 (m + 1) = runAr σ (m + k)
          rw [← hF1', ← runAr_append, hsplit]
        · intro A I ν hs
          rw [hassoc] at hs ⊢
          have hs₂ : Sats I Eq ν (d₁ ++ [c₀]) := hs.of_append
          have hs₁ : Sats I Eq ν d₁ := hs₂.of_append
          have hU₁ : ν (d₁.length - 1) = run ν p.1 k (Holds I T) := h₁.sem I ν hs₁
          have hU₀ : ν d₁.length = run ν p.1 k (fun _ => False) := by
            rw [hs₂ d₁.length (by simp)]
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
            rfl
          rw [h₂.sem I ν hs, hJar]
          show run ν p.2 (m + 1) ((Step.ap d₁.length (d₁.length - 1)).rel ν m (Holds I S)) =
            run ν σ (m + k) (Holds I (join S T))
          rw [← run_join ν hFab' hF1 hU₁ hU₀, ← hF1', ← run_append, hsplit]
        · simp only [List.length_append, List.length_singleton]
          have := h₁.len; have := h₂.len
          simp only [Term.size]; omega
        · intro c hc
          simp only [List.mem_append, List.mem_singleton] at hc
          simp only [Term.size]
          rcases hc with (hc | rfl) | hc
          · have := h₁.steps c hc; omega
          · show p.1.length ≤ _; omega
          · have := h₂.steps c hc; simp only [List.length_cons] at this; omega
        · intro c hc j
          simp only [List.mem_append, List.mem_singleton] at hc
          rw [hJar]
          rcases hc with (hc | rfl) | hc
          · have := h₁.arity c hc j
            refine le_trans this (max_le (le_trans hmaxT (le_max_left _ _)) ?_)
            exact le_trans hmaxF (le_max_right _ _)
          · show runAr (p.1.take j) k ≤ _
            exact le_trans (runAr_take_le_maxRun p.1 k j)
              (le_trans hmaxF (le_max_right _ _))
          · have := h₂.arity c hc j
            simp only [maxRun] at this
            refine le_trans this (max_le (le_trans hmaxS (le_max_left _ _)) (max_le ?_ ?_))
            · exact le_trans hmS (le_trans hmaxS (le_max_left _ _))
            · exact le_trans hmaxR (le_max_right _ _)
  | eq V _ => intro hu; simp [Uses, rotOps] at hu
  | cyl V U _ _ => intro hu; simp [Uses, rotOps] at hu
  | inter V U _ _ => intro hu; simp [Uses, rotOps] at hu
  | test V U _ _ => intro hu; simp [Uses, rotOps] at hu

/-! ### Lemma `rot:lem:prod` -/

/-- The chain definitions of a closed term. -/
def defsOf (T : Term τ) : List (Chain τ) := compile T [] []

/-- **Lemma `rot:lem:prod`.** A closed term `T` of `GRA(e, s, I, ¬, J, ∃)` is written as a list of
well-formed chain definitions, each defining a unary or nullary name from earlier names and input
symbols. In every structure, every valuation satisfying the definitions (one exists, by
`exists_sats`) gives the last name the truth value of `T`. There are at most `2|T|` definitions,
each chain has at most `|T|` steps, and every intermediate relation has arity at most the largest
arity of a subterm of `T`. -/
theorem lemma_prod (T : Term τ) (hT : T.Uses rotOps) (h0 : T.arity = 0) :
    WF (defsOf T) ∧ defsOf T ≠ [] ∧ outAr (defsOf T) ((defsOf T).length - 1) = 0 ∧
      (∀ {A : Type} (I : τ.Interp A) (ν : ℕ → List A → Prop), Sats I Eq ν (defsOf T) →
        (ν ((defsOf T).length - 1) [] ↔ Holds I T [])) ∧
      (defsOf T).length ≤ 2 * T.size ∧
      ∀ c ∈ defsOf T, c.steps.length ≤ T.size ∧ ∀ j, c.arAt j ≤ Ord.maxAr T := by
  obtain ⟨e, he, h⟩ := compile_spec T hT [] [] (by simp [runAr, h0]) (by simp)
  simp only [List.nil_append] at he
  have hd : defsOf T = e := he
  rw [hd]
  refine ⟨fun i hi => by simpa using h.ok i (Nat.zero_le _) (by simpa using hi), h.ne, ?_, ?_,
    h.len, ?_⟩
  · have := h.last
    simp only [List.nil_append] at this
    rw [this]
    simp [runAr, h0]
  · intro A I ν hs
    have := h.sem I ν (by simpa using hs)
    simp only [List.nil_append] at this
    rw [this]
    rfl
  · intro c hc
    refine ⟨by simpa using h.steps c hc, fun j => ?_⟩
    have := h.arity c hc j
    simp only [maxRun, h0] at this
    exact le_trans this (max_le le_rfl (Nat.zero_le _))

end NoCyclic

end OpenProblems
