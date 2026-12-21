import Dissertation.LFP1.Defs

/-!
# Positive formulas with nested least fixed points

The working logic of manuscript 012 ("positive least-fixed-point definitions", Lemmas
`ord:compare` and `ord:interpret`). Formulas are built from literals (atoms and negated atoms of
`τ`, equalities and inequalities), `⊤`, `⊥`, relation variables `X(ȳ)` and least fixed points
`[LFP_{X,x̄} φ](ū)` by `∧`, `∨`, `∃` and `∀`. There is no negation, so every formula is positive
in every relation variable, and fixed points may be nested and may have parameters.

`LFP₁` (`LFP1/Defs.lean`) embeds into this logic (`LFP1.toPF`, in `LFP1/ToSCL.lean`), and every formula
of this logic compiles into SCL (`PF/Compile.lean`).

* Tuples are lists. A relation variable denotes a predicate on lists of elements. `WF Γ φ` checks
  that relation variables are used with the arity of the fixed point that binds them (`Γ` gives the
  arities of the free ones), that fixed-point variables are distinct and that `|x̄| = |ū|`.
* `[LFP_{X,x̄} φ](ū)` is true iff `s(ū)` lies in every relation `P` closed under the operator of
  `φ`: the least fixed point (`lfpF_post`, `lfpF_pre`, `lfpF_least`).

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace PF

/-- Positive formulas over `τ`, with first-order variables and relation variables in `ℕ`. -/
inductive Fml (τ : Vocab) : Type
  /-- `R(ȳ)` if `pos`, `¬R(ȳ)` otherwise. -/
  | lit (pos : Bool) (R : τ.Sym) (ys : Fin (τ.arity R) → ℕ)
  /-- `x = y` if `pos`, `x ≠ y` otherwise. -/
  | eq (pos : Bool) (x y : ℕ)
  | tt
  | ff
  | and (φ ψ : Fml τ)
  | or (φ ψ : Fml τ)
  | ex (x : ℕ) (φ : Fml τ)
  | all (x : ℕ) (φ : Fml τ)
  /-- `X(ȳ)`. -/
  | rvar (X : ℕ) (ys : List ℕ)
  /-- `[LFP_{X,x̄} φ](ū)`. -/
  | lfp (X : ℕ) (xs : List ℕ) (φ : Fml τ) (us : List ℕ)

/-! ### Simultaneous assignment on lists -/

section UpdL

variable {A : Type u}

/-- `s[x̄ := t]` for lists; later entries win. -/
def updL (s : ℕ → A) : List ℕ → List A → ℕ → A
  | x :: xs, a :: as => updL (Function.update s x a) xs as
  | _, _ => s

@[simp] theorem updL_nil (s : ℕ → A) (t : List A) : updL s [] t = s := by
  cases t <;> rfl

@[simp] theorem updL_cons_cons (s : ℕ → A) (x : ℕ) (xs : List ℕ) (a : A) (as : List A) :
    updL s (x :: xs) (a :: as) = updL (Function.update s x a) xs as := rfl

theorem updL_of_not_mem {v : ℕ} : ∀ (s : ℕ → A) (xs : List ℕ) (t : List A), v ∉ xs →
    updL s xs t v = s v
  | _, [], _, _ => by simp
  | _, _ :: _, [], _ => rfl
  | s, x :: xs, a :: as, h => by
    rw [updL_cons_cons, updL_of_not_mem _ xs as (fun h' => h (List.mem_cons_of_mem _ h'))]
    exact Function.update_of_ne (fun h' => h (by subst h'; exact List.mem_cons_self)) _ _

/-- On the assigned variables, `s[x̄ := t]` does not depend on `s`. -/
theorem updL_indep {v : ℕ} : ∀ (s s' : ℕ → A) (xs : List ℕ) (t : List A),
    t.length = xs.length → v ∈ xs → updL s xs t v = updL s' xs t v
  | _, _, [], _, _, h => absurd h List.not_mem_nil
  | _, _, _ :: _, [], hl, _ => by simp at hl
  | s, s', x :: xs, a :: as, hl, h => by
    rw [updL_cons_cons, updL_cons_cons]
    by_cases hv : v ∈ xs
    · exact updL_indep _ _ xs as (by simpa using hl) hv
    · rw [updL_of_not_mem _ xs as hv, updL_of_not_mem _ xs as hv]
      have : v = x := by
        rcases List.mem_cons.1 h with h | h
        · exact h
        · exact absurd h hv
      subst this
      simp

theorem updL_congr {s s' : ℕ → A} (xs : List ℕ) (t : List A) (hl : t.length = xs.length)
    (h : ∀ v, v ∉ xs → s v = s' v) : updL s xs t = updL s' xs t := by
  funext v
  by_cases hv : v ∈ xs
  · exact updL_indep s s' xs t hl hv
  · rw [updL_of_not_mem s xs t hv, updL_of_not_mem s' xs t hv]
    exact h v hv

/-- With distinct variables, `s[x̄ := t](x̄) = t`. -/
theorem updL_map : ∀ (s : ℕ → A) (xs : List ℕ) (t : List A), xs.Nodup → t.length = xs.length →
    xs.map (updL s xs t) = t
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, _, hl => by simp at hl
  | _, _ :: _, [], _, hl => by simp at hl
  | s, x :: xs, a :: as, hnd, hl => by
    rw [List.nodup_cons] at hnd
    rw [updL_cons_cons, List.map_cons, updL_of_not_mem _ xs as hnd.1, Function.update_self,
      updL_map _ xs as hnd.2 (by simpa using hl)]

theorem updL_getElem (s : ℕ → A) {xs : List ℕ} {t : List A} (hnd : xs.Nodup)
    (hl : t.length = xs.length) (i : ℕ) (hi : i < xs.length) :
    updL s xs t xs[i] = t[i]'(hl ▸ hi) := by
  have h := congrArg (fun l => l[i]?) (updL_map s xs t hnd hl)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (hl ▸ hi : i < t.length), Option.map_some, Option.some.injEq] at h
  exact h

theorem updL_updL (s : ℕ → A) (xs : List ℕ) (t t' : List A) (hl : t'.length = xs.length) :
    updL (updL s xs t) xs t' = updL s xs t' := by
  funext v
  by_cases hv : v ∈ xs
  · exact updL_indep _ _ xs t' hl hv
  · rw [updL_of_not_mem _ xs t' hv, updL_of_not_mem _ xs t' hv, updL_of_not_mem _ xs t hv]

end UpdL

namespace Fml

variable {τ : Vocab}

/-! ### Semantics -/

/-- Truth under an interpretation `I`, a valuation `ρ` of the relation variables and an
assignment `s`. -/
def Sat {A : Type u} (I : τ.Interp A) : Fml τ → (ℕ → List A → Prop) → (ℕ → A) → Prop
  | lit pos R ys, _, s => (I R (s ∘ ys) ↔ pos = true)
  | eq pos x y, _, s => (s x = s y ↔ pos = true)
  | tt, _, _ => True
  | ff, _, _ => False
  | and φ ψ, ρ, s => φ.Sat I ρ s ∧ ψ.Sat I ρ s
  | or φ ψ, ρ, s => φ.Sat I ρ s ∨ ψ.Sat I ρ s
  | ex x φ, ρ, s => ∃ a, φ.Sat I ρ (Function.update s x a)
  | all x φ, ρ, s => ∀ a, φ.Sat I ρ (Function.update s x a)
  | rvar X ys, ρ, s => ρ X (ys.map s)
  | lfp X xs φ us, ρ, s => ∀ P : List A → Prop,
      (∀ t : List A, t.length = xs.length → φ.Sat I (Function.update ρ X P) (updL s xs t) → P t) →
      P (us.map s)

/-- Well-formedness. `Γ X = some n`: the free relation variable `X` has arity `n`. -/
def WF : (ℕ → Option ℕ) → Fml τ → Prop
  | _, lit _ _ _ => True
  | _, eq _ _ _ => True
  | _, tt => True
  | _, ff => True
  | Γ, and φ ψ => φ.WF Γ ∧ ψ.WF Γ
  | Γ, or φ ψ => φ.WF Γ ∧ ψ.WF Γ
  | Γ, ex _ φ => φ.WF Γ
  | Γ, all _ φ => φ.WF Γ
  | Γ, rvar X ys => Γ X = some ys.length
  | Γ, lfp X xs φ us => xs.Nodup ∧ us.length = xs.length ∧ φ.WF (Function.update Γ X (some xs.length))

/-- Free first-order variables. -/
def fv : Fml τ → Set ℕ
  | lit _ _ ys => Set.range ys
  | eq _ x y => {x, y}
  | tt => ∅
  | ff => ∅
  | and φ ψ => φ.fv ∪ ψ.fv
  | or φ ψ => φ.fv ∪ ψ.fv
  | ex x φ => φ.fv \ {x}
  | all x φ => φ.fv \ {x}
  | rvar _ ys => {y | y ∈ ys}
  | lfp _ xs φ us => (φ.fv \ {y | y ∈ xs}) ∪ {y | y ∈ us}

/-- Free relation variables. -/
def frv : Fml τ → Set ℕ
  | lit _ _ _ => ∅
  | eq _ _ _ => ∅
  | tt => ∅
  | ff => ∅
  | and φ ψ => φ.frv ∪ ψ.frv
  | or φ ψ => φ.frv ∪ ψ.frv
  | ex _ φ => φ.frv
  | all _ φ => φ.frv
  | rvar X _ => {X}
  | lfp X _ φ _ => φ.frv \ {X}

/-- The number of symbols. -/
def len : Fml τ → ℕ
  | lit pos R _ => τ.arity R + (if pos then 1 else 2)
  | eq pos _ _ => if pos then 3 else 4
  | tt => 1
  | ff => 1
  | and φ ψ => φ.len + ψ.len + 1
  | or φ ψ => φ.len + ψ.len + 1
  | ex _ φ => φ.len + 2
  | all _ φ => φ.len + 2
  | rvar _ ys => ys.length + 1
  | lfp _ xs φ us => φ.len + xs.length + us.length + 1

/-! ### Basic properties -/

section Props

variable {A : Type u} (I : τ.Interp A)

/-- **Positivity.** Truth is monotone in the valuation of the relation variables. -/
theorem sat_mono : ∀ (φ : Fml τ) {ρ ρ' : ℕ → List A → Prop}, (∀ X t, ρ X t → ρ' X t) →
    ∀ s, φ.Sat I ρ s → φ.Sat I ρ' s
  | lit _ _ _, _, _, _, _, h => h
  | eq _ _ _, _, _, _, _, h => h
  | tt, _, _, _, _, h => h
  | ff, _, _, _, _, h => h
  | and φ ψ, _, _, hρ, s, h => ⟨sat_mono φ hρ s h.1, sat_mono ψ hρ s h.2⟩
  | or φ ψ, _, _, hρ, s, h => h.imp (sat_mono φ hρ s) (sat_mono ψ hρ s)
  | ex _ φ, _, _, hρ, _, ⟨a, h⟩ => ⟨a, sat_mono φ hρ _ h⟩
  | all _ φ, _, _, hρ, _, h => fun a => sat_mono φ hρ _ (h a)
  | rvar X _, _, _, hρ, _, h => hρ X _ h
  | lfp X _ φ _, ρ, ρ', hρ, _, h => fun P hP => h P fun t ht hs =>
      hP t ht (sat_mono φ (ρ := Function.update ρ X P) (ρ' := Function.update ρ' X P)
        (fun Y t' hY => by
          by_cases hYX : Y = X
          · subst hYX; simpa using hY
          · rw [Function.update_of_ne hYX] at hY ⊢; exact hρ Y t' hY) _ hs)

/-- **Coincidence.** Truth depends only on the free variables and the free relation variables. -/
theorem sat_congr : ∀ (φ : Fml τ) {ρ ρ' : ℕ → List A → Prop} {s s' : ℕ → A},
    (∀ x ∈ φ.fv, s x = s' x) → (∀ X ∈ φ.frv, ρ X = ρ' X) → (φ.Sat I ρ s ↔ φ.Sat I ρ' s')
  | lit pos R ys, _, _, s, s', hs, _ => by
    have : s ∘ ys = s' ∘ ys := funext fun i => hs _ ⟨i, rfl⟩
    simp only [Sat, this]
  | eq pos x y, _, _, s, s', hs, _ => by
    simp only [Sat, hs x (by simp [fv]), hs y (by simp [fv])]
  | tt, _, _, _, _, _, _ => Iff.rfl
  | ff, _, _, _, _, _, _ => Iff.rfl
  | and φ ψ, _, _, _, _, hs, hρ => and_congr
      (sat_congr φ (fun x hx => hs x (Or.inl hx)) fun X hX => hρ X (Or.inl hX))
      (sat_congr ψ (fun x hx => hs x (Or.inr hx)) fun X hX => hρ X (Or.inr hX))
  | or φ ψ, _, _, _, _, hs, hρ => or_congr
      (sat_congr φ (fun x hx => hs x (Or.inl hx)) fun X hX => hρ X (Or.inl hX))
      (sat_congr ψ (fun x hx => hs x (Or.inr hx)) fun X hX => hρ X (Or.inr hX))
  | ex x φ, _, _, s, s', hs, hρ => exists_congr fun a => sat_congr φ (fun y hy => by
      by_cases hyx : y = x
      · subst hyx; simp
      · simp only [Function.update_of_ne hyx]; exact hs y ⟨hy, hyx⟩) hρ
  | all x φ, _, _, s, s', hs, hρ => forall_congr' fun a => sat_congr φ (fun y hy => by
      by_cases hyx : y = x
      · subst hyx; simp
      · simp only [Function.update_of_ne hyx]; exact hs y ⟨hy, hyx⟩) hρ
  | rvar X ys, ρ, ρ', s, s', hs, hρ => by
    have : ys.map s = ys.map s' := List.map_congr_left fun y hy => hs y hy
    simp only [Sat, this, hρ X rfl]
  | lfp X xs φ us, ρ, ρ', s, s', hs, hρ => by
    have hus : us.map s = us.map s' := List.map_congr_left fun y hy => hs y (Or.inr hy)
    simp only [Sat, hus]
    refine forall_congr' fun P => imp_congr_left (forall_congr' fun t => forall_congr' fun ht => ?_)
    refine imp_congr_left (sat_congr φ (fun y hy => ?_) fun Y hY => ?_)
    · by_cases hyx : y ∈ xs
      · exact updL_indep _ _ xs t ht hyx
      · rw [updL_of_not_mem _ xs t hyx, updL_of_not_mem _ xs t hyx]
        exact hs y (Or.inl ⟨hy, hyx⟩)
    · by_cases hYX : Y = X
      · subst hYX; simp
      · simp only [Function.update_of_ne hYX]; exact hρ Y ⟨hY, hYX⟩

/-! ### The fixed point -/

variable (X : ℕ) (xs : List ℕ) (φ : Fml τ) (ρ : ℕ → List A → Prop) (s : ℕ → A)

/-- The operator of `[LFP_{X,x̄} φ]`. -/
def opF (P : List A → Prop) (t : List A) : Prop :=
  t.length = xs.length ∧ φ.Sat I (Function.update ρ X P) (updL s xs t)

/-- The least fixed point: the intersection of all relations closed under the operator. -/
def lfpF (t : List A) : Prop :=
  ∀ P : List A → Prop,
    (∀ t' : List A, t'.length = xs.length → φ.Sat I (Function.update ρ X P) (updL s xs t') → P t') →
    P t

theorem sat_lfp_iff (us : List ℕ) : (lfp X xs φ us).Sat I ρ s ↔ lfpF I X xs φ ρ s (us.map s) :=
  Iff.rfl

variable {I X xs φ ρ s}

theorem opF_mono {P Q : List A → Prop} (hPQ : ∀ t, P t → Q t) {t : List A}
    (h : opF I X xs φ ρ s P t) : opF I X xs φ ρ s Q t :=
  ⟨h.1, sat_mono I φ (fun Y t' hY => by
    by_cases hYX : Y = X
    · subst hYX; simp only [Function.update_self] at hY ⊢; exact hPQ t' hY
    · rw [Function.update_of_ne hYX] at hY ⊢; exact hY) _ h.2⟩

theorem lfpF_least {P : List A → Prop} (hP : ∀ t, opF I X xs φ ρ s P t → P t) {t : List A}
    (h : lfpF I X xs φ ρ s t) : P t :=
  h P fun t' ht hs => hP t' ⟨ht, hs⟩

theorem lfpF_pre {t : List A} (h : opF I X xs φ ρ s (lfpF I X xs φ ρ s) t) :
    lfpF I X xs φ ρ s t :=
  fun P hP => hP t h.1 (opF_mono (fun t' ht' => lfpF_least (fun t'' h'' => hP t'' h''.1 h''.2) ht') h).2

theorem lfpF_post {t : List A} (h : lfpF I X xs φ ρ s t) : opF I X xs φ ρ s (lfpF I X xs φ ρ s) t :=
  lfpF_least (P := opF I X xs φ ρ s (lfpF I X xs φ ρ s))
    (fun _ ht => opF_mono (fun _ h' => lfpF_pre h') ht) h

theorem lfpF_iff {t : List A} : lfpF I X xs φ ρ s t ↔ opF I X xs φ ρ s (lfpF I X xs φ ρ s) t :=
  ⟨lfpF_post, lfpF_pre⟩

theorem lfpF_length {t : List A} (h : lfpF I X xs φ ρ s t) : t.length = xs.length :=
  (lfpF_post h).1

end Props

end Fml

end PF

end Dissertation
