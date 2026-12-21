import Dissertation.SCL.Gadgets

/-!
# The logic `LFP₁`

Dissertation §4.2.3 (printed pp. 99–101) and §1.3.2 (p. 24): "`LFP₁` is the logic obtained by
closing least fixed points of FO-formulas under `∧`, `∨`, `∃` and `∀`." Its formulas are built from
first-order formulas and atoms `[LFP_{X,x̄} φ](ū)`, where `|x̄| = |ū|` and `φ ∈ FO[τ ∪ {X}]` is
positive in `X` (p. 99), by `∧`, `∨`, `∃` and `∀`. Least fixed points may have parameters: `φ` may
have free variables besides `x̄`.

* First-order formulas are the claim-free, label-free formulas of `SCL.Formula`; their semantics is
  Tarski truth `Formula.Sat` (`SCL/Sanity.lean`). The constructor `fo` adds nothing new: an FO
  formula `θ` is equivalent to `[LFP_{X,y} θ](y)` with `X` not in `θ` and `y` not free in `θ`, so
  FO formulas are `LFP₁` formulas in the dissertation's sense too.
* `τ ∪ {X}` is `τ.ext n`: the extra symbol `X` of arity `n` is `none`.
* `[LFP_{X,x̄} φ](ū)` is true under `s` iff `s(ū)` lies in every relation `P` that is closed under
  the operator of `φ`: `φ(P, t) → P(t)` for all `t`, where `x̄` is assigned `t` and the other
  variables keep their values under `s`. This is the least fixed point when `φ` is positive in `X`
  (`LFP1.lfp_isLeast` below).
* `Formula.len` and `LFP1.len` count symbols: an atom costs its arity plus one, a quantifier two,
  and `[LFP_{X,x̄} φ](ū)` costs `|φ| + 2|x̄| + 1`. These measure the size of translations
  (Theorem 4.21: "there are polynomial translations in both directions").

**Not yet author-audited.**
-/

universe u

namespace Dissertation

open SCL SCL.Formula

/-- `τ ∪ {X}`: the vocabulary `τ` with one more relation symbol `X`, written `none`, of arity `n`. -/
abbrev Vocab.ext (τ : Vocab) (n : ℕ) : Vocab where
  Sym := Option τ.Sym
  arity := fun R => Option.casesOn (motive := fun _ => ℕ) R n τ.arity

/-- The expansion of `I` that interprets `X` as `P`. -/
def Vocab.Interp.ext {τ : Vocab} {A : Type u} (I : τ.Interp A) {n : ℕ} (P : (Fin n → A) → Prop) :
    (τ.ext n).Interp A := fun R =>
  match R with
  | none => P
  | some R => I R

@[simp] theorem Vocab.Interp.ext_none {τ : Vocab} {A : Type u} (I : τ.Interp A) {n : ℕ}
    (P : (Fin n → A) → Prop) (t : Fin n → A) : I.ext P none t = P t := rfl

@[simp] theorem Vocab.Interp.ext_some {τ : Vocab} {A : Type u} (I : τ.Interp A) {n : ℕ}
    (P : (Fin n → A) → Prop) (R : τ.Sym) (t : Fin (τ.arity R) → A) : I.ext P (some R) t = I R t :=
  rfl

namespace SCL.Formula

variable {τ : Vocab} {V : Type}

/-- The number of symbols: an atom costs its arity plus one, a quantifier two (the quantifier and
its variable), a label or a claim one. -/
def len : Formula τ V → ℕ
  | rel R _ => τ.arity R + 1
  | eq _ _ => 3
  | neg φ => φ.len + 1
  | conj φ ψ => φ.len + ψ.len + 1
  | disj φ ψ => φ.len + ψ.len + 1
  | ex _ φ => φ.len + 2
  | all _ φ => φ.len + 2
  | claim _ => 1
  | label _ φ => φ.len + 1

theorem size_le_len (φ : Formula τ V) : φ.size ≤ φ.len := by
  induction φ <;> simp only [size, len] <;> omega

/-- `XPol φ b`: `φ` is a first-order formula (no claims, no labels) over `τ ∪ {X}` in which every
occurrence of `X` has polarity `b`, counting negations from the root of `φ`. `XPol φ true` says that
`φ` is positive in `X`. -/
def XPol {n : ℕ} : Formula (τ.ext n) V → Bool → Prop
  | rel none _, b => b = true
  | rel (some _) _, _ => True
  | eq _ _, _ => True
  | neg φ, b => φ.XPol (!b)
  | conj φ ψ, b => φ.XPol b ∧ ψ.XPol b
  | disj φ ψ, b => φ.XPol b ∧ ψ.XPol b
  | ex _ φ, b => φ.XPol b
  | all _ φ, b => φ.XPol b
  | claim _, _ => False
  | label _ _, _ => False

theorem XPol.claimFree {n : ℕ} {φ : Formula (τ.ext n) V} {b : Bool} (h : φ.XPol b) :
    φ.ClaimFree := by
  induction φ generalizing b with
  | rel R xs => trivial
  | eq x y => trivial
  | neg φ ih => exact ih (b := !b) h
  | conj φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | disj φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | ex x φ ih => exact ih (b := b) h
  | all x φ ih => exact ih (b := b) h
  | claim L => exact h.elim
  | label L φ ih => exact h.elim

theorem XPol.labelFree {n : ℕ} {φ : Formula (τ.ext n) V} {b : Bool} (h : φ.XPol b) :
    φ.LabelFree := by
  induction φ generalizing b with
  | rel R xs => trivial
  | eq x y => trivial
  | neg φ ih => exact ih (b := !b) h
  | conj φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | disj φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | ex x φ ih => exact ih (b := b) h
  | all x φ ih => exact ih (b := b) h
  | claim L => exact h.elim
  | label L φ ih => exact h.elim

end SCL.Formula

/-! ### Simultaneous assignment -/

section UpdAll

variable {A : Type u}

/-- `s[x̄ := t]`: assign `t i` to `xs i`. -/
def updAll : {n : ℕ} → (ℕ → A) → (Fin n → ℕ) → (Fin n → A) → ℕ → A
  | 0, s, _, _ => s
  | n + 1, s, xs, t =>
    Function.update (updAll s (Fin.init xs) (Fin.init t)) (xs (Fin.last n)) (t (Fin.last n))

theorem updAll_of_not_mem : ∀ {n : ℕ} (s : ℕ → A) (xs : Fin n → ℕ) (t : Fin n → A) (v : ℕ),
    v ∉ Set.range xs → updAll s xs t v = s v
  | 0, _, _, _, _, _ => rfl
  | n + 1, s, xs, t, v, hv => by
    simp only [updAll]
    rw [Function.update_of_ne (fun h => hv ⟨_, h.symm⟩)]
    exact updAll_of_not_mem s _ _ v fun ⟨i, hi⟩ => hv ⟨i.castSucc, hi⟩

theorem updAll_apply : ∀ {n : ℕ} (s : ℕ → A) {xs : Fin n → ℕ}, Function.Injective xs →
    ∀ (t : Fin n → A) (i : Fin n), updAll s xs t (xs i) = t i
  | 0, _, _, _, _, i => i.elim0
  | n + 1, s, xs, hxs, t, i => by
    simp only [updAll]
    by_cases hi : i = Fin.last n
    · subst hi
      exact Function.update_self _ _ _
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
      rw [Function.update_of_ne (fun h => hi (hxs h))]
      exact updAll_apply s (fun a b h => Fin.castSucc_injective n (hxs h)) _ j

theorem updAll_comp {n : ℕ} (s : ℕ → A) {xs : Fin n → ℕ} (hxs : Function.Injective xs)
    (t : Fin n → A) : updAll s xs t ∘ xs = t :=
  funext fun i => updAll_apply s hxs t i

/-- On the assigned variables, `s[x̄ := t]` does not depend on `s`. -/
theorem updAll_indep : ∀ {n : ℕ} (s s' : ℕ → A) (xs : Fin n → ℕ) (t : Fin n → A) (v : ℕ),
    v ∈ Set.range xs → updAll s xs t v = updAll s' xs t v
  | 0, _, _, _, _, _, ⟨i, _⟩ => i.elim0
  | n + 1, s, s', xs, t, v, hv => by
    simp only [updAll]
    by_cases hl : v = xs (Fin.last n)
    · subst hl
      simp
    · rw [Function.update_of_ne hl, Function.update_of_ne hl]
      obtain ⟨i, rfl⟩ := hv
      have hi : i ≠ Fin.last n := fun h => hl (h ▸ rfl)
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
      exact updAll_indep s s' _ _ _ ⟨j, rfl⟩

theorem updAll_congr {n : ℕ} {s s' : ℕ → A} (xs : Fin n → ℕ) (t : Fin n → A)
    (h : ∀ v, v ∉ Set.range xs → s v = s' v) : updAll s xs t = updAll s' xs t := by
  funext v
  by_cases hv : v ∈ Set.range xs
  · exact updAll_indep s s' xs t v hv
  · rw [updAll_of_not_mem s xs t v hv, updAll_of_not_mem s' xs t v hv]
    exact h v hv

end UpdAll

/-! ### Syntax -/

/-- Formulas of `LFP₁` over `τ`, with variables `ℕ`. -/
inductive LFP1 (τ : Vocab) : Type
  /-- A first-order formula. -/
  | fo (φ : SCL.Formula τ ℕ)
  /-- `[LFP_{X,x̄} φ](ū)` with `|x̄| = |ū| = n`; `X` is `none` in `τ.ext n`. -/
  | lfp (n : ℕ) (xs : Fin n → ℕ) (φ : SCL.Formula (τ.ext n) ℕ) (us : Fin n → ℕ)
  | conj (φ ψ : LFP1 τ)
  | disj (φ ψ : LFP1 τ)
  | ex (x : ℕ) (φ : LFP1 τ)
  | all (x : ℕ) (φ : LFP1 τ)

namespace LFP1

variable {τ : Vocab}

/-- Well-formed formulas: first-order parts have no claims and no labels; the fixed-point
variables `x̄` are distinct; the body of a least fixed point is positive in `X`. -/
def WF : LFP1 τ → Prop
  | fo φ => φ.ClaimFree ∧ φ.LabelFree
  | lfp _ xs φ _ => Function.Injective xs ∧ φ.XPol true
  | conj φ ψ => φ.WF ∧ ψ.WF
  | disj φ ψ => φ.WF ∧ ψ.WF
  | ex _ φ => φ.WF
  | all _ φ => φ.WF

/-- Truth. `[LFP_{X,x̄} φ](ū)` holds iff `s(ū)` lies in every relation closed under the operator
of `φ`, i.e. in the least fixed point. -/
def Sat {A : Type u} (I : τ.Interp A) : LFP1 τ → (ℕ → A) → Prop
  | fo φ, s => φ.Sat I s
  | lfp n xs φ us, s =>
    ∀ P : (Fin n → A) → Prop, (∀ t, φ.Sat (I.ext P) (updAll s xs t) → P t) → P (s ∘ us)
  | conj φ ψ, s => φ.Sat I s ∧ ψ.Sat I s
  | disj φ ψ, s => φ.Sat I s ∨ ψ.Sat I s
  | ex x φ, s => ∃ a, φ.Sat I (Function.update s x a)
  | all x φ, s => ∀ a, φ.Sat I (Function.update s x a)

/-- The number of symbols. -/
def len : LFP1 τ → ℕ
  | fo φ => φ.len
  | lfp n _ φ _ => φ.len + 2 * n + 1
  | conj φ ψ => φ.len + ψ.len + 1
  | disj φ ψ => φ.len + ψ.len + 1
  | ex _ φ => φ.len + 2
  | all _ φ => φ.len + 2

/-! ### The fixed point -/

section Fix

variable {A : Type u} (I : τ.Interp A) {n : ℕ} (φ : SCL.Formula (τ.ext n) ℕ) (xs : Fin n → ℕ)
  (s : ℕ → A)

/-- The operator of `φ`: `P ↦ {t | φ(P) holds with x̄ := t}`. -/
def op (P : (Fin n → A) → Prop) (t : Fin n → A) : Prop := φ.Sat (I.ext P) (updAll s xs t)

/-- The intersection of all relations closed under the operator. -/
def lfpRel (t : Fin n → A) : Prop := ∀ P : (Fin n → A) → Prop, (∀ t', op I φ xs s P t' → P t') → P t

theorem sat_lfp_iff (us : Fin n → ℕ) : (lfp n xs φ us).Sat I s ↔ lfpRel I φ xs s (s ∘ us) := Iff.rfl

variable {I φ}

/-- Truth of a formula over `τ ∪ {X}` is monotone in `X` where `X` occurs positively, and
antitone where it occurs negatively. -/
theorem sat_mono_of_XPol {P Q : (Fin n → A) → Prop} (hPQ : ∀ t, P t → Q t) :
    ∀ (ψ : SCL.Formula (τ.ext n) ℕ) (b : Bool), ψ.XPol b → ∀ s : ℕ → A,
      (b = true → ψ.Sat (I.ext P) s → ψ.Sat (I.ext Q) s) ∧
      (b = false → ψ.Sat (I.ext Q) s → ψ.Sat (I.ext P) s) := by
  intro ψ
  induction ψ with
  | rel R ys =>
    intro b hb s
    cases R with
    | none =>
      simp only [SCL.Formula.XPol] at hb
      subst hb
      exact ⟨fun _ h => hPQ _ h, fun h => absurd h (by decide)⟩
    | some R => exact ⟨fun _ h => h, fun _ h => h⟩
  | eq x y => intro b _ s; exact ⟨fun _ h => h, fun _ h => h⟩
  | neg ψ ih =>
    intro b hb s
    have := ih (!b) hb s
    cases b
    · exact ⟨fun h => absurd h (by decide), fun _ h h' => h (this.1 rfl h')⟩
    · exact ⟨fun _ h h' => h (this.2 rfl h'), fun h => absurd h (by decide)⟩
  | conj ψ χ ih₁ ih₂ =>
    intro b hb s
    have h₁ := ih₁ b hb.1 s
    have h₂ := ih₂ b hb.2 s
    exact ⟨fun hb' h => ⟨h₁.1 hb' h.1, h₂.1 hb' h.2⟩, fun hb' h => ⟨h₁.2 hb' h.1, h₂.2 hb' h.2⟩⟩
  | disj ψ χ ih₁ ih₂ =>
    intro b hb s
    have h₁ := ih₁ b hb.1 s
    have h₂ := ih₂ b hb.2 s
    exact ⟨fun hb' h => h.imp (h₁.1 hb') (h₂.1 hb'), fun hb' h => h.imp (h₁.2 hb') (h₂.2 hb')⟩
  | ex x ψ ih =>
    intro b hb s
    exact ⟨fun hb' ⟨a, h⟩ => ⟨a, (ih b hb _).1 hb' h⟩, fun hb' ⟨a, h⟩ => ⟨a, (ih b hb _).2 hb' h⟩⟩
  | all x ψ ih =>
    intro b hb s
    exact ⟨fun hb' h a => (ih b hb _).1 hb' (h a), fun hb' h a => (ih b hb _).2 hb' (h a)⟩
  | claim L => intro b hb; exact hb.elim
  | label L ψ ih => intro b hb; exact hb.elim

theorem op_mono (hφ : φ.XPol true) {P Q : (Fin n → A) → Prop} (hPQ : ∀ t, P t → Q t) (t : Fin n → A)
    (h : op I φ xs s P t) : op I φ xs s Q t :=
  (sat_mono_of_XPol hPQ φ true hφ _).1 rfl h

/-- **Sanity check.** For a body positive in `X`, `lfpRel` is a fixed point of the operator, and it
is contained in every relation closed under the operator. So `[LFP_{X,x̄} φ](ū)` is the least
fixed point. -/
theorem lfp_isLeast (hφ : φ.XPol true) :
    (∀ t, op I φ xs s (lfpRel I φ xs s) t ↔ lfpRel I φ xs s t) ∧
    ∀ P : (Fin n → A) → Prop, (∀ t, op I φ xs s P t → P t) → ∀ t, lfpRel I φ xs s t → P t := by
  have hpre : ∀ t, op I φ xs s (lfpRel I φ xs s) t → lfpRel I φ xs s t :=
    fun t ht P hP => hP t (op_mono xs s hφ (fun t' h => h P hP) t ht)
  refine ⟨fun t => ⟨hpre t, fun ht => ht _ fun t' h => op_mono xs s hφ (hpre) t' h⟩,
    fun P hP t ht => ht P hP⟩

end Fix

end LFP1

/-- **Theorem 4.21** (dissertation pp. 99–101): "`SCL ≡ LFP₁`. Furthermore, there are polynomial
translations in both direction", for a fixed finite vocabulary `τ`.

* Every SCL formula `φ` has an equivalent well-formed `LFP₁` formula of length at most
  `c (|φ| + 1)²`, and
* every well-formed `LFP₁` formula `ψ` has an equivalent SCL formula of length at most
  `c (|ψ| + 1)`,

where `c` depends only on `τ`, lengths are `len`, and *equivalent* means: the same truth value in
every structure (domains in `Type u`) under every assignment. -/
def SCLEquivLFP1 (τ : Vocab) : Prop :=
  (∃ c : ℕ, ∀ φ : SCL.Formula τ ℕ, ∃ ψ : LFP1 τ, ψ.WF ∧ ψ.len ≤ c * (φ.len + 1) ^ 2 ∧
    ∀ (A : Type u) (I : τ.Interp A) (s : ℕ → A), SCL.Holds I φ s ↔ ψ.Sat I s) ∧
  (∃ c : ℕ, ∀ ψ : LFP1 τ, ψ.WF → ∃ φ : SCL.Formula τ ℕ, φ.len ≤ c * (ψ.len + 1) ∧
    ∀ (A : Type u) (I : τ.Interp A) (s : ℕ → A), ψ.Sat I s ↔ SCL.Holds I φ s)

end Dissertation
