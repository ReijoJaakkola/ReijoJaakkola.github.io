import Mathlib.Data.List.Basic
import Mathlib.Basic.Finite.Defs

/-!
# Equality-free monadic first-order logic in prenex form

The source logic of the lower bound of 002 (Section "The lower bound"): first-order logic without
equality whose predicates are all unary. A sentence is in prenex form `Q₁x₁ ⋯ Qₖxₖ θ` with a
quantifier-free matrix `θ`. The manuscript starts from arbitrary sentences and first puts them in
prenex form, the standard polynomial normalization, which is not formalized here.

* Predicates are natural numbers; `atom P i` is `P(xᵢ)`, where the variables `x₀, x₁, …` are
  numbered from `0` in the order of the prefix.
* An assignment is a list: the variable `xᵢ` takes the value `l[i]`.
* A sentence is well formed (`PSent.Scoped`) when every variable of the matrix is quantified.
* Structures have non-empty domains.
-/

universe u v

namespace OpenProblems

namespace Monadic

/-- Quantifier-free formulas of equality-free monadic first-order logic. -/
inductive QF : Type
  /-- `P(xᵢ)`. -/
  | atom (P i : ℕ)
  | neg (φ : QF)
  | conj (φ ψ : QF)
  | disj (φ ψ : QF)

namespace QF

/-- The number of nodes (gates) of the formula. -/
def nodes : QF → ℕ
  | atom _ _ => 1
  | neg φ => φ.nodes + 1
  | conj φ ψ => φ.nodes + ψ.nodes + 1
  | disj φ ψ => φ.nodes + ψ.nodes + 1

theorem one_le_nodes (φ : QF) : 1 ≤ φ.nodes := by
  cases φ <;> simp [nodes]

/-- Every variable of the formula is below `k`. -/
def Scoped (k : ℕ) : QF → Prop
  | atom _ i => i < k
  | neg φ => φ.Scoped k
  | conj φ ψ => φ.Scoped k ∧ ψ.Scoped k
  | disj φ ψ => φ.Scoped k ∧ ψ.Scoped k

variable {A : Type u}

/-- Truth under the assignment `l`, which gives `xᵢ` the value `l[i]`. -/
def eval (P : ℕ → A → Prop) (l : List A) : QF → Prop
  | atom n i => ∃ a, l[i]? = some a ∧ P n a
  | neg φ => ¬ φ.eval P l
  | conj φ ψ => φ.eval P l ∧ ψ.eval P l
  | disj φ ψ => φ.eval P l ∨ ψ.eval P l

/-- A scoped formula only looks at the first `k` values of the assignment. -/
theorem eval_append {P : ℕ → A → Prop} {l l' : List A} :
    ∀ {φ : QF}, φ.Scoped l.length → (φ.eval P (l ++ l') ↔ φ.eval P l)
  | atom n i, h => by
      simp only [eval, Scoped] at h ⊢
      rw [List.getElem?_append_left h]
  | neg φ, h => by simp only [eval]; rw [eval_append (φ := φ) h]
  | conj φ ψ, h => by simp only [eval]; rw [eval_append h.1, eval_append h.2]
  | disj φ ψ, h => by simp only [eval]; rw [eval_append h.1, eval_append h.2]

/-- Pulling the predicates back along a map. -/
theorem eval_map {B : Type v} (f : B → A) {P : ℕ → A → Prop} {l : List B} :
    ∀ {φ : QF}, φ.eval P (l.map f) ↔ φ.eval (fun n b => P n (f b)) l
  | atom n i => by
      simp only [eval, List.getElem?_map]
      constructor
      · rintro ⟨a, ha, hP⟩
        cases hl : l[i]? with
        | none => simp [hl] at ha
        | some b =>
            simp only [hl, Option.map_some, Option.some.injEq] at ha
            exact ⟨b, rfl, ha ▸ hP⟩
      · rintro ⟨b, hb, hP⟩
        exact ⟨f b, by simp [hb], hP⟩
  | neg φ => by simp only [eval]; rw [eval_map]
  | conj φ ψ => by simp only [eval]; rw [eval_map, eval_map]
  | disj φ ψ => by simp only [eval]; rw [eval_map, eval_map]

end QF

variable {A : Type u}

/-- `Q₁x₁ ⋯ Qₖxₖ θ`: the quantifiers `qs` (`true` is `∃`, `false` is `∀`) applied to the property
`θ` of the assignment `[x₁, …, xₖ]`. -/
def evalPre : List Bool → (List A → Prop) → Prop
  | [], θ => θ []
  | true :: qs, θ => ∃ a, evalPre qs (fun l => θ (a :: l))
  | false :: qs, θ => ∀ a, evalPre qs (fun l => θ (a :: l))

/-- Quantifiers are monotone. -/
theorem evalPre_mono :
    ∀ {qs : List Bool} {θ₁ θ₂ : List A → Prop},
      (∀ l, l.length = qs.length → θ₁ l → θ₂ l) → evalPre qs θ₁ → evalPre qs θ₂
  | [], θ₁, θ₂, h, h₁ => h [] rfl h₁
  | true :: qs, θ₁, θ₂, h, ⟨a, ha⟩ =>
      ⟨a, evalPre_mono (fun l hl hθ => h (a :: l) (by simp [hl]) hθ) ha⟩
  | false :: qs, θ₁, θ₂, h, h₁ => fun a =>
      evalPre_mono (fun l hl hθ => h (a :: l) (by simp [hl]) hθ) (h₁ a)

theorem evalPre_congr {qs : List Bool} {θ₁ θ₂ : List A → Prop}
    (h : ∀ l, l.length = qs.length → (θ₁ l ↔ θ₂ l)) : evalPre qs θ₁ ↔ evalPre qs θ₂ :=
  ⟨evalPre_mono fun l hl => (h l hl).1, evalPre_mono fun l hl => (h l hl).2⟩

theorem evalPre_append :
    ∀ {qs rs : List Bool} {θ : List A → Prop},
      evalPre (qs ++ rs) θ ↔ evalPre qs (fun l => evalPre rs (fun l' => θ (l ++ l')))
  | [], rs, θ => Iff.rfl
  | true :: qs, rs, θ => by
      simp only [List.cons_append, evalPre]
      exact exists_congr fun a => evalPre_append
  | false :: qs, rs, θ => by
      simp only [List.cons_append, evalPre]
      exact forall_congr' fun a => evalPre_append

theorem evalPre_replicate_true :
    ∀ {m : ℕ} {θ : List A → Prop},
      evalPre (List.replicate m true) θ ↔ ∃ l, l.length = m ∧ θ l
  | 0, θ => by
      simp only [List.replicate_zero, evalPre, List.length_eq_zero_iff]
      exact ⟨fun h => ⟨[], rfl, h⟩, fun ⟨l, hl, h⟩ => hl ▸ h⟩
  | m + 1, θ => by
      simp only [List.replicate_succ, evalPre]
      rw [exists_congr fun a => evalPre_replicate_true]
      constructor
      · rintro ⟨a, l, hl, h⟩
        exact ⟨a :: l, by simp [hl], h⟩
      · rintro ⟨l, hl, h⟩
        cases l with
        | nil => simp at hl
        | cons a l => exact ⟨a, l, by simpa using hl, h⟩

/-- Quantifiers commute with pulling back along a surjection. -/
theorem evalPre_map {B : Type v} {f : B → A} (hf : Function.Surjective f) :
    ∀ {qs : List Bool} {θ : List A → Prop},
      evalPre qs (fun l => θ (l.map f)) ↔ evalPre qs θ
  | [], θ => Iff.rfl
  | true :: qs, θ => by
      simp only [evalPre]
      constructor
      · rintro ⟨b, hb⟩
        refine ⟨f b, ?_⟩
        rw [← evalPre_map hf]
        exact hb
      · rintro ⟨a, ha⟩
        obtain ⟨b, rfl⟩ := hf a
        refine ⟨b, ?_⟩
        have := (evalPre_map hf (qs := qs) (θ := fun l => θ (f b :: l))).2 ha
        simpa using this
  | false :: qs, θ => by
      simp only [evalPre]
      constructor
      · intro h a
        obtain ⟨b, rfl⟩ := hf a
        have := (evalPre_map hf (qs := qs) (θ := fun l => θ (f b :: l))).1 (by simpa using h b)
        exact this
      · intro h b
        have := (evalPre_map hf (qs := qs) (θ := fun l => θ (f b :: l))).2 (h (f b))
        simpa using this

/-- A prenex sentence `Q₁x₁ ⋯ Qₖxₖ θ` of equality-free monadic first-order logic. -/
structure PSent where
  /-- The quantifier prefix: `true` is `∃`, `false` is `∀`. -/
  pre : List Bool
  /-- The matrix. -/
  mat : QF

namespace PSent

/-- The length of the prefix plus the number of nodes of the matrix. -/
def size (φ : PSent) : ℕ := φ.pre.length + φ.mat.nodes

/-- Every variable of the matrix is quantified. -/
def Scoped (φ : PSent) : Prop := φ.mat.Scoped φ.pre.length

/-- Truth in the structure with the unary predicates `P`. -/
def Holds (φ : PSent) (P : ℕ → A → Prop) : Prop := evalPre φ.pre (fun l => φ.mat.eval P l)

/-- Satisfiability, in a structure with a non-empty domain. -/
def Sat (φ : PSent) : Prop := ∃ (A : Type) (_ : Nonempty A) (P : ℕ → A → Prop), φ.Holds P

/-- Finite satisfiability. -/
def FinSat (φ : PSent) : Prop :=
  ∃ (A : Type) (_ : Nonempty A) (_ : Finite A) (P : ℕ → A → Prop), φ.Holds P

end PSent

end Monadic

end OpenProblems
