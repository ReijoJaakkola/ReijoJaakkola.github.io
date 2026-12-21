import Dissertation.SCL.Bounded.Main
import Mathlib.Tactic.DeriveCountable

/-!
# There are countably many formulas over `{<}`

`countableFormulas` discharges `CountableFormulas` (manuscript 012, "Reduction to ordinal cuts":
"there are only countably many SCL sentences over the order vocabulary"). Formulas inject into
`Code`, an inductive type whose data are natural numbers and lists of them, and `Code` is
countable by the `deriving Countable` handler of Mathlib.
-/

namespace Dissertation

namespace Bounded

/-- A shadow of the formulas over `{<}`: the relation symbol is forgotten (there is one), and the
argument tuple is a list. -/
inductive Code : Type
  | rel (xs : List ℕ)
  | eq (x y : ℕ)
  | neg (φ : Code)
  | conj (φ ψ : Code)
  | disj (φ ψ : Code)
  | ex (x : ℕ) (φ : Code)
  | all (x : ℕ) (φ : Code)
  | claim (L : ℕ)
  | label (L : ℕ) (φ : Code)
  deriving Countable

/-- The code of a formula. -/
def toCode : SCL.Formula ordVocab ℕ → Code
  | .rel _ xs => .rel (List.ofFn xs)
  | .eq x y => .eq x y
  | .neg φ => .neg (toCode φ)
  | .conj φ ψ => .conj (toCode φ) (toCode ψ)
  | .disj φ ψ => .disj (toCode φ) (toCode ψ)
  | .ex x φ => .ex x (toCode φ)
  | .all x φ => .all x (toCode φ)
  | .claim L => .claim L
  | .label L φ => .label L (toCode φ)

theorem toCode_injective : Function.Injective toCode := by
  intro φ
  induction φ with
  | rel R xs =>
    intro ψ h
    cases ψ with
    | rel R' xs' =>
      simp only [toCode, Code.rel.injEq] at h
      cases R
      cases R'
      rw [List.ofFn_injective h]
    | _ => simp [toCode] at h
  | eq x y =>
    intro ψ h
    cases ψ <;> simp_all [toCode]
  | neg φ ih =>
    intro ψ h
    cases ψ <;> simp only [toCode, reduceCtorEq, Code.neg.injEq] at h
    rw [ih h]
  | conj φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ <;> simp only [toCode, reduceCtorEq, Code.conj.injEq] at h
    rw [ih₁ h.1, ih₂ h.2]
  | disj φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ <;> simp only [toCode, reduceCtorEq, Code.disj.injEq] at h
    rw [ih₁ h.1, ih₂ h.2]
  | ex x φ ih =>
    intro ψ h
    cases ψ <;> simp only [toCode, reduceCtorEq, Code.ex.injEq] at h
    rw [h.1, ih h.2]
  | all x φ ih =>
    intro ψ h
    cases ψ <;> simp only [toCode, reduceCtorEq, Code.all.injEq] at h
    rw [h.1, ih h.2]
  | claim L =>
    intro ψ h
    cases ψ <;> simp_all [toCode]
  | label L φ ih =>
    intro ψ h
    cases ψ <;> simp only [toCode, reduceCtorEq, Code.label.injEq] at h
    rw [h.1, ih h.2]

/-- **There are countably many formulas over `{<}`.** -/
theorem countableFormulas : CountableFormulas := toCode_injective.countable

end Bounded

end Dissertation
