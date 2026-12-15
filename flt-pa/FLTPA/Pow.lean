module

public import Foundation.FirstOrder.Arithmetic.HFS.PRF
public import Foundation.FirstOrder.Arithmetic.Schemata
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# Exponentiation as a defined function of the language of arithmetic

The language `ℒₒᵣ` has no symbol for `x ^ r`, so Fermat's Last Theorem has to be written with a
formula defining its graph.  This is what the note means by

> Integer exponentiation abbreviates its usual primitive recursive definition.

`powDef` is that formula, built from the library's wrapper for definition by primitive
recursion.  What matters is that it is pinned down *in every model*, not only on `ℕ`: in any
model `V` of `𝗜𝚺₁` it names a function `pow : V → V → V` satisfying

  `pow x 0 = 1`,   `pow x (r + 1) = pow x r * x`,

by `pow_zero` and `pow_succ`.  A formula that merely defined `x ^ r` on `ℕ` would not do: it
could behave arbitrarily on nonstandard elements, and then the hypotheses below would not be the
note's claims.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- `x ^ r` by recursion on `r`: the value `1` at `0`, and `z * x` at `i + 1`. -/
def powBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “y x. y = 1”
  succ := .mkSigma “u z i x. u = z * x”

/-- The formula defining exponentiation.  `powDef y r x` reads `y = x ^ r`. -/
def powDef : 𝚺ᴬ₁.Semisentence 3 := powBlueprint.resultDef

section

variable (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The construction of exponentiation inside a model of `𝗜𝚺₁`. -/
noncomputable def powConstruction : PR.Construction V powBlueprint where
  zero := fun _ ↦ 1
  succ := fun v _ z ↦ z * v 0
  zero_defined := by constructor; intro v; simp [powBlueprint]
  succ_defined := by constructor; intro v; simp [powBlueprint]

variable {V}

/-- Exponentiation on a model of `𝗜𝚺₁`. -/
noncomputable def pow (x r : V) : V := (powConstruction V).result ![x] r

@[simp] lemma pow_zero (x : V) : pow x 0 = 1 := by simp [pow, powConstruction]

@[simp] lemma pow_succ (x r : V) : pow x (r + 1) = pow x r * x := by
  simp [pow, powConstruction]

@[simp] lemma eval_powDef {y r x : V} : powDef.val.Evalb ![y, r, x] ↔ y = pow x r := by
  have := (powConstruction V).result_defined_iff (v := ![y, r, x])
  simpa [powDef, pow, Matrix.constant_eq_singleton] using this

/-- On standard arguments the defined function is `ℕ`'s `x ^ r`. -/
@[simp] lemma pow_natCast (x r : ℕ) : pow (x : V) (r : V) = ((x ^ r : ℕ) : V) := by
  induction r with
  | zero => simp
  | succ r ih => push_cast; rw [pow_succ, ih]; push_cast; ring

/-- The base `2` case, in the form the height argument needs. -/
@[simp] lemma pow_two_natCast (n : ℕ) : pow (2 : V) (n : V) = ((2 ^ n : ℕ) : V) := by
  rw [show (2 : V) = ((2 : ℕ) : V) by norm_cast, pow_natCast]

end

@[simp] lemma pow_nat (x r : ℕ) : pow x r = x ^ r := by
  simpa using pow_natCast (V := ℕ) x r

end FLTPA
