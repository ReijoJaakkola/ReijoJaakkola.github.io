import CQC.Linear
import Mathlib.FieldTheory.Finiteness

/-!
# The linear model is an entropy vector

For `X` uniform on the finite `𝔽₂`-vector space `Ω`, the Shannon entropy (in bits) of the joint
observation `(obs_ℓ X)_{ℓ ∈ S}` equals `hlin S = dim Ω - dim ⋂_{ℓ ∈ S} ker obs_ℓ`.
So the counterexample of Section 7 is the entropy vector of linear images of one uniform vector
over `𝔽₂`, as claimed in Theorem 2.
-/

open Finset Module

namespace CQC

/-- Shannon entropy (base 2) of `f X` for `X` uniformly distributed on a finite type. -/
noncomputable def entUnif {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) : ℝ :=
  ∑ y ∈ univ.image f, ((univ.filter (fun x => f x = y)).card / Fintype.card α : ℝ) *
    Real.logb 2 (Fintype.card α / (univ.filter (fun x => f x = y)).card)

/-- All fibres of an additive homomorphism over its image have the size of the kernel. -/
theorem card_fiber_hom {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [DecidableEq H] (f : G →+ H) (x₀ : G) :
    (univ.filter (fun x => f x = f x₀)).card = (univ.filter (fun x => f x = 0)).card := by
  apply Finset.card_bij (fun x _ => x - x₀)
  · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; rw [map_sub, hx, sub_self]
  · intro x _ y _ h; simpa using h
  · intro y hy
    refine ⟨y + x₀, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hy ⊢; rw [map_add, hy, zero_add]

/-- The entropy of a uniformly distributed homomorphic image is `log₂ (|G| / |ker f|)`. -/
theorem entUnif_hom {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [DecidableEq H] (f : G →+ H) :
    entUnif f = Real.logb 2 (Fintype.card G / (univ.filter (fun x => f x = 0)).card) := by
  set k := (univ.filter (fun x => f x = 0)).card with hk
  have hfib : ∀ y ∈ univ.image f, (univ.filter (fun x => f x = y)).card = k := by
    intro y hy
    obtain ⟨x₀, -, rfl⟩ := mem_image.mp hy
    exact card_fiber_hom f x₀
  have hsum : ∑ y ∈ univ.image f, (univ.filter (fun x => f x = y)).card = Fintype.card G := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image f univ]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const] at hsum
  unfold entUnif
  rw [Finset.sum_congr rfl (fun y hy => by rw [hfib y hy])]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hk0 : (0 : ℝ) < k := by
    have : 0 ∈ univ.filter (fun x => f x = 0) := by simp
    exact_mod_cast Finset.card_pos.mpr ⟨0, this⟩
  have hG : ((univ.image f).card : ℝ) * k = Fintype.card G := by exact_mod_cast hsum
  rw [← mul_assoc, mul_div_assoc', hG, div_self (by positivity), one_mul]

namespace LinModel

variable {Sym : Type} [DecidableEq Sym] [Fintype Sym] {N m : ℕ} [NeZero m] (w : ℕ → List Sym)

/-- The joint observation `x ↦ (obs_ℓ x)_{ℓ ∈ S}`, an additive homomorphism. -/
def jointObs (S : Finset (Obs Sym)) : Ω N m →+ (S → V N m) where
  toFun x ℓ := obs w ℓ.1 x
  map_zero' := by funext ℓ; simp
  map_add' x y := by funext ℓ; simp

theorem jointObs_eq_zero_iff (S : Finset (Obs Sym)) (x : Ω N m) :
    jointObs w S x = 0 ↔ x ∈ K N m w S := by
  rw [mem_K]
  constructor
  · intro h ℓ hℓ; exact congrFun h ⟨ℓ, hℓ⟩
  · intro h; funext ℓ; exact h ℓ.1 ℓ.2

open Classical in
theorem card_kernel (S : Finset (Obs Sym)) :
    (univ.filter (fun x : Ω N m => jointObs w S x = 0)).card = Fintype.card (K N m w S) := by
  rw [Fintype.card_subtype]
  exact congrArg Finset.card (Finset.filter_congr (fun x _ => jointObs_eq_zero_iff w S x))

/-- **The rank function of the linear model is the entropy vector** of the observations of a
uniformly distributed `X ∈ Ω`. -/
theorem hlin_eq_entropy (S : Finset (Obs Sym)) :
    hlin N m w S = entUnif (jointObs (N := N) (m := m) w S) := by
  classical
  rw [entUnif_hom, card_kernel]
  have h1 : (Fintype.card (Ω N m) : ℝ) = 2 ^ finrank (ZMod 2) (Ω N m) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Ω N m), ZMod.card]; push_cast; ring
  have h2 : (Fintype.card (K N m w S) : ℝ) = 2 ^ finrank (ZMod 2) (K N m w S) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := K N m w S), ZMod.card]; push_cast; ring
  rw [h1, h2, Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  simp [hlin]

end LinModel

/-! ### Entropy vectors of finite random variables -/

/-- A family of finite random variables, indexed by labels `α`, on a finite probability space.
Only finitely many labels carry a non-constant variable (`support`); this loses nothing for
inequality (4), which mentions finitely many labels. -/
structure FinRV (α : Type) where
  /-- The sample space. -/
  Ω : Type
  [fin : Fintype Ω]
  /-- The probability of each outcome. -/
  p : Ω → ℝ
  p_nonneg : ∀ ω, 0 ≤ p ω
  p_sum : ∑ ω, p ω = 1
  /-- The value of each variable (values in `ℕ`; the range is finite since `Ω` is). -/
  val : α → Ω → ℕ
  /-- The labels carrying non-constant variables. -/
  support : Finset α
  const : ∀ ℓ ∉ support, ∀ ω ω', val ℓ ω = val ℓ ω'

attribute [instance] FinRV.fin

namespace FinRV

variable {α : Type} [DecidableEq α] (X : FinRV α)

/-- The joint value of the variables in `S`. -/
def joint (S : Finset α) (ω : X.Ω) : S → ℕ := fun ℓ => X.val ℓ ω

/-- The law of the joint value of the variables in `S`. -/
noncomputable def prob (S : Finset α) (y : S → ℕ) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => X.joint S ω = y), X.p ω

/-- The Shannon entropy (in bits) of the joint variable `(X_ℓ)_{ℓ ∈ S}`: the entropy vector. -/
noncomputable def entropy (S : Finset α) : ℝ :=
  ∑ y ∈ univ.image (X.joint S), -(X.prob S y) * Real.logb 2 (X.prob S y)

end FinRV

end CQC
