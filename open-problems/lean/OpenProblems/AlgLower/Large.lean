import OpenProblems.AlgLower.Voc

/-!
# The system of Lemma `alg:lem:large`: definitions and semantics

This file writes down the system of the manuscript's Lemma `alg:lem:large` (subsections "Words of
exponential bit length" and "A forced finite cardinality of fourfold exponential size") as a list
`largeSys m` of formulas over `voc`, and computes the meaning of every formula.

With `L = 2^m` and `S = 2^L`:

* `axIuniq`, `axIzero`, `axIsucc`: the sort `I` has `m` labels, two different elements never
  have the same labels, the zero word occurs and every nonmaximal label word has a successor.
* `axRoot`, `axChildren`, `axParent`, `axLeaf`: a tree with `m + 1` depth bits; a root of depth
  zero; every node of depth below `L` has a child carrying `Pc` and a child carrying `¬Pc` at the
  next depth; every node has at most one parent; the leaves are the nodes of depth `L`.
* `axWords`: two different leaves give an inequality witness `neq` for their words `B(a, ·)`.
* `axHdom`, `axHfun`, `axHwit`: the maps `H0` and `H1` from `D` to the leaves. `H0` selects the
  leaf with the same word and `H1` the leaf whose incremented word is the word of the element.
* `axZero`: the block of the zero word has two elements.
* `axSquare`: at every leaf with a nonmaximal word the next block is the square of the block.
* `axLast`, and the product gadget at the end: `Dl` is the block of the all-one word and
  `|A| = |Dl|²`.

The inequality witness `neq` is the manuscript's `V_D^B(a, b)` combined with its swapped reading
`sV_{sD}^{B'}(a, b)`; `rdBp` is the incremented word `B⁺`.
-/

namespace OpenProblems

open Dissertation

namespace AlgLower

open GRA

section Defs

variable (m : ℕ)

/-- The bit formulas `K j (xᵢ)` of a unary family `K` at coordinate `i`. -/
def rb (K : ℕ → Sym) (i : ℕ) : ℕ → Fm voc := fun j => ra (K j) i

/-- Different elements of `I` have different labels. -/
def axIuniq : Fm voc :=
  .all (.all (.imp (.and (ra .I 0) (.and (ra .I 1) (eqB (rb .lab 0) (rb .lab 1) m))) (eqa 0 1)))

/-- The zero label word occurs in `I`. -/
def axIzero : Fm voc := .ex (.and (ra .I 0) (zeroB (rb .lab 0) m))

/-- Every nonmaximal label word in `I` has a successor in `I`. -/
def axIsucc : Fm voc :=
  .all (.imp (.and (ra .I 0) (.neg (oneB (rb .lab 0) m)))
    (.ex (.and (ra .I 1) (succB (rb .lab 0) (rb .lab 1) m))))

/-- A root of depth zero. -/
def axRoot : Fm voc := .ex (.and (ra .Tn 0) (zeroB (rb .dep 0) (m + 1)))

/-- A child with polarity `b` at the next depth. -/
def child (b : Bool) : Fm voc :=
  .ex (.and (ra .Ch 1) (.and (ra .Tn 1) (.and (if b then ra .Pc 1 else .neg (ra .Pc 1))
    (succB (rb .dep 0) (rb .dep 1) (m + 1)))))

/-- Every node of depth below `2^m` has two children of opposite polarity. -/
def axChildren : Fm voc :=
  .all (.imp (.and (ra .Tn 0) (.neg (ra (.dep m) 0))) (.and (child m false) (child m true)))

/-- Every node has at most one parent. -/
def axParent : Fm voc := .all (.all (.all (.imp (.and (rs .Ch 1) (rs .Ch 2)) (eqa 1 2))))

/-- The leaves are the nodes of depth `2^m`. -/
def axLeaf : Fm voc :=
  .all (.iff (ra .Leaf 0) (.and (ra .Tn 0) (.and (ra (.dep m) 0) (zeroB (rb .dep 0) m))))

/-- The reading `V_D^{Rd}(x₀, x₁) = ∃p (I(p) ∧ Rd ∧ D(x₀, x₁) = labels(p))`. -/
def vread (c : ℕ) (Rd : Fm voc) : Fm voc :=
  .ex (.and (ra .I 2) (.and Rd (eqB (fun j => ra (.adr c j) 1) (rb .lab 2) m)))

/-- The swapped reading `sV_{sD}^{Rd}(x₀, x₁)`. -/
def vreadS (c : ℕ) (Rd : Fm voc) : Fm voc :=
  .swp (.ex (.and (ra .I 2) (.and Rd (eqB (fun j => rs (.adr c j) 1) (rb .lab 2) m))))

/-- The inequality witness: the two readings at the address `adr c ·(x₀, x₁)` differ. -/
def neq (c : ℕ) (Ra Rb : Fm voc) : Fm voc := .xor (vread m c Ra) (vreadS m c Rb)

/-- The bit `B(x₀, x₂)`. -/
def rdB : Fm voc := ra .B 2

/-- The bit `B⁺(x₀, x₂)` of the incremented word. -/
def rdBp : Fm voc :=
  .xor (ra .B 2) (.all (.imp (.and (ra .I 3) (ltB (rb .lab 3) (rb .lab 2) m)) (ra .B 3)))

/-- Different leaves have different words. -/
def axWords : Fm voc :=
  .all (.all (.imp (.and (ra .Leaf 0) (.and (ra .Leaf 1) (.neg (eqa 0 1)))) (neq m 0 rdB rdB)))

/-- `H ⊆ D × Leaf`. -/
def axHdom (H : Sym) : Fm voc := .all (.all (.imp (ra H 1) (.and (ra .D 0) (ra .Leaf 1))))

/-- `H` is functional. -/
def axHfun (H : Sym) : Fm voc := .all (.all (.all (.imp (.and (ra H 1) (ra H 2)) (eqa 1 2))))

/-- Pairs outside `H` have different words (read by `Rb` on the leaf). -/
def axHwit (H : Sym) (c : ℕ) (Rb : Fm voc) : Fm voc :=
  .all (.all (.imp (.and (ra .D 0) (.and (ra .Leaf 1) (.neg (ra H 1)))) (neq m c rdB Rb)))

/-- All bits of the word of `x₀` are `b`. -/
def allB (b : Bool) : Fm voc := .all (.imp (ra .I 1) (if b then ra .B 1 else .neg (ra .B 1)))

/-- The block of the zero word has two elements. -/
def axZero : Fm voc := .all (.imp (.and (ra .Leaf 0) (allB false)) (two 1 (.srel .H0)))

/-- At a nonmaximal word the next block is the square of the block. -/
def axSquare : Fm voc :=
  .all (.imp (.and (ra .Leaf 0) (.neg (allB true)))
    (.conj (prod 1 (.srel .H1) (.srel .H0) (.srel .H0) (.pr 0 0 3) (.pr 0 1 4))))

/-- `Dl` is the block of the all-one word. -/
def axLast : Fm voc := .all (.iff (ra .Dl 0) (.and (ra .D 0) (allB true)))

/-- The system of Lemma `alg:lem:large`. -/
def largeSys : List (Fm voc) :=
  [axIuniq m, axIzero m, axIsucc m, axRoot m, axChildren m, axParent, axLeaf m, axWords m,
   axHdom .H0, axHfun .H0, axHwit m .H0 1 rdB, axHdom .H1, axHfun .H1, axHwit m .H1 2 (rdBp m),
   axZero, axSquare, axLast] ++ prod (σ := voc) 0 (.rel .A) (.rel .Dl) (.rel .Dl) (.pr 1 0 2) (.pr 1 1 3)

end Defs

/-! ### Semantics of the formulas -/

section Sem

open Classical

variable {α : Type} (J : LInterp voc α)

/-- The bits `K j (p)`. -/
noncomputable def bitsOf (K : ℕ → Sym) (p : α) : ℕ → Bool := fun j => decide (J (K j) [p])

/-- The bits `K j (xᵢ)` in the context `l`. -/
noncomputable def bitsAt (K : ℕ → Sym) (l : List α) (i : ℕ) : ℕ → Bool :=
  fun j => decide (∃ a, l[i]? = some a ∧ J (K j) [a])

@[simp] theorem bitsAt_zero (K : ℕ → Sym) (p : α) (l : List α) :
    bitsAt J K (p :: l) 0 = bitsOf J K p := by
  funext j; simp [bitsAt, bitsOf]

@[simp] theorem bitsAt_succ (K : ℕ → Sym) (p : α) (l : List α) (i : ℕ) :
    bitsAt J K (p :: l) (i + 1) = bitsAt J K l i := by
  funext j; simp [bitsAt]

@[simp] theorem bitsOf_eq_true {K : ℕ → Sym} {p : α} {j : ℕ} :
    bitsOf J K p j = true ↔ J (K j) [p] := by
  simp [bitsOf]

@[simp] theorem lab_ar (j : ℕ) : (Sym.lab j).ar = 1 := rfl
@[simp] theorem dep_ar (j : ℕ) : (Sym.dep j).ar = 1 := rfl

theorem holds_rb {K : ℕ → Sym} (hK : ∀ j, (K j).ar = 1) {i j : ℕ} {l : List α} :
    (rb K i j).Holds J l ↔ bitsAt J K l i j = true := by
  simp [rb, holds_ra1 (hK j), bitsAt]

variable {J}

@[simp] theorem holds_eqB_rb {K K' : ℕ → Sym} (hK : ∀ j, (K j).ar = 1) (hK' : ∀ j, (K' j).ar = 1)
    {i i' n : ℕ} {l : List α} :
    (eqB (rb K i) (rb K' i') n).Holds J l ↔ bval (bitsAt J K l i) n = bval (bitsAt J K' l i') n :=
  holds_eqB (fun _ => holds_rb J hK) (fun _ => holds_rb J hK') n

@[simp] theorem holds_ltB_rb {K K' : ℕ → Sym} (hK : ∀ j, (K j).ar = 1) (hK' : ∀ j, (K' j).ar = 1)
    {i i' n : ℕ} {l : List α} :
    (ltB (rb K i) (rb K' i') n).Holds J l ↔ bval (bitsAt J K l i) n < bval (bitsAt J K' l i') n :=
  holds_ltB (fun _ => holds_rb J hK) (fun _ => holds_rb J hK') n

@[simp] theorem holds_succB_rb {K K' : ℕ → Sym} (hK : ∀ j, (K j).ar = 1)
    (hK' : ∀ j, (K' j).ar = 1) {i i' n : ℕ} {l : List α} :
    (succB (rb K i) (rb K' i') n).Holds J l ↔
      bval (bitsAt J K' l i') n = bval (bitsAt J K l i) n + 1 :=
  holds_succB (fun _ => holds_rb J hK) (fun _ => holds_rb J hK') n

@[simp] theorem holds_zeroB_rb {K : ℕ → Sym} (hK : ∀ j, (K j).ar = 1) {i n : ℕ} {l : List α} :
    (zeroB (rb K i) n).Holds J l ↔ bval (bitsAt J K l i) n = 0 :=
  holds_zeroB (fun _ => holds_rb J hK) n

@[simp] theorem holds_oneB_rb {K : ℕ → Sym} (hK : ∀ j, (K j).ar = 1) {i n : ℕ} {l : List α} :
    (oneB (rb K i) n).Holds J l ↔ bval (bitsAt J K l i) n + 1 = 2 ^ n :=
  holds_oneB (fun _ => holds_rb J hK) n

/-- Atoms of unary symbols. -/
@[simp] theorem holds_ra_un {s : Sym} (hs : s.ar = 1) {i : ℕ} {l : List α} :
    (ra s i).Holds J l ↔ ∃ a, l[i]? = some a ∧ J s [a] := holds_ra1 hs

/-- Atoms of binary symbols. -/
@[simp] theorem holds_ra_bin {s : Sym} (hs : s.ar = 2) {i : ℕ} {x : α} {l : List α} :
    (ra s i).Holds J (x :: l) ↔ ∃ a, (x :: l)[i]? = some a ∧ J s [x, a] := holds_ra2 hs

/-- Converse atoms of binary symbols. -/
@[simp] theorem holds_rs_bin {s : Sym} (hs : s.ar = 2) {i : ℕ} {x : α} {l : List α} :
    (rs s i).Holds J (x :: l) ↔ ∃ a, (x :: l)[i]? = some a ∧ J s [a, x] := holds_rs2 hs

@[simp] theorem holds_eqa' {a i : ℕ} {l : List α} (ha : a < l.length) :
    (eqa a i).Holds J l ↔ l[i]? = l[a]? := holds_eqa ha

end Sem

end AlgLower

end OpenProblems
