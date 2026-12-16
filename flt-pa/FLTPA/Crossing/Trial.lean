module

public import FLTPA.Crossing.Digits

/-!
# Four-table contraction in a model of PA

A single index runs through the two wires of each size. Tables and lists
are given by functions with arithmetic graphs. The external functions are
only a presentation of internal data. No enumeration of the elements of
a nonstandard interval by standard naturals is involved.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

structure Quad (V : Type*) where
  x₁ : V
  x₂ : V
  x₃ : V
  x₄ : V

def Inside (k : V) (x : Quad V) : Prop :=
  x.x₁ < Exp.exp k ∧ x.x₂ < Exp.exp k ∧ x.x₃ < Exp.exp k ∧ x.x₄ < Exp.exp k

noncomputable def target (x : Quad V) : Signed V := by
  classical
  exact if x.x₁ = x.x₃ ∧ x.x₂ = x.x₄ then 1 else 0

/-- Row, exposed coordinate, first hidden wire, second hidden wire. -/
abbrev Local (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] :=
  V → V → V → V → Signed V

def Regular (t : Local V) : Prop :=
  ∀ ⦃r x i j : V → V⦄, Numeric r → Numeric x → Numeric i → Numeric j →
    Integral (fun s ↦ t (r s) (x s) (i s) (j s))

def BoundedAt (t : Local V) (r k u v : V) (B : Signed V) : Prop :=
  ∀ x < Exp.exp k, ∀ i < Exp.exp u, ∀ j < Exp.exp v, |t r x i j| ≤ B

/-- A list of local images with a common denominator. For shift `L` the
dyadic exponent of row `r` is the integer `p r - L`. -/
structure Trial (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  n : V
  u : V → V
  v : V → V
  p : V → V
  t₁ : Local V
  t₂ : Local V
  t₃ : Local V
  t₄ : Local V
  hu : Numeric u
  hv : Numeric v
  hp : Numeric p
  ht₁ : Regular t₁
  ht₂ : Regular t₂
  ht₃ : Regular t₃
  ht₄ : Regular t₄

namespace Trial

variable (s : Trial V)

def Fits (k : V) : Prop := ∀ r < s.n, s.u r + s.v r ≤ k

def Bounded (k : V) (B : Signed V) : Prop :=
  ∀ r < s.n, BoundedAt s.t₁ r k (s.u r) (s.v r) B ∧
    BoundedAt s.t₂ r k (s.u r) (s.v r) B ∧
    BoundedAt s.t₃ r k (s.u r) (s.v r) B ∧ BoundedAt s.t₄ r k (s.u r) (s.v r) B

noncomputable def wires (r : V) : V :=
  (Exp.exp (s.u r) * Exp.exp (s.u r)) * (Exp.exp (s.v r) * Exp.exp (s.v r))

lemma wires_eq (r : V) : s.wires r = Exp.exp (2*(s.u r + s.v r)) := by
  unfold wires
  rw [← exp_add, ← exp_add, ← exp_add]
  congr 1
  ring

noncomputable def split (r w : V) : Quad V :=
  let U := Exp.exp (s.u r)
  let W := Exp.exp (s.v r)
  ⟨w/(W*W)/U, w/(W*W)%U, w%(W*W)/W, w%(W*W)%W⟩

lemma split_inside {r w : V} (hw : w < s.wires r) :
    (s.split r w).x₁ < Exp.exp (s.u r) ∧ (s.split r w).x₂ < Exp.exp (s.u r) ∧
    (s.split r w).x₃ < Exp.exp (s.v r) ∧ (s.split r w).x₄ < Exp.exp (s.v r) := by
  unfold wires at hw
  exact ⟨div_lt_of_lt_mul (div_lt_of_lt_mul hw), mod_lt _ (exp_pos _),
    div_lt_of_lt_mul (mod_lt _ (mul_pos (exp_pos _) (exp_pos _))), mod_lt _ (exp_pos _)⟩

/-- The order of the four wire pairs is `(i,β), (i,α), (j,α), (j,β)`. -/
noncomputable def entry (x : Quad V) (r w : V) : Signed V :=
  let q := s.split r w
  (s.t₁ r x.x₁ q.x₁ q.x₄ * s.t₂ r x.x₂ q.x₁ q.x₃) *
  (s.t₃ r x.x₃ q.x₂ q.x₃ * s.t₄ r x.x₄ q.x₂ q.x₄)

noncomputable def contract (x : Quad V) (r : V) : Signed V :=
  zsum (s.wires r) (s.entry x r)

noncomputable def value (x : Quad V) : Signed V :=
  zsum s.n (fun r ↦ scale (s.p r) * s.contract x r)

lemma entry_integral (x : Quad V) {r w : V → V} (hr : Numeric r) (hw : Numeric w) :
    Integral (fun i ↦ s.entry x (r i) (w i)) := by
  have hu := (s.hu.compose hr).exp
  have hv := (s.hv.compose hr).exp
  have hw' := hv.mul hv
  have hi := (hw.div hw').div hu
  have hj := (hw.div hw').mod hu
  have ha := (hw.mod hw').div hv
  have hb := (hw.mod hw').mod hv
  exact ((s.ht₁ hr (.const x.x₁) hi hb).mul (s.ht₂ hr (.const x.x₂) hi ha)).mul
    ((s.ht₃ hr (.const x.x₃) hj ha).mul (s.ht₄ hr (.const x.x₄) hj hb))

lemma entry_row (x : Quad V) (r : V) : Integral (s.entry x r) :=
  s.entry_integral x (.const r) .id

lemma contract_integral (x : Quad V) : Integral (s.contract x) := by
  have hh : Integral₂ (s.entry x) := s.entry_integral x Numeric.id.fst Numeric.id.snd
  exact hh.zsum_family ((s.hu.exp.mul s.hu.exp).mul (s.hv.exp.mul s.hv.exp))

lemma terms_integral (x : Quad V) : Integral (fun r ↦ scale (s.p r) * s.contract x r) :=
  (scale_internal s.hp).mul (s.contract_integral x)

variable {s : Trial V}

lemma entry_abs {k r w : V} {x : Quad V} (ht : s.Bounded k 1)
    (hx : Inside k x) (hr : r < s.n) (hw : w < s.wires r) : |s.entry x r w| ≤ 1 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ht r hr
  obtain ⟨hi,hj,ha,hb⟩ := s.split_inside hw
  obtain ⟨hx₁,hx₂,hx₃,hx₄⟩ := hx
  have pair {a b : Signed V} (h : |a| ≤ 1) (g : |b| ≤ 1) : |a*b| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul h g (abs_nonneg _) zero_le_one
  exact pair (pair (h₁ _ hx₁ _ hi _ hb) (h₂ _ hx₂ _ hi _ ha))
    (pair (h₃ _ hx₃ _ hj _ ha) (h₄ _ hx₄ _ hj _ hb))

lemma contract_abs {k r : V} {x : Quad V} (hf : s.Fits k) (ht : s.Bounded k 1)
    (hx : Inside k x) (hr : r < s.n) : |s.contract x r| ≤ scale (2*k) := by
  have hh := abs_zsum_le (s.entry_row x r) (n := s.wires r)
    (fun _ hw ↦ entry_abs ht hx hr hw)
  rw [mul_one] at hh
  apply hh.trans
  rw [wires_eq]
  exact scale_mono (Arithmetic.mul_le_mul_left (hf r hr))

/-- Clear all dyadic denominators in the simultaneous real and modular
error test. The integer witness may depend on the input. -/
def Close (s : Trial V) (k L P : V) : Prop :=
  ∀ x, Inside k x → ∃ z : Signed V,
    |scale L * target x - s.value x - scale (L+P) * z| * scale P ≤ scale L

end Trial

/-- The ternary test with the prescribed half-open exponent window. -/
def F (A D k : V) : Prop :=
  ∃ s : Trial V, s.n ≤ Exp.exp (k/D) ∧ s.Fits k ∧ s.Bounded k 1 ∧
    (∀ r < s.n, s.p r < (A+4)*k + A*k) ∧ s.Close k ((A+4)*k) (A*k)

/-- The integer test with common bounds on entries and absolute exponents. -/
def G (A D C k : V) : Prop :=
  ∃ s : Trial V, s.n ≤ Exp.exp (k/D) ∧ s.Fits k ∧ s.Bounded k (scale (C*k)) ∧
    (∀ r < s.n, s.p r ≤ C*k + C*k) ∧ s.Close k (C*k) (A*k)

end FLTPA.Crossing
