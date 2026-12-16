module

public import FLTPA.Induction
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# Signed differences in a model of PA

We construct a discretely ordered ring from the nonnegative semiring. Positive
elements still have representatives in the original model. No well foundedness
of the positive cone is asserted.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def signedBalance (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] : Setoid (V × V) where
  r x y := x.1 + y.2 = y.1 + x.2
  iseqv := by
    refine ⟨fun _ ↦ rfl, fun h ↦ h.symm, ?_⟩
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ h k
    change a + d = c + b at h
    change c + f = e + d at k
    change a + f = e + b
    apply add_right_cancel (b := d)
    calc
      _ = a + d + f := by ring
      _ = c + f + b := by rw [h]; ring
      _ = _ := by rw [k]; ring

/-- A pair of model elements represents the difference of the two coordinates. -/
def Signed (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] := Quotient (signedBalance V)

namespace Signed

def diff (a b : V) : Signed V := Quotient.mk (signedBalance V) (a,b)

lemma diff_eq {a b c d : V} : diff a b = diff c d ↔ a + d = c + b :=
  Quotient.eq (r := signedBalance V)

@[elab_as_elim]
lemma ind {P : Signed V → Prop} (h : ∀ a b, P (diff a b)) : ∀ x, P x :=
  fun x ↦ Quotient.inductionOn x (fun p ↦ h p.1 p.2)

instance : Zero (Signed V) := ⟨diff 0 0⟩
instance : One (Signed V) := ⟨diff 1 0⟩

instance : Neg (Signed V) := ⟨Quotient.map Prod.swap (by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change a + d = c + b at h
  change b + c = d + a
  rw [add_comm b, ← h, add_comm])⟩

instance : Add (Signed V) := ⟨Quotient.map₂
  (fun p q : V × V ↦ (p.1 + q.1, p.2 + q.2)) (by
    rintro ⟨a,b⟩ ⟨c,d⟩ h ⟨e,f⟩ ⟨g,i⟩ k
    change a + d = c + b at h
    change e + i = g + f at k
    change a + e + (d + i) = c + g + (b + f)
    rw [add_add_add_comm, h, k, add_add_add_comm])⟩

def product (p q : V × V) : V × V :=
  (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1)

lemma product_comm (p q : V × V) : product p q = product q p := by
  ext <;> simp [product] <;> ring

lemma product_balance {p p' : V × V} (h : (signedBalance V).r p p') (q : V × V) :
    (signedBalance V).r (product p q) (product p' q) := by
  rcases p with ⟨a, b⟩
  rcases p' with ⟨c, d⟩
  rcases q with ⟨e, f⟩
  change a + d = c + b at h
  change a * e + b * f + (c * f + d * e) = c * e + d * f + (a * f + b * e)
  calc
    _ = (a + d) * e + (c + b) * f := by ring
    _ = (c + b) * e + (a + d) * f := by rw [h]
    _ = _ := by ring

instance : Mul (Signed V) := ⟨Quotient.map₂ product (by
  intro p p' hp q q' hq
  refine (signedBalance V).iseqv.trans (product_balance hp q) ?_
  rw [product_comm p' q, product_comm p' q']
  exact product_balance hq p')⟩

lemma diff_add (a b c d : V) : diff a b + diff c d = diff (a+c) (b+d) := rfl
lemma diff_neg (a b : V) : -diff a b = diff b a := rfl
lemma diff_mul (a b c d : V) :
    diff a b * diff c d = diff (a*c+b*d) (a*d+b*c) := rfl

instance : CommRing (Signed V) := by
  refine CommRing.ofMinimalAxioms ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x y z
    induction x using ind; induction y using ind; induction z using ind
    simp only [diff_add, diff_eq]
    ring
  · intro x
    induction x using ind
    rw [show (0 : Signed V) = diff 0 0 from rfl, diff_add, zero_add, zero_add]
  · intro x
    induction x using ind
    rw [show (0 : Signed V) = diff 0 0 from rfl, diff_neg, diff_add, diff_eq]
    ring
  · intro x y z
    induction x using ind; induction y using ind; induction z using ind
    simp only [diff_mul, diff_eq]
    ring
  · intro x y
    induction x using ind; induction y using ind
    simp only [diff_mul, diff_eq]
    ring
  · intro x
    induction x using ind
    simp [show (1 : Signed V) = diff 1 0 from rfl, diff_mul]
  · intro x y z
    induction x using ind; induction y using ind; induction z using ind
    simp only [diff_mul, diff_add, diff_eq]
    ring

/-- Embedding of the original model. -/
def inc : V →+* Signed V where
  toFun x := diff x 0
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by simp [diff_add]
  map_mul' x y := by simp [diff_mul]

lemma inc_injective : Function.Injective (inc : V → Signed V) := by
  intro a b h
  change diff a 0 = diff b 0 at h
  simpa [diff_eq] using h

@[simp] lemma inc_inj {a b : V} : inc a = inc b ↔ a = b := inc_injective.eq_iff

lemma diff_eq_sub (a b : V) : diff a b = inc a - inc b := by
  change diff a b = diff a 0 - diff b 0
  simp [sub_eq_add_neg, diff_add, diff_neg]

lemma exists_diff (x : Signed V) : ∃ a b : V, x = inc a - inc b := by
  induction x using ind with
  | h a b => exact ⟨a, b, diff_eq_sub a b⟩

lemma cases_sign (x : Signed V) : (∃ n : V, x = inc n) ∨ ∃ n : V, x = -inc n := by
  obtain ⟨a, b, rfl⟩ := exists_diff x
  rcases le_total a b with h | h
  · obtain ⟨n, rfl⟩ := exists_add_of_le h
    exact .inr ⟨n, by rw [map_add]; ring⟩
  · obtain ⟨n, rfl⟩ := exists_add_of_le h
    exact .inl ⟨n, by rw [map_add]; ring⟩

instance : LE (Signed V) := ⟨fun x y ↦ ∃ n : V, y = x + inc n⟩

lemma le_iff {x y : Signed V} : x ≤ y ↔ ∃ n : V, y = x + inc n := Iff.rfl

noncomputable instance : LinearOrder (Signed V) where
  le_refl x := ⟨0, by simp⟩
  le_trans := by
    rintro a b c ⟨n, rfl⟩ ⟨m, rfl⟩
    exact ⟨n + m, by rw [map_add, add_assoc]⟩
  le_antisymm := by
    rintro a b ⟨n, rfl⟩ ⟨m, hm⟩
    have hh : inc (n + m) = (inc 0 : Signed V) := by
      rw [map_add, map_zero]
      exact add_left_cancel (a := a) (by rw [← add_assoc, ← hm, add_zero])
    have hn : n = 0 := (add_eq_zero_iff_of_nonneg (by simp) (by simp)).mp (inc_inj.mp hh) |>.1
    simp [hn]
  le_total a b := by
    rcases cases_sign (b - a) with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact .inl ⟨n, by rw [← hn]; ring⟩
    · exact .inr ⟨n, by rw [← neg_inj, neg_add, ← hn]; ring⟩
  toDecidableLE := Classical.decRel _

instance : IsOrderedAddMonoid (Signed V) where
  add_le_add_left := by
    rintro a b ⟨n, rfl⟩ c
    exact ⟨n, by ring⟩

@[simp] lemma inc_le {a b : V} : inc a ≤ inc b ↔ a ≤ b := by
  constructor
  · rintro ⟨n, hn⟩
    rw [← map_add, inc_inj] at hn
    simp [hn]
  · intro h
    obtain ⟨n, rfl⟩ := exists_add_of_le h
    exact ⟨n, map_add _ _ _⟩

@[simp] lemma inc_lt {a b : V} : inc a < inc b ↔ a < b := by
  rw [← not_le, inc_le, not_le]

@[simp] lemma inc_nonneg (a : V) : 0 ≤ inc a := by
  rw [← map_zero inc, inc_le]
  simp

@[simp] lemma inc_pos {a : V} : 0 < inc a ↔ 0 < a := by
  rw [← map_zero inc, inc_lt]

lemma of_nonneg {x : Signed V} (hx : 0 ≤ x) : ∃ n : V, x = inc n := by
  obtain ⟨n, h⟩ := le_iff.mp hx
  exact ⟨n, by simpa using h⟩

instance : Nontrivial (Signed V) :=
  ⟨⟨inc 0, inc 1, fun h ↦ zero_ne_one (inc_inj.mp h)⟩⟩

instance : ZeroLEOneClass (Signed V) := ⟨by simpa using inc_nonneg (1 : V)⟩

instance : IsStrictOrderedRing (Signed V) := by
  apply IsStrictOrderedRing.of_mul_pos
  intro a b ha hb
  obtain ⟨u, rfl⟩ := of_nonneg ha.le
  obtain ⟨v, rfl⟩ := of_nonneg hb.le
  rw [← map_mul, inc_pos]
  exact mul_pos (inc_pos.mp ha) (inc_pos.mp hb)

lemma one_le_of_pos {x : Signed V} (hx : 0 < x) : 1 ≤ x := by
  obtain ⟨a, rfl⟩ := of_nonneg hx.le
  rw [← map_one inc, inc_le]
  exact pos_iff_one_le.mp (inc_pos.mp hx)

end Signed

end FLTPA
