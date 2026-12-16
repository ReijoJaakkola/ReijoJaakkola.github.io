module

public import FLTPA.Crossing.ValueFormula

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing.Arith

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def indicator (x y z t : V) : V := by
  classical
  exact if x = z ∧ y = t then 1 else 0

def indicatorDef : ArithmeticSemisentence 5 :=
  “e x y z t. (x = z ∧ y = t ∧ e = 1) ∨ (¬(x = z ∧ y = t) ∧ e = 0)”

@[simp] lemma eval_indicatorDef {e x y z t : V} :
    indicatorDef.Evalb ![e,x,y,z,t] ↔ e = indicator x y z t := by
  by_cases h : x = z ∧ y = t
  · simp [indicatorDef, indicator, h]
  · simp [indicatorDef, indicator, h, ← and_assoc]
    exact fun _ ↦ not_and_or.mp h

@[simp] lemma inc_indicator (x y z t : V) : inc (indicator x y z t) = target ⟨x,y,z,t⟩ := by
  unfold indicator target
  split <;> simp_all

/-- Two inequalities over the original nonnegative domain. -/
def errorDef : ArithmeticSemisentence 8 :=
  “a b e l s w p q.
    (l*e + b + w*q)*s ≤ l + (a + w*p)*s ∧ (a + w*p)*s ≤ l + (l*e + b + w*q)*s”

lemma eval_errorDef {a b e l s w p q : V} :
    errorDef.Evalb ![a,b,e,l,s,w,p,q] ↔
      |inc l * inc e - (inc a - inc b) - inc w * (inc p - inc q)| * inc s ≤ inc l := by
  simp [errorDef]
  rw [← abs_of_nonneg (inc_nonneg s), ← abs_mul, abs_le]
  constructor
  · rintro ⟨h₁,h₂⟩
    have hh₁ := inc_le.mpr h₁
    have hh₂ := inc_le.mpr h₂
    simp only [map_add, map_mul] at hh₁ hh₂
    constructor <;> linarith only [hh₁,hh₂]
  · rintro ⟨h₁,h₂⟩
    constructor <;> apply inc_le.mp <;> simp only [map_add, map_mul] <;> linarith only [h₁,h₂]

def pointDef : ArithmeticSemisentence 7 :=
  “c x y z t l s. ∃ e u v w a b, !indicatorDef e x y z t ∧
    !expDef.val u l ∧ !expDef.val v s ∧ !expDef.val w (l+s) ∧
    !valueDef a b c x y z t ∧ ∃ p q, !errorDef a b e u v w p q”

@[simp] lemma eval_pointDef {c x y z t L P : V} :
    pointDef.Evalb ![c,x,y,z,t,L,P] ↔ ∃ z' : Signed V,
      |scale L * target ⟨x,y,z,t⟩ - (Code.decode c).value ⟨x,y,z,t⟩ -
        scale (L+P) * z'| * scale P ≤ scale L := by
  simp [pointDef, compose_vector, exp_defined_deltaZero.iff, eval_errorDef, scale]
  constructor
  · rintro ⟨a,b,he,p,q,h⟩
    exact ⟨inc p - inc q, by rw [he] at h; exact h⟩
  · rintro ⟨z', hz⟩
    obtain ⟨a,b,he⟩ := exists_diff ((Code.decode c).value ⟨x,y,z,t⟩)
    obtain ⟨p,q,rfl⟩ := exists_diff z'
    exact ⟨a,b,he.symm,p,q,by rw [← he]; exact hz⟩

def closeDef : ArithmeticSemisentence 4 :=
  “c k l s. ∃ m, !expDef.val m k ∧
    ∀ x < m, ∀ y < m, ∀ z < m, ∀ t < m, !pointDef c x y z t l s”

@[simp] lemma eval_closeDef {c k L P : V} :
    closeDef.Evalb ![c,k,L,P] ↔ (Code.decode c).Close k L P := by
  simp [closeDef, compose_vector, exp_defined_deltaZero.iff]
  constructor
  · intro h
    rintro ⟨x,y,z,t⟩ ⟨hx,hy,hz,ht⟩
    exact h x hx y hy z hz t ht
  · intro h x hx y hy z hz t ht
    exact h ⟨x,y,z,t⟩ ⟨hx,hy,hz,ht⟩

end FLTPA.Crossing.Arith
