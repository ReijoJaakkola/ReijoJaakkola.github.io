module

public import FLTPA.Crossing.ErrorFormula

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing.Arith

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def smallDef : ArithmeticSemisentence 2 :=
  “z b. ∃ p q, !pi₁Def.val p z ∧ !pi₂Def.val q z ∧ p ≤ q+b ∧ q ≤ p+b”

@[simp] lemma eval_smallDef {z b : V} :
    smallDef.Evalb ![z,b] ↔ |asInt z| ≤ inc b := by
  simp [smallDef, pi₁_defined.iff, pi₂_defined.iff, asInt, abs_le]
  constructor
  · rintro ⟨h₁,h₂⟩
    have hh₁ := inc_le.mpr h₁
    have hh₂ := inc_le.mpr h₂
    simp only [map_add] at hh₁ hh₂
    constructor <;> linarith only [hh₁,hh₂]
  · rintro ⟨h₁,h₂⟩
    constructor <;> apply inc_le.mp <;> rw [map_add] <;> linarith only [h₁,h₂]

def tableDef : ArithmeticSemisentence 6 :=
  “a r k u v b. ∃ m n l h, !expDef.val m k ∧ !expDef.val n u ∧
    !expDef.val l v ∧ !expDef.val h b ∧
    ∀ x < m, ∀ i < n, ∀ j < l, ∃ z, !wordDef z a r x i j ∧ !smallDef z h”

@[simp] lemma eval_tableDef {a r k u v b : V} :
    tableDef.Evalb ![a,r,k,u,v,b] ↔ BoundedAt (Code.read a) r k u v (scale b) := by
  simp [tableDef, compose_vector, exp_defined_deltaZero.iff]
  rfl

def boundDef : ArithmeticSemisentence 4 :=
  “c n k b. ∃ h d e f g, !pi₂Def.val h c ∧ !fields d e f g h ∧
    ∀ r < n, ∃ u v p, !rowDef u v p c r ∧
      !tableDef d r k u v b ∧ !tableDef e r k u v b ∧
      !tableDef f r k u v b ∧ !tableDef g r k u v b”

@[simp] lemma eval_boundDef {c k b : V} :
    boundDef.Evalb ![c,(Code.decode c).n,k,b] ↔ (Code.decode c).Bounded k (scale b) := by
  simp [boundDef, compose_vector, pi₂_defined.iff]
  rfl

def shapeDef : ArithmeticSemisentence 5 :=
  “c n k d w. ∃ m l, !divDef.val m k d ∧ !expDef.val l m ∧ n ≤ l ∧
    ∀ r < n, ∃ u v p, !rowDef u v p c r ∧ u+v ≤ k ∧ p < w”

@[simp] lemma eval_shapeDef {c k D w : V} :
    shapeDef.Evalb ![c,(Code.decode c).n,k,D,w] ↔
    (Code.decode c).n ≤ Exp.exp (k/D) ∧ (Code.decode c).Fits k ∧
      ∀ r < (Code.decode c).n, (Code.decode c).p r < w := by
  simp [shapeDef, compose_vector, div_defined.iff, exp_defined_deltaZero.iff,
    Trial.Fits, forall_and]

def codedDef : ArithmeticSemisentence 6 :=
  “k d l p b w. ∃ c n, !lengthDef n c ∧ !shapeDef c n k d w ∧
    !boundDef c n k b ∧ !closeDef c k l p”

@[simp] theorem eval_codedDef {k D L P b w : V} :
    codedDef.Evalb ![k,D,L,P,b,w] ↔ Coded k D L P b w := by
  simp [codedDef, compose_vector, Coded, Passes]
  apply exists_congr
  intro c
  tauto

/-- The arithmetic formulas for the two tests in §6.2. -/
def ternary : ArithmeticSemisentence 3 :=
  “a d k. !codedDef k d ((a+4)*k) (a*k) 0 ((a+4)*k+a*k)”

def integer : ArithmeticSemisentence 4 :=
  “a d c k. !codedDef k d (c*k) (a*k) (c*k) (c*k+c*k+1)”

@[simp] theorem eval_ternary {A D k : V} :
    ternary.Evalb ![A,D,k] ↔ F A D k := by
  simp [ternary, compose_vector, F_iff_coded]

@[simp] theorem eval_integer {A D C k : V} :
    integer.Evalb ![A,D,C,k] ↔ G A D C k := by
  simp [integer, compose_vector, G_iff_coded]

end FLTPA.Crossing.Arith
