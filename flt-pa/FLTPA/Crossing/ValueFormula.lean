module

public import FLTPA.Crossing.ReadFormula
public import FLTPA.Internal.SumFormula

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing.Arith

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def entryDef : ArithmeticSemisentence 9 :=
  “p q w r c x y z t. ∃ i j a b h l m n o,
    !wiresDef i j a b w r c ∧ !pi₂Def.val h c ∧ !fields l m n o h ∧
    ∃ d e f g, !wordDef d l r x i b ∧ !wordDef e m r y i a ∧
      !wordDef f n r z j a ∧ !wordDef g o r t j b ∧
      ∃ u v s, !productDef u d e ∧ !productDef v f g ∧ !productDef s u v ∧ !diffDef p q s”

@[simp] lemma eval_entryDef {p q w r c x y z t : V} :
    entryDef.Evalb ![p,q,w,r,c,x,y,z,t] ↔
      inc p - inc q = (Code.decode c).entry ⟨x,y,z,t⟩ r w := by
  simp [entryDef, compose_vector, pi₂_defined.iff]
  rfl

def contractDef : ArithmeticSemisentence 9 := zsumDef (k := 6) entryDef

@[simp] lemma eval_contractDef {p q n r c x y z t : V} :
    contractDef.Evalb ![p,q,n,r,c,x,y,z,t] ↔
      inc p - inc q = zsum n ((Code.decode c).entry ⟨x,y,z,t⟩ r) :=
  eval_zsumDef (v := ![r,c,x,y,z,t]) (R := entryDef)
    ((Code.decode c).entry_row ⟨x,y,z,t⟩ r) (fun _ _ _ ↦ eval_entryDef) p q n

/-- Multiply an arbitrary signed value by a natural scalar. -/
def scalarDef : ArithmeticSemisentence 5 :=
  “p q s a b. p + s*b = q + s*a”

@[simp] lemma eval_scalarDef {p q s a b : V} :
    scalarDef.Evalb ![p,q,s,a,b] ↔ inc p - inc q = inc s * (inc a - inc b) := by
  simp [scalarDef]
  rw [← inc_inj (V := V), map_add, map_add, map_mul, map_mul]
  constructor <;> intro he <;> linarith only [he]

def termDef : ArithmeticSemisentence 8 :=
  “p q r c x y z t. ∃ i j s, !sizes i j s c r ∧
    ∃ a b, !contractDef a b ((i*i)*(j*j)) r c x y z t ∧ !scalarDef p q s a b”

@[simp] lemma eval_termDef {p q r c x y z t : V} :
    termDef.Evalb ![p,q,r,c,x,y,z,t] ↔ inc p - inc q =
      scale ((Code.decode c).p r) * (Code.decode c).contract ⟨x,y,z,t⟩ r := by
  simp [termDef, compose_vector, scale, Trial.contract, Trial.wires]
  constructor
  · rintro ⟨a,b,he,h⟩
    rw [he] at h
    exact h
  · intro h
    obtain ⟨a,b,he⟩ := exists_diff ((Code.decode c).contract ⟨x,y,z,t⟩ r)
    refine ⟨a,b,he.symm,?_⟩
    rw [← he]
    exact h

def listDef : ArithmeticSemisentence 8 := zsumDef (k := 5) termDef

@[simp] lemma eval_listDef {p q n c x y z t : V} :
    listDef.Evalb ![p,q,n,c,x,y,z,t] ↔ inc p - inc q =
      zsum n (fun r ↦ scale ((Code.decode c).p r) * (Code.decode c).contract ⟨x,y,z,t⟩ r) :=
  eval_zsumDef (v := ![c,x,y,z,t]) (R := termDef)
    ((Code.decode c).terms_integral ⟨x,y,z,t⟩) (fun _ _ _ ↦ eval_termDef) p q n

/-- This formula uses only first-order arithmetic, with the input
length taken from the code. -/
def valueDef : ArithmeticSemisentence 7 :=
  “p q c x y z t. ∃ n, !lengthDef n c ∧ !listDef p q n c x y z t”

@[simp] lemma eval_valueDef {p q c x y z t : V} :
    valueDef.Evalb ![p,q,c,x,y,z,t] ↔ inc p - inc q =
      (Code.decode c).value ⟨x,y,z,t⟩ := by
  simp [valueDef, compose_vector, Trial.value]

end FLTPA.Crossing.Arith
