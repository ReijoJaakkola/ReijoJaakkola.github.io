module

public import FLTPA.Crossing.Code

/-!
# Reading a crossing trial by first-order formulas

The dimension and wire formulas use model division. No argument depends
on the widths being standard or on a canonical code for the whole trial.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing.Arith

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma compose_vector {α β : Type*} {n : ℕ} (f : α → β) (a : α) (s : Fin n → α) :
    f ∘ (a :> s) = f a :> f ∘ s := Matrix.comp_vecCons f a s

def fields : ArithmeticSemisentence 5 :=
  “a b c d t. ∃ l r, !pi₁Def.val l t ∧ !pi₂Def.val r t ∧
    !pi₁Def.val a l ∧ !pi₂Def.val b l ∧ !pi₁Def.val c r ∧ !pi₂Def.val d r”

@[simp] lemma eval_fields {a b c d t : V} :
    fields.Evalb ![a,b,c,d,t] ↔ a = π₁ (π₁ t) ∧ b = π₂ (π₁ t) ∧
      c = π₁ (π₂ t) ∧ d = π₂ (π₂ t) := by
  simp [fields, pi₁_defined.iff, pi₂_defined.iff]

def lengthDef : ArithmeticSemisentence 2 :=
  “n c. ∃ l a, !pi₁Def.val l c ∧ !pi₁Def.val a l ∧ !pi₁Def.val n a”

@[simp] lemma eval_lengthDef {n c : V} :
    lengthDef.Evalb ![n,c] ↔ n = (Code.decode c).n := by
  simp [lengthDef, pi₁_defined.iff, Code.decode, Code.unpack]

def rowDef : ArithmeticSemisentence 5 :=
  “u v p c r. ∃ l n a b d, !pi₁Def.val l c ∧ !fields n a b d l ∧
    !znthDef.val u a r ∧ !znthDef.val v b r ∧ !znthDef.val p d r”

@[simp] lemma eval_rowDef {u v p c r : V} :
    rowDef.Evalb ![u,v,p,c,r] ↔ u = (Code.decode c).u r ∧ v = (Code.decode c).v r ∧
      p = (Code.decode c).p r := by
  simp [rowDef, compose_vector, pi₁_defined.iff, znth_defined.iff, Code.decode, Code.unpack]

def sizes : ArithmeticSemisentence 5 :=
  “x y z c r. ∃ u v p, !rowDef u v p c r ∧
    !expDef.val x u ∧ !expDef.val y v ∧ !expDef.val z p”

@[simp] lemma eval_sizes {x y z c r : V} :
    sizes.Evalb ![x,y,z,c,r] ↔ x = Exp.exp ((Code.decode c).u r) ∧
      y = Exp.exp ((Code.decode c).v r) ∧ z = Exp.exp ((Code.decode c).p r) := by
  simp [sizes, compose_vector, exp_defined_deltaZero.iff]

def divModDef : ArithmeticSemisentence 4 :=
  “a b w s. !divDef.val a w s ∧ s*a+b = w”

@[simp] lemma eval_divModDef {a b w s : V} :
    divModDef.Evalb ![a,b,w,s] ↔ a = w/s ∧ b = w%s := by
  simp [divModDef, div_defined.iff]
  rintro rfl
  exact ⟨fun h ↦ add_left_cancel (h.trans (Arithmetic.div_add_mod w s).symm),
    fun h ↦ by rw [h, Arithmetic.div_add_mod]⟩

def wiresDef : ArithmeticSemisentence 7 :=
  “i j a b w r c. ∃ x y z l m, !sizes x y z c r ∧
    !divModDef l m w (y*y) ∧ !divModDef i j l x ∧ !divModDef a b m y”

@[simp] lemma eval_wiresDef {i j a b w r c : V} :
    wiresDef.Evalb ![i,j,a,b,w,r,c] ↔
      i = ((Code.decode c).split r w).x₁ ∧ j = ((Code.decode c).split r w).x₂ ∧
      a = ((Code.decode c).split r w).x₃ ∧ b = ((Code.decode c).split r w).x₄ := by
  simp [wiresDef, compose_vector, Trial.split, and_assoc]

noncomputable def word (t r x i j : V) : V := znth t ⟪r,⟪x,⟪i,j⟫⟫⟫

def wordDef : ArithmeticSemisentence 6 :=
  “z t r x i j. ∃ w, !pair₄Def.val w r x i j ∧ !znthDef.val z t w”

@[simp] lemma eval_wordDef {z t r x i j : V} :
    wordDef.Evalb ![z,t,r,x,i,j] ↔ z = word t r x i j := by
  simp [wordDef, pair₄_defined.iff, znth_defined.iff, word]

noncomputable def asInt (x : V) : Signed V := inc (π₁ x) - inc (π₂ x)

noncomputable def product (x y : V) : V :=
  ⟪π₁ x * π₁ y + π₂ x * π₂ y, π₁ x * π₂ y + π₂ x * π₁ y⟫

@[simp] lemma asInt_product (x y : V) : asInt (product x y) = asInt x * asInt y := by
  simp only [product, asInt, pi₁_pair, pi₂_pair, map_add, map_mul]
  ring

def productDef : ArithmeticSemisentence 3 :=
  “z x y. ∃ a b c d,
    !pi₁Def.val a x ∧ !pi₂Def.val b x ∧ !pi₁Def.val c y ∧ !pi₂Def.val d y ∧
    !pairDef.val z (a*c + b*d) (a*d + b*c)”

@[simp] lemma eval_productDef {z x y : V} :
    productDef.Evalb ![z,x,y] ↔ z = product x y := by
  simp [productDef, pi₁_defined.iff, pi₂_defined.iff, pair_defined.iff, product]

def diffDef : ArithmeticSemisentence 3 :=
  “p q z. ∃ a b, !pi₁Def.val a z ∧ !pi₂Def.val b z ∧ p + b = q + a”

@[simp] lemma eval_diffDef {p q z : V} :
    diffDef.Evalb ![p,q,z] ↔ inc p - inc q = asInt z := by
  simp [diffDef, pi₁_defined.iff, pi₂_defined.iff, asInt]
  rw [← inc_inj (V := V), map_add, map_add]
  constructor <;> intro he <;> linarith only [he]

end FLTPA.Crossing.Arith
