module

public import FLTPA.Internal.Sum
public import FLTPA.Signed

/-!
# Definability of integer-valued arithmetic functions

The positive and negative parts have graphs in the original language of PA.
This permits induction on equalities and inequalities of signed values.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Internal

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma Numeric.compose {f g : V → V} (hf : Numeric f) (hg : Numeric g) :
    Numeric (fun i ↦ f (g i)) := by definability

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
lemma Numeric.const (c : V) : Numeric (fun _ : V ↦ c) := by definability

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
lemma Numeric.id : Numeric (fun i : V ↦ i) := by definability

lemma Numeric.add {f g : V → V} (hf : Numeric f) (hg : Numeric g) :
    Numeric (fun i ↦ f i + g i) := by definability

lemma Numeric.mul {f g : V → V} (hf : Numeric f) (hg : Numeric g) :
    Numeric (fun i ↦ f i * g i) := by definability

lemma Numeric.sub {f g : V → V} (hf : Numeric f) (hg : Numeric g) :
    Numeric (fun i ↦ f i - g i) := by definability

lemma Numeric.exp {f : V → V} (hf : Numeric f) :
    Numeric (fun i ↦ Exp.exp (f i)) := by definability

lemma Numeric.div {f g : V → V} (hf : Numeric f) (hg : Numeric g) :
    Numeric (fun i ↦ f i / g i) := by definability

lemma Numeric.mod {f g : V → V} (hf : Numeric f) (hg : Numeric g) :
    Numeric (fun i ↦ f i % g i) := by definability

lemma Numeric.fst {f : V → V} (hf : Numeric f) :
    Numeric (fun i ↦ π₁ (f i)) := by definability

lemma Numeric.snd {f : V → V} (hf : Numeric f) :
    Numeric (fun i ↦ π₂ (f i)) := by definability

lemma Numeric.pair {f g : V → V} (hf : Numeric f) (hg : Numeric g) :
    Numeric (fun i ↦ ⟪f i,g i⟫) := by definability

lemma Numeric.get {f g : V → V} (hf : Numeric f) (hg : Numeric g) :
    Numeric (fun i ↦ znth (f i) (g i)) := by definability

noncomputable def pos (x : Signed V) : V :=
  Classical.choose (of_nonneg (show 0 ≤ max x 0 by simp))

@[simp] lemma inc_pos_part (x : Signed V) : inc (pos x) = max x 0 :=
  (Classical.choose_spec (of_nonneg (show 0 ≤ max x 0 by simp))).symm

lemma parts (x : Signed V) : inc (pos x) - inc (pos (-x)) = x := by
  rw [inc_pos_part, inc_pos_part]
  rcases le_total x 0 with h|h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

lemma pos_diff (a b : V) : pos (inc a - inc b) = a - b := by
  apply inc_injective
  rw [inc_pos_part]
  rcases le_total a b with h | h
  · rw [max_eq_right (sub_nonpos.mpr (inc_le.mpr h)), sub_spec_of_le h, map_zero]
  · rw [max_eq_left (sub_nonneg.mpr (inc_le.mpr h)), sub_eq_iff_eq_add,
        ← map_add, sub_add_self_of_le h]

/-- A signed function is internal when both its parts are numerical. -/
structure Integral (f : V → Signed V) : Prop where
  plus : Numeric (fun i ↦ pos (f i))
  minus : Numeric (fun i ↦ pos (-f i))

variable {f g : V → Signed V}

lemma Integral.of_diff {p q : V → V} (hp : Numeric p) (hq : Numeric q)
    (he : ∀ i, f i = inc (p i) - inc (q i)) : Integral f := by
  constructor
  · simpa only [he, pos_diff] using (show Numeric (fun i ↦ p i - q i) from hp.sub hq)
  · simpa only [he, neg_sub, pos_diff] using (show Numeric (fun i ↦ q i - p i) from hq.sub hp)

lemma Integral.embed {p : V → V} (hp : Numeric p) : Integral (fun i ↦ inc (p i)) :=
  .of_diff hp (.const 0) (by simp)

lemma Integral.const (x : Signed V) : Integral (fun _ : V ↦ x) :=
  ⟨.const _, .const _⟩

lemma Integral.compose (hf : Integral f) {p : V → V} (hp : Numeric p) :
    Integral (fun i ↦ f (p i)) := ⟨hf.plus.compose hp, hf.minus.compose hp⟩

lemma Integral.neg (hf : Integral f) : Integral (fun i ↦ -f i) :=
  ⟨hf.minus, by simpa only [neg_neg] using hf.plus⟩

lemma Integral.add (hf : Integral f) (hg : Integral g) : Integral (fun i ↦ f i + g i) := by
  apply Integral.of_diff (hf.plus.add hg.plus) (hf.minus.add hg.minus)
  intro i
  simp only [map_add]
  calc
    _ = (inc (pos (f i)) - inc (pos (-f i))) +
        (inc (pos (g i)) - inc (pos (-g i))) := by rw [parts, parts]
    _ = _ := by ring

lemma Integral.sub (hf : Integral f) (hg : Integral g) : Integral (fun i ↦ f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma Integral.mul (hf : Integral f) (hg : Integral g) : Integral (fun i ↦ f i * g i) := by
  apply Integral.of_diff ((hf.plus.mul hg.plus).add (hf.minus.mul hg.minus))
    ((hf.plus.mul hg.minus).add (hf.minus.mul hg.plus))
  intro i
  simp only [map_add, map_mul]
  calc
    _ = (inc (pos (f i)) - inc (pos (-f i))) *
        (inc (pos (g i)) - inc (pos (-g i))) := by rw [parts, parts]
    _ = _ := by ring

lemma Integral.eq (hf : Integral f) (hg : Integral g) :
    𝚺ᴬ₁-Predicate (fun i ↦ f i = g i) := by
  have aux {a b : V → V} (ha : Numeric a) (hb : Numeric b) :
      𝚺ᴬ₁-Predicate (fun i ↦ a i = b i) := by definability
  apply (aux (hf.plus.add hg.minus) (hg.plus.add hf.minus)).of_iff
  intro v
  rw [← inc_inj (V := V), map_add, map_add]
  constructor <;> intro h <;> linarith only [h, parts (f v), parts (g v)]

lemma Integral.le (hf : Integral f) (hg : Integral g) :
    𝚺ᴬ₁-Predicate (fun i ↦ f i ≤ g i) := by
  have aux {a b : V → V} (ha : Numeric a) (hb : Numeric b) :
      𝚺ᴬ₁-Predicate (fun i ↦ a i ≤ b i) := by definability
  apply (aux (hf.plus.add hg.minus) (hg.plus.add hf.minus)).of_iff
  intro v
  rw [← inc_le, map_add, map_add]
  constructor <;> intro h <;> linarith only [h, parts (f v), parts (g v)]

abbrev Integral₂ (a : V → V → Signed V) : Prop :=
  Integral (fun w : V ↦ a (π₁ w) (π₂ w))

variable {a : V → V → Signed V}

lemma Integral₂.apply (ha : Integral₂ a) {p q : V → V} (hp : Numeric p) (hq : Numeric q) :
    Integral (fun i ↦ a (p i) (q i)) := by
  have hd : Integral (fun w : V ↦ a (π₁ w) (π₂ w)) := ha
  simpa only [pi₁_pair, pi₂_pair] using hd.compose (hp.pair hq)

lemma Integral₂.left (ha : Integral₂ a) (x : V) : Integral (a x) :=
  ha.apply (.const x) .id

lemma Integral₂.right (ha : Integral₂ a) (y : V) : Integral (fun i ↦ a i y) :=
  ha.apply .id (.const y)

lemma Integral₂.flip (ha : Integral₂ a) : Integral₂ (fun i j ↦ a j i) :=
  ha.apply (Numeric.id.snd) (Numeric.id.fst)

end FLTPA.Internal
