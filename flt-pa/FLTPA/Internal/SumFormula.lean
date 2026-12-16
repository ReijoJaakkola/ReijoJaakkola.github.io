module

public import FLTPA.Internal.SignedSum

/-!
# A uniform arithmetic formula for an internal signed sum

A signed output is represented by any two elements whose difference is
the result. This convention permits composition without canonicalizing
the representation at each arithmetic operation.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Internal

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma sum_of_codes {s t n : V} {f : V → Signed V} (hf : Integral f)
    (h : ∀ i < n, inc (znth s i) - inc (znth t i) = f i) :
    inc (prefixSum n s) - inc (prefixSum n t) = zsum n f := by
  have hp (a : V) : Numeric (fun i ↦ prefixSum i a) := by definability
  have hh := (Integral.embed (hp s)).sub (Integral.embed (hp t))
  refine initial_induction n (hh.eq hf.prefixes) ?_ ?_
  · simp
  · intro i hi ih
    rw [prefixSum_succ, prefixSum_succ, map_add, map_add, zsum_succ hf]
    linarith only [ih,h i hi]

lemma zsum_iff_tables {a b n : V} {f : V → Signed V} (hf : Integral f) :
    inc a - inc b = zsum n f ↔ ∃ s t : V,
      a + prefixSum n t = b + prefixSum n s ∧
      ∀ i < n, inc (znth s i) - inc (znth t i) = f i := by
  constructor
  · intro he
    refine ⟨table n (fun i ↦ pos (f i)), table n (fun i ↦ pos (-f i)), ?_, ?_⟩
    · unfold zsum sum at he
      apply inc_injective
      rw [map_add, map_add]
      linarith only [he]
    · intro i hi
      rw [table_spec hf.plus _ _ hi, table_spec hf.minus _ _ hi, parts]
  · rintro ⟨s,t,he,h⟩
    rw [← sum_of_codes hf h]
    have hh := congrArg inc he
    rw [map_add, map_add] at hh
    linarith only [hh]

def zsumDef {k : ℕ} (R : ArithmeticSemisentence (k+3)) : ArithmeticSemisentence (k+3) :=
  “a b n. ∃ s t p q,
    !prefixBlueprint.resultDef.val p n s ∧ !prefixBlueprint.resultDef.val q n t ∧
    a + q = b + p ∧ ∀ i < n, ∃ u v,
    !znthDef.val u s i ∧ !znthDef.val v t i ∧ !R u v i ⋯”

lemma eval_zsumDef {k : ℕ} {R : ArithmeticSemisentence (k+3)} {v : Fin k → V}
    {f : V → Signed V} (hf : Integral f)
    (he : ∀ p q i : V, R.Evalb (p :> q :> i :> v) ↔ inc p - inc q = f i) (a b n : V) :
    (zsumDef R).Evalb (a :> b :> n :> v) ↔ inc a - inc b = zsum n f := by
  rw [zsum_iff_tables hf]
  simp [zsumDef, prefixSum_defined.iff, znth_defined.iff]
  apply exists_congr; intro s
  apply exists_congr; intro t
  apply and_congr_right; intro _
  apply forall_congr'; intro i
  apply forall_congr'; intro _
  rw [← he]
  unfold Semiformula.Evalb
  apply iff_of_eq
  congr 2
  funext j
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j) j) j <;> rfl

end FLTPA.Internal
