module

public import FLTPA.Pointed
public import FLTPA.HeightFormula

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- Strictly above the entire standard cut, an external predicate. -/
def Nonstandard {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (t : V) : Prop :=
  ∀ n : ℕ, (n : V) < t

lemma nonstandard_iff {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (t : V) :
    Nonstandard t ↔ ¬ ∃ n : ℕ, t = (n : V) := by
  constructor
  · rintro h ⟨n, rfl⟩
    exact (Arithmetic.lt_irrefl _) (h n)
  · intro hn n
    exact lt_of_not_ge (fun h ↦ hn (eq_nat_of_le_nat h))

def NoLargeHeights : Prop :=
  ∀ (V : Type) [Countable V] [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔],
    ∀ t : V, HeightOfSolution t → Nonstandard t → False

def largeHeightConditions (i : ℕ) : ArithmeticSemisentence 1 :=
  “t. !heightOfSolutionDef t ∧ ↑i < t”

@[simp] lemma eval_largeHeightConditions {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {t : V} {i : ℕ} : (largeHeightConditions i).Evalb ![t] ↔
      HeightOfSolution t ∧ (i : V) < t := by
  simp [largeHeightConditions, numeral_eq_natCast]

theorem uniformHeightBound_iff : UniformHeightBound ↔ NoLargeHeights := by
  constructor
  · rintro ⟨b, hb⟩ V _ _ _ t ht ht'
    exact (not_lt_of_ge (hb V t ht)) (ht' b)
  · intro h
    by_contra hn
    unfold UniformHeightBound at hn
    push Not at hn
    have H : Pointed.FiniteRealizations largeHeightConditions := by
      intro n
      obtain ⟨V, s, hPA, t, ht, hnt⟩ := hn n
      refine ⟨V, s, hPA, t, fun i hi ↦ eval_largeHeightConditions.mpr ⟨ht, ?_⟩⟩
      exact lt_of_le_of_lt (by exact_mod_cast hi) hnt
    obtain ⟨V, hc, s, hPA, t, ht⟩ := Pointed.countable_realization _ H
    exact h V t (eval_largeHeightConditions.mp (ht 0)).1
      (fun i ↦ (eval_largeHeightConditions.mp (ht i)).2)

theorem provableHeightBound_iff_noLargeHeights : ProvableHeightBound ↔ NoLargeHeights :=
  provableHeightBound_iff.trans uniformHeightBound_iff

end FLTPA
