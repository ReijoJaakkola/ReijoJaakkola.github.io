module

public import FLTPA.HeightCompactness

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- A standard bound provable in PA for one arithmetic formula. -/
def ProvesBound (P : ArithmeticSemisentence 1) : Prop :=
  ∃ b : ℕ, 𝗣𝗔 ⊢ “∀ x, !P x → x ≤ ↑b”

def aboveNumeral (P : ArithmeticSemisentence 1) (n : ℕ) : ArithmeticSemisentence 1 :=
  “x. !P x ∧ ↑n < x”

lemma eval_aboveNumeral {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {P : ArithmeticSemisentence 1} {x : V} {n : ℕ} :
    (aboveNumeral P n).Evalb ![x] ↔ P.Evalb ![x] ∧ (n : V) < x := by
  simp [aboveNumeral, numeral_eq_natCast]

/-- Compactness in §1.1, for an arbitrary arithmetic formula. -/
theorem provesBound_iff (P : ArithmeticSemisentence 1) : ProvesBound P ↔
    ∀ (V : Type) [Countable V] [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      ∀ x : V, P.Evalb ![x] → Nonstandard x → False := by
  constructor
  · rintro ⟨b, hb⟩ V _ _ _ x hx hn
    exact (nonstandard_iff _).mp hn (standard_of_provable_bound P b hb V x hx)
  · intro h
    by_contra hn
    have H : Pointed.FiniteRealizations (aboveNumeral P) := by
      intro n
      by_contra hc
      apply hn
      refine ⟨n, Arithmetic.complete.{0} _ _ (fun V s hp ↦ ?_)⟩
      simp only [models_iff, Semiformula.Realize]
      suffices ∀ x : V, P.Evalb ![x] → x ≤ (n : V) by
        simpa [numeral_eq_natCast] using this
      intro x hx
      apply le_of_not_gt
      intro hh
      refine hc ⟨V, s, hp, x, fun i hi ↦ eval_aboveNumeral.mpr ⟨hx, ?_⟩⟩
      exact lt_of_le_of_lt (by exact_mod_cast hi) hh
    obtain ⟨V, _, _, _, x, hx⟩ := Pointed.countable_realization _ H
    exact h V x (eval_aboveNumeral.mp (hx 0)).1
      (fun i ↦ (eval_aboveNumeral.mp (hx i)).2)

end FLTPA
