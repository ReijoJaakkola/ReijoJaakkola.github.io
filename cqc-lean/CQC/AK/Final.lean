import CQC.AK.Lemma3
import CQC.Theorem1
import CQC.Theorem1Bin

/-!
# The main theorems with Lemma 3 proved

Lemma 3 is proved (`CQC.AK.lemma3`) from four textbook facts that the note uses without proof
(`EntropyBackground`: type-class sizes, rational approximation, Shannon inequalities, conditional
support bound). Here the main theorems are restated with these facts in place of Lemma 3.
-/

namespace CQC

open AK

/-- `Lemma3All` from the background facts. -/
theorem lemma3All_of_background (hbg : EntropyBackground) : Lemma3All := by
  intro α _
  obtain ⟨hTC, h⟩ := hbg
  obtain ⟨hRA, hSh, hCS⟩ := h α
  exact lemma3 hTC hRA hSh hCS

section

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] [Fintype Q] [Fintype Γ]

/-- **Theorem 2, nonhalting direction**, for finite random variables. -/
theorem theorem2_nonhalting_bg (hbg : EntropyBackground) (M : Machine Q Γ) (hM : ¬ M.Halts)
    (X : FinRV (Obs (Sym Q Γ))) : Ineq4 M.ruleSystem X.entropy :=
  theorem2_nonhalting_entropy M hM (lemma3All_of_background hbg _) X

end

/-- **Theorem 1, varying schema**: the reduction is correct. -/
theorem reduce_spec_bg (hbg : EntropyBackground) (c : MCode) :
    (haltsCode c ↔ ¬ bagCont (reduce c)) ∧ (haltsCode c ↔ ¬ setCont (reduce c)) :=
  reduce_spec (lemma3All_of_background hbg) c

/-- **Theorem 1, varying schema**: undecidability. -/
theorem theorem1_undecidable_bg (hbg : EntropyBackground) (hH : ¬ ComputablePred haltsCode)
    (hF : Computable reduce) : ¬ ComputablePred bagCont ∧ ¬ ComputablePred setCont :=
  theorem1_undecidable (lemma3All_of_background hbg) hH hF

/-- **Theorem 1, varying schema**: co-r.e.-completeness. -/
theorem theorem1_bg (hbg : EntropyBackground) (hH : HaltingComplete) (hF : Computable reduce)
    (hREb : REPred fun p => ¬ bagCont p) (hREs : REPred fun p => ¬ setCont p) :
    CoREComplete bagCont ∧ CoREComplete setCont :=
  theorem1 (lemma3All_of_background hbg) hH hF hREb hREs

/-- **Theorem 1, one binary relation**: the reduction is correct. -/
theorem reduceBin_spec_bg (hbg : EntropyBackground) (c : MCode) :
    (haltsCode c ↔ ¬ bagCont (reduceBin c)) ∧ (haltsCode c ↔ ¬ setCont (reduceBin c)) :=
  reduceBin_spec (lemma3All_of_background hbg) c

/-- **Theorem 1, one binary relation**: undecidability. -/
theorem theorem1_bin_undecidable_bg (hbg : EntropyBackground)
    (hH : ¬ ComputablePred haltsCode) (hF : Computable reduceBin) :
    ¬ ComputablePred bagCont ∧ ¬ ComputablePred setCont :=
  theorem1_bin_undecidable (lemma3All_of_background hbg) hH hF

/-- **Theorem 1, one binary relation**: co-r.e.-completeness. -/
theorem theorem1_bin_bg (hbg : EntropyBackground) (hH : HaltingComplete)
    (hF : Computable reduceBin) (hREb : REPred fun p => ¬ bagCont p)
    (hREs : REPred fun p => ¬ setCont p) : CoREComplete bagCont ∧ CoREComplete setCont :=
  theorem1_bin (lemma3All_of_background hbg) hH hF hREb hREs

end CQC
