import CQC.Final.BitSim
import CQC.Final.TCSBag
import CQC.AK.Final

/-!
# Undecidability of TCS500's `bagContainment`, from the entropy background facts

`not_bagContainment_bg`: if the four background facts of Lemma 3 hold, no TCS500 bit machine
decides `bagContainment`. The reduction: a partial recursive code `e` goes to the machine
`haltRed e` (halting on the blank tape iff `e` halts on `0`), then to the queries `cred` (contained
iff the machine does not halt), then to the input `toBits` of `bagContainment`.
-/

namespace CQC

open TCS500.Full.D

/-- The many-one reduction from the complement of the halting problem. -/
noncomputable def haltToBag (e : Nat.Partrec.Code) : Bits := TCS.toBits (Conc.cred (Univ.haltRed e))

theorem computable_haltToBag : Computable haltToBag :=
  (TCS.primrec_toBits.to_comp.comp (Conc.primrec_cred.to_comp.comp Univ.computable_haltRed))

theorem haltToBag_spec (hL3 : Lemma3All) (e : Nat.Partrec.Code) :
    TCS.Lang (haltToBag e) ↔ ¬ (e.eval 0).Dom := by
  rw [haltToBag, TCS.lang_toBits, Conc.cred_spec hL3, Univ.code_eval_dom_iff]
  rfl

/-- **`bagContainment` is undecidable**, assuming Lemma 3. -/
theorem not_bagContainment_of_lemma3 (hL3 : Lemma3All) : ¬ bagContainment := by
  intro h
  have hc : ComputablePred TCS.Lang := computablePred_of_decidableTM h
  have h1 : ComputablePred fun e : Nat.Partrec.Code => ¬ (e.eval 0).Dom :=
    ComputablePred.computable_of_manyOneReducible
      ⟨haltToBag, computable_haltToBag, fun e => (haltToBag_spec hL3 e).symm⟩ hc
  have h2 := h1.not
  simp only [not_not] at h2
  exact ComputablePred.halting_problem 0 h2

/-- **`bagContainment` is undecidable**, assuming the four background facts on entropy. -/
theorem not_bagContainment_bg (hbg : EntropyBackground) : ¬ bagContainment :=
  not_bagContainment_of_lemma3 (lemma3All_of_background hbg)

end CQC
