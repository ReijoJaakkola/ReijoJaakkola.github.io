import CQC.Final.Assemble
import CQC.Final.EntShannon
import CQC.Final.EntApprox
import CQC.Final.EntTypes

/-!
# TCS500 problem 34: bag containment of conjunctive queries is undecidable

`not_bagContainment : ¬ TCS500.Full.D.bagContainment`, with no hypotheses: there is no TCS500
bit machine that halts on every input and accepts exactly the encodings of pairs of conjunctive
queries `(a, b)` with `a ⊆ b` under bag semantics.

The four background facts on entropy used in the proof of Lemma 3 are proved here
(`entropyBackground`), so Lemma 3 (`lemma3All`) and the undecidability of containment for
concrete queries (`bagCont_not_computable`) hold unconditionally as well.
-/

namespace CQC

/-- The four background facts on entropy used in Lemma 3. -/
theorem entropyBackground : EntropyBackground :=
  ⟨typeClassBound, fun α _ => ⟨rationalApprox α, shannonIneq α, condSupport α⟩⟩

/-- **Lemma 3** of the note, for every label type. -/
theorem lemma3All : Lemma3All := lemma3All_of_background entropyBackground

/-- **Bag containment of conjunctive queries is undecidable** (concrete queries with natural
number relation names and variables). -/
theorem bagCont_not_computable : ¬ ComputablePred bagCont := by
  intro h
  apply Univ.haltsCode_not_computable
  have h1 : ComputablePred fun c => bagCont (Conc.cred c) :=
    ComputablePred.computable_of_manyOneReducible
      (ManyOneReducible.mk bagCont Conc.primrec_cred.to_comp) h
  have h2 := h1.not
  have e : (fun c => ¬ bagCont (Conc.cred c)) = haltsCode := by
    funext c
    exact propext ((not_congr (Conc.cred_spec lemma3All c)).trans not_not)
  rwa [e] at h2

/-- **TCS500 problem 34**: no TCS500 bit machine decides bag containment of conjunctive
queries. -/
theorem not_bagContainment : ¬ TCS500.Full.D.bagContainment :=
  not_bagContainment_bg entropyBackground

end CQC
