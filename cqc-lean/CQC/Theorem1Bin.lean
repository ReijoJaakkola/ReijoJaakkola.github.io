import CQC.Binary6
import CQC.Lemma6
import CQC.Theorem1

/-!
# Theorem 1 over a fixed schema with one binary relation

`reduceBin` maps a machine code to two Boolean conjunctive queries in which every atom is
`E(u, v)` for a single binary relation `E` (named `0`). Assuming Lemma 3 (Lemma 6 is proved in
`CQC.Lemma6`):

* `reduceBin_spec`: the machine halts iff containment fails, for bag and for bag-set semantics;
* `theorem1_bin_undecidable`, `theorem1_bin`: undecidability and co-r.e.-completeness, under the
  same computability hypotheses as for the varying schema (with `Computable reduceBin`).
-/

open Finset

namespace CQC

open Reduction Prop5

instance (s r k : ℕ) : Encodable (FPriv s r k) :=
  inferInstanceAs (Encodable (Unit ⊕ Fin k ⊕ (Σ τ : TagIdx k, Fin (tagSz s (τ.ty r) - 1))))

instance {W : Type} (s : ℕ) (Q : CQ ℕ W) : Encodable (SubV (FPriv s) Q) :=
  inferInstanceAs (Encodable (Σ i : Fin Q.length, FPriv s (Q.get i).1 (Q.get i).2.length))

/-- **Section 9 for a linear form**: containment of `Q₁, Q₂` transfers to `F_{Q₁}, F_{Q₂}`, and
non-containment (on a set database) too. -/
theorem bin_transfer {α : Type} [DecidableEq α] [Inhabited α] (code : α → ℕ) (L : LForm α) :
    (BagContained (redQ1 code L) (redQ2 code L) →
      BagContained (binQ1 (sP (Slist code L)) (Slist code L) (Tlist code L))
        (binQ2 (sP (Slist code L)) (Slist code L) (Tlist code L))) ∧
    (¬ SetContained (redQ1 code L) (redQ2 code L) →
      ¬ SetContained (binQ1 (sP (Slist code L)) (Slist code L) (Tlist code L))
        (binQ2 (sP (Slist code L)) (Slist code L) (Tlist code L))) := by
  refine ⟨fun h => bin_pos _ _ _ h, fun h => ?_⟩
  classical
  unfold SetContained at h
  push Not at h
  obtain ⟨Dom, _, D, -, hset, hlt⟩ := h
  exact bin_neg (Slist code L) (Tlist code L) (lemma6 _)
    (fun A hA => ⟨_, Slist_star code L A hA⟩) (Nat.succ_pos _) D hset hlt

/-- The binary-relation queries `(F_{Q₁}, F_{Q₂})` with natural-number variables. -/
def reduceBinL {α : Type} [DecidableEq α] (code : α → ℕ) (L : LForm α) : NCQ × NCQ :=
  ((binQ1 (sP (Slist code L)) (Slist code L) (Tlist code L)).rename Encodable.encode,
    (binQ2 (sP (Slist code L)) (Slist code L) (Tlist code L)).rename Encodable.encode)

/-- **The reduction to a single binary relation.** -/
def reduceBin (c : MCode) : NCQ × NCQ := reduceBinL (obsCode symCode) (form4 c.decode.ruleSystem)

/-- **Correctness of the binary-relation reduction** (assuming Lemma 3). -/
theorem reduceBin_spec (hL3 : Lemma3All) (c : MCode) :
    (haltsCode c ↔ ¬ bagCont (reduceBin c)) ∧ (haltsCode c ↔ ¬ setCont (reduceBin c)) := by
  have h := machine_spec c.decode (obsCode_injective symCode_injective) (hL3 _)
  unfold haltsCode bagCont setCont reduceBin reduceBinL
  simp only
  rw [bagContained_rename_iff Encodable.encode_injective Encodable.encode_injective,
    setContained_rename_iff Encodable.encode_injective Encodable.encode_injective]
  generalize form4 c.decode.ruleSystem = L at h ⊢
  obtain ⟨hpos, hneg⟩ := bin_transfer (obsCode symCode) L
  constructor
  · constructor
    · intro hM hb
      exact hneg (h.2.mp hM) hb.setContained
    · intro hb
      by_contra hM
      exact hb (hpos (not_not.mp (mt h.1.mpr hM)))
  · constructor
    · intro hM
      exact hneg (h.2.mp hM)
    · intro hs
      by_contra hM
      exact hs (hpos (not_not.mp (mt h.1.mpr hM))).setContained

theorem subst_schema {W : Type} [DecidableEq W] [Fintype W] (s : ℕ) (Q : CQ ℕ W) {V' : Type}
    (e : (W ⊕ SubV (FPriv s) Q) → V') :
    ∀ a ∈ (subst (frag s) Q).rename e, a.1 = 0 ∧ a.2.length = 2 := by
  intro a ha
  obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp ha'
  unfold substAtom CQ.rename at hi
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
  rcases mem_frag s hb with ⟨j, hj⟩ | ⟨τ, u, v, -, hj⟩
  · rcases hj with rfl | rfl | rfl | rfl <;> simp
  · subst hj; simp

theorem reduceBinL_schema {α : Type} [DecidableEq α] [Inhabited α] (code : α → ℕ) (L : LForm α) :
    (∀ a ∈ (reduceBinL code L).1, a.1 = 0 ∧ a.2.length = 2) ∧
      (∀ a ∈ (reduceBinL code L).2, a.1 = 0 ∧ a.2.length = 2) :=
  ⟨subst_schema _ _ _, subst_schema _ _ _⟩

/-- **The schema is one binary relation**: every atom of both queries is `E(u, v)`. -/
theorem reduceBin_schema (c : MCode) :
    (∀ a ∈ (reduceBin c).1, a.1 = 0 ∧ a.2.length = 2) ∧
      (∀ a ∈ (reduceBin c).2, a.1 = 0 ∧ a.2.length = 2) :=
  reduceBinL_schema (obsCode symCode) (form4 c.decode.ruleSystem)

/-- **Theorem 1 for one binary relation, undecidability.** -/
theorem theorem1_bin_undecidable (hL3 : Lemma3All) (hH : ¬ ComputablePred haltsCode) (hF : Computable reduceBin) :
    ¬ ComputablePred bagCont ∧ ¬ ComputablePred setCont := by
  constructor
  · intro hb
    apply hH
    have h1 : ComputablePred fun c => bagCont (reduceBin c) :=
      ComputablePred.computable_of_manyOneReducible (ManyOneReducible.mk bagCont hF) hb
    have e : (fun c => ¬ bagCont (reduceBin c)) = haltsCode := by
      funext c; exact propext (reduceBin_spec hL3 c).1.symm
    have h2 := h1.not
    rwa [e] at h2
  · intro hs
    apply hH
    have h1 : ComputablePred fun c => setCont (reduceBin c) :=
      ComputablePred.computable_of_manyOneReducible (ManyOneReducible.mk setCont hF) hs
    have e : (fun c => ¬ setCont (reduceBin c)) = haltsCode := by
      funext c; exact propext (reduceBin_spec hL3 c).2.symm
    have h2 := h1.not
    rwa [e] at h2

/-- **Theorem 1 for one binary relation** (co-r.e.-completeness, bag and bag-set semantics). -/
theorem theorem1_bin (hL3 : Lemma3All) (hH : HaltingComplete)
    (hF : Computable reduceBin) (hREb : REPred fun p => ¬ bagCont p)
    (hREs : REPred fun p => ¬ setCont p) :
    CoREComplete bagCont ∧ CoREComplete setCont := by
  refine ⟨⟨hREb, fun p hp => ?_⟩, ⟨hREs, fun p hp => ?_⟩⟩
  · obtain ⟨g, hg, hpg⟩ := hH _ hp
    refine ⟨fun a => reduceBin (g a), hF.comp hg, fun a => ?_⟩
    have h1 : ¬ p a ↔ haltsCode (g a) := hpg a
    exact not_iff_not.mp (h1.trans (reduceBin_spec hL3 (g a)).1)
  · obtain ⟨g, hg, hpg⟩ := hH _ hp
    refine ⟨fun a => reduceBin (g a), hF.comp hg, fun a => ?_⟩
    have h1 : ¬ p a ↔ haltsCode (g a) := hpg a
    exact not_iff_not.mp (h1.trans (reduceBin_spec hL3 (g a)).2)

end CQC
