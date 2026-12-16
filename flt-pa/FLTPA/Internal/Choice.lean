module

public import FLTPA.Internal.Integral

/-!
# Simultaneous choice over model-finite intervals

A local existence statement with an arbitrary first-order predicate
supplies a single coded sequence of answers. There is no assumption
that the answers are given by a uniform algorithm.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Internal

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def ArithRelation (R : V → V → Prop) : Prop :=
  ∃ φ : ArithmeticSemiformula V 2, ∀ i y, R i y ↔ φ.Eval ![i,y] id

lemma extend_get {s i : V} (hs : Arithmetic.Seq s) (hi : i < lh s) (x : V) :
    znth (s ⁀' x) i = znth s i :=
  (hs.seqCons x).znth_eq_of_mem
    ((Seq.mem_seqCons_iff_of_lt hi).mpr (hs.znth hi))

lemma last_get {s : V} (hs : Arithmetic.Seq s) (x : V) :
    znth (s ⁀' x) (lh s) = x :=
  (hs.seqCons x).znth_eq_of_mem (lh_mem_seqCons _ _)

/-- Finite choice for *arbitrary* formulas with parameters. -/
theorem choose_table {R : V → V → Prop} (hp : ArithRelation R) {n : V}
    (h : ∀ i < n, ∃ y, R i y) :
    ∃ s : V, Arithmetic.Seq s ∧ lh s = n ∧ ∀ i < n, R i (znth s i) := by
  have hh : ∀ k : V, k ≤ n → ∃ s : V, Arithmetic.Seq s ∧ lh s = k ∧ ∀ i < k, R i (znth s i) := by
    refine pa_induction ?_ ?_ ?_
    · obtain ⟨φ,hφ⟩ := hp
      refine ⟨“k. k ≤ &n → ∃ s, !seqDef.val.emb s ∧ !lhDef.val.emb k s ∧
        ∀ i < k, ∃ y, !znthDef.val.emb y s i ∧ !φ i y”, ?_⟩
      intro k
      simp [seq_defined.iff, lh_defined.iff, znth_defined.iff, hφ, Semiformula.eval_substs,
        eq_comm (a := k)]
    · intro _
      exact ⟨∅, by simp⟩
    · intro k ih hk
      have hk' := succ_le_iff_lt.mp hk
      obtain ⟨s,hs,hl,hR⟩ := ih hk'.le
      obtain ⟨x,hx⟩ := h k hk'
      subst k
      refine ⟨s ⁀' x, hs.seqCons x, hs.lh_seqCons x, ?_⟩
      intro i hi
      rcases (lt_succ_iff_le.mp hi).lt_or_eq with hi'|rfl
      · rw [extend_get hs hi']
        exact hR _ hi'
      · rw [last_get hs]
        exact hx
  exact hh n (le_refl _)

theorem choose_numeric {R : V → V → Prop} (hp : ArithRelation R) {n : V}
    (h : ∀ i < n, ∃ y, R i y) : ∃ f : V → V, Numeric f ∧ ∀ i < n, R i (f i) := by
  obtain ⟨s,_,_,hs⟩ := choose_table hp h
  exact ⟨znth s, (Numeric.const s).get .id, hs⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
lemma ArithRelation.of_sigma {R : V → V → Prop} (h : 𝚺ᴬ₁-Relation R) : ArithRelation R := by
  obtain ⟨φ,hφ⟩ := h.definable
  exact ⟨φ.val,fun i y ↦ (hφ ![i,y]).symm⟩

lemma ArithRelation.of_pair {R : V → V → Prop}
    (h : 𝚺ᴬ₁-Predicate (fun w : V ↦ R (π₁ w) (π₂ w))) : ArithRelation R := by
  have hh (P : V → Prop) (hp : 𝚺ᴬ₁-Predicate P) :
      𝚺ᴬ₁-Relation (fun x y ↦ P ⟪x,y⟫) := by definability
  apply ArithRelation.of_sigma
  simpa only [pi₁_pair, pi₂_pair] using hh _ h

noncomputable def signedOf (z : V) : Signed V := inc (π₁ z) - inc (π₂ z)

lemma signedOf_internal {p : V → V} (hp : Numeric p) : Integral (fun i ↦ signedOf (p i)) :=
  .of_diff hp.fst hp.snd (fun _ ↦ rfl)

/-- A signed choice with a definable graph on an internal interval. -/
theorem choose_signed {R : V → Signed V → Prop}
    (hp : 𝚺ᴬ₁-Predicate (fun w : V ↦ R (π₁ w) (signedOf (π₂ w)))) {n : V}
    (h : ∀ i < n, ∃ z, R i z) : ∃ f : V → Signed V, Integral f ∧ ∀ i < n, R i (f i) := by
  have hh (i : V) (hi : i < n) : ∃ w, R i (signedOf w) := by
    obtain ⟨z,hz⟩ := h i hi
    obtain ⟨a,b,rfl⟩ := exists_diff z
    exact ⟨⟪a,b⟫, by simpa [signedOf]⟩
  obtain ⟨p,hp',hR⟩ := choose_numeric
    (ArithRelation.of_pair (R := fun i y ↦ R i (signedOf y)) hp) hh
  exact ⟨_, signedOf_internal hp', hR⟩

end FLTPA.Internal
