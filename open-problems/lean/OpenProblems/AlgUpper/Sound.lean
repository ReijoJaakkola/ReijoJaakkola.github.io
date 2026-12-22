import OpenProblems.AlgUpper.Real

/-!
# 001, upper bound: soundness of certificates

Subsection `alg:quant:cert`: "Lemma `alg:lem:glue` proves soundness by induction on the tree."
A valid certificate of index `k` for a normal system `S` yields a countable model of `S` whose unary
cells have the counts computed at the root node (`sound_core`). The root node is realized by
`realize`; its base equations hold because they are checked on the computed profiles
(`lower_holds_iff`); the children are realized by induction, and `glue` expands the structure.
-/

noncomputable section

open Classical

namespace OpenProblems

namespace AlgUpper

variable {S : Sys}

theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact (ih h').trans (le_max_right _ _)

theorem height_le_maxAr {e : Eqn} (he : e ∈ S.eqs) : e.height S.ar ≤ S.maxAr :=
  le_foldr_max (List.mem_map.mpr ⟨e, he, rfl⟩)

theorem utOf_congr {A : Type*} {M M' : ℕ → List A → Prop}
    (h : ∀ p (l : List A), l.length ≤ 2 → (M' p l ↔ M p l)) : utOf S M' = utOf S M := by
  funext a
  refine UT.ext ?_ ?_
  · funext p
    simp only [utOf]
    rw [decide_eq_decide]
    exact h _ _ (by simp)
  · funext p
    simp only [utOf]
    rw [decide_eq_decide]
    exact h _ _ (by simp)

/-- The root node of a valid certificate gives the base equations, the prescriptions and the cell
counts. -/
theorem realize_base (hS : S.WF) (n : Node S) (hOK : n.OK) :
    ∃ (A : Type) (_ : Countable A) (_ : Nonempty A) (M : ℕ → List A → Prop)
      (o : A → Fin n.nH ⊕ Fin n.nR),
      (∀ a, prof S M a = Sum.elim n.profH n.profR (o a)) ∧
      (∀ e ∈ S.lower, e.Holds S.ar M) ∧ (∀ pb ∈ S.nul, (M pb.1 [] ↔ pb.2 = true)) ∧
      ∀ κ, n.ExtOK κ → ExtHolds S M κ := by
  obtain ⟨A, hA, hne, M, o, hprof, hut, hnul, hreal, hcnt⟩ := realize n hOK
  refine ⟨A, hA, hne, M, o, hprof, ?_, ?_, ?_⟩
  · refine (lower_holds_iff M hS).mpr ⟨fun a => ?_, ?_⟩
    · rw [hut a, hprof a]
      cases o a with
      | inl h => exact hOK.base_core h
      | inr ρ => exact hOK.base_rec ρ
    · have hr : realizedOf M S = n.realized := funext fun υ => propext (hreal υ)
      rw [hnul, hr]
      exact hOK.base_nul
  · intro pb hpb
    have h1 : nulvOf M pb.1 = n.nulv pb.1 := by rw [hnul]
    rw [hOK.base_pres pb hpb] at h1
    simp only [nulvOf] at h1
    rw [← h1]
    simp
  · intro κ hκ κ' hκ' σ
    rw [hcnt (fun υ => υ.un = σ)]
    exact hκ κ' hκ' σ

/-- **Soundness of certificates.** A valid certificate of index `k` for a well-formed normal system
`S` whose root node has the external counts `κ` yields a countable model of `S` with these counts. -/
theorem sound_core : ∀ (k : ℕ) (S : Sys), S.WF → ∀ c : Cert k S, ValidCore k S c →
    ∀ κ, c.node.ExtOK κ → ∃ (A : Type) (_ : Countable A) (_ : Nonempty A)
      (M : ℕ → List A → Prop), S.Holds M ∧ ExtHolds S M κ := by
  intro k
  induction k with
  | zero =>
    intro S hS c hc κ hκ
    obtain ⟨hmax, hOK⟩ := hc
    obtain ⟨A, hA, hne, M, o, -, hlow, hpres, hext⟩ := realize_base hS c hOK
    refine ⟨A, hA, hne, M, ⟨fun e he => ?_, hpres⟩, hext κ hκ⟩
    exact hlow e (mem_lower.mpr ⟨he, (height_le_maxAr he).trans hmax⟩)
  | succ k ih =>
    intro S hS c hc κ hκ
    obtain ⟨hOK, hH, hR⟩ := hc
    obtain ⟨A, hA, hne, M, o, hprof, hlow, hpres, hext⟩ := realize_base hS c.1 hOK
    have hch : ∀ a, ∃ (B : Type) (_ : Countable B) (N : ℕ → List B → Prop), S.sec.Holds N ∧
        ExtHolds S.sec N (some (childExt S (prof S M a))) := by
      intro a
      rw [hprof a]
      cases o a with
      | inl h =>
        obtain ⟨B, hB, -, N, hN, hNe⟩ := ih S.sec (sec_WF hS) (c.2.1 h) (hH h).1 _ (hH h).2
        exact ⟨B, hB, N, hN, hNe⟩
      | inr ρ =>
        obtain ⟨B, hB, -, N, hN, hNe⟩ := ih S.sec (sec_WF hS) (c.2.2 ρ) (hR ρ).1 _ (hR ρ).2
        exact ⟨B, hB, N, hN, hNe⟩
    obtain ⟨M', hagree, hall⟩ := glue hS M hlow hch
    refine ⟨A, hA, hne, M', ⟨hall, fun pb hpb => ?_⟩, ?_⟩
    · rw [hagree pb.1 [] (by simp)]
      exact hpres pb hpb
    · intro κ' hκ' σ
      rw [utOf_congr hagree]
      exact hext κ hκ κ' hκ' σ

/-- A valid certificate for a well-formed normal system yields a model on a non-empty countable
domain. -/
theorem sound_sys (k : ℕ) (hS : S.WF) (c : Cert k S) (hc : ValidCore k S c) :
    ∃ (A : Type) (_ : Countable A) (_ : Nonempty A) (M : ℕ → List A → Prop), S.Holds M := by
  obtain ⟨A, hA, hne, M, hM, -⟩ := sound_core k S hS c hc none (fun κ' h => by cases h)
  exact ⟨A, hA, hne, M, hM⟩

end AlgUpper

end OpenProblems
