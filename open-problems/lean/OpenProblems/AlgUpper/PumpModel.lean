import OpenProblems.AlgUpper.Complete

/-!
# 001, upper bound: Lemma `alg:quant:pump` in the form of the manuscript

Lemma `alg:quant:pump` (Cardinality extension) as it is stated: from a model `M` of a normal system
`S` at level `k + 1` (maximum arity at most `k + 2`) and a bound `m`, put `x = max(s₀, m)`. There is
a countable model `M'` of `S` such that for every set `U` of complete unary types,

1. if `|U^M| ≤ m`, then `|U^{M'}| = |U^M|`;
2. if `|U^M| ≥ K_{k+1}(x)`, then `|U^{M'}| = ∞`;

every unary type realized in `M` is realized in `M'` and conversely; `M'` is presented by the root
node of a valid certificate, of size at most `K_{k+1}(x)` (the whole certificate has size at most
`Sz d k x`); and every finite coordinate of every profile of `M'` is at most `K_{k+1}(x)`
(`pump_model`).

The lemma combines the certificate form `complete_core` with the realization of a valid
certificate (`sound_root`). The manuscript assumes `M` countable; here `M` may have any
cardinality.

`forced_finite_bound` is the consequence noted after the proof: a system that forces a set of
unary types to stay finite for finite input cardinalities bounds it polynomially in them.
-/

noncomputable section

open Classical

namespace OpenProblems

namespace AlgUpper

variable {S : Sys}

theorem tpOf_congr {A : Type} {M M' : ℕ → List A → Prop}
    (h : ∀ p (l : List A), l.length ≤ 2 → (M' p l ↔ M p l)) : tpOf S M' = tpOf S M := by
  have hu := utOf_congr (S := S) h
  funext a b
  refine Ty.ext rfl ?_ ?_ ?_ ?_
  · show utOf S M' a = utOf S M a
    rw [hu]
  · show utOf S M' b = utOf S M b
    rw [hu]
  · funext p
    show decide (M' p.1 [a, b]) = decide (M p.1 [a, b])
    rw [decide_eq_decide]
    exact h _ _ (by simp)
  · funext p
    show decide (M' p.1 [b, a]) = decide (M p.1 [b, a])
    rw [decide_eq_decide]
    exact h _ _ (by simp)

theorem prof_congr {A : Type} {M M' : ℕ → List A → Prop}
    (h : ∀ p (l : List A), l.length ≤ 2 → (M' p l ↔ M p l)) : prof S M' = prof S M := by
  funext a τ
  simp only [prof, tpOf_congr h]

/-- A node passing the local checks is realized by a countable structure satisfying the base
equations and the nullary prescriptions, with the computed profiles, realized types and counts. -/
theorem realize_full (hS : S.WF) (n : Node S) (hOK : n.OK) :
    ∃ (B : Type) (_ : Countable B) (_ : Nonempty B) (M : ℕ → List B → Prop)
      (o : B → Fin n.nH ⊕ Fin n.nR),
      (∀ b, prof S M b = Sum.elim n.profH n.profR (o b)) ∧
      (∀ e ∈ S.lower, e.Holds S.ar M) ∧ (∀ pb ∈ S.nul, (M pb.1 [] ↔ pb.2 = true)) ∧
      (∀ υ, realizedOf M S υ ↔ n.realized υ) ∧
      ∀ U : UT S → Prop, {b | U (utOf S M b)}.encard = n.cnt U := by
  obtain ⟨B, hB, hne, M, o, hprof, hut, hnul, hreal, hcnt⟩ := realize n hOK
  refine ⟨B, hB, hne, M, o, hprof, ?_, ?_, hreal, hcnt⟩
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

/-- **The model of a valid certificate** (Lemma `alg:lem:glue` and Subsection `alg:quant:cert`):
a valid certificate yields a countable model of `S` whose profiles, realized unary types and
counts of sets of unary types are those computed at the root node. -/
theorem sound_root : ∀ (k : ℕ) (S : Sys), S.WF → ∀ c : Cert k S, ValidCore k S c →
    ∃ (B : Type) (_ : Countable B) (_ : Nonempty B) (M : ℕ → List B → Prop)
      (o : B → Fin c.node.nH ⊕ Fin c.node.nR), S.Holds M ∧
      (∀ b, prof S M b = Sum.elim c.node.profH c.node.profR (o b)) ∧
      (∀ υ, realizedOf M S υ ↔ c.node.realized υ) ∧
      ∀ U : UT S → Prop, {b | U (utOf S M b)}.encard = c.node.cnt U
  | 0, S, hS, c, hc => by
    obtain ⟨hmax, hOK⟩ := hc
    obtain ⟨B, hB, hne, M, o, hprof, hlow, hpres, hreal, hcnt⟩ := realize_full hS c hOK
    refine ⟨B, hB, hne, M, o, ⟨fun e he => ?_, hpres⟩, hprof, hreal, hcnt⟩
    exact hlow e (mem_lower.mpr ⟨he, (height_le_maxAr he).trans hmax⟩)
  | k + 1, S, hS, c, hc => by
    obtain ⟨hOK, hH, hR⟩ := hc
    obtain ⟨B, hB, hne, M, o, hprof, hlow, hpres, hreal, hcnt⟩ := realize_full hS c.1 hOK
    have hch : ∀ b, ∃ (C : Type) (_ : Countable C) (N : ℕ → List C → Prop), S.sec.Holds N ∧
        ExtHolds S.sec N (some (childExt S (prof S M b))) := by
      intro b
      rw [hprof b]
      cases o b with
      | inl h =>
        obtain ⟨C, hC, -, N, hN, hNe⟩ :=
          sound_core k S.sec (sec_WF hS) (c.2.1 h) (hH h).1 _ (hH h).2
        exact ⟨C, hC, N, hN, hNe⟩
      | inr ρ =>
        obtain ⟨C, hC, -, N, hN, hNe⟩ :=
          sound_core k S.sec (sec_WF hS) (c.2.2 ρ) (hR ρ).1 _ (hR ρ).2
        exact ⟨C, hC, N, hN, hNe⟩
    obtain ⟨M', hagree, hall⟩ := glue hS M hlow hch
    refine ⟨B, hB, hne, M', o, ⟨hall, fun pb hpb => ?_⟩, fun b => ?_, fun υ => ?_, fun U => ?_⟩
    · rw [hagree pb.1 [] (by simp)]
      exact hpres pb hpb
    · rw [prof_congr hagree]
      exact hprof b
    · have e : realizedOf M' S υ ↔ realizedOf M S υ := by
        unfold realizedOf
        rw [utOf_congr hagree]
      exact e.trans (hreal υ)
    · rw [utOf_congr hagree]
      exact hcnt U

/-- **Lemma `alg:quant:pump` (Cardinality extension).** Let `M` be a model (of any cardinality) of a
well-formed normal system `S` of maximum arity at most `k + 2`, where `d ≥ 1` bounds the number of
2-types and of nullary symbols of all iterated sections. Fix `m` and put `x = max(s₀, m)`. There is
a countable model `M'` of `S` such that, for every set `U` of complete unary types, a count of at
most `m` is preserved and a count of at least `K_{k+1}(x)` becomes infinite; `M'` realizes exactly
the unary types realized in `M`; every finite coordinate of a profile of `M'` is at most
`K_{k+1}(x)`; and `M'` is presented by the root node, of size at most `K_{k+1}(x)`, of a valid
certificate of size at most `Sz d k x`. -/
theorem pump_model (d : ℕ) (hd1 : 1 ≤ d) (k : ℕ) (S : Sys) (hS : S.WF) (hmax : S.maxAr ≤ k + 2)
    (hit : ∀ j, Fintype.card (Ty (Sys.sec^[j] S)) ≤ d ∧ (Sys.sec^[j] S).N0.card ≤ d)
    {A : Type} [Nonempty A] (M : ℕ → List A → Prop) (hM : S.Holds M) (m : ℕ) :
    ∃ (B : Type) (_ : Countable B) (_ : Nonempty B) (M' : ℕ → List B → Prop), S.Holds M' ∧
      (∀ U : UT S → Prop,
        ({a | U (utOf S M a)}.encard ≤ m →
          {b | U (utOf S M' b)}.encard = {a | U (utOf S M a)}.encard) ∧
        ((KK d (k + 1) (max (s0 d) m) : ℕ∞) ≤ {a | U (utOf S M a)}.encard →
          {b | U (utOf S M' b)}.encard = ⊤)) ∧
      (∀ υ, realizedOf M' S υ ↔ realizedOf M S υ) ∧
      (∀ b τ, prof S M' b τ ≠ ⊤ → prof S M' b τ ≤ (KK d (k + 1) (max (s0 d) m) : ℕ∞)) ∧
      ∃ c : Cert k S, ValidCore k S c ∧ Cert.size k S c ≤ Sz d k (max (s0 d) m) ∧
        c.node.size ≤ KK d (k + 1) (max (s0 d) m) ∧
        (∀ U : UT S → Prop, {b | U (utOf S M' b)}.encard = c.node.cnt U) ∧
        ∃ o : B → Fin c.node.nH ⊕ Fin c.node.nR,
          ∀ b, prof S M' b = Sum.elim c.node.profH c.node.profR (o b) := by
  obtain ⟨c, hc, hsz, hcnt, hroot⟩ := complete_core d hd1 k S hS hmax hit M hM m
  obtain ⟨B, hB, hne, M', o, hM', hprof, hreal, hcnt'⟩ := sound_root k S hS c hc
  refine ⟨B, hB, hne, M', hM', fun U => ⟨fun hU => ?_, fun hU => ?_⟩, fun υ => ?_, ?_,
    c, hc, hsz, hroot.size, hcnt', o, hprof⟩
  · rw [hcnt' U]
    exact (hcnt U).1 hU
  · rw [hcnt' U]
    exact (hcnt U).2 hU
  · exact (hreal υ).trans (hroot.realized υ)
  · intro b τ
    rw [hprof b]
    cases o b with
    | inl i => exact hroot.profH i τ
    | inr ρ => exact hroot.profR ρ τ

/-- **Forced finiteness is polynomially bounded** (the remark after the proof of Lemma
`alg:quant:pump`). Suppose that in every countable model of a normal system `S` the set `V` of unary
types has finitely many elements as soon as each of the sets `U i` has. Then in every model in which
each `U i` has at most `m` elements, `V` has fewer than `K_{k+1}(max(s₀, m)) = max(s₀, m)^{e_{k+1}}`
elements: a polynomial in `m` whose degree depends only on `S` (through `d` and `k`). -/
theorem forced_finite_bound (d : ℕ) (hd1 : 1 ≤ d) (k : ℕ) (S : Sys) (hS : S.WF)
    (hmax : S.maxAr ≤ k + 2)
    (hit : ∀ j, Fintype.card (Ty (Sys.sec^[j] S)) ≤ d ∧ (Sys.sec^[j] S).N0.card ≤ d)
    {ι : Type} (U : ι → UT S → Prop) (V : UT S → Prop)
    (hforce : ∀ (B : Type) [Countable B] [Nonempty B] (M : ℕ → List B → Prop), S.Holds M →
      (∀ i, {b | U i (utOf S M b)}.encard ≠ ⊤) → {b | V (utOf S M b)}.encard ≠ ⊤)
    {A : Type} [Nonempty A] (M : ℕ → List A → Prop) (hM : S.Holds M) (m : ℕ)
    (hm : ∀ i, {a | U i (utOf S M a)}.encard ≤ m) :
    {a | V (utOf S M a)}.encard < (KK d (k + 1) (max (s0 d) m) : ℕ∞) := by
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨B, hB, hne, M', hM', hcnt, -⟩ := pump_model d hd1 k S hS hmax hit M hM m
  have hin : ∀ i, {b | U i (utOf S M' b)}.encard ≠ ⊤ := by
    intro i
    rw [(hcnt (U i)).1 (hm i)]
    exact ne_top_of_le_ne_top (ENat.coe_ne_top m) (hm i)
  exact hforce B M' hM' hin ((hcnt V).2 hcon)

end AlgUpper

end OpenProblems
