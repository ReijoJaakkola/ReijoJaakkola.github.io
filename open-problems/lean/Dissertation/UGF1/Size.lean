import Dissertation.UGF1.Main
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# UGF₁ (manuscript 005): sizes

Size facts used by the bounds of §4 of 005 (Theorem `int:thm:ordinaryupper`, Corollary
`int:cor:rank`).

* Sizes of the derived connectives (`size_disj`, `size_bigConj_le`, ...).
* Counting facts: `card_subF_le`, `card_symsF_le`, `arity_lt_size_of_mem_symsF`.
* Parameters of the normal form of a run, in terms of the size of the input
  (`nfOf_req_size`, `card_symsF_nfOf_le`, `wOfL_nfOf_le`).

**Not yet author-audited.**
-/

namespace Dissertation

namespace UGF

open Fml

open scoped Classical

section General

variable {σ : Vocab} {V : Type} [DecidableEq V]

theorem size_disj (φ ψ : Fml σ V) : (disj φ ψ).size = φ.size + ψ.size + 4 := by
  simp only [disj, size]
  omega

theorem size_exU (x : V) (φ : Fml σ V) : (exU x φ).size = φ.size + 6 := by
  simp only [exU, size, Finset.card_singleton]
  omega

theorem size_topS (x : V) : (topS x : Fml σ V).size = 9 := by
  simp [topS, size_exU, size]

theorem size_botS (x : V) : (botS x : Fml σ V).size = 10 := by
  simp [botS, size, size_topS]

theorem size_bigConj_le (e : Fml σ V) :
    ∀ (l : List (Fml σ V)) (B : ℕ), (∀ φ ∈ l, φ.size ≤ B) →
      (bigConj e l).size ≤ l.length * (B + 1) + e.size
  | [], B, _ => by simp [bigConj]
  | [φ], B, h => by
    have h1 := h φ (List.mem_singleton_self φ)
    simp only [bigConj, List.length_singleton]
    omega
  | φ :: ψ :: l, B, h => by
    have ih := size_bigConj_le e (ψ :: l) B fun χ hχ => h χ (List.mem_cons_of_mem _ hχ)
    have h1 := h φ (List.mem_cons_self ..)
    simp only [bigConj, size, List.length_cons] at ih ⊢
    nlinarith

theorem size_bigDisj_le (e : Fml σ V) :
    ∀ (l : List (Fml σ V)) (B : ℕ), (∀ φ ∈ l, φ.size ≤ B) →
      (bigDisj e l).size ≤ l.length * (B + 4) + e.size
  | [], B, _ => by simp [bigDisj]
  | [φ], B, h => by
    have h1 := h φ (List.mem_singleton_self φ)
    simp only [bigDisj, List.length_singleton]
    omega
  | φ :: ψ :: l, B, h => by
    have ih := size_bigDisj_le e (ψ :: l) B fun χ hχ => h χ (List.mem_cons_of_mem _ hχ)
    have h1 := h φ (List.mem_cons_self ..)
    simp only [bigDisj, size_disj, List.length_cons] at ih ⊢
    nlinarith

theorem size_conjL_le (x : V) (l : List (Fml σ V)) (B : ℕ) (h : ∀ φ ∈ l, φ.size ≤ B) :
    (conjL x l).size ≤ l.length * (B + 1) + 3 :=
  size_bigConj_le _ l B h

theorem size_disjL_le (x : V) (l : List (Fml σ V)) (B : ℕ) (h : ∀ φ ∈ l, φ.size ≤ B) :
    (disjL x l).size ≤ l.length * (B + 4) + 4 :=
  size_bigDisj_le _ l B h

theorem size_conjS_le (x : V) (l : List (Fml σ V)) (B : ℕ) (h : ∀ φ ∈ l, φ.size ≤ B) :
    (conjS x l).size ≤ l.length * (B + 1) + 9 := by
  have := size_bigConj_le (topS x) l B h
  rwa [size_topS] at this

theorem size_disjS_le (x : V) (l : List (Fml σ V)) (B : ℕ) (h : ∀ φ ∈ l, φ.size ≤ B) :
    (disjS x l).size ≤ l.length * (B + 4) + 10 := by
  have := size_bigDisj_le (botS x) l B h
  rwa [size_botS] at this

theorem card_subF_le : ∀ φ : Fml σ V, φ.subF.card ≤ φ.size
  | rel R xs => by simp [subF, size]
  | eq x y => by simp [subF, size]
  | neg φ => by
    have := card_subF_le φ
    simp only [subF, size]
    exact (Finset.card_insert_le _ _).trans (by omega)
  | conj φ ψ => by
    have h1 := card_subF_le φ
    have h2 := card_subF_le ψ
    have h3 := Finset.card_union_le φ.subF ψ.subF
    simp only [subF, size]
    exact (Finset.card_insert_le _ _).trans (by omega)
  | ex ys φ => by
    have := card_subF_le φ
    simp only [subF, size]
    exact (Finset.card_insert_le _ _).trans (by omega)

theorem card_symsF_le : ∀ φ : Fml σ V, φ.symsF.card ≤ φ.size
  | rel R xs => by simp [symsF, size]
  | eq x y => by simp [symsF, size]
  | neg φ => by
    have := card_symsF_le φ
    simp only [symsF, size]
    omega
  | conj φ ψ => by
    have h1 := card_symsF_le φ
    have h2 := card_symsF_le ψ
    have h3 := Finset.card_union_le φ.symsF ψ.symsF
    simp only [symsF, size]
    omega
  | ex ys φ => by
    have := card_symsF_le φ
    simp only [symsF, size]
    omega

theorem arity_lt_size_of_mem_symsF : ∀ {φ : Fml σ V} {R : σ.Sym}, R ∈ φ.symsF →
    σ.arity R < φ.size
  | rel R' xs, R, h => by
    simp only [symsF, Finset.mem_singleton] at h
    subst h
    simp [size]
  | eq x y, R, h => by simp [symsF] at h
  | neg φ, R, h => by
    have := arity_lt_size_of_mem_symsF (φ := φ) h
    simp only [size]
    omega
  | conj φ ψ, R, h => by
    simp only [symsF, Finset.mem_union] at h
    simp only [size]
    rcases h with h | h
    · have := arity_lt_size_of_mem_symsF (φ := φ) h
      omega
    · have := arity_lt_size_of_mem_symsF (φ := ψ) h
      omega
  | ex ys φ, R, h => by
    have := arity_lt_size_of_mem_symsF (φ := φ) h
    simp only [size]
    omega

end General

/-! ### Parameters of the normal form of a run -/

section NFBounds

variable {τ : Vocab}

theorem nfOf_sizeLe (g : Fml τ ℕ → Prop) {φ : Fml τ ℕ} {M : ℕ} (hM : φ.size ≤ M) :
    (nfOf g φ).SizeLe (8 * M + 24) ∧ (nfOf g φ).len ≤ 2 * φ.size + 3 := by
  obtain ⟨⟨h1, h2, h3⟩, hlen⟩ := reqs_size g none φ M hM (by simp)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · simp [padT, TReq.toFml, size]
    · exact h1 t ht
  · intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · simp [padI, ExReq.toFml, gall, size]
    · exact h2 r hr
  · intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · simp [padJ, UnReq.toFml, gall, imp, size]
    · exact h3 r hr
  · simp only [NF.len, nfOf, List.length_cons] at hlen ⊢
    omega

theorem card_symsF_NF_le {σ : Vocab} {n : NF σ ℕ} {B : ℕ} (h : n.SizeLe B) :
    n.symsF.card ≤ n.len * B := by
  obtain ⟨hT, hI, hJ⟩ := h
  have eT : (n.T.toFinset.biUnion fun t => t.lam.symsF).card ≤ n.T.length * B := by
    refine (Finset.card_biUnion_le).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ B fun t ht => ?_).trans ?_
    · have := hT t (List.mem_toFinset.1 ht)
      have h1 := card_symsF_le t.lam
      rw [size_tReq] at this
      omega
    · rw [Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (List.toFinset_card_le _)
  have eI : (n.I.toFinset.biUnion fun r => r.α.symsF ∪ r.β.symsF ∪ r.ψ.symsF).card ≤
      n.I.length * B := by
    refine (Finset.card_biUnion_le).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ B fun r hr => ?_).trans ?_
    · have := hI r (List.mem_toFinset.1 hr)
      have h1 := card_symsF_le r.α
      have h2 := card_symsF_le r.β
      have h3 := card_symsF_le r.ψ
      have h4 := Finset.card_union_le (r.α.symsF ∪ r.β.symsF) r.ψ.symsF
      have h5 := Finset.card_union_le r.α.symsF r.β.symsF
      rw [size_exReq] at this
      omega
    · rw [Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (List.toFinset_card_le _)
  have eJ : (n.J.toFinset.biUnion fun r =>
      r.κ.symsF ∪ r.θ.symsF ∪ r.γ.symsF ∪ r.χ.symsF).card ≤ n.J.length * B := by
    refine (Finset.card_biUnion_le).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ B fun r hr => ?_).trans ?_
    · have := hJ r (List.mem_toFinset.1 hr)
      have h1 := card_symsF_le r.κ
      have h2 := card_symsF_le r.θ
      have h3 := card_symsF_le r.γ
      have h4 := card_symsF_le r.χ
      have h5 := Finset.card_union_le (r.κ.symsF ∪ r.θ.symsF ∪ r.γ.symsF) r.χ.symsF
      have h6 := Finset.card_union_le (r.κ.symsF ∪ r.θ.symsF) r.γ.symsF
      have h7 := Finset.card_union_le r.κ.symsF r.θ.symsF
      rw [size_unReq] at this
      omega
    · rw [Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (List.toFinset_card_le _)
  unfold NF.symsF NF.len
  refine (Finset.card_union_le _ _).trans ?_
  have := Finset.card_union_le (n.T.toFinset.biUnion fun t => t.lam.symsF)
    (n.I.toFinset.biUnion fun r => r.α.symsF ∪ r.β.symsF ∪ r.ψ.symsF)
  nlinarith

theorem wOfL_le {l : List (ExReq (extV τ ℕ) ℕ)} {B : ℕ} (hB : 1 ≤ B)
    (h : ∀ r ∈ l, r.toFml.size ≤ B) : wOfL l ≤ B := by
  induction l with
  | nil => exact hB
  | cons r l ih =>
    have h1 := h r (List.mem_cons_self ..)
    have h2 := card_freeVars_le_size r.β
    rw [size_exReq] at h1
    exact max_le (by omega) (ih fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

end NFBounds

end UGF

end Dissertation
