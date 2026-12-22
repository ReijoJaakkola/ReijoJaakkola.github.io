import OpenProblems.DescGraph.Syntax
import Mathlib.Data.Finset.Option
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# 014: counting short sentences

The lower bounds of *Graph description complexity* (the Theorem of its Section "A uniform upper
bound and the typical lower bound") and of *Description complexity beyond graphs* (Theorem
`new:polycomp`) count sentences. This file proves the counting with explicit constants.

* **Unique readability.** A formula is determined by its prefix (Polish) notation `toks φ`, a list
  of `φ.size` tokens (`toks_append_inj`). Padding the list with `none` to length `L` gives the code
  `code L φ : Fin L → Option (Tok τ)`, injective on formulas of size at most `L` (`code_inj`).
* **Renaming.** A sentence of size at most `L` has the same models as a formula of the same size
  whose variables are all below `L` (`exists_small_rename` and `card_vars_lt_of_sentence` in
  `OpenProblems.DescGraph.Syntax`). The codes of such formulas lie in `codeSet L L`, a set of
  `(|tokSet L| + 1)^L ≤ sentBound τ L` elements, where `tokSet L` is the set of tokens with
  variables below `L` (`card_tokSet_le`).
* **Classes and labeled structures.** A sentence that defines `I` among the structures in a
  comparison class `P` (`DefinesIn P φ I`) determines the isomorphism class of `I`. Hence the
  structures `I` of a set `𝒮 ⊆ P` that have defining sentences of size at most `L` fall into at most
  `sentBound τ L` isomorphism classes (`card_classes_le`). Each class has at most `n!` members on
  `Fin n` (`card_le_factorial_mul`). The comparison class is a parameter so that the same lemma
  serves for all structures on `Fin n` and for simple graphs.
* **Arithmetic.** `sentBound τ L · n! · 2^⌊n^r/(2m)⌋ ≤ 2^⌊n^r/m⌋` whenever
  `lowConst τ r m · L · ⌊log₂ n⌋ ≤ n^r` and `64 m² ≤ n` (`sentBound_mul_le`). Here
  `lowConst τ r m = 4m(κ + 2r²)` with `κ = ⌊log₂(2σ + 7)⌋ + 1` and `σ` the number of symbols.
  The manuscripts' bound `2^{O(L log(L+2))}` on the number of sentences appears as
  `sentBound τ L ≤ ((2σ + 7) L^r)^L` (`sentBound_le`).
-/

namespace OpenProblems

open Dissertation FO

namespace DescGraph

variable {τ : Vocab}

/-! ### Prefix notation -/

/-- The labels of the nodes of a formula. -/
inductive Tok (τ : Vocab) : Type
  | rel (R : τ.Sym) (xs : Fin (τ.arity R) → ℕ)
  | nrel (R : τ.Sym) (xs : Fin (τ.arity R) → ℕ)
  | eq (x y : ℕ)
  | neq (x y : ℕ)
  | and
  | or
  | ex (x : ℕ)
  | all (x : ℕ)

/-- The prefix (Polish) notation of a formula: the labels of its nodes in preorder. -/
def toks : Fml τ → List (Tok τ)
  | .rel R xs => [.rel R xs]
  | .nrel R xs => [.nrel R xs]
  | .eq x y => [.eq x y]
  | .neq x y => [.neq x y]
  | .and φ ψ => .and :: (toks φ ++ toks ψ)
  | .or φ ψ => .or :: (toks φ ++ toks ψ)
  | .ex x φ => .ex x :: toks φ
  | .all x φ => .all x :: toks φ

theorem length_toks : ∀ φ : Fml τ, (toks φ).length = φ.size
  | .rel _ _ => rfl
  | .nrel _ _ => rfl
  | .eq _ _ => rfl
  | .neq _ _ => rfl
  | .and φ ψ => by
      simp only [toks, List.length_cons, List.length_append, length_toks φ, length_toks ψ,
        Fml.size]
  | .or φ ψ => by
      simp only [toks, List.length_cons, List.length_append, length_toks φ, length_toks ψ,
        Fml.size]
  | .ex _ φ => by simp only [toks, List.length_cons, length_toks φ, Fml.size]
  | .all _ φ => by simp only [toks, List.length_cons, length_toks φ, Fml.size]

/-- **Unique readability** of prefix notation. -/
theorem toks_append_inj : ∀ (φ ψ : Fml τ) (l l' : List (Tok τ)),
    toks φ ++ l = toks ψ ++ l' → φ = ψ ∧ l = l'
  | .rel R xs, ψ, l, l', h => by
      cases ψ with
      | rel R' xs' =>
        simp only [toks, List.singleton_append, List.cons.injEq, Tok.rel.injEq] at h
        obtain ⟨⟨rfl, h1⟩, rfl⟩ := h
        obtain rfl := eq_of_heq h1
        exact ⟨rfl, rfl⟩
      | _ => simp [toks] at h
  | .nrel R xs, ψ, l, l', h => by
      cases ψ with
      | nrel R' xs' =>
        simp only [toks, List.singleton_append, List.cons.injEq, Tok.nrel.injEq] at h
        obtain ⟨⟨rfl, h1⟩, rfl⟩ := h
        obtain rfl := eq_of_heq h1
        exact ⟨rfl, rfl⟩
      | _ => simp [toks] at h
  | .eq x y, ψ, l, l', h => by
      cases ψ with
      | eq x' y' =>
        simp only [toks, List.singleton_append, List.cons.injEq, Tok.eq.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨rfl, rfl⟩
      | _ => simp [toks] at h
  | .neq x y, ψ, l, l', h => by
      cases ψ with
      | neq x' y' =>
        simp only [toks, List.singleton_append, List.cons.injEq, Tok.neq.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨rfl, rfl⟩
      | _ => simp [toks] at h
  | .and φ₁ φ₂, ψ, l, l', h => by
      cases ψ with
      | and ψ₁ ψ₂ =>
        simp only [toks, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
        obtain ⟨rfl, h2⟩ := toks_append_inj φ₁ ψ₁ _ _ h
        obtain ⟨rfl, rfl⟩ := toks_append_inj φ₂ ψ₂ _ _ h2
        exact ⟨rfl, rfl⟩
      | _ => simp [toks] at h
  | .or φ₁ φ₂, ψ, l, l', h => by
      cases ψ with
      | or ψ₁ ψ₂ =>
        simp only [toks, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
        obtain ⟨rfl, h2⟩ := toks_append_inj φ₁ ψ₁ _ _ h
        obtain ⟨rfl, rfl⟩ := toks_append_inj φ₂ ψ₂ _ _ h2
        exact ⟨rfl, rfl⟩
      | _ => simp [toks] at h
  | .ex x φ, ψ, l, l', h => by
      cases ψ with
      | ex y ψ =>
        simp only [toks, List.cons_append, List.cons.injEq, Tok.ex.injEq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨rfl, rfl⟩ := toks_append_inj φ ψ _ _ h
        exact ⟨rfl, rfl⟩
      | _ => simp [toks] at h
  | .all x φ, ψ, l, l', h => by
      cases ψ with
      | all y ψ =>
        simp only [toks, List.cons_append, List.cons.injEq, Tok.all.injEq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨rfl, rfl⟩ := toks_append_inj φ ψ _ _ h
        exact ⟨rfl, rfl⟩
      | _ => simp [toks] at h

/-! ### Codes -/

/-- The code of length `L` of a formula: its prefix notation, padded with `none`. -/
def code (L : ℕ) (φ : Fml τ) : Fin L → Option (Tok τ) := fun i => (toks φ)[i.1]?

/-- The code of length `L` is injective on the formulas of size at most `L`. -/
theorem code_inj {L : ℕ} {φ ψ : Fml τ} (hφ : φ.size ≤ L) (hψ : ψ.size ≤ L)
    (h : code L φ = code L ψ) : φ = ψ := by
  have : toks φ = toks ψ := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < L
    · exact congrFun h ⟨i, hi⟩
    · rw [List.getElem?_eq_none_iff.2 (by rw [length_toks]; omega),
        List.getElem?_eq_none_iff.2 (by rw [length_toks]; omega)]
  exact (toks_append_inj φ ψ [] [] (by simpa using this)).1

section TokSet

variable [Fintype τ.Sym]

open Classical in
/-- The tokens all of whose variables are below `M`. -/
noncomputable def tokSet (M : ℕ) : Finset (Tok τ) :=
  ((Finset.univ.sigma fun R : τ.Sym => Fintype.piFinset fun _ : Fin (τ.arity R) =>
      Finset.range M).image fun p => Tok.rel p.1 p.2) ∪
  ((Finset.univ.sigma fun R : τ.Sym => Fintype.piFinset fun _ : Fin (τ.arity R) =>
      Finset.range M).image fun p => Tok.nrel p.1 p.2) ∪
  ((Finset.range M ×ˢ Finset.range M).image fun p => Tok.eq p.1 p.2) ∪
  ((Finset.range M ×ˢ Finset.range M).image fun p => Tok.neq p.1 p.2) ∪
  ({Tok.and, Tok.or} : Finset (Tok τ)) ∪
  ((Finset.range M).image Tok.ex) ∪
  ((Finset.range M).image Tok.all)

variable (τ) in
/-- The number of tokens with variables below `M`, bounded: `2 ∑_R M^{ar R} + 2M² + 2M + 2`. -/
def tokCount (M : ℕ) : ℕ := 2 * ∑ R : τ.Sym, M ^ τ.arity R + 2 * M ^ 2 + 2 * M + 2

theorem card_tokSet_le (M : ℕ) : (tokSet (τ := τ) M).card ≤ tokCount τ M := by
  classical
  set S := (Finset.univ.sigma fun R : τ.Sym => Fintype.piFinset fun _ : Fin (τ.arity R) =>
      Finset.range M) with hS
  have hSc : S.card = ∑ R : τ.Sym, M ^ τ.arity R := by
    rw [hS, Finset.card_sigma]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Fintype.card_piFinset]
    simp
  set A1 := S.image fun p => Tok.rel p.1 p.2
  set A2 := S.image fun p => Tok.nrel p.1 p.2
  set A3 := (Finset.range M ×ˢ Finset.range M).image fun p => (Tok.eq p.1 p.2 : Tok τ)
  set A4 := (Finset.range M ×ˢ Finset.range M).image fun p => (Tok.neq p.1 p.2 : Tok τ)
  set A5 := ({Tok.and, Tok.or} : Finset (Tok τ))
  set A6 := (Finset.range M).image (Tok.ex : ℕ → Tok τ)
  set A7 := (Finset.range M).image (Tok.all : ℕ → Tok τ)
  have e : tokSet (τ := τ) M = A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6 ∪ A7 := by
    simp only [tokSet, A1, A2, A3, A4, A5, A6, A7, hS]
  rw [e]
  have u1 := Finset.card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6) A7
  have u2 := Finset.card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5) A6
  have u3 := Finset.card_union_le (A1 ∪ A2 ∪ A3 ∪ A4) A5
  have u4 := Finset.card_union_le (A1 ∪ A2 ∪ A3) A4
  have u5 := Finset.card_union_le (A1 ∪ A2) A3
  have u6 := Finset.card_union_le A1 A2
  have c1 : A1.card ≤ S.card := Finset.card_image_le
  have c2 : A2.card ≤ S.card := Finset.card_image_le
  have c3 : A3.card ≤ M ^ 2 := by
    refine Finset.card_image_le.trans ?_
    simp [Finset.card_product, sq]
  have c4 : A4.card ≤ M ^ 2 := by
    refine Finset.card_image_le.trans ?_
    simp [Finset.card_product, sq]
  have c5 : A5.card ≤ 2 := Finset.card_le_two
  have c6 : A6.card ≤ M := Finset.card_image_le.trans (by simp)
  have c7 : A7.card ≤ M := Finset.card_image_le.trans (by simp)
  unfold tokCount
  omega

theorem toks_mem_tokSet {M : ℕ} :
    ∀ (φ : Fml τ), (∀ z ∈ vars φ, z < M) → ∀ t ∈ toks φ, t ∈ tokSet M
  | .rel R xs, h, t, ht => by
      classical
      simp only [toks, List.mem_singleton] at ht
      subst ht
      simp only [tokSet, Finset.mem_union]
      left; left; left; left; left; left
      refine Finset.mem_image.2 ⟨⟨R, xs⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        Finset.mem_range]
      exact fun i => h _ (by simp [vars])
  | .nrel R xs, h, t, ht => by
      classical
      simp only [toks, List.mem_singleton] at ht
      subst ht
      simp only [tokSet, Finset.mem_union]
      left; left; left; left; left; right
      refine Finset.mem_image.2 ⟨⟨R, xs⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        Finset.mem_range]
      exact fun i => h _ (by simp [vars])
  | .eq x y, h, t, ht => by
      classical
      simp only [toks, List.mem_singleton] at ht
      subst ht
      simp only [tokSet, Finset.mem_union]
      left; left; left; left; right
      refine Finset.mem_image.2 ⟨(x, y), ?_, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨h x (by simp [vars]), h y (by simp [vars])⟩
  | .neq x y, h, t, ht => by
      classical
      simp only [toks, List.mem_singleton] at ht
      subst ht
      simp only [tokSet, Finset.mem_union]
      left; left; left; right
      refine Finset.mem_image.2 ⟨(x, y), ?_, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨h x (by simp [vars]), h y (by simp [vars])⟩
  | .and φ ψ, h, t, ht => by
      classical
      simp only [toks, List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | ht | ht
      · simp [tokSet]
      · exact toks_mem_tokSet φ (fun z hz => h z (by simp [vars, hz])) t ht
      · exact toks_mem_tokSet ψ (fun z hz => h z (by simp [vars, hz])) t ht
  | .or φ ψ, h, t, ht => by
      classical
      simp only [toks, List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | ht | ht
      · simp [tokSet]
      · exact toks_mem_tokSet φ (fun z hz => h z (by simp [vars, hz])) t ht
      · exact toks_mem_tokSet ψ (fun z hz => h z (by simp [vars, hz])) t ht
  | .ex x φ, h, t, ht => by
      classical
      simp only [toks, List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp only [tokSet, Finset.mem_union]
        left; right
        exact Finset.mem_image.2 ⟨x, Finset.mem_range.2 (h x (by simp [vars])), rfl⟩
      · exact toks_mem_tokSet φ (fun z hz => h z (by simp [vars, hz])) t ht
  | .all x φ, h, t, ht => by
      classical
      simp only [toks, List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp only [tokSet, Finset.mem_union]
        right
        exact Finset.mem_image.2 ⟨x, Finset.mem_range.2 (h x (by simp [vars])), rfl⟩
      · exact toks_mem_tokSet φ (fun z hz => h z (by simp [vars, hz])) t ht

/-- The codes of length `L` whose tokens have variables below `M`. -/
noncomputable def codeSet (L M : ℕ) : Finset (Fin L → Option (Tok τ)) :=
  Fintype.piFinset fun _ => Finset.insertNone (tokSet M)

theorem card_codeSet (L M : ℕ) : (codeSet (τ := τ) L M).card = ((tokSet (τ := τ) M).card + 1) ^ L := by
  simp [codeSet, Fintype.card_piFinset, Finset.card_insertNone]

theorem code_mem_codeSet {L M : ℕ} {φ : Fml τ} (h : ∀ z ∈ vars φ, z < M) :
    code L φ ∈ codeSet L M := by
  rw [codeSet, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_insertNone]
  intro t ht
  exact toks_mem_tokSet φ h t (List.mem_of_getElem? (Option.mem_def.1 ht))

variable (τ) in
/-- The bound on the number of sentences of size at most `L`, up to renaming. -/
def sentBound (L : ℕ) : ℕ := (tokCount τ L + 1) ^ L

/-! ### Counting classes and labeled structures -/

/-- `φ` defines `I` among the structures on `Fin n` that satisfy `P` (the comparison class). -/
def DefinesIn {n : ℕ} (P : τ.Interp (Fin n) → Prop) (φ : Fml τ) (I : τ.Interp (Fin n)) : Prop :=
  ∀ J, P J → (Models J φ ↔ Nonempty (Iso J I))

omit [Fintype τ.Sym] in
theorem definesAmongCard_iff {φ : Fml τ} {n : ℕ} {I : τ.Interp (Fin n)} :
    DefinesAmongCard φ n I ↔ φ.IsSentence ∧ DefinesIn (fun _ => True) φ I := by
  simp [DefinesAmongCard, DefinesIn]

open Classical in
/-- **Counting classes.** The structures of `𝒮 ⊆ P` that have defining sentences (among `P`) of
size at most `L` fall into at most `sentBound τ L` isomorphism classes. -/
theorem card_classes_le {n L : ℕ} (P : τ.Interp (Fin n) → Prop)
    (𝒮 : Finset (τ.Interp (Fin n))) (hP : ∀ I ∈ 𝒮, P I)
    (hdef : ∀ I ∈ 𝒮, ∃ φ : Fml τ, φ.IsSentence ∧ φ.size ≤ L ∧ DefinesIn P φ I) :
    (𝒮.image (Quotient.mk (isoSetoid (Fin n)))).card ≤ sentBound τ L := by
  have hdef' : ∀ I ∈ 𝒮, ∃ ψ : Fml τ, ψ.size ≤ L ∧ (∀ z ∈ vars ψ, z < L) ∧ DefinesIn P ψ I := by
    intro I hI
    obtain ⟨φ, hs, hL, hd⟩ := hdef I hI
    obtain ⟨ψ, hsz, hv, hm⟩ := exists_small_rename.{0} φ
    have hc := card_vars_lt_of_sentence hs
    refine ⟨ψ, by omega, fun z hz => by have := hv z hz; omega,
      fun J hJ => (hm J).trans (hd J hJ)⟩
  have : Nonempty (Fml τ) := ⟨top⟩
  choose! ψ hψL hψv hψd using hdef'
  let k : Quotient (isoSetoid (τ := τ) (Fin n)) → Fin L → Option (Tok τ) := fun κ =>
    if h : ∃ I ∈ 𝒮, Quotient.mk _ I = κ then code L (ψ h.choose) else fun _ => none
  calc (𝒮.image (Quotient.mk (isoSetoid (Fin n)))).card
      ≤ (codeSet (τ := τ) L L).card := by
        refine Finset.card_le_card_of_injOn k ?_ ?_
        · intro κ hκ
          have h : ∃ I ∈ 𝒮, Quotient.mk _ I = κ := by simpa using hκ
          simp only [k, h, dite_true]
          exact code_mem_codeSet (hψv _ h.choose_spec.1)
        · intro κ₁ hκ₁ κ₂ hκ₂ he
          have h₁ : ∃ I ∈ 𝒮, Quotient.mk _ I = κ₁ := by simpa using hκ₁
          have h₂ : ∃ I ∈ 𝒮, Quotient.mk _ I = κ₂ := by simpa using hκ₂
          simp only [k, h₁, h₂, dite_true] at he
          obtain ⟨hI₁, hk₁⟩ := h₁.choose_spec
          obtain ⟨hI₂, hk₂⟩ := h₂.choose_spec
          have hψ := code_inj (hψL _ hI₁) (hψL _ hI₂) he
          rw [← hk₁, ← hk₂]
          apply Quotient.sound
          have hm : Models h₁.choose (ψ h₁.choose) :=
            ((hψd _ hI₁) _ (hP _ hI₁)).2 ⟨isoRefl _⟩
          rw [hψ] at hm
          exact ((hψd _ hI₂) _ (hP _ hI₁)).1 hm
    _ = ((tokSet (τ := τ) L).card + 1) ^ L := card_codeSet L L
    _ ≤ sentBound τ L := Nat.pow_le_pow_left (by have := card_tokSet_le (τ := τ) L; omega) L

end TokSet

open Classical in
/-- **Labeled structures.** An isomorphism class of structures on `Fin n` has at most `n!`
members. -/
theorem card_le_factorial_mul {n : ℕ} (𝒮 : Finset (τ.Interp (Fin n))) :
    𝒮.card ≤ n.factorial * (𝒮.image (Quotient.mk (isoSetoid (Fin n)))).card := by
  refine Finset.card_le_mul_card_image 𝒮 n.factorial fun κ hκ => ?_
  obtain ⟨I₀, -, rfl⟩ := Finset.mem_image.1 hκ
  calc (𝒮.filter fun I => Quotient.mk (isoSetoid (Fin n)) I = Quotient.mk _ I₀).card
      ≤ ((Finset.univ : Finset (Equiv.Perm (Fin n))).image fun e => pull e I₀).card := by
        refine Finset.card_le_card fun I hI => ?_
        rw [Finset.mem_filter] at hI
        obtain ⟨e⟩ := Quotient.exact hI.2
        exact Finset.mem_image.2 ⟨e.toEquiv, Finset.mem_univ _, (eq_pull_of_iso e).symm⟩
    _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_image_le
    _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-! ### The number of structures -/

section Card

variable [Fintype τ.Sym] [DecidableEq τ.Sym]

theorem card_interp (n : ℕ) :
    Fintype.card (τ.Interp (Fin n)) = ∏ R : τ.Sym, 2 ^ (n ^ τ.arity R) := by
  simp [Vocab.Interp, Fintype.card_pi, Fintype.card_prop]

/-- There are at least `2^(n^r)` structures on `Fin n` when a symbol has arity `r`. -/
theorem pow_le_card_interp (n : ℕ) (R₀ : τ.Sym) :
    2 ^ (n ^ τ.arity R₀) ≤ Fintype.card (τ.Interp (Fin n)) := by
  rw [card_interp]
  exact Finset.single_le_prod (f := fun R => 2 ^ (n ^ τ.arity R)) (fun R _ => Nat.one_le_two_pow)
    (Finset.mem_univ R₀)

end Card

/-! ### Arithmetic -/

theorem sq_succ_le_four_mul_two_pow : ∀ ℓ : ℕ, (ℓ + 1) ^ 2 ≤ 4 * 2 ^ ℓ
  | 0 => by norm_num
  | k + 1 => by
      have ih := sq_succ_le_four_mul_two_pow k
      have h : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      rw [h2]
      nlinarith

/-- For `n ≥ 64 m²`, `4m(⌊log₂ n⌋ + 1) ≤ n`. -/
theorem four_mul_log_le {m n : ℕ} (hmn : 64 * m ^ 2 ≤ n) : 4 * m * (Nat.log 2 n + 1) ≤ n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hn : n ≠ 0 := by
    intro h0
    have : 0 < 64 * m ^ 2 := by positivity
    omega
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
  have h2 := sq_succ_le_four_mul_two_pow (Nat.log 2 n)
  have h3 : (4 * m * (Nat.log 2 n + 1)) ^ 2 ≤ n ^ 2 := by
    calc (4 * m * (Nat.log 2 n + 1)) ^ 2 = 16 * m ^ 2 * (Nat.log 2 n + 1) ^ 2 := by ring
      _ ≤ 16 * m ^ 2 * (4 * n) := by
        apply Nat.mul_le_mul_left; omega
      _ = 64 * m ^ 2 * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hmn
      _ = n ^ 2 := by ring
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h3

/-- `κ σ = ⌊log₂(2σ + 7)⌋ + 1`, so that `2σ + 7 < 2^(κ σ)`. -/
def kappa (σ : ℕ) : ℕ := Nat.log 2 (2 * σ + 7) + 1

/-- The arithmetic of the lower bounds. -/
theorem arith {σ r m n L : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) (hn2 : 2 ≤ n)
    (hn : 4 * m * (Nat.log 2 n + 1) ≤ n)
    (hL : 4 * m * (kappa σ + 2 * r ^ 2) * L * Nat.log 2 n ≤ n ^ r) :
    ((2 * σ + 7) * L ^ r) ^ L * n.factorial * 2 ^ (n ^ r / (2 * m)) ≤ 2 ^ (n ^ r / m) := by
  set ℓ := Nat.log 2 n with hℓ
  have hℓ1 : 1 ≤ ℓ := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn2)
  have hnlt : n < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hK : 2 * σ + 7 < 2 ^ kappa σ := Nat.lt_pow_succ_log_self (by norm_num) _
  set κ := kappa σ with hκ
  have hpos : 1 ≤ 4 * m * (κ + 2 * r ^ 2) * ℓ := by
    have : 1 ≤ κ + 2 * r ^ 2 := by rw [hκ]; unfold kappa; omega
    have h4m : 1 ≤ 4 * m := by omega
    calc 1 = 1 * 1 * 1 := by norm_num
      _ ≤ 4 * m * (κ + 2 * r ^ 2) * ℓ := by gcongr
  have hLn : L ≤ n ^ r := by
    calc L = L * 1 := by ring
      _ ≤ L * (4 * m * (κ + 2 * r ^ 2) * ℓ) := Nat.mul_le_mul_left L hpos
      _ = 4 * m * (κ + 2 * r ^ 2) * L * ℓ := by ring
      _ ≤ n ^ r := hL
  have hL2 : L ^ r ≤ 2 ^ ((ℓ + 1) * r * r) := by
    have h1 : L ≤ 2 ^ ((ℓ + 1) * r) := by
      calc L ≤ n ^ r := hLn
        _ ≤ (2 ^ (ℓ + 1)) ^ r := Nat.pow_le_pow_left hnlt.le r
        _ = 2 ^ ((ℓ + 1) * r) := by rw [← pow_mul]
    calc L ^ r ≤ (2 ^ ((ℓ + 1) * r)) ^ r := Nat.pow_le_pow_left h1 r
      _ = 2 ^ ((ℓ + 1) * r * r) := by rw [← pow_mul]
  have hA : ((2 * σ + 7) * L ^ r) ^ L ≤ 2 ^ (L * (κ + (ℓ + 1) * r * r)) := by
    calc ((2 * σ + 7) * L ^ r) ^ L ≤ (2 ^ κ * 2 ^ ((ℓ + 1) * r * r)) ^ L :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hK.le hL2) L
      _ = 2 ^ (L * (κ + (ℓ + 1) * r * r)) := by
          rw [← pow_add, ← pow_mul, mul_comm]
  have hB : n.factorial ≤ 2 ^ ((ℓ + 1) * n) := by
    calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (2 ^ (ℓ + 1)) ^ n := Nat.pow_le_pow_left hnlt.le n
      _ = 2 ^ ((ℓ + 1) * n) := by rw [← pow_mul]
  have hE : L * (κ + (ℓ + 1) * r * r) + (ℓ + 1) * n + n ^ r / (2 * m) ≤ n ^ r / m := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : 4 * m * (L * (κ + (ℓ + 1) * r * r)) ≤ n ^ r := by
      have hκℓ : κ ≤ ℓ * κ := Nat.le_mul_of_pos_left κ hℓ1
      have hrr : (ℓ + 1) * r * r ≤ ℓ * (2 * r ^ 2) := by
        have : ℓ + 1 ≤ 2 * ℓ := by omega
        calc (ℓ + 1) * r * r ≤ (2 * ℓ) * r * r := by gcongr
          _ = ℓ * (2 * r ^ 2) := by ring
      calc 4 * m * (L * (κ + (ℓ + 1) * r * r))
          ≤ 4 * m * (L * (ℓ * κ + ℓ * (2 * r ^ 2))) := by gcongr
        _ = 4 * m * (κ + 2 * r ^ 2) * L * ℓ := by ring
        _ ≤ n ^ r := hL
    have h2 : 4 * m * ((ℓ + 1) * n) ≤ n ^ r := by
      calc 4 * m * ((ℓ + 1) * n) = (4 * m * (ℓ + 1)) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hn
        _ = n ^ 2 := by ring
        _ ≤ n ^ r := Nat.pow_le_pow_right (by omega) hr
    have h3 : n ^ r / (2 * m) * (2 * m) ≤ n ^ r := Nat.div_mul_le_self _ _
    nlinarith
  calc ((2 * σ + 7) * L ^ r) ^ L * n.factorial * 2 ^ (n ^ r / (2 * m))
      ≤ 2 ^ (L * (κ + (ℓ + 1) * r * r)) * 2 ^ ((ℓ + 1) * n) * 2 ^ (n ^ r / (2 * m)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hA hB) le_rfl
    _ = 2 ^ (L * (κ + (ℓ + 1) * r * r) + (ℓ + 1) * n + n ^ r / (2 * m)) := by
        rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ (n ^ r / m) := Nat.pow_le_pow_right (by norm_num) hE

section Bounds

variable [Fintype τ.Sym]

/-- The bound `2^{O(L log(L + 2))}` of the manuscripts: `sentBound τ L ≤ ((2σ + 7) L^r)^L` when
all arities are at most `r ≥ 2`. -/
theorem sentBound_le {r : ℕ} (hr : 2 ≤ r) (har : ∀ R, τ.arity R ≤ r) (L : ℕ) :
    sentBound τ L ≤ ((2 * Fintype.card τ.Sym + 7) * L ^ r) ^ L := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [sentBound]
  unfold sentBound tokCount
  apply Nat.pow_le_pow_left
  have h1 : ∑ R : τ.Sym, L ^ τ.arity R ≤ Fintype.card τ.Sym * L ^ r := by
    calc ∑ R : τ.Sym, L ^ τ.arity R ≤ ∑ _R : τ.Sym, L ^ r :=
          Finset.sum_le_sum fun R _ => Nat.pow_le_pow_right hL (har R)
      _ = Fintype.card τ.Sym * L ^ r := by simp
  have h2 : L ^ 2 ≤ L ^ r := Nat.pow_le_pow_right hL hr
  have h3 : L ≤ L ^ r := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ r := Nat.pow_le_pow_right hL (by omega)
  have h4 : 1 ≤ L ^ r := Nat.one_le_pow _ _ hL
  nlinarith

variable (τ) in
/-- The constant of the lower bounds, `4m(κ + 2r²)` with `κ = ⌊log₂(2σ + 7)⌋ + 1`. -/
def lowConst (r m : ℕ) : ℕ := 4 * m * (kappa (Fintype.card τ.Sym) + 2 * r ^ 2)

/-- The main inequality of the lower bounds. -/
theorem sentBound_mul_le {r m n L : ℕ} (hr : 2 ≤ r) (har : ∀ R, τ.arity R ≤ r) (hm : 1 ≤ m)
    (hn : 64 * m ^ 2 ≤ n) (hL : lowConst τ r m * L * Nat.log 2 n ≤ n ^ r) :
    sentBound τ L * n.factorial * 2 ^ (n ^ r / (2 * m)) ≤ 2 ^ (n ^ r / m) := by
  have hn2 : 2 ≤ n := by nlinarith
  calc sentBound τ L * n.factorial * 2 ^ (n ^ r / (2 * m))
      ≤ ((2 * Fintype.card τ.Sym + 7) * L ^ r) ^ L * n.factorial * 2 ^ (n ^ r / (2 * m)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (sentBound_le hr har L) le_rfl) le_rfl
    _ ≤ 2 ^ (n ^ r / m) := arith hr hm hn2 (four_mul_log_le hn) hL

end Bounds

end DescGraph

end OpenProblems
