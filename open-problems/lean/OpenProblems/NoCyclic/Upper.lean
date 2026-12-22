import OpenProblems.NoCyclic.Transfer
import OpenProblems.NoCyclic.TranslSize

/-!
# 002: the upper bound, explicit arities

002 (`GRA-Without-Cyclic-Permutation`), Theorem `rot:thm`, upper bound, for explicit arities:
every satisfiable term of `G(e, s, I, ¬, J, ∃)` has a model of size `2 ^ poly(n)`, and
satisfiability coincides with finite satisfiability.

The proof follows the manuscript (Section "The upper bound", final paragraph). Close the term by
projections. Compile it into chain definitions (Lemma `rot:lem:prod`, `lemma_prod`). Translate the
definitions into the ordered algebra `G(s, I, ¬, C, ∩, ∃)` (`transl`); a model of the input gives
a model of the translation (`forward_model`). The small-model theorem of the ordered algebra
(`Ord.thesis_6_13`) gives a small model of the translation, and Lemma `rot:lem:eq` (`lemma_eq`)
turns it into a model of the definitions on a subset of its domain.

* `upper_closed`: for closed terms, the explicit bound `2 ^ (2 ^ 35 * W ^ 8)`, where
  `W = T.size + Ord.maxAr T + 1`, `T.size` is the number of nodes and `Ord.maxAr T` the largest
  arity of a subterm.
* `upper_bound`: for all terms, the explicit bound `2 ^ (2 ^ 43 * W ^ 8)`.
* `upper_bound_explicitLen`: in terms of the length `explicitLen T` of the term with every leaf
  arity written in unary, the bound `2 ^ (2 ^ 59 * explicitLen T ^ 8)`.
* `sat_iff_finSat`: satisfiability and finite satisfiability coincide on the fragment.

Binary arity declarations are treated in `OpenProblems.NoCyclic.Arity`.
-/

namespace OpenProblems

open Dissertation GRA

namespace NoCyclic

open Term

variable {τ : Vocab}

theorem hasModelOfSize_mono {T : Term τ} {n n' : ℕ} (h : HasModelOfSize T n) (hn : n ≤ n') :
    HasModelOfSize T n' := by
  obtain ⟨m, hm, hmn, I, l, hl⟩ := h
  exact ⟨m, hm, hmn.trans hn, I, l, hl⟩

theorem subterms_iterate_proj (T : Term τ) (j : ℕ) :
    ∀ ψ ∈ Ord.subterms (proj^[j] T), ψ.arity ≤ Ord.maxAr T := by
  induction j with
  | zero =>
    intro ψ hψ
    exact Ord.arity_le_maxAr hψ
  | succ j ih =>
    intro ψ hψ
    rw [Function.iterate_succ_apply'] at hψ
    simp only [Ord.subterms, List.mem_cons] at hψ
    rcases hψ with rfl | hψ
    · have := ih _ (Ord.mem_subterms_self _)
      show (proj^[j] T).arity - 1 ≤ Ord.maxAr T
      omega
    · exact ih ψ hψ

theorem maxAr_iterate_proj_le (T : Term τ) (j : ℕ) : Ord.maxAr (proj^[j] T) ≤ Ord.maxAr T := by
  rw [Ord.maxAr, foldr_max_le_iff]
  intro x hx
  obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hx
  exact subterms_iterate_proj T j ψ hψ

/-- The arithmetic of the bound for closed terms. -/
theorem arith_closed {s a N L S m : ℕ} (hN : N ≤ 2 * s) (hL : L ≤ s)
    (hS : S ≤ 610 * (N + L + a + 2) ^ 4) (hm : m ≤ a + 2) :
    9 * (S + m + 1) ^ 2 ≤ 2 ^ 35 * (s + a + 1) ^ 8 := by
  have hY : N + L + a + 2 ≤ 3 * (s + a + 1) := by omega
  have hY4 : (N + L + a + 2) ^ 4 ≤ (3 * (s + a + 1)) ^ 4 := Nat.pow_le_pow_left hY 4
  have e1 : (3 * (s + a + 1)) ^ 4 = 81 * (s + a + 1) ^ 4 := by ring
  have hW : s + a + 1 ≤ (s + a + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h1 : S + m + 1 ≤ 49413 * (s + a + 1) ^ 4 := by
    rw [e1] at hY4
    omega
  calc 9 * (S + m + 1) ^ 2 ≤ 9 * (49413 * (s + a + 1) ^ 4) ^ 2 := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left h1 2
    _ = 21974801121 * (s + a + 1) ^ 8 := by ring
    _ ≤ 2 ^ 35 * (s + a + 1) ^ 8 := by
        apply Nat.mul_le_mul_right
        norm_num

/-- **Theorem `rot:thm`, upper bound, closed terms.** A satisfiable closed term `T` of
`G(e, s, I, ¬, J, ∃)` has a model with at most `2 ^ (2 ^ 35 * (T.size + Ord.maxAr T + 1) ^ 8)`
elements. -/
theorem upper_closed (T : Term τ) (hT : T.Uses rotOps) (h0 : T.arity = 0) (hsat : Sat T) :
    HasModelOfSize T (2 ^ (2 ^ 35 * (T.size + Ord.maxAr T + 1) ^ 8)) := by
  obtain ⟨hwf, hne, hout, hsem, hlen, hsteps⟩ := lemma_prod T hT h0
  obtain ⟨A, hA, I, l, hl⟩ := hsat
  have hl0 : l = [] := List.length_eq_zero_iff.mp ((holds_length _ hl).trans h0)
  subst hl0
  obtain ⟨ν, hs⟩ := exists_sats I Eq (defsOf T) hwf.names_lt
  have hfin : ν ((defsOf T).length - 1) [] := (hsem I ν hs).mpr hl
  obtain ⟨J, hJ⟩ := forward_model (defsOf T) hwf hne hout I ν hs hfin
  have hM : ∀ c ∈ defsOf T, ∀ j, c.arAt j ≤ Ord.maxAr T := fun c hc => (hsteps c hc).2
  have hsat' : Sat (transl (defsOf T)) := ⟨A, hA, J, [], hJ⟩
  have hsmall := Ord.thesis_6_13 _ (uses_transl _ hM) hsat'
  obtain ⟨B, hBf, hBn, I', ν', hcard, hs', hfin'⟩ := (lemma_eq _ hwf hne hout).2 _ hsmall
  have hT' : Holds I' T [] := (hsem I' ν' hs').mp hfin'
  apply hasModelOfSize_mono (hasModelOfSize_of_fintype I' [] hT' hcard)
  apply Nat.pow_le_pow_right (by norm_num)
  have hL : maxLen (defsOf T) ≤ T.size := by
    rw [maxLen, foldr_max_le_iff]
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact (hsteps c hc).1
  exact arith_closed hlen hL (size_transl_le _ hM) (maxAr_transl_le _ hM)

/-- **Theorem `rot:thm`, upper bound** (explicit arities). A satisfiable term `T` of
`G(e, s, I, ¬, J, ∃)` has a model with at most `2 ^ (2 ^ 43 * (T.size + Ord.maxAr T + 1) ^ 8)`
elements, where `T.size` is the number of nodes of `T` and `Ord.maxAr T` the largest arity of a
subterm. -/
theorem upper_bound (T : Term τ) (hT : T.Uses rotOps) (hsat : Sat T) :
    HasModelOfSize T (2 ^ (2 ^ 43 * (T.size + Ord.maxAr T + 1) ^ 8)) := by
  have hT' : (proj^[T.arity] T).Uses rotOps :=
    Ord.uses_iterate_proj (by simp [rotOps]) hT T.arity
  have h0 : (proj^[T.arity] T).arity = 0 := by
    rw [Ord.arity_iterate_proj]
    omega
  have hsat' : Sat (proj^[T.arity] T) := by
    obtain ⟨A, hA, I, l, hl⟩ := hsat
    refine ⟨A, hA, I, [], ?_⟩
    rw [Ord.holds_iterate_proj T T.arity le_rfl]
    exact ⟨l, holds_length _ hl, by simpa using hl⟩
  obtain ⟨m, hm, hmn, J, l', hl'⟩ := upper_closed _ hT' h0 hsat'
  have hl'0 : l' = [] := List.length_eq_zero_iff.mp ((holds_length _ hl').trans h0)
  subst hl'0
  rw [Ord.holds_iterate_proj T T.arity le_rfl] at hl'
  obtain ⟨l, _, hl⟩ := hl'
  refine ⟨m, hm, hmn.trans ?_, J, [] ++ l, hl⟩
  apply Nat.pow_le_pow_right (by norm_num)
  have hk : T.arity ≤ Ord.maxAr T := Ord.arity_le_maxAr (Ord.mem_subterms_self T)
  have hs := Ord.size_iterate_proj T T.arity
  have ha := maxAr_iterate_proj_le T T.arity
  have h2 : (proj^[T.arity] T).size + Ord.maxAr (proj^[T.arity] T) + 1 ≤
      2 * (T.size + Ord.maxAr T + 1) := by omega
  calc 2 ^ 35 * ((proj^[T.arity] T).size + Ord.maxAr (proj^[T.arity] T) + 1) ^ 8
      ≤ 2 ^ 35 * (2 * (T.size + Ord.maxAr T + 1)) ^ 8 := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left h2 8
    _ = 2 ^ 43 * (T.size + Ord.maxAr T + 1) ^ 8 := by ring

/-- **Theorem `rot:thm`: satisfiability and finite satisfiability coincide** on
`G(e, s, I, ¬, J, ∃)`. -/
theorem sat_iff_finSat (T : Term τ) (hT : T.Uses rotOps) : Sat T ↔ FinSat T := by
  constructor
  · intro h
    obtain ⟨m, hm, _, I, l, hl⟩ := upper_bound T hT h
    exact ⟨Fin m, ⟨⟨0, hm⟩⟩, inferInstance, I, l, hl⟩
  · rintro ⟨A, hA, _, I, l, hl⟩
    exact ⟨A, hA, I, l, hl⟩

/-! ### The length of a term with explicit arities -/

/-- The length of a term with explicit arities: one symbol for every node, and the arity of every
atom written in unary. -/
def explicitLen : Term τ → ℕ
  | atom R => τ.arity R + 1
  | diag => 1
  | swap T => explicitLen T + 1
  | eq T => explicitLen T + 1
  | subst T => explicitLen T + 1
  | neg T => explicitLen T + 1
  | join S T => explicitLen S + explicitLen T + 1
  | proj T => explicitLen T + 1
  | cyl T U => explicitLen T + explicitLen U + 1
  | inter S T => explicitLen S + explicitLen T + 1
  | test T P => explicitLen T + explicitLen P + 1

theorem size_le_explicitLen (T : Term τ) : T.size ≤ explicitLen T := by
  induction T <;> simp only [Term.size, explicitLen] <;> omega

theorem one_le_explicitLen (T : Term τ) : 1 ≤ explicitLen T := by
  cases T <;> simp only [explicitLen] <;> omega

theorem arity_le_explicitLen (T : Term τ) : T.arity ≤ 2 * explicitLen T := by
  induction T with
  | atom R => simp only [Term.arity, explicitLen]; omega
  | diag => simp only [Term.arity, explicitLen]; omega
  | swap T ih => simp only [Term.arity, explicitLen]; omega
  | eq T ih => simp only [Term.arity, explicitLen]; omega
  | subst T ih => simp only [Term.arity, explicitLen]; split_ifs <;> omega
  | neg T ih => simp only [Term.arity, explicitLen]; omega
  | join S T ihS ihT => simp only [Term.arity, explicitLen]; omega
  | proj T ih => simp only [Term.arity, explicitLen]; omega
  | cyl T U ihT ihU => simp only [Term.arity, explicitLen]; split_ifs <;> omega
  | inter S T ihS ihT => simp only [Term.arity, explicitLen]; split_ifs <;> omega
  | test T P ihT ihP => simp only [Term.arity, explicitLen]; omega

theorem explicitLen_subterms (T : Term τ) : ∀ ψ ∈ Ord.subterms T, explicitLen ψ ≤ explicitLen T := by
  induction T with
  | atom R => intro ψ hψ; simp only [Ord.subterms, List.mem_singleton] at hψ; rw [hψ]
  | diag => intro ψ hψ; simp only [Ord.subterms, List.mem_singleton] at hψ; rw [hψ]
  | swap T ih =>
    intro ψ hψ
    simp only [Ord.subterms, List.mem_cons] at hψ
    rcases hψ with rfl | hψ
    · exact le_rfl
    · have := ih ψ hψ; simp only [explicitLen]; omega
  | eq T ih =>
    intro ψ hψ
    simp only [Ord.subterms, List.mem_cons] at hψ
    rcases hψ with rfl | hψ
    · exact le_rfl
    · have := ih ψ hψ; simp only [explicitLen]; omega
  | subst T ih =>
    intro ψ hψ
    simp only [Ord.subterms, List.mem_cons] at hψ
    rcases hψ with rfl | hψ
    · exact le_rfl
    · have := ih ψ hψ; simp only [explicitLen]; omega
  | neg T ih =>
    intro ψ hψ
    simp only [Ord.subterms, List.mem_cons] at hψ
    rcases hψ with rfl | hψ
    · exact le_rfl
    · have := ih ψ hψ; simp only [explicitLen]; omega
  | join S T ihS ihT =>
    intro ψ hψ
    simp only [Ord.subterms, List.mem_cons, List.mem_append] at hψ
    rcases hψ with rfl | hψ | hψ
    · exact le_rfl
    · have := ihS ψ hψ; simp only [explicitLen]; omega
    · have := ihT ψ hψ; simp only [explicitLen]; omega
  | proj T ih =>
    intro ψ hψ
    simp only [Ord.subterms, List.mem_cons] at hψ
    rcases hψ with rfl | hψ
    · exact le_rfl
    · have := ih ψ hψ; simp only [explicitLen]; omega
  | cyl T U ihT ihU =>
    intro ψ hψ
    simp only [Ord.subterms, List.mem_cons, List.mem_append] at hψ
    rcases hψ with rfl | hψ | hψ
    · exact le_rfl
    · have := ihT ψ hψ; simp only [explicitLen]; omega
    · have := ihU ψ hψ; simp only [explicitLen]; omega
  | inter S T ihS ihT =>
    intro ψ hψ
    simp only [Ord.subterms, List.mem_cons, List.mem_append] at hψ
    rcases hψ with rfl | hψ | hψ
    · exact le_rfl
    · have := ihS ψ hψ; simp only [explicitLen]; omega
    · have := ihT ψ hψ; simp only [explicitLen]; omega
  | test T P ihT ihP =>
    intro ψ hψ
    simp only [Ord.subterms, List.mem_cons, List.mem_append] at hψ
    rcases hψ with rfl | hψ | hψ
    · exact le_rfl
    · have := ihT ψ hψ; simp only [explicitLen]; omega
    · have := ihP ψ hψ; simp only [explicitLen]; omega

theorem maxAr_le_explicitLen (T : Term τ) : Ord.maxAr T ≤ 2 * explicitLen T := by
  rw [Ord.maxAr, foldr_max_le_iff]
  intro x hx
  obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hx
  have h1 := arity_le_explicitLen ψ
  have h2 := explicitLen_subterms T ψ hψ
  omega

/-- **Theorem `rot:thm`, upper bound, in the length with explicit arities.** A satisfiable term `T`
of `G(e, s, I, ¬, J, ∃)` whose length with unary arities is `n = explicitLen T` has a model with at
most `2 ^ (2 ^ 59 * n ^ 8)` elements. -/
theorem upper_bound_explicitLen (T : Term τ) (hT : T.Uses rotOps) (hsat : Sat T) :
    HasModelOfSize T (2 ^ (2 ^ 59 * explicitLen T ^ 8)) := by
  apply hasModelOfSize_mono (upper_bound T hT hsat)
  apply Nat.pow_le_pow_right (by norm_num)
  have h1 := size_le_explicitLen T
  have h2 := maxAr_le_explicitLen T
  have h3 := one_le_explicitLen T
  have h4 : T.size + Ord.maxAr T + 1 ≤ 4 * explicitLen T := by omega
  calc 2 ^ 43 * (T.size + Ord.maxAr T + 1) ^ 8 ≤ 2 ^ 43 * (4 * explicitLen T) ^ 8 := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left h4 8
    _ = 2 ^ 59 * explicitLen T ^ 8 := by ring

end NoCyclic

end OpenProblems
