import OpenProblems.UGF1.ReductionBound
import Mathlib.Data.Nat.Log

/-!
# 005: small propositional interpolants give small interpolants

**Corollary `int:cor:conditional` of 005**, and the function `c_PL` of Theorem
`int:thm:reduction`.

* `PL.projItp F G`: the projection interpolant `⋁_β F[β]`, where `β` ranges over the assignments
  of truth constants to the variables of `F` that do not occur in `G`. It is an interpolant for
  every valid `F ⊨ G` (`PL.projItp_isInterp`), of DAG-size at most `2 (2^|F| (|F| + 1) + 1)`
  (`PL.dag_projItp_le`). So interpolants always exist (`PL.interpBound_proj`).
* `PL.cPL N`: the function `c_PL` of 005: the least `c` such that every valid implication of
  size at most `N` has an interpolant of DAG-size at most `c`. By `PL.interpBound_cPL` and
  `PL.cPL_max` it is the maximum, over these implications, of the least DAG-size of an
  interpolant; by `PL.cPL_le` it is below every `c` with `PL.InterpBound c`.
* `reduction_cPL`: Theorem `int:thm:reduction` with `c = c_PL`:
  `c_UGF₁(n) ≤ 2^(p(n)) (1 + c_PL(2^(p(n))))` with `p n = redP n = 245 (n + 4)³`.
* `conditional`: **Corollary `int:cor:conditional`**, the first statement: if
  `c_PL(N) ≤ 2^(C (log₂ N + 1)^d)` for all `N` (quasipolynomial DAG-size), then every valid
  implication between UGF₁ sentences of combined size at most `n` has a UGF₁ interpolant of
  DAG-size at most `2^(redP n + C (redP n + 1)^d + 1)`, a bound of the form `2^(n^O(1))`.
* `PL.isInterp_of_projection`: the propositional fact behind the second statement: every
  formula over common variables that computes the projection (whether the values of the
  variables outside `F.vars \ G.vars` extend to a valuation satisfying `F`) is an interpolant
  for `F ⊨ G`; this is the formula obtained by fixing the left-hand formula in a circuit for the
  projection. That such circuits have polynomial size under `NP ⊆ P/poly` is a statement about
  complexity classes and is not formalized.
-/

universe u

namespace OpenProblems

namespace UGF1

namespace PL

open scoped Classical

variable {α : Type}

/-! ### Sizes -/

theorem card_vars_le_size : ∀ F : PL α, F.vars.card ≤ F.size
  | var a => by simp [vars, size]
  | top => by simp [vars, size]
  | bot => by simp [vars, size]
  | neg F => by
    have := card_vars_le_size F
    simp only [vars, size]
    omega
  | conj F G => by
    have h1 := card_vars_le_size F
    have h2 := card_vars_le_size G
    have h3 := Finset.card_union_le F.vars G.vars
    simp only [vars, size]
    omega
  | disj F G => by
    have h1 := card_vars_le_size F
    have h2 := card_vars_le_size G
    have h3 := Finset.card_union_le F.vars G.vars
    simp only [vars, size]
    omega

theorem card_subF_le_size : ∀ F : PL α, F.subF.card ≤ F.size
  | var a => by simp [subF, size]
  | top => by simp [subF, size]
  | bot => by simp [subF, size]
  | neg F => by
    have h1 := card_subF_le_size F
    have h2 := Finset.card_insert_le (neg F) F.subF
    simp only [subF, size]
    omega
  | conj F G => by
    have h1 := card_subF_le_size F
    have h2 := card_subF_le_size G
    have h3 := Finset.card_union_le F.subF G.subF
    have h4 := Finset.card_insert_le (conj F G) (F.subF ∪ G.subF)
    simp only [subF, size]
    omega
  | disj F G => by
    have h1 := card_subF_le_size F
    have h2 := card_subF_le_size G
    have h3 := Finset.card_union_le F.subF G.subF
    have h4 := Finset.card_insert_le (disj F G) (F.subF ∪ G.subF)
    simp only [subF, size]
    omega

theorem dag_le_two_size (F : PL α) : F.dag ≤ 2 * F.size := by
  have := card_subF_le_size F
  unfold dag
  omega

/-! ### The projection interpolant -/

/-- The substitution of the truth constants given by `β` for the variables of `F` that do not
occur in `G`. -/
noncomputable def psub (F G : PL α) (β : ↥(F.vars \ G.vars) → Bool) (a : α) : PL α :=
  if h : a ∈ F.vars \ G.vars then (if β ⟨a, h⟩ then top else bot) else var a

theorem psub_leaf (F G : PL α) (β : ↥(F.vars \ G.vars) → Bool) (a : α) : (psub F G β a).Leaf := by
  unfold psub
  split_ifs <;> trivial

/-- **The projection interpolant** `⋁_β F[β]`. -/
noncomputable def projItp (F G : PL α) : PL α :=
  disjL ((Finset.univ : Finset (↥(F.vars \ G.vars) → Bool)).toList.map fun β =>
    subst (psub F G β) F)

theorem vars_projItp (F G : PL α) : ∀ a ∈ (projItp F G).vars, a ∈ F.vars ∧ a ∈ G.vars := by
  intro a ha
  obtain ⟨F', hF', ha⟩ := vars_disjL _ a ha
  obtain ⟨β, -, rfl⟩ := List.mem_map.1 hF'
  obtain ⟨b, hb, hab⟩ := vars_subst _ F a ha
  unfold psub at hab
  split_ifs at hab with h1 h2
  · simp [vars] at hab
  · simp [vars] at hab
  · simp only [vars, Finset.mem_singleton] at hab
    subst hab
    refine ⟨hb, ?_⟩
    by_contra hG
    exact h1 (Finset.mem_sdiff.2 ⟨hb, hG⟩)

/-- **The projection is an interpolant** for every valid implication. -/
theorem projItp_isInterp {F G : PL α} (h : Entails F G) : IsInterp F G (projItp F G) := by
  refine ⟨vars_projItp F G, fun v hv => ?_, fun v hv => ?_⟩
  · rw [projItp, eval_disjL]
    let β : ↥(F.vars \ G.vars) → Bool := fun x => decide (v x.1)
    refine ⟨_, List.mem_map.2 ⟨β, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩, ?_⟩
    rw [eval_subst]
    refine (eval_congr F fun a _ => ?_).1 hv
    show v a ↔ eval v (psub F G β a)
    unfold psub
    split_ifs with h1 h2
    · exact ⟨fun _ => trivial, fun _ => of_decide_eq_true h2⟩
    · exact ⟨fun hva => h2 (decide_eq_true hva), fun hf => hf.elim⟩
    · exact Iff.rfl
  · rw [projItp, eval_disjL] at hv
    obtain ⟨F', hF', hv'⟩ := hv
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 hF'
    rw [eval_subst] at hv'
    refine (eval_congr G fun a ha => ?_).1 (h _ hv')
    show eval v (psub F G β a) ↔ v a
    unfold psub
    rw [dif_neg (fun h' => (Finset.mem_sdiff.1 h').2 ha)]
    exact Iff.rfl

theorem size_projItp_le (F G : PL α) : (projItp F G).size ≤ 2 ^ F.size * (F.size + 1) + 1 := by
  unfold projItp
  refine (size_disjL_le _ F.size fun F' hF' => ?_).trans ?_
  · obtain ⟨β, -, rfl⟩ := List.mem_map.1 hF'
    exact (size_subst (psub_leaf F G β) F).le
  · rw [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe]
    have h1 : (F.vars \ G.vars).card ≤ F.size :=
      (Finset.card_le_card Finset.sdiff_subset).trans (card_vars_le_size F)
    have h2 : 2 ^ (F.vars \ G.vars).card ≤ 2 ^ F.size := Nat.pow_le_pow_right (by norm_num) h1
    have := Nat.mul_le_mul_right (F.size + 1) h2
    omega

theorem dag_projItp_le (F G : PL α) : (projItp F G).dag ≤ 2 * (2 ^ F.size * (F.size + 1) + 1) :=
  (dag_le_two_size _).trans (Nat.mul_le_mul_left 2 (size_projItp_le F G))

/-- **Interpolants exist**, of DAG-size at most `2 (2^N (N + 1) + 1)`. -/
theorem interpBound_proj : InterpBound fun N => 2 * (2 ^ N * (N + 1) + 1) := by
  intro N F G hN h
  refine ⟨projItp F G, projItp_isInterp h, (dag_projItp_le F G).trans ?_⟩
  have h1 : F.size ≤ N := by have := one_le_size G; omega
  have h2 : 2 ^ F.size ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) h1
  have h3 : 2 ^ F.size * (F.size + 1) ≤ 2 ^ N * (N + 1) := Nat.mul_le_mul h2 (by omega)
  show 2 * (2 ^ F.size * (F.size + 1) + 1) ≤ 2 * (2 ^ N * (N + 1) + 1)
  omega

/-! ### The function `c_PL` -/

/-- Every valid implication of size at most `N` has an interpolant of DAG-size at most `c0`. -/
def UnifBound (N c0 : ℕ) : Prop :=
  ∀ F G : PL ℕ, F.size + G.size ≤ N → Entails F G → ∃ I : PL ℕ, IsInterp F G I ∧ I.dag ≤ c0

theorem exists_unifBound (N : ℕ) : ∃ c0, UnifBound N c0 :=
  ⟨_, fun F G hN h => interpBound_proj N F G hN h⟩

/-- **The function `c_PL` of 005**: the least `c0` such that every valid implication of size at
most `N` has an interpolant of DAG-size at most `c0`. -/
noncomputable def cPL (N : ℕ) : ℕ := Nat.find (exists_unifBound N)

theorem interpBound_cPL : InterpBound cPL := fun N F G hN h =>
  Nat.find_spec (exists_unifBound N) F G hN h

theorem cPL_le {c : ℕ → ℕ} (hc : InterpBound c) (N : ℕ) : cPL N ≤ c N :=
  Nat.find_min' (exists_unifBound N) fun F G hN h => hc N F G hN h

/-- `c_PL(N)` is attained: below it, some valid implication of size at most `N` has no
interpolant of that DAG-size. -/
theorem cPL_max (N : ℕ) {c0 : ℕ} (h : c0 < cPL N) :
    ∃ F G : PL ℕ, F.size + G.size ≤ N ∧ Entails F G ∧ ∀ I, IsInterp F G I → c0 < I.dag := by
  by_contra hne
  apply Nat.find_min (exists_unifBound N) h
  intro F G hN hE
  by_contra hno
  exact hne ⟨F, G, hN, hE, fun I hI => Nat.lt_of_not_le fun hle => hno ⟨I, hI, hle⟩⟩

/-! ### Formulas computing the projection -/

/-- **A formula computing the projection is an interpolant** (proof of Corollary
`int:cor:conditional`). Let `F ⊨ G` be valid and let `I` be a formula over common variables of
`F` and `G` that is true under a valuation exactly when the valuation can be changed on the
variables of `F` not in `G` so that `F` becomes true. Then `I` is an interpolant. -/
theorem isInterp_of_projection [DecidableEq α] {F G I : PL α} (h : Entails F G)
    (hv : ∀ a ∈ I.vars, a ∈ F.vars ∧ a ∈ G.vars)
    (hI : ∀ v : α → Prop, eval v I ↔
      ∃ v' : α → Prop, (∀ a, a ∉ F.vars \ G.vars → (v' a ↔ v a)) ∧ eval v' F) :
    IsInterp F G I := by
  refine ⟨hv, fun v hF => (hI v).2 ⟨v, fun _ _ => Iff.rfl, hF⟩, fun v hIv => ?_⟩
  obtain ⟨v', hv', hF⟩ := (hI v).1 hIv
  exact (eval_congr G fun a ha => hv' a fun h' => (Finset.mem_sdiff.1 h').2 ha).1 (h v' hF)

/-- If for every valid implication `F ⊨ G` of size at most `N` some formula over common
variables of DAG-size at most `c N` computes the projection, then `InterpBound c`. With
`conditional_of_bound` this gives the second statement of Corollary `int:cor:conditional` from
small formulas (circuits) for the projection. -/
theorem interpBound_of_projection {c : ℕ → ℕ}
    (h : ∀ (N : ℕ) (F G : PL ℕ), F.size + G.size ≤ N → Entails F G → ∃ I : PL ℕ,
      (∀ a ∈ I.vars, a ∈ F.vars ∧ a ∈ G.vars) ∧
      (∀ v : ℕ → Prop, eval v I ↔
        ∃ v' : ℕ → Prop, (∀ a, a ∉ F.vars \ G.vars → (v' a ↔ v a)) ∧ eval v' F) ∧
      I.dag ≤ c N) :
    InterpBound c := fun N F G hN hE => by
  obtain ⟨I, hv, hI, hd⟩ := h N F G hN hE
  exact ⟨I, isInterp_of_projection hE hv hI, hd⟩

end PL

/-! ### Corollary `int:cor:conditional` -/

open Dissertation UGF Fml

section Cor

variable {τ : Vocab} {φ ψ : Fml τ ℕ}

/-- **Theorem `int:thm:reduction` with `c = c_PL`**: every valid implication between UGF₁
sentences of combined size at most `n` has a UGF₁ interpolant of DAG-size at most
`2^(p(n)) (1 + c_PL(2^(p(n))))`, where `p n = redP n = 245 (n + 4)³`. -/
theorem reduction_cPL (hτ : ∀ R, 0 < τ.arity R) (n : ℕ) (hφ : φ.IsUGF1) (hφs : φ.IsSentence)
    (hψ : ψ.IsUGF1) (hψs : ψ.IsSentence) (hn : φ.size + ψ.size ≤ n) (h : Entails.{u} φ ψ) :
    ∃ θ : Fml τ ℕ, θ.IsUGF1 ∧ θ.IsSentence ∧ θ.syms ⊆ φ.syms ∩ ψ.syms ∧
      Entails.{u} φ θ ∧ Entails.{u} θ ψ ∧ θ.dag ≤ 2 ^ redP n * (1 + PL.cPL (2 ^ redP n)) :=
  reduction_exists hτ PL.interpBound_cPL n hφ hφs hψ hψs hn h

/-- **005, Corollary `int:cor:conditional`.** If propositional interpolants have quasipolynomial
DAG-size, `c_PL(N) ≤ 2^(C (log₂ N + 1)^d)` for all `N`, then every valid implication between UGF₁
sentences of combined size at most `n` has a UGF₁ interpolant of DAG-size at most
`2^(redP n + C (redP n + 1)^d + 1)`, where `redP n = 245 (n + 4)³`. -/
theorem conditional (hτ : ∀ R, 0 < τ.arity R) {C d : ℕ}
    (hq : ∀ N, PL.cPL N ≤ 2 ^ (C * (Nat.log 2 N + 1) ^ d)) (n : ℕ) (hφ : φ.IsUGF1)
    (hφs : φ.IsSentence) (hψ : ψ.IsUGF1) (hψs : ψ.IsSentence) (hn : φ.size + ψ.size ≤ n)
    (h : Entails.{u} φ ψ) :
    ∃ θ : Fml τ ℕ, θ.IsUGF1 ∧ θ.IsSentence ∧ θ.syms ⊆ φ.syms ∩ ψ.syms ∧
      Entails.{u} φ θ ∧ Entails.{u} θ ψ ∧
      θ.dag ≤ 2 ^ (redP n + C * (redP n + 1) ^ d + 1) := by
  obtain ⟨θ, h1, h2, h3, h4, h5, h6⟩ := reduction_cPL hτ n hφ hφs hψ hψs hn h
  refine ⟨θ, h1, h2, h3, h4, h5, h6.trans ?_⟩
  have hlog : Nat.log 2 (2 ^ redP n) = redP n := Nat.log_pow (by norm_num) _
  have hc := hq (2 ^ redP n)
  rw [hlog] at hc
  have e1 : 1 + PL.cPL (2 ^ redP n) ≤ 2 ^ (C * (redP n + 1) ^ d + 1) := by
    have := @Nat.one_le_two_pow (C * (redP n + 1) ^ d)
    rw [pow_succ 2 (C * (redP n + 1) ^ d)]
    omega
  calc 2 ^ redP n * (1 + PL.cPL (2 ^ redP n)) ≤
        2 ^ redP n * 2 ^ (C * (redP n + 1) ^ d + 1) := Nat.mul_le_mul_left _ e1
    _ = 2 ^ (redP n + C * (redP n + 1) ^ d + 1) := by
      rw [← pow_add, Nat.add_assoc]

/-- Corollary `int:cor:conditional` for any quasipolynomial `c` with `PL.InterpBound c`. -/
theorem conditional_of_bound (hτ : ∀ R, 0 < τ.arity R) {c : ℕ → ℕ} (hc : PL.InterpBound c)
    {C d : ℕ} (hq : ∀ N, c N ≤ 2 ^ (C * (Nat.log 2 N + 1) ^ d)) (n : ℕ) (hφ : φ.IsUGF1)
    (hφs : φ.IsSentence) (hψ : ψ.IsUGF1) (hψs : ψ.IsSentence) (hn : φ.size + ψ.size ≤ n)
    (h : Entails.{u} φ ψ) :
    ∃ θ : Fml τ ℕ, θ.IsUGF1 ∧ θ.IsSentence ∧ θ.syms ⊆ φ.syms ∩ ψ.syms ∧
      Entails.{u} φ θ ∧ Entails.{u} θ ψ ∧
      θ.dag ≤ 2 ^ (redP n + C * (redP n + 1) ^ d + 1) :=
  conditional hτ (fun N => (PL.cPL_le hc N).trans (hq N)) n hφ hφs hψ hψs hn h

end Cor

end UGF1

end OpenProblems
