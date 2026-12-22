import OpenProblems.UGF1.TableauSize

/-!
# 005: small interpolants give circuit separators (Theorem `int:thm:reverse`,
Corollary `int:cor:lowerconditional`)

The window systems `M₀`, `M₁` stand for the tableau descriptions of the machines for `L₀` and
`L₁` on inputs of length `N = 2^m`, with `2^r × 2^r` tableaux (`m < r`); `Accepts M r m w` says
that the input `w` has an accepting tableau. A propositional formula `E` over the input positions
`Fin m → Bool` *separates* the systems (`Separates`) if it is true on every input accepted by `M₀`
and false on every input accepted by `M₁`. DAG-size is the size of a Boolean circuit, so a
separator of DAG-size `s` is a circuit separator of size `s`.

* `tableau_entails`: by Lemma `int:lem:tableau` (i), `α_m ⊨ ¬β_m` is valid when no input has
  accepting tableaux of both systems.
* `separator_of_interpolant`: every interpolant `θ` of `α_m ⊨ ¬β_m` gives a separator of
  DAG-size at most `dag(θ) · 2^(8r + 5)`. This is the circuit evaluation of the proof of
  Theorem `int:thm:reverse`, applied to the structures `C_w` of the lemma.
* `reverse`: if every valid implication between UGF₁ sentences of combined size at most `n` (over
  vocabularies without nullary symbols) has an interpolant of DAG-size at most `c n`
  (`UGFBound c`), then the systems have a separator of
  DAG-size at most `c(tabSize) · 2^(8r + 5)`, where `tabSize = 1400 (k₀ + k₁ + 1)^4 (r + 1)^4`
  bounds `|α_m| + |¬β_m|` (`k₀`, `k₁` the numbers of labels).
* `reverse_quasi`: for `c n ≤ 2^(C (n + 1)^d)` the bound is `2^(C (tabSize + 1)^d + 8r + 5)`. For
  fixed machines `r = O(m) = O(log N)` and `tabSize` is polynomial in `r`, so this is
  `2^((log N)^(O(1)))`: quasipolynomial.
* `computes_of_separates`: if `M₀` accepts exactly the words of `L` and `M₁` exactly the other
  words, then a separator computes `L` (the last clause of the theorem, `L₁` the complement of
  `L₀`).
* `lower_conditional`, `lower_conditional_exp`: Corollary `int:cor:lowerconditional`. If every
  separator has DAG-size at least `S`, then the valid implication `α_m ⊨ ¬β_m` between UGF₁
  sentences of combined size at most `tabSize` has only interpolants of DAG-size at least
  `S / 2^(8r + 5)`; for `S = 2^(2^e)` (`2^e = N^ε`) at least `2^(2^e - (8r + 5))`.
* `padW`, `restrictE`, `padW_inj`, `separates_restrict`: the padding argument. A word `w` of
  length `N < 2^m` is padded to `w 1 0^j` of length `2^m` (positions enumerated by any bijection
  `e` with `Fin (2^m)`); the padding is injective across lengths (decoding by the last `1`), and
  substituting the padding into a separator of the padded words gives a separator of the words of
  length `N` of no larger DAG-size.
-/

universe u

namespace OpenProblems

open Dissertation UGF Fml

namespace UGF1

/-- Every valid implication between UGF₁ sentences of combined size at most `n` (over a vocabulary
without nullary symbols, as in Theorem `int:thm:reduction`) has a UGF₁ interpolant of DAG-size at
most `c n`. -/
def UGFBound (c : ℕ → ℕ) : Prop :=
  ∀ (τ : Vocab), (∀ R, 0 < τ.arity R) → ∀ (n : ℕ) (φ ψ : Fml τ ℕ), φ.IsUGF1 → φ.IsSentence →
    ψ.IsUGF1 → ψ.IsSentence → φ.size + ψ.size ≤ n → Entails.{0} φ ψ →
    ∃ θ : Fml τ ℕ, θ.IsUGF1 ∧ θ.IsSentence ∧ θ.syms ⊆ φ.syms ∩ ψ.syms ∧
      Entails.{0} φ θ ∧ Entails.{0} θ ψ ∧ θ.dag ≤ c n

/-- `E` is true on every input accepted by `M₀` and false on every input accepted by `M₁`. -/
def Separates (M0 M1 : WSys) (r m : ℕ) (E : PL (Fin m → Bool)) : Prop :=
  (∀ w, Accepts M0 r m w → PL.eval (fun p => w p = true) E) ∧
    (∀ w, Accepts M1 r m w → ¬ PL.eval (fun p => w p = true) E)

variable {M0 M1 : WSys} {r m : ℕ}

/-- Lemma `int:lem:tableau` (i) as a valid implication. -/
theorem tableau_entails (hdis : ∀ w, ¬ (Accepts M0 r m w ∧ Accepts M1 r m w)) :
    Entails.{u} (alphaT M0 M1 r m) (neg (betaT M0 M1 r m)) := by
  intro X I s hα
  rw [sat_neg]
  exact fun hβ => not_sat_both hdis X I s ⟨hα, hβ⟩

/-- **Interpolants give separators** (the circuit evaluation in the proof of Theorem
`int:thm:reverse`). Every UGF₁ interpolant `θ` of `α_m ⊨ ¬β_m` gives a separator of DAG-size at
most `dag(θ) · 2^(8r + 5)`. -/
theorem separator_of_interpolant (hm : m < r) {θ : TF M0 M1 r} (hθ : θ.IsUGF1)
    (hs : θ.IsSentence) (hsy : θ.syms ⊆ (alphaT M0 M1 r m).syms ∩ (neg (betaT M0 M1 r m)).syms)
    (h1 : Entails.{0} (alphaT M0 M1 r m) θ) (h2 : Entails.{0} θ (neg (betaT M0 M1 r m))) :
    ∃ E : PL (Fin m → Bool), E.dag ≤ θ.dag * 2 ^ (8 * r + 5) ∧ Separates M0 M1 r m E := by
  obtain ⟨E, hd, -, hα, hβ⟩ := separator (leafT M0 M1 r m) hθ.1.1 hs
    (hsy.trans (syms_common M0 M1 r m)) h1 h2 (a := 4 * r + 2) (by omega)
    (fun R _ => le_rfl) (fun R _ t => leafT_leaf R t)
  refine ⟨E, ?_, fun w hw => hα _ (expands_alpha hm hw), fun w hw => hβ _ (expands_beta hm hw)⟩
  rwa [show 8 * r + 5 = 2 * (4 * r + 2) + 1 by ring]

/-- **005, Theorem `int:thm:reverse`** (the separators). If every valid implication between UGF₁
sentences of combined size at most `n` has an interpolant of DAG-size at most `c n`, then two
window systems without a common accepted input of length `2^m` have a separator of DAG-size at
most `c(tabSize k₀ k₁ r) · 2^(8r + 5)`. -/
theorem reverse {c : ℕ → ℕ} (hc : UGFBound c) (hm : m < r)
    (hdis : ∀ w, ¬ (Accepts M0 r m w ∧ Accepts M1 r m w)) :
    ∃ E : PL (Fin m → Bool),
      E.dag ≤ c (tabSize (Fintype.card M0.Lab) (Fintype.card M1.Lab) r) * 2 ^ (8 * r + 5) ∧
        Separates M0 M1 r m E := by
  obtain ⟨hα, hαs⟩ := alphaT_ugf1 M0 M1 r m
  obtain ⟨hβ, hβs⟩ := betaT_ugf1 M0 M1 r m
  obtain ⟨θ, h1, h2, h3, h4, h5, h6⟩ := hc _ (fun _ => by show 0 < 4 * r + 2; omega) _ _ _ hα hαs
    (hβ.neg hβs) hβs
    (size_tableau M0 M1 r m) (tableau_entails hdis)
  obtain ⟨E, hE, hsep⟩ := separator_of_interpolant hm h1 h2 h3 h4 h5
  exact ⟨E, hE.trans (Nat.mul_le_mul_right _ h6), hsep⟩

/-- **005, Theorem `int:thm:reverse`, quasipolynomial form.** If moreover
`c n ≤ 2^(C (n + 1)^d)` for all `n`, the separator has DAG-size at most
`2^(C (tabSize k₀ k₁ r + 1)^d + 8r + 5)`. -/
theorem reverse_quasi {c : ℕ → ℕ} (hc : UGFBound c) {C d : ℕ}
    (hq : ∀ n, c n ≤ 2 ^ (C * (n + 1) ^ d)) (hm : m < r)
    (hdis : ∀ w, ¬ (Accepts M0 r m w ∧ Accepts M1 r m w)) :
    ∃ E : PL (Fin m → Bool),
      E.dag ≤ 2 ^ (C * (tabSize (Fintype.card M0.Lab) (Fintype.card M1.Lab) r + 1) ^ d +
        (8 * r + 5)) ∧ Separates M0 M1 r m E := by
  obtain ⟨E, hE, hsep⟩ := reverse hc hm hdis
  exact ⟨E, hE.trans ((Nat.mul_le_mul_right _ (hq _)).trans_eq (pow_add _ _ _).symm), hsep⟩

/-- **005, Theorem `int:thm:reverse`, last clause.** If `M₀` accepts exactly the inputs in `L`
and `M₁` exactly the others, a separator computes `L`. -/
theorem computes_of_separates {E : PL (Fin m → Bool)} (hE : Separates M0 M1 r m E)
    {L : ((Fin m → Bool) → Bool) → Prop} (h0 : ∀ w, L w → Accepts M0 r m w)
    (h1 : ∀ w, ¬ L w → Accepts M1 r m w) (w : (Fin m → Bool) → Bool) :
    PL.eval (fun p => w p = true) E ↔ L w := by
  by_cases hw : L w
  · exact iff_of_true (hE.1 w (h0 w hw)) hw
  · exact iff_of_false (hE.2 w (h1 w hw)) hw

/-- **005, Corollary `int:cor:lowerconditional`.** If every separator has DAG-size at least `S`,
then `α_m ⊨ ¬β_m` is a valid implication between UGF₁ sentences of combined size at most
`tabSize k₀ k₁ r`, and every interpolant `θ` of it satisfies `S ≤ dag(θ) · 2^(8r + 5)`. -/
theorem lower_conditional (hm : m < r) (hdis : ∀ w, ¬ (Accepts M0 r m w ∧ Accepts M1 r m w))
    {S : ℕ} (hS : ∀ E : PL (Fin m → Bool), Separates M0 M1 r m E → S ≤ E.dag) :
    (alphaT M0 M1 r m).IsUGF1 ∧ (alphaT M0 M1 r m).IsSentence ∧
      (neg (betaT M0 M1 r m)).IsUGF1 ∧ (neg (betaT M0 M1 r m)).IsSentence ∧
      (alphaT M0 M1 r m).size + (neg (betaT M0 M1 r m)).size ≤
        tabSize (Fintype.card M0.Lab) (Fintype.card M1.Lab) r ∧
      Entails.{u} (alphaT M0 M1 r m) (neg (betaT M0 M1 r m)) ∧
      ∀ θ : TF M0 M1 r, θ.IsUGF1 → θ.IsSentence →
        θ.syms ⊆ (alphaT M0 M1 r m).syms ∩ (neg (betaT M0 M1 r m)).syms →
        Entails.{0} (alphaT M0 M1 r m) θ → Entails.{0} θ (neg (betaT M0 M1 r m)) →
        S ≤ θ.dag * 2 ^ (8 * r + 5) := by
  obtain ⟨hα, hαs⟩ := alphaT_ugf1 M0 M1 r m
  obtain ⟨hβ, hβs⟩ := betaT_ugf1 M0 M1 r m
  refine ⟨hα, hαs, hβ.neg hβs, hβs, size_tableau M0 M1 r m, tableau_entails hdis,
    fun θ h1 h2 h3 h4 h5 => ?_⟩
  obtain ⟨E, hE, hsep⟩ := separator_of_interpolant hm h1 h2 h3 h4 h5
  exact (hS E hsep).trans hE

theorem one_le_dag (θ : TF M0 M1 r) : 1 ≤ θ.dag := by
  unfold Fml.dag
  have := Finset.card_pos.2 ⟨θ, Dissertation.UGF.self_mem_subF θ⟩
  omega

/-- **005, Corollary `int:cor:lowerconditional`, exponential form.** If every separator has
DAG-size at least `2^(2^e)` (with `2^e = N^ε` for `N = 2^m`), every interpolant of
`α_m ⊨ ¬β_m` has DAG-size at least `2^(2^e - (8r + 5))`. -/
theorem lower_conditional_exp (hm : m < r)
    (hdis : ∀ w, ¬ (Accepts M0 r m w ∧ Accepts M1 r m w)) {e : ℕ}
    (hS : ∀ E : PL (Fin m → Bool), Separates M0 M1 r m E → 2 ^ (2 ^ e) ≤ E.dag)
    (θ : TF M0 M1 r) (h1 : θ.IsUGF1) (h2 : θ.IsSentence)
    (h3 : θ.syms ⊆ (alphaT M0 M1 r m).syms ∩ (neg (betaT M0 M1 r m)).syms)
    (h4 : Entails.{0} (alphaT M0 M1 r m) θ) (h5 : Entails.{0} θ (neg (betaT M0 M1 r m))) :
    2 ^ (2 ^ e - (8 * r + 5)) ≤ θ.dag := by
  have h := (lower_conditional.{0} hm hdis hS).2.2.2.2.2.2 θ h1 h2 h3 h4 h5
  by_cases hb : 2 ^ e ≤ 8 * r + 5
  · rw [Nat.sub_eq_zero_of_le hb, pow_zero]
    exact one_le_dag θ
  · have e1 : 2 ^ (2 ^ e) = 2 ^ (2 ^ e - (8 * r + 5)) * 2 ^ (8 * r + 5) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [e1] at h
    exact Nat.le_of_mul_le_mul_right h (by positivity)

/-! ### Padding -/

section Padding

variable {m : ℕ} (e : (Fin m → Bool) ≃ Fin (2 ^ m))

/-- The padded word `w 1 0^j` of length `2^m` of a word `w` of length `N`, the positions in the
order `e`. -/
def padW {N : ℕ} (w : Fin N → Bool) : (Fin m → Bool) → Bool := fun p =>
  if h : (e p : ℕ) < N then w ⟨e p, h⟩ else decide ((e p : ℕ) = N)

/-- The value of a position under the padding: an input variable, the `1`, or a `0`. -/
def padLeaf (N : ℕ) (p : Fin m → Bool) : PL (Fin N) :=
  if h : (e p : ℕ) < N then PL.var ⟨e p, h⟩ else if (e p : ℕ) = N then PL.top else PL.bot

/-- The restriction of a formula over the positions of length `2^m` to the words of length `N`:
substitute the padding. -/
def restrictE (N : ℕ) (E : PL (Fin m → Bool)) : PL (Fin N) := PL.subst (padLeaf e N) E

theorem eval_restrictE {N : ℕ} (E : PL (Fin m → Bool)) (w : Fin N → Bool) :
    PL.eval (fun i => w i = true) (restrictE e N E) ↔ PL.eval (fun p => padW e w p = true) E := by
  unfold restrictE
  rw [PL.eval_subst]
  refine PL.eval_congr E fun p _ => ?_
  unfold padLeaf padW
  by_cases h : (e p : ℕ) < N
  · rw [dif_pos h, dif_pos h]
    rfl
  · rw [dif_neg h, dif_neg h]
    by_cases h' : (e p : ℕ) = N
    · rw [ite_cond_eq_true _ _ (eq_true h'), decide_eq_true h']
      exact iff_of_true trivial rfl
    · rw [ite_cond_eq_false _ _ (eq_false h'), decide_eq_false h']
      exact iff_of_false id Bool.false_ne_true

theorem dag_restrictE_le (N : ℕ) (E : PL (Fin m → Bool)) : (restrictE e N E).dag ≤ E.dag :=
  PL.dag_subst_le (fun p => by unfold padLeaf; split_ifs <;> trivial) E

/-- **Decoding by the last `1`.** For lengths below `2^m`, padded words determine the length and
the word. -/
theorem padW_inj {N N' : ℕ} (hN : N < 2 ^ m) (hN' : N' < 2 ^ m) {w : Fin N → Bool}
    {w' : Fin N' → Bool} (h : padW e w = padW e w') :
    N = N' ∧ ∀ (i : ℕ) (hi : i < N) (hi' : i < N'), w ⟨i, hi⟩ = w' ⟨i, hi'⟩ := by
  have key : ∀ (x : ℕ) (hx : x < 2 ^ m), padW e w (e.symm ⟨x, hx⟩) = padW e w' (e.symm ⟨x, hx⟩) :=
    fun x hx => congrFun h _
  have hNN : N = N' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have k := key N' hN'
      simp only [padW, Equiv.apply_symm_apply, lt_irrefl, dite_false] at k
      rw [dif_neg (by omega)] at k
      simp at k
      omega
    · have k := key N hN
      simp only [padW, Equiv.apply_symm_apply, lt_irrefl, dite_false] at k
      rw [dif_neg (by omega)] at k
      simp at k
      omega
  refine ⟨hNN, fun i hi hi' => ?_⟩
  have k := key i (by omega)
  simp only [padW, Equiv.apply_symm_apply] at k
  rwa [dif_pos hi, dif_pos hi'] at k

/-- **The padding argument.** A separator of the padded words of two sets of words of length `N`
restricts to a separator of the words themselves, of no larger DAG-size. -/
theorem separates_restrict {N : ℕ} {L0 L1 : (Fin N → Bool) → Prop} {E : PL (Fin m → Bool)}
    (h0 : ∀ w, L0 w → PL.eval (fun p => padW e w p = true) E)
    (h1 : ∀ w, L1 w → ¬ PL.eval (fun p => padW e w p = true) E) :
    (restrictE e N E).dag ≤ E.dag ∧
      (∀ w, L0 w → PL.eval (fun i => w i = true) (restrictE e N E)) ∧
      (∀ w, L1 w → ¬ PL.eval (fun i => w i = true) (restrictE e N E)) :=
  ⟨dag_restrictE_le e N E, fun w hw => (eval_restrictE e E w).2 (h0 w hw),
    fun w hw h => h1 w hw ((eval_restrictE e E w).1 h)⟩

end Padding

end UGF1

end OpenProblems
