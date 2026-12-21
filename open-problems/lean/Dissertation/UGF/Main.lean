import Dissertation.UGF.Verify
import Dissertation.UGF.NormalForm.Shape

/-!
# The exponential model property of UGF (dissertation Question 1, manuscript 004)

* `normal_form`: the Scott normal form of the dissertation (Lemma 2.27, with the step on p. 55
  that gives every polyadic chase constraint a body). The nondeterministic procedure is
  parametrized by its guesses `g`.
  - Every run produces a UGF sentence in strong normal form of size at most `75 (|φ| + 1)²`.
  - Every model of `φ` expands to a model of the output of some admissible run.
  - The reduct of a model of the output of an admissible run is a model of `φ`.
* `ugf_exponential_model_property`: every satisfiable UGF sentence `φ` has a finite model with at
  most `2 ^ (2^21 · (|φ| + 1)^6)` elements. This is manuscript 004's Theorem 1, with the
  polynomial `p(n) = 2^21 (n + 1)^6` made explicit.

Standing assumptions: relation symbols have positive arity (`hτ`), and the variable type is
inhabited. Sizes count symbols (`Fml.size`). That the procedure runs in polynomial time is a
complexity statement (layer 2) and is not formalized here; its output size is.
-/

universe u

namespace Dissertation

namespace UGF

open Fml

open scoped Classical

variable {τ : Vocab} {V : Type} [DecidableEq V]

/-! ### Conjunctions and normal-form data -/

theorem size_le_of_mem_conjList {σ : Vocab} :
    ∀ {l : List (Fml σ V)} {φ : Fml σ V}, conjList l = some φ → ∀ ψ ∈ l, ψ.size ≤ φ.size
  | [], _, h, _, _ => by simp [conjList] at h
  | ψ :: l, φ, h, χ, hχ => by
    simp only [conjList, Option.some.injEq] at h
    subst h
    cases hc : conjList l with
    | none =>
      have : l = [] := by
        cases l with
        | nil => rfl
        | cons _ _ => simp [conjList] at hc
      subst this
      simp only [List.mem_singleton] at hχ
      subst hχ
      exact le_rfl
    | some ξ =>
      simp only [size]
      rcases List.mem_cons.1 hχ with rfl | hχ
      · omega
      · have := size_le_of_mem_conjList hc χ hχ
        omega

theorem length_le_size_conjList {σ : Vocab} :
    ∀ {l : List (Fml σ V)} {φ : Fml σ V}, conjList l = some φ → l.length ≤ φ.size
  | [], _, h => by simp [conjList] at h
  | ψ :: l, φ, h => by
    simp only [conjList, Option.some.injEq] at h
    subst h
    cases hc : conjList l with
    | none =>
      have : l = [] := by
        cases l with
        | nil => rfl
        | cons _ _ => simp [conjList] at hc
      subst this
      simpa using size_pos ψ
    | some ξ =>
      have := length_le_size_conjList hc
      simp only [size, List.length_cons]
      omega

theorem sat_of_holdsAll {σ : Vocab} {B : Type u} {J : σ.Interp B} {n : NF σ V} {φ' : Fml σ V}
    (hφ' : conjList n.conjuncts = some φ') (h : n.HoldsAll J) (s : V → B) : Sat J φ' s :=
  (sat_nf hφ' s).2 ⟨fun t ht => h.1 t ht s, fun r hr => h.2.1 r hr s, fun r hr => h.2.2 r hr s⟩

theorem holdsAll_of_sat {σ : Vocab} {B : Type u} {J : σ.Interp B} {n : NF σ V} {φ' : Fml σ V}
    (hφ' : conjList n.conjuncts = some φ') (hs : φ'.IsSentence) {s : V → B}
    (h : Sat J φ' s) : n.HoldsAll J := by
  have hall : ∀ s', Sat J φ' s' := fun s' => (sat_of_sentence hs s s').1 h
  exact ⟨fun t ht s' => ((sat_nf hφ' s').1 (hall s')).1 t ht,
    fun r hr s' => ((sat_nf hφ' s').1 (hall s')).2.1 r hr,
    fun r hr s' => ((sat_nf hφ' s').1 (hall s')).2.2 r hr⟩

theorem width_le {σ : Vocab} {n : NF σ V} {φ' : Fml σ V} (h : conjList n.conjuncts = some φ') :
    n.width ≤ φ'.size := by
  unfold NF.width
  refine max_le (size_pos φ') (Finset.sup_le fun r hr => ?_)
  have h1 := size_le_of_mem_conjList h _ (NF.mem_conjuncts_I (List.mem_toFinset.1 hr))
  have h2 := size_exReq r
  omega

theorem card_I_le {σ : Vocab} {n : NF σ V} {φ' : Fml σ V} (h : conjList n.conjuncts = some φ') :
    n.I.toFinset.card ≤ φ'.size := by
  have h1 := length_le_size_conjList h
  have h2 := List.toFinset_card_le n.I
  rw [conjuncts_length] at h1
  simp only [NF.len] at h1
  omega

/-! ### Arithmetic of the bound -/

theorem lt_two_pow' : ∀ n : ℕ, n < 2 ^ n
  | 0 => by norm_num
  | n + 1 => by
    rw [pow_succ]
    have := lt_two_pow' n
    omega

theorem modulus_pow_le (E : ℕ) : modulus (2 ^ E) ≤ 2 ^ (3 * E + 5) := by
  have h1 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  rw [pow_add, pow_mul']
  unfold modulus off
  generalize 2 ^ E = M at h1 ⊢
  have h2 : M ≤ M ^ 2 := by nlinarith
  have h3 : M ^ 2 ≤ M ^ 3 := by nlinarith
  nlinarith

/-- The bound of `exists_small_model_nf`, in terms of one parameter `N`. -/
theorem final_bound {N S w k b : ℕ} (hN : 1 ≤ N) (hS : S ≤ N) (hw : w ≤ N) (hk : k ≤ N)
    (hb : b ≤ k * w ^ w + 1) :
    2 ^ S * modulus (2 ^ S * (w * (w * b ^ w))) ≤ 2 ^ (3 * N ^ 3 + 3 * N ^ 2 + 13 * N + 5) := by
  have hN2 : N ≤ 2 ^ N := (lt_two_pow' N).le
  have e1 : w ^ w ≤ 2 ^ (N * N) :=
    calc w ^ w ≤ N ^ w := Nat.pow_le_pow_left hw w
      _ ≤ N ^ N := Nat.pow_le_pow_right hN hw
      _ ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left hN2 N
      _ = 2 ^ (N * N) := (pow_mul 2 N N).symm
  have e2 : k * w ^ w + 1 ≤ 2 ^ (N * N + N + 1) := by
    have h3 : k * w ^ w ≤ 2 ^ N * 2 ^ (N * N) := Nat.mul_le_mul (hk.trans hN2) e1
    have h4 : 2 ^ (N * N + N + 1) = 2 * (2 ^ N * 2 ^ (N * N)) := by
      rw [pow_succ, pow_add]
      ring
    have h5 : 1 ≤ 2 ^ N * 2 ^ (N * N) := Nat.mul_le_mul Nat.one_le_two_pow Nat.one_le_two_pow
    omega
  have e3 : b ^ w ≤ 2 ^ ((N * N + N + 1) * N) :=
    calc b ^ w ≤ (2 ^ (N * N + N + 1)) ^ w := Nat.pow_le_pow_left (hb.trans e2) w
      _ ≤ (2 ^ (N * N + N + 1)) ^ N := Nat.pow_le_pow_right Nat.one_le_two_pow hw
      _ = 2 ^ ((N * N + N + 1) * N) := (pow_mul _ _ _).symm
  have e4 : 2 ^ S * (w * (w * b ^ w)) ≤ 2 ^ (N + (N + (N + (N * N + N + 1) * N))) := by
    rw [pow_add, pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hS)
      (Nat.mul_le_mul (hw.trans hN2) (Nat.mul_le_mul (hw.trans hN2) e3))
  have e5 := (modulus_mono e4).trans (modulus_pow_le _)
  calc 2 ^ S * modulus (2 ^ S * (w * (w * b ^ w)))
      ≤ 2 ^ N * 2 ^ (3 * (N + (N + (N + (N * N + N + 1) * N))) + 5) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hS) e5
    _ = 2 ^ (3 * N ^ 3 + 3 * N ^ 2 + 13 * N + 5) := by
        rw [← pow_add]
        congr 1
        ring

theorem exponent_le {N n : ℕ} (h : N ≤ 75 * (n + 1) ^ 2) :
    3 * N ^ 3 + 3 * N ^ 2 + 13 * N + 5 ≤ 2 ^ 21 * (n + 1) ^ 6 := by
  have hm : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have h6 : (n + 1) ^ 6 = ((n + 1) ^ 2) ^ 3 := by ring
  rw [h6, show (2 : ℕ) ^ 21 = 2097152 by norm_num]
  generalize (n + 1) ^ 2 = m at h hm ⊢
  have hN3 : N ^ 3 ≤ (75 * m) ^ 3 := Nat.pow_le_pow_left h 3
  have hN2 : N ^ 2 ≤ (75 * m) ^ 2 := Nat.pow_le_pow_left h 2
  have hm2 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm (by norm_num)
  have hm1 : m ≤ m ^ 3 :=
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 3 := Nat.pow_le_pow_right hm (by norm_num)
  have e3 : (75 * m) ^ 3 = 421875 * m ^ 3 := by ring
  have e2 : (75 * m) ^ 2 = 5625 * m ^ 2 := by ring
  omega

/-! ### The main results -/

/-- **Lemma 2.27 of the dissertation (Scott normal form), in a strengthened form.** It includes
the step on p. 55 that gives every polyadic chase constraint a body. The procedure's nondeterminism is the run `g`, a guess of truth values for the existential
subsentences.
1. Every run outputs a UGF sentence in strong normal form, of size at most `75 (|φ| + 1)²`.
2. Every model of `φ` expands to a model of the output of some admissible run.
3. For an admissible run, the reduct of any model of the output is a model of `φ`. -/
theorem normal_form [Inhabited V] (hτ : ∀ R, 0 < τ.arity R) {φ : Fml τ V}
    (hu : φ.IsUGF) (hs : φ.IsSentence) :
    (∀ g : Fml τ V → Prop, ∃ φ' : Fml (extV τ V) V,
        conjList (nfOf g φ).conjuncts = some φ' ∧ IsStrongNF φ' ∧
          φ'.size ≤ 75 * (φ.size + 1) ^ 2) ∧
    (∀ {A : Type u} (I : τ.Interp A), Holds I φ →
        ∃ g, bval g φ ∧ ∃ J : (extV τ V).Interp A, reduct J = I ∧
          ∀ φ', conjList (nfOf g φ).conjuncts = some φ' → ∀ s, Sat J φ' s) ∧
    (∀ g, bval g φ → ∀ {B : Type u} (J : (extV τ V).Interp B) (φ' : Fml (extV τ V) V),
        conjList (nfOf g φ).conjuncts = some φ' → Holds J φ' → ∀ s, Sat (reduct J) φ s) := by
  refine ⟨fun g => ?_, fun I hI => ?_, fun g hg B J φ' hφ' hJ s' => ?_⟩
  · obtain ⟨φ', h1, h2, -, h3⟩ := nfOf_shape hτ g hu hs
    exact ⟨φ', h1, h2, h3⟩
  · obtain ⟨s0, h0⟩ := hI
    obtain ⟨hb, hall, hred⟩ := completeness I s0 hτ hs h0
    exact ⟨_, hb, _, hred, fun φ' hφ' s => sat_of_holdsAll hφ' hall s⟩
  · obtain ⟨s, hJ⟩ := hJ
    obtain ⟨φ'', h1, h2, -, -⟩ := nfOf_shape hτ g hu hs
    have : φ'' = φ' := Option.some.inj (h1.symm.trans hφ')
    subst this
    exact soundness hτ hu.1 hs hg (holdsAll_of_sat h1 h2.1 hJ) s'

/-- **Manuscript 004, Theorem 1 (answer to dissertation Question 1).** UGF has the exponential
model property. Every satisfiable UGF sentence `φ` has a finite model with at most
`2 ^ (2^21 · (|φ| + 1)^6)` elements. -/
theorem ugf_exponential_model_property [Inhabited V] (hτ : ∀ R, 0 < τ.arity R)
    {φ : Fml τ V} (hu : φ.IsUGF) (hs : φ.IsSentence) {A : Type u} {I : τ.Interp A}
    (hA : Holds I φ) :
    ∃ (B : Type) (_ : Fintype B), Fintype.card B ≤ 2 ^ (2 ^ 21 * (φ.size + 1) ^ 6) ∧
      ∃ J : τ.Interp B, Holds J φ := by
  obtain ⟨s0, h0⟩ := hA
  obtain ⟨hb, hall, -⟩ := completeness I s0 hτ hs h0
  obtain ⟨φ', hφ', hnf, hstrong, hsize⟩ := nfOf_shape hτ (guessOf I s0) hu hs
  obtain ⟨B, hB, hcard, J', s', hJ'⟩ :=
    exists_small_model_nf (extV_arity_pos hτ) hφ' hnf.2.1 hstrong (intended I s0)
      (sat_of_holdsAll hφ' hall s0)
  refine ⟨B, hB, ?_, reduct J', s', soundness hτ hu.1 hs hb (holdsAll_of_sat hφ' hnf.1 hJ') s'⟩
  refine hcard.trans ((final_bound (size_pos φ') φ'.card_symset_le (width_le hφ')
    (card_I_le hφ') le_rfl).trans ?_)
  exact Nat.pow_le_pow_right (by norm_num) (exponent_le hsize)

end UGF

end Dissertation
