import OpenProblems.DescGraph.IffSyntax

/-!
# 014: counting sentences with the biconditional

The counting argument of the lower bounds of *Graph description complexity* (the Theorem of its
Section "A uniform upper bound and the typical lower bound") and of *Description complexity beyond
graphs* (Theorem `new:polycomp`), for the syntax `BFml τ` of `OpenProblems.DescGraph.IffSyntax`, in
which `⊤`, `⊥`, `¬`, `∧`, `∨`, `→` and `↔` are primitive and every atom, constant, connective and
quantifier has size one.

* **Encoding** (`BFml.enc`). A formula of `BFml` is written as a formula of negation normal form,
  with the literal `m = (x₀ ≠ x₀)` as a marker: `⊤ ↦ m ∧ m`, `⊥ ↦ m ∨ m`, `¬φ ↦ m ∧ φ`,
  `φ → ψ ↦ m ∨ (φ ∧ ψ)` and `φ ↔ ψ ↦ m ∨ (φ ∨ ψ)`; atoms, `∧`, `∨` and the quantifiers are kept.
  The encoding is only syntactic, not an equivalence. It is injective (`BFml.enc_injective`): the
  encoding of a formula is never a literal `x ≠ y`, so a conjunction or disjunction whose left part
  is such a literal comes from a marker. It at most triples the size (`BFml.size_enc_le`), and its
  only new variable is `0` (`BFml.vars_enc`).
* **Counting formulas** (`BFml.card_le_tokCount_pow`). At most `(tokCount τ M + 1)^{3L}` formulas
  of `BFml` have size at most `L` and all their variables below `M ≥ 1`: their encodings have
  distinct codes of length `3L` (`OpenProblems.DescGraph.Count`). For `M = L` the bound is
  `sentBound τ L ^ 3 ≤ ((2σ + 7) L^r)^{3L}` when all arities are at most `r ≥ 2`
  (`BFml.card_le_sentBound_pow`), the bound `2^{O(L log(L + 2))}` of the manuscripts.
* **Counting classes** (`BFml.card_classes_le`). After systematic renaming
  (`BFml.exists_small_rename`), a `BFml`-sentence of size at most `L` has all its variables below
  `L`. Hence the structures of a set `𝒮 ⊆ P` that have `BFml`-sentences of size at most `L`
  defining them among the structures satisfying `P` fall into at most `sentBound τ L ^ 3`
  isomorphism classes, and `sentBound τ L ^ 3 ≤ sentBound τ (3L)` (`sentBound_pow_three_le`).
-/

namespace OpenProblems

open Dissertation FO

namespace DescGraph

variable {τ : Vocab}

section Bounds

variable [Fintype τ.Sym]

theorem tokCount_mono {M M' : ℕ} (h : M ≤ M') : tokCount τ M ≤ tokCount τ M' := by
  unfold tokCount
  have h1 : ∑ R : τ.Sym, M ^ τ.arity R ≤ ∑ R : τ.Sym, M' ^ τ.arity R :=
    Finset.sum_le_sum fun R _ => Nat.pow_le_pow_left h _
  have h2 : M ^ 2 ≤ M' ^ 2 := Nat.pow_le_pow_left h 2
  omega

theorem sentBound_pow_three (L : ℕ) : sentBound τ L ^ 3 = (tokCount τ L + 1) ^ (3 * L) := by
  rw [sentBound, ← pow_mul, Nat.mul_comm L 3]

/-- `sentBound τ L ^ 3 ≤ sentBound τ (3L)`. -/
theorem sentBound_pow_three_le (L : ℕ) : sentBound τ L ^ 3 ≤ sentBound τ (3 * L) := by
  rw [sentBound_pow_three]
  unfold sentBound
  exact Nat.pow_le_pow_left (by have := tokCount_mono (τ := τ) (show L ≤ 3 * L by omega); omega) _

end Bounds

namespace BFml

/-- The syntactic encoding of `BFml` into formulas of negation normal form, with the marker
`x₀ ≠ x₀`. -/
def enc : BFml τ → Fml τ
  | .rel R xs => .rel R xs
  | .eq x y => .eq x y
  | .top => .and (.neq 0 0) (.neq 0 0)
  | .bot => .or (.neq 0 0) (.neq 0 0)
  | .not φ => .and (.neq 0 0) (enc φ)
  | .and φ ψ => .and (enc φ) (enc ψ)
  | .or φ ψ => .or (enc φ) (enc ψ)
  | .imp φ ψ => .or (.neq 0 0) (.and (enc φ) (enc ψ))
  | .iff φ ψ => .or (.neq 0 0) (.or (enc φ) (enc ψ))
  | .ex x φ => .ex x (enc φ)
  | .all x φ => .all x (enc φ)

/-- The encoding of a formula is never a literal `x ≠ y`. -/
theorem enc_ne_neq (φ : BFml τ) (x y : ℕ) : enc φ ≠ .neq x y := by
  cases φ <;> simp [enc]

theorem neq_ne_enc (φ : BFml τ) (x y : ℕ) : (.neq x y : Fml τ) ≠ enc φ :=
  (enc_ne_neq φ x y).symm

/-- The encoding is injective. -/
theorem enc_injective : Function.Injective (enc (τ := τ)) := by
  intro φ
  induction φ with
  | rel R xs =>
    intro ψ h
    cases ψ <;> simp [enc] at h
    obtain ⟨rfl, h1⟩ := h
    obtain rfl := eq_of_heq h1
    rfl
  | eq x y =>
    intro ψ h
    cases ψ <;> simp [enc] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | top =>
    intro ψ h
    cases ψ <;> simp [enc, neq_ne_enc] at h
    rfl
  | bot =>
    intro ψ h
    cases ψ <;> simp [enc, neq_ne_enc] at h
    rfl
  | not φ ih =>
    intro ψ h
    cases ψ <;> simp [enc, enc_ne_neq, neq_ne_enc] at h
    rw [ih h]
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ <;> simp [enc, enc_ne_neq] at h
    rw [ih₁ h.1, ih₂ h.2]
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ <;> simp [enc, enc_ne_neq] at h
    rw [ih₁ h.1, ih₂ h.2]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ <;> simp [enc, neq_ne_enc] at h
    rw [ih₁ h.1, ih₂ h.2]
  | iff φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ <;> simp [enc, neq_ne_enc] at h
    rw [ih₁ h.1, ih₂ h.2]
  | ex x φ ih =>
    intro ψ h
    cases ψ <;> simp [enc] at h
    obtain ⟨rfl, h⟩ := h
    rw [ih h]
  | all x φ ih =>
    intro ψ h
    cases ψ <;> simp [enc] at h
    obtain ⟨rfl, h⟩ := h
    rw [ih h]

/-- The encoding at most triples the size. -/
theorem size_enc_le (φ : BFml τ) : (enc φ).size ≤ 3 * φ.size := by
  induction φ with
  | rel _ _ => simp only [enc, size, Fml.size]; omega
  | eq _ _ => simp only [enc, size, Fml.size]; omega
  | top => simp only [enc, size, Fml.size]; omega
  | bot => simp only [enc, size, Fml.size]; omega
  | not φ ih => simp only [enc, size, Fml.size]; omega
  | and φ ψ ih1 ih2 => simp only [enc, size, Fml.size]; omega
  | or φ ψ ih1 ih2 => simp only [enc, size, Fml.size]; omega
  | imp φ ψ ih1 ih2 => simp only [enc, size, Fml.size]; omega
  | iff φ ψ ih1 ih2 => simp only [enc, size, Fml.size]; omega
  | ex _ φ ih => simp only [enc, size, Fml.size]; omega
  | all _ φ ih => simp only [enc, size, Fml.size]; omega

/-- The only variable that the encoding adds is `0`. -/
theorem vars_enc (φ : BFml τ) : ∀ z ∈ DescGraph.vars (enc φ), z = 0 ∨ z ∈ vars φ := by
  induction φ with
  | rel R xs => intro z hz; exact Or.inr hz
  | eq x y => intro z hz; exact Or.inr hz
  | top => intro z hz; left; simpa [enc, DescGraph.vars] using hz
  | bot => intro z hz; left; simpa [enc, DescGraph.vars] using hz
  | not φ ih =>
    intro z hz
    have h1 := ih z
    simp only [enc, DescGraph.vars, vars, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hz h1 ⊢
    tauto
  | and φ ψ ih1 ih2 =>
    intro z hz
    have h1 := ih1 z
    have h2 := ih2 z
    simp only [enc, DescGraph.vars, vars, Finset.mem_union] at hz h1 h2 ⊢
    tauto
  | or φ ψ ih1 ih2 =>
    intro z hz
    have h1 := ih1 z
    have h2 := ih2 z
    simp only [enc, DescGraph.vars, vars, Finset.mem_union] at hz h1 h2 ⊢
    tauto
  | imp φ ψ ih1 ih2 =>
    intro z hz
    have h1 := ih1 z
    have h2 := ih2 z
    simp only [enc, DescGraph.vars, vars, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hz h1 h2 ⊢
    tauto
  | iff φ ψ ih1 ih2 =>
    intro z hz
    have h1 := ih1 z
    have h2 := ih2 z
    simp only [enc, DescGraph.vars, vars, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hz h1 h2 ⊢
    tauto
  | ex x φ ih =>
    intro z hz
    have h1 := ih z
    simp only [enc, DescGraph.vars, vars, Finset.mem_insert] at hz h1 ⊢
    tauto
  | all x φ ih =>
    intro z hz
    have h1 := ih z
    simp only [enc, DescGraph.vars, vars, Finset.mem_insert] at hz h1 ⊢
    tauto

theorem enc_vars_lt {M : ℕ} (hM : 0 < M) {φ : BFml τ} (h : ∀ z ∈ vars φ, z < M) :
    ∀ z ∈ DescGraph.vars (enc φ), z < M := fun z hz => by
  rcases vars_enc φ z hz with rfl | hz'
  · exact hM
  · exact h z hz'

section Count

variable [Fintype τ.Sym]

/-- **Counting formulas.** At most `(tokCount τ M + 1)^{3L}` formulas of `BFml` have size at most
`L` and all their variables below `M ≥ 1`. -/
theorem card_le_tokCount_pow {L M : ℕ} (hM : 0 < M) (S : Finset (BFml τ))
    (hS : ∀ φ ∈ S, φ.size ≤ L ∧ ∀ z ∈ vars φ, z < M) :
    S.card ≤ (tokCount τ M + 1) ^ (3 * L) := by
  calc S.card ≤ (codeSet (τ := τ) (3 * L) M).card := by
        refine Finset.card_le_card_of_injOn (fun φ => code (3 * L) (enc φ)) ?_ ?_
        · intro φ hφ
          exact code_mem_codeSet (enc_vars_lt hM (hS φ (by simpa using hφ)).2)
        · intro φ hφ ψ hψ he
          have h1 := (hS φ (by simpa using hφ)).1
          have h2 := (hS ψ (by simpa using hψ)).1
          have hφ' : (enc φ).size ≤ 3 * L := (size_enc_le φ).trans (by omega)
          have hψ' : (enc ψ).size ≤ 3 * L := (size_enc_le ψ).trans (by omega)
          exact enc_injective (code_inj hφ' hψ' he)
    _ = ((tokSet (τ := τ) M).card + 1) ^ (3 * L) := card_codeSet _ _
    _ ≤ (tokCount τ M + 1) ^ (3 * L) :=
        Nat.pow_le_pow_left (by have := card_tokSet_le (τ := τ) M; omega) _

/-- **The bound `2^{O(L log(L + 2))}`.** If all arities are at most `r ≥ 2`, at most
`sentBound τ L ^ 3 ≤ ((2σ + 7) L^r)^{3L}` formulas of `BFml` have size at most `L` and all their
variables below `L`. -/
theorem card_le_sentBound_pow {r L : ℕ} (hr : 2 ≤ r) (har : ∀ R, τ.arity R ≤ r)
    (S : Finset (BFml τ)) (hS : ∀ φ ∈ S, φ.size ≤ L ∧ ∀ z ∈ vars φ, z < L) :
    S.card ≤ sentBound τ L ^ 3 ∧
      sentBound τ L ^ 3 ≤ ((2 * Fintype.card τ.Sym + 7) * L ^ r) ^ (3 * L) := by
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos L with hL | hL
    · have hS0 : S = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun φ hφ => ?_
        have := (hS φ hφ).1
        have := size_pos φ
        omega
      simp [hS0]
    · rw [sentBound_pow_three]
      exact card_le_tokCount_pow hL S hS
  · calc sentBound τ L ^ 3 ≤ (((2 * Fintype.card τ.Sym + 7) * L ^ r) ^ L) ^ 3 :=
          Nat.pow_le_pow_left (sentBound_le hr har L) 3
      _ = ((2 * Fintype.card τ.Sym + 7) * L ^ r) ^ (3 * L) := by
          rw [← pow_mul, Nat.mul_comm L 3]

open Classical in
/-- **Counting classes.** The structures of `𝒮 ⊆ P` that have `BFml`-sentences of size at most
`L` defining them among `P` fall into at most `sentBound τ L ^ 3` isomorphism classes. -/
theorem card_classes_le {n L : ℕ} (P : τ.Interp (Fin n) → Prop)
    (𝒮 : Finset (τ.Interp (Fin n))) (hP : ∀ I ∈ 𝒮, P I)
    (hdef : ∀ I ∈ 𝒮, ∃ φ : BFml τ, φ.IsSentence ∧ φ.size ≤ L ∧ DefinesIn P φ I) :
    (𝒮.image (Quotient.mk (isoSetoid (Fin n)))).card ≤ sentBound τ L ^ 3 := by
  have hdef' : ∀ I ∈ 𝒮, ∃ ψ : BFml τ, ψ.size ≤ L ∧ (∀ z ∈ vars ψ, z < L) ∧ DefinesIn P ψ I := by
    intro I hI
    obtain ⟨φ, hs, hL, hd⟩ := hdef I hI
    obtain ⟨ψ, hsz, hv, hm⟩ := exists_small_rename.{0} φ
    have hc := card_vars_lt_of_sentence hs
    exact ⟨ψ, by omega, fun z hz => by have := hv z hz; omega,
      fun J hJ => (hm J).trans (hd J hJ)⟩
  have : Nonempty (BFml τ) := ⟨.top⟩
  choose! ψ hψL hψv hψd using hdef'
  let k : Quotient (isoSetoid (τ := τ) (Fin n)) → Fin (3 * L) → Option (Tok τ) := fun κ =>
    if h : ∃ I ∈ 𝒮, Quotient.mk _ I = κ then code (3 * L) (enc (ψ h.choose)) else fun _ => none
  calc (𝒮.image (Quotient.mk (isoSetoid (Fin n)))).card
      ≤ (codeSet (τ := τ) (3 * L) L).card := by
        refine Finset.card_le_card_of_injOn k ?_ ?_
        · intro κ hκ
          have h : ∃ I ∈ 𝒮, Quotient.mk _ I = κ := by simpa using hκ
          simp only [k, h, dite_true]
          have hL : 0 < L := by
            have := hψL _ h.choose_spec.1
            have := size_pos (ψ h.choose)
            omega
          exact code_mem_codeSet (enc_vars_lt hL (hψv _ h.choose_spec.1))
        · intro κ₁ hκ₁ κ₂ hκ₂ he
          have h₁ : ∃ I ∈ 𝒮, Quotient.mk _ I = κ₁ := by simpa using hκ₁
          have h₂ : ∃ I ∈ 𝒮, Quotient.mk _ I = κ₂ := by simpa using hκ₂
          simp only [k, h₁, h₂, dite_true] at he
          obtain ⟨hI₁, hk₁⟩ := h₁.choose_spec
          obtain ⟨hI₂, hk₂⟩ := h₂.choose_spec
          have hs₁ : (enc (ψ h₁.choose)).size ≤ 3 * L :=
            (size_enc_le _).trans (by have := hψL _ hI₁; omega)
          have hs₂ : (enc (ψ h₂.choose)).size ≤ 3 * L :=
            (size_enc_le _).trans (by have := hψL _ hI₂; omega)
          have hψ := enc_injective (code_inj hs₁ hs₂ he)
          rw [← hk₁, ← hk₂]
          apply Quotient.sound
          have hm : Models h₁.choose (ψ h₁.choose) :=
            ((hψd _ hI₁) _ (hP _ hI₁)).2 ⟨isoRefl _⟩
          rw [hψ] at hm
          exact ((hψd _ hI₂) _ (hP _ hI₁)).1 hm
    _ = ((tokSet (τ := τ) L).card + 1) ^ (3 * L) := card_codeSet _ _
    _ ≤ (tokCount τ L + 1) ^ (3 * L) :=
        Nat.pow_le_pow_left (by have := card_tokSet_le (τ := τ) L; omega) _
    _ = sentBound τ L ^ 3 := (sentBound_pow_three L).symm

end Count

end BFml

end DescGraph

end OpenProblems
