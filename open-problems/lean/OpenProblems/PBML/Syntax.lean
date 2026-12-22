import Dissertation.PML.Main

/-!
# Polyadic Boolean modal logic with intersection and equality

Syntax and semantics of `PML(I, p, s, ¬, ∩)` for manuscript 003 (`Polyadic-Boolean-Modal-Logics`),
Theorems `mod:th:eq` and `mod:th:arity`. Models are the Kripke models `Dissertation.PML.Model` of
the dissertation (§3.1): a signature `σ` gives each symbol `R` the arity `σ.nargs R + 2`.

* A *term* of arity `m + 2` (`Term σ m`) is built from the symbols of arity `m + 2`, the binary
  diagonal `I` (`diag`), the coordinate equality tests `eqc i j` (the tuples whose coordinates `i`
  and `j` agree; Theorem `mod:th:eq` allows them in its upper bound), the cyclic permutation `p`,
  the swap `s`, complement `¬` and intersection `∩`. The clauses for `p` and `s` are those of
  `Dissertation.PML.termSem`.
* A *formula* is a proposition symbol, a negation, a conjunction or a diamond
  `⟨T⟩(ψ₀, …, ψ_m)` for a term `T` of arity `m + 2`. It holds at `w` iff some tuple `b ∈ ⟦T⟧` has
  `b 0 = w` and `ψⱼ` true at `b (j + 1)`.
* `Fml.size` counts every node of a term, every connective and every argument position, so the
  arity of a term in `φ` is at most `|φ|`.
* `Fml.Uses O` says that every term of `φ` uses only the operators in `O`; this delimits the
  fragments `PML(p, ¬, ∩)`, `PML(I, ¬, ∩)` and so on.

`ofPML` embeds `PML(p, s, ¬) + ⟨E⟩` (`Dissertation.PML.Fml`) on the same models, with
`⟨E⟩ψ = ⟨¬(I ∩ ¬I)⟩ψ` (`sat_ofPML`). Truth is invariant under bijections of domains
(`Fml.sat_map`), so satisfiability passes to larger universes (`satisfiable_ulift`) and a model on
a finite domain can be moved to some `Fin n` (`exists_fin_of_fintype`, `satisfiable_of_fin`).
-/

universe u v

namespace OpenProblems

open Dissertation

namespace PBML

open PML (Sig Model swapLast)

/-- The relation operators of `PML(I, p, s, ¬, ∩)`, together with the coordinate equality
tests. -/
inductive TOp : Type
  | I
  | eqc
  | p
  | s
  | neg
  | inter
  deriving DecidableEq

/-- Relation terms over `σ`; `Term σ m` is the type of terms of arity `m + 2`. -/
inductive Term (σ : Sig) : ℕ → Type
  | atom (R : σ.Sym) : Term σ (σ.nargs R)
  /-- The binary diagonal `I`. -/
  | diag : Term σ 0
  /-- The tuples whose coordinates `i` and `j` agree. -/
  | eqc {m : ℕ} (i j : Fin (m + 2)) : Term σ m
  | p {m : ℕ} (T : Term σ m) : Term σ m
  | s {m : ℕ} (T : Term σ m) : Term σ m
  | neg {m : ℕ} (T : Term σ m) : Term σ m
  | inter {m : ℕ} (T U : Term σ m) : Term σ m

/-- Formulas of `PML(I, p, s, ¬, ∩)` over `σ`, with proposition symbols from `ℕ`. -/
inductive Fml (σ : Sig) : Type
  | prop (P : ℕ)
  | neg (φ : Fml σ)
  | conj (φ ψ : Fml σ)
  /-- `⟨T⟩(ψ₀, …, ψ_m)` for a term `T` of arity `m + 2`. -/
  | dia {m : ℕ} (T : Term σ m) (args : Fin (m + 1) → Fml σ)

variable {σ : Sig} {W : Type u}

namespace Term

/-- The interpretation of a term. -/
def sem (M : Model σ W) : {m : ℕ} → Term σ m → Set (Fin (m + 2) → W)
  | _, atom R => M.rel R
  | _, diag => {b | b 0 = b 1}
  | _, eqc i j => {b | b i = b j}
  | m, p T => {b | b ∘ finRotate (m + 2) ∈ T.sem M}
  | m, s T => {b | b ∘ swapLast m ∈ T.sem M}
  | _, neg T => (T.sem M)ᶜ
  | _, inter T U => T.sem M ∩ U.sem M

/-- The number of nodes of a term. -/
def size : {m : ℕ} → Term σ m → ℕ
  | _, atom _ => 1
  | _, diag => 1
  | _, eqc _ _ => 1
  | _, p T => T.size + 1
  | _, s T => T.size + 1
  | _, neg T => T.size + 1
  | _, inter T U => T.size + U.size + 1

/-- The term uses only operators in `O`. -/
def Uses (O : TOp → Prop) : {m : ℕ} → Term σ m → Prop
  | _, atom _ => True
  | _, diag => O .I
  | _, eqc _ _ => O .eqc
  | _, p T => O .p ∧ T.Uses O
  | _, s T => O .s ∧ T.Uses O
  | _, neg T => O .neg ∧ T.Uses O
  | _, inter T U => O .inter ∧ T.Uses O ∧ U.Uses O

theorem one_le_size {m : ℕ} (T : Term σ m) : 1 ≤ T.size := by
  cases T <;> simp [size]

end Term

namespace Fml

/-- Truth at a world. -/
def Sat (M : Model σ W) : Fml σ → W → Prop
  | prop P, w => w ∈ M.val P
  | neg φ, w => ¬ φ.Sat M w
  | conj φ ψ, w => φ.Sat M w ∧ ψ.Sat M w
  | dia T args, w => ∃ b ∈ T.sem M, b 0 = w ∧ ∀ j, (args j).Sat M (b j.succ)

/-- The length of a formula: every node of a term, every connective and every argument position
counts. -/
def size : Fml σ → ℕ
  | prop _ => 1
  | neg φ => φ.size + 1
  | conj φ ψ => φ.size + ψ.size + 1
  | dia T args => T.size + 1 + ∑ j, (args j).size

/-- Every term of the formula uses only operators in `O`. -/
def Uses (O : TOp → Prop) : Fml σ → Prop
  | prop _ => True
  | neg φ => φ.Uses O
  | conj φ ψ => φ.Uses O ∧ ψ.Uses O
  | dia T args => T.Uses O ∧ ∀ j, (args j).Uses O

theorem one_le_size (φ : Fml σ) : 1 ≤ φ.size := by
  cases φ <;> simp only [size] <;> omega

/-- The arity of the term of a diamond is at most the length of the diamond. -/
theorem arity_le_size {m : ℕ} (T : Term σ m) (args : Fin (m + 1) → Fml σ) :
    m + 2 ≤ (dia T args).size := by
  simp only [size]
  have h1 : ∑ _j : Fin (m + 1), 1 ≤ ∑ j, (args j).size :=
    Finset.sum_le_sum fun j _ => one_le_size (args j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
  have h2 := T.one_le_size
  omega

theorem size_arg_lt {m : ℕ} (T : Term σ m) (args : Fin (m + 1) → Fml σ) (j : Fin (m + 1)) :
    (args j).size < (dia T args).size := by
  simp only [size]
  have : (args j).size ≤ ∑ i, (args i).size :=
    Finset.single_le_sum (f := fun i => (args i).size) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  omega

end Fml

/-- Pointed satisfiability: true at some world of some model with a non-empty domain. -/
def Satisfiable (φ : Fml σ) : Prop :=
  ∃ (W : Type u) (_ : Nonempty W) (M : Model σ W) (w : W), φ.Sat M w

/-- Finite satisfiability: true at some world of some model with a finite domain. -/
def FinSatisfiable (φ : Fml σ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (M : Model σ W) (w : W), φ.Sat M w

/-! ### Invariance under bijections -/

section Map

variable {W' : Type v}

theorem Term.sem_map (e : W ≃ W') (M : Model σ W) :
    ∀ {m : ℕ} (T : Term σ m) (b : Fin (m + 2) → W), e ∘ b ∈ T.sem (M.map e) ↔ b ∈ T.sem M := by
  intro m T
  induction T with
  | atom R =>
    intro b
    simp only [Term.sem, PML.Model.map, Set.mem_setOf_eq]
    rw [← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]
  | diag => intro b; simp [Term.sem]
  | eqc i j => intro b; simp [Term.sem]
  | p T ih => intro b; simpa only [Term.sem, Set.mem_setOf_eq, Function.comp_assoc] using ih _
  | s T ih => intro b; simpa only [Term.sem, Set.mem_setOf_eq, Function.comp_assoc] using ih _
  | neg T ih => intro b; simp only [Term.sem, Set.mem_compl_iff, ih]
  | inter T U ihT ihU => intro b; simp only [Term.sem, Set.mem_inter_iff, ihT, ihU]

theorem Fml.sat_map (e : W ≃ W') (M : Model σ W) :
    ∀ (φ : Fml σ) (w : W), φ.Sat (M.map e) (e w) ↔ φ.Sat M w := by
  intro φ
  induction φ with
  | prop P => intro w; simp [Fml.Sat, PML.Model.map]
  | neg φ ih => intro w; simp only [Fml.Sat, ih]
  | conj φ ψ ihφ ihψ => intro w; simp only [Fml.Sat, ihφ, ihψ]
  | dia T args ih =>
    intro w
    simp only [Fml.Sat]
    constructor
    · rintro ⟨b, hb, h0, hargs⟩
      have hb' : e ∘ (e.symm ∘ b) ∈ T.sem (M.map e) := by
        rwa [← Function.comp_assoc, Equiv.self_comp_symm, Function.id_comp]
      refine ⟨e.symm ∘ b, (Term.sem_map e M T _).1 hb', by simp [h0], fun j => ?_⟩
      have := hargs j
      rw [← e.apply_symm_apply (b j.succ), ih] at this
      exact this
    · rintro ⟨b, hb, h0, hargs⟩
      exact ⟨e ∘ b, (Term.sem_map e M T b).2 hb, by simp [h0], fun j => (ih j _).2 (hargs j)⟩

/-- Satisfiability does not depend on the universe of domains, upwards. -/
theorem satisfiable_ulift {φ : Fml σ} (h : Satisfiable.{v} φ) : Satisfiable.{max u v} φ := by
  obtain ⟨W, ⟨w₀⟩, M, w, hw⟩ := h
  exact ⟨ULift.{u} W, ⟨⟨w₀⟩⟩, M.map Equiv.ulift.symm, ⟨w⟩,
    (Fml.sat_map Equiv.ulift.symm M φ w).2 hw⟩

/-- A model on `Fin n` gives satisfiability in every universe. -/
theorem satisfiable_of_fin {φ : Fml σ} {n : ℕ} (M : Model σ (Fin n)) (w : Fin n)
    (hw : φ.Sat M w) : Satisfiable.{u} φ :=
  ⟨ULift.{u} (Fin n), ⟨⟨w⟩⟩, M.map Equiv.ulift.symm, ⟨w⟩,
    (Fml.sat_map Equiv.ulift.symm M φ w).2 hw⟩

/-- A model on a finite type gives a model on `Fin n` with `n` its cardinality. -/
theorem exists_fin_of_fintype {φ : Fml σ} {D : Type v} [Fintype D] (M : Model σ D) (w : D)
    (hw : φ.Sat M w) :
    ∃ (M' : Model σ (Fin (Fintype.card D))) (w' : Fin (Fintype.card D)), φ.Sat M' w' := by
  let e := Fintype.equivFin D
  exact ⟨M.map e, e w, (Fml.sat_map e M φ w).2 hw⟩

end Map

/-! ### Embedding `PML(p, s, ¬) + ⟨E⟩` -/

section Embed

/-- One operator of `Dissertation.PML` as a term operator. -/
def opTerm {m : ℕ} : PML.Op → Term σ m → Term σ m
  | .p, T => .p T
  | .s, T => .s T
  | .neg, T => .neg T

/-- The term `o₁(o₂(⋯ oₖ T))` of a word `o₁ ⋯ oₖ`. -/
def wordTerm {m : ℕ} (ws : List PML.Op) (T : Term σ m) : Term σ m :=
  ws.foldr opTerm T

/-- The universal binary relation `¬(I ∩ ¬I)`. -/
def univ : Term σ 0 := .neg (.inter .diag (.neg .diag))

theorem mem_sem_univ (M : Model σ W) (b : Fin 2 → W) : b ∈ (univ : Term σ 0).sem M := by
  simp [univ, Term.sem]

theorem termSem_eq_sem (M : Model σ W) (R : σ.Sym) :
    ∀ ws : List PML.Op, PML.termSem M R ws = (wordTerm ws (.atom R)).sem M
  | [] => rfl
  | .p :: ws => by
    simp only [PML.termSem, wordTerm, List.foldr_cons, opTerm, Term.sem]
    rw [← wordTerm, ← termSem_eq_sem M R ws]
  | .s :: ws => by
    simp only [PML.termSem, wordTerm, List.foldr_cons, opTerm, Term.sem]
    rw [← wordTerm, ← termSem_eq_sem M R ws]
  | .neg :: ws => by
    simp only [PML.termSem, wordTerm, List.foldr_cons, opTerm, Term.sem]
    rw [← wordTerm, ← termSem_eq_sem M R ws]

/-- The embedding of `PML(p, s, ¬) + ⟨E⟩`: words become terms and `⟨E⟩ψ` becomes
`⟨¬(I ∩ ¬I)⟩ψ`. -/
def ofPML : PML.Fml σ → Fml σ
  | .prop P => .prop P
  | .neg φ => .neg (ofPML φ)
  | .conj φ ψ => .conj (ofPML φ) (ofPML ψ)
  | .dia R ws args => .dia (wordTerm ws (.atom R)) fun j => ofPML (args j)
  | .E φ => .dia univ fun _ => ofPML φ

/-- The embedding preserves truth in every model. -/
theorem sat_ofPML (M : Model σ W) : ∀ (φ : PML.Fml σ) (w : W), (ofPML φ).Sat M w ↔ φ.Sat M w := by
  intro φ
  induction φ with
  | prop P => intro w; rfl
  | neg φ ih => intro w; simp only [ofPML, Fml.Sat, PML.Fml.Sat, ih]
  | conj φ ψ ihφ ihψ => intro w; simp only [ofPML, Fml.Sat, PML.Fml.Sat, ihφ, ihψ]
  | dia R ws args ih =>
    intro w
    simp only [ofPML, Fml.Sat, PML.Fml.Sat, ← termSem_eq_sem, ih]
  | E φ ih =>
    intro w
    simp only [ofPML, Fml.Sat, PML.Fml.Sat, ih]
    constructor
    · rintro ⟨b, -, -, hb⟩
      exact ⟨_, hb 0⟩
    · rintro ⟨v, hv⟩
      refine ⟨![w, v], mem_sem_univ M _, rfl, fun j => ?_⟩
      have hj : j = 0 := Fin.fin_one_eq_zero j
      subst hj
      exact hv

theorem size_wordTerm {m : ℕ} (T : Term σ m) :
    ∀ ws : List PML.Op, (wordTerm ws T).size = T.size + ws.length
  | [] => rfl
  | o :: ws => by
    have ih := size_wordTerm T ws
    show (opTerm o (wordTerm ws T)).size = _
    cases o <;> simp only [opTerm, Term.size, List.length_cons] <;> omega

/-- The embedding is linear. -/
theorem size_ofPML : ∀ φ : PML.Fml σ, (ofPML φ).size ≤ 6 * φ.size
  | .prop P => by simp [ofPML, Fml.size, PML.Fml.size]
  | .neg φ => by
    have := size_ofPML φ
    simp only [ofPML, Fml.size, PML.Fml.size]; omega
  | .conj φ ψ => by
    have := size_ofPML φ
    have := size_ofPML ψ
    simp only [ofPML, Fml.size, PML.Fml.size]; omega
  | .dia R ws args => by
    simp only [ofPML, Fml.size, PML.Fml.size, size_wordTerm, Term.size]
    have h : ∑ j, (ofPML (args j)).size ≤ ∑ j, 6 * (args j).size :=
      Finset.sum_le_sum fun j _ => size_ofPML (args j)
    rw [← Finset.mul_sum] at h
    omega
  | .E φ => by
    have := size_ofPML φ
    simp only [ofPML, Fml.size, PML.Fml.size, univ, Term.size, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega

/-- The words of a formula of `Dissertation.PML` use only operators in `ops`. -/
def wordsIn (ops : PML.Op → Prop) : PML.Fml σ → Prop
  | .prop _ => True
  | .neg φ => wordsIn ops φ
  | .conj φ ψ => wordsIn ops φ ∧ wordsIn ops ψ
  | .dia _ ws args => (∀ o ∈ ws, ops o) ∧ ∀ j, wordsIn ops (args j)
  | .E φ => wordsIn ops φ

/-- The operators of `TOp` corresponding to those of `Dissertation.PML`. -/
def ofOp : PML.Op → TOp
  | .p => .p
  | .s => .s
  | .neg => .neg

theorem uses_wordTerm (O : TOp → Prop) {m : ℕ} {T : Term σ m} (hT : T.Uses O) :
    ∀ ws : List PML.Op, (∀ o ∈ ws, O (ofOp o)) → (wordTerm ws T).Uses O
  | [], _ => hT
  | o :: ws, h => by
    have ih := uses_wordTerm O hT ws fun o' ho' => h o' (List.mem_cons_of_mem _ ho')
    have ho := h o List.mem_cons_self
    cases o <;> simp only [wordTerm, List.foldr_cons, opTerm, Term.Uses] <;>
      exact ⟨ho, ih⟩

/-- The embedding uses `I`, `¬`, `∩` and the operators of the words. -/
theorem uses_ofPML (O : TOp → Prop) (hI : O .I) (hneg : O .neg) (hinter : O .inter) :
    ∀ φ : PML.Fml σ, wordsIn (fun o => O (ofOp o)) φ → (ofPML φ).Uses O
  | .prop _, _ => trivial
  | .neg φ, h => uses_ofPML O hI hneg hinter φ h
  | .conj φ ψ, h => ⟨uses_ofPML O hI hneg hinter φ h.1, uses_ofPML O hI hneg hinter ψ h.2⟩
  | .dia R ws args, h =>
    ⟨uses_wordTerm O (T := .atom R) trivial ws h.1, fun j => uses_ofPML O hI hneg hinter (args j) (h.2 j)⟩
  | .E φ, h => ⟨⟨hneg, hinter, hI, hneg, hI⟩, fun _ => uses_ofPML O hI hneg hinter φ h⟩

end Embed

end PBML

end OpenProblems
