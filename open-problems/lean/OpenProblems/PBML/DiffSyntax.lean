import OpenProblems.PBML.Syntax
import Mathlib.Data.Fin.VecNotation

/-!
# The difference modality: the logic `PML(p, s) + ⟨d⟩`

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`), paragraph *The difference modality* at the end
of the section of Theorem `mod:th:eq`. There `⟨d⟩ψ` holds at a world `w` iff some world other than
`w` satisfies `ψ`, and the logic is `PML(p, s) + ⟨d⟩` of unrestricted arity, with any number of
relation symbols.

* `DFml σ` is the syntax: proposition symbols, negation, conjunction, polyadic diamonds
  `⟨ws R⟩(ψ₀, …, ψ_m)` over a word `ws` in `p`, `s` and complement (as in
  `Dissertation.PML.Fml`), and the difference diamond `⟨d⟩ψ` (`DFml.diff`). `DFml.CompFree`
  delimits `PML(p, s) + ⟨d⟩`: no word uses complement.
* `DFml.Sat` evaluates formulas in the Kripke models `Dissertation.PML.Model`, a diamond over
  `ws R` through `Dissertation.PML.termSem`. `DFml.sat_dia` restates a diamond with the native
  positions of Theorem `mod:th:pos`.
* `DFml.size` counts the letters of the words, every connective and every argument position, as
  `Dissertation.PML.Fml.size` does; `⟨d⟩` counts one.
* `toFml` translates into the formulas `Fml` of `PML(I, p, s, ¬, ∩)` (`Syntax.lean`), with
  `⟨d⟩ψ = ⟨¬I⟩ψ`. The diamond of the complement of the binary diagonal is the difference modality
  (`sat_dia_neg_diag`), so the translation preserves truth in every model (`sat_toFml`) and
  satisfiability (`dsatisfiable_iff_toFml`).
* Truth is invariant under bijections of domains (`DFml.sat_map`), so satisfiability passes to
  larger universes (`dsatisfiable_ulift`).
* `dsubs φ` lists the subformulas of `φ`; it is closed under subformulas and has at most `|φ|`
  entries (`length_dsubs_le`).
-/

universe u v

namespace OpenProblems

open Dissertation

namespace PBML

namespace Diff

open PML (Sig Model)

/-- Formulas of `PML(p, s, ¬) + ⟨d⟩` over `σ`, with proposition symbols from `ℕ`. -/
inductive DFml (σ : Sig) : Type
  | prop (P : ℕ)
  | neg (φ : DFml σ)
  | conj (φ ψ : DFml σ)
  /-- `⟨ws R⟩(ψ₀, …, ψ_m)` for a symbol `R` of arity `m + 2`, read as in
  `Dissertation.PML.Fml.dia`. -/
  | dia (R : σ.Sym) (ws : List PML.Op) (args : Fin (σ.nargs R + 1) → DFml σ)
  /-- The difference diamond `⟨d⟩ψ`. -/
  | diff (φ : DFml σ)

variable {σ : Sig} {W : Type u}

namespace DFml

/-- Truth at a world. -/
def Sat (M : Model σ W) : DFml σ → W → Prop
  | prop P, w => w ∈ M.val P
  | neg φ, w => ¬ φ.Sat M w
  | conj φ ψ, w => φ.Sat M w ∧ ψ.Sat M w
  | dia R ws args, w => ∃ b ∈ PML.termSem M R ws, b 0 = w ∧ ∀ j, (args j).Sat M (b j.succ)
  | diff φ, w => ∃ v, v ≠ w ∧ φ.Sat M v

/-- The length of a formula: every letter of a word, every connective and every argument
position counts. -/
def size : DFml σ → ℕ
  | prop _ => 1
  | neg φ => φ.size + 1
  | conj φ ψ => φ.size + ψ.size + 1
  | dia _ ws args => ws.length + 1 + ∑ j, (args j).size
  | diff φ => φ.size + 1

/-- `φ` is a formula of `PML(p, s) + ⟨d⟩`: no word uses complement. -/
def CompFree : DFml σ → Prop
  | prop _ => True
  | neg φ => φ.CompFree
  | conj φ ψ => φ.CompFree ∧ ψ.CompFree
  | dia _ ws args => PML.Op.neg ∉ ws ∧ ∀ j, (args j).CompFree
  | diff φ => φ.CompFree

theorem one_le_size (φ : DFml σ) : 1 ≤ φ.size := by
  cases φ <;> simp only [size] <;> omega

/-- The arity of a diamond is at most its length. -/
theorem nargs_add_two_le_size (R : σ.Sym) (ws : List PML.Op)
    (args : Fin (σ.nargs R + 1) → DFml σ) : σ.nargs R + 2 ≤ (dia R ws args).size := by
  simp only [size]
  have h1 : ∑ _j : Fin (σ.nargs R + 1), 1 ≤ ∑ j, (args j).size :=
    Finset.sum_le_sum fun j _ => one_le_size (args j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
  omega

/-- **Native positions.** A diamond over `ws R` holds at `w` iff some tuple of `R^𝔐` (if the sign
of `ws` is positive) or of its complement has `w` at `π⁻¹ 0` and satisfies argument `j` at
`π⁻¹ (j + 1)`, where `π = wordPerm ws`. -/
theorem sat_dia (M : Model σ W) (R : σ.Sym) (ws : List PML.Op)
    (args : Fin (σ.nargs R + 1) → DFml σ) (w : W) :
    (dia R ws args).Sat M w ↔ ∃ a : Fin (σ.nargs R + 2) → W,
      (a ∈ M.rel R ↔ PML.wordSign ws = true) ∧ a ((PML.wordPerm _ ws).symm 0) = w ∧
      ∀ j, (args j).Sat M (a ((PML.wordPerm _ ws).symm j.succ)) := by
  simp only [Sat, PML.mem_termSem]
  constructor
  · rintro ⟨b, hb, rfl, hargs⟩
    exact ⟨b ∘ PML.wordPerm _ ws, hb, by simp, fun j => by simpa using hargs j⟩
  · rintro ⟨a, ha, rfl, hargs⟩
    refine ⟨a ∘ (PML.wordPerm _ ws).symm, ?_, by simp, fun j => by simpa using hargs j⟩
    rwa [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

/-- Truth is invariant under bijections of domains. -/
theorem sat_map {W' : Type v} (e : W ≃ W') (M : Model σ W) :
    ∀ (φ : DFml σ) (w : W), φ.Sat (M.map e) (e w) ↔ φ.Sat M w := by
  intro φ
  induction φ with
  | prop P => intro w; simp [Sat, PML.Model.map]
  | neg φ ih => intro w; simp only [Sat, ih]
  | conj φ ψ ihφ ihψ => intro w; simp only [Sat, ihφ, ihψ]
  | diff φ ih =>
    intro w
    simp only [Sat]
    constructor
    · rintro ⟨v', hne, hv'⟩
      refine ⟨e.symm v', fun h => hne ?_, (ih _).1 (by simpa using hv')⟩
      rw [← h, Equiv.apply_symm_apply]
    · rintro ⟨v, hne, hv⟩
      exact ⟨e v, fun h => hne (e.injective h), (ih v).2 hv⟩
  | dia R ws args ih =>
    intro w
    rw [sat_dia, sat_dia]
    constructor
    · rintro ⟨a, ha, h0, hargs⟩
      refine ⟨e.symm ∘ a, ?_, by simp [h0], fun j => ?_⟩
      · simpa [PML.Model.map] using ha
      · have := hargs j
        rw [← e.apply_symm_apply (a _), ih] at this
        exact this
    · rintro ⟨a, ha, h0, hargs⟩
      refine ⟨e ∘ a, ?_, by simp [h0], fun j => (ih j _).2 (hargs j)⟩
      have hc : (⇑e.symm ∘ ⇑e ∘ a) = a := by
        rw [← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]
      simpa [PML.Model.map, hc] using ha

end DFml

/-- Pointed satisfiability: true at some world of some model with a non-empty domain. -/
def DSatisfiable (φ : DFml σ) : Prop :=
  ∃ (W : Type u) (_ : Nonempty W) (M : Model σ W) (w : W), φ.Sat M w

/-- Satisfiability does not depend on the universe of domains, upwards. -/
theorem dsatisfiable_ulift {φ : DFml σ} (h : DSatisfiable.{0} φ) : DSatisfiable.{u} φ := by
  obtain ⟨W, ⟨w₀⟩, M, w, hw⟩ := h
  exact ⟨ULift.{u} W, ⟨⟨w₀⟩⟩, M.map Equiv.ulift.symm, ⟨w⟩,
    (DFml.sat_map Equiv.ulift.symm M φ w).2 hw⟩

/-! ### The difference modality as the diamond of `¬I` -/

/-- **The difference modality.** The diamond of the complement of the binary diagonal `I` holds at
`w` iff some world other than `w` satisfies its argument. -/
theorem sat_dia_neg_diag (M : Model σ W) (ψ : Fml σ) (w : W) :
    (Fml.dia (Term.neg Term.diag) fun _ => ψ).Sat M w ↔ ∃ y, y ≠ w ∧ ψ.Sat M y := by
  simp only [Fml.Sat, Term.sem, Set.mem_compl_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, hb, h0, hj⟩
    exact ⟨b 1, fun h => hb (h0.trans h.symm), hj 0⟩
  · rintro ⟨y, hy, hψ⟩
    refine ⟨![w, y], fun h => hy h.symm, rfl, fun j => ?_⟩
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    exact hψ

/-- The translation into `PML(I, p, s, ¬, ∩)`: a diamond over `ws R` becomes the diamond of the
term `ws R`, and `⟨d⟩ψ` becomes `⟨¬I⟩ψ`. -/
def toFml : DFml σ → Fml σ
  | .prop P => .prop P
  | .neg φ => .neg (toFml φ)
  | .conj φ ψ => .conj (toFml φ) (toFml ψ)
  | .dia R ws args => .dia (wordTerm ws (.atom R)) fun j => toFml (args j)
  | .diff φ => .dia (Term.neg Term.diag) fun _ => toFml φ

/-- The translation preserves truth in every model. -/
theorem sat_toFml (M : Model σ W) : ∀ (φ : DFml σ) (w : W), (toFml φ).Sat M w ↔ φ.Sat M w := by
  intro φ
  induction φ with
  | prop P => intro w; rfl
  | neg φ ih => intro w; simp only [toFml, Fml.Sat, DFml.Sat, ih]
  | conj φ ψ ihφ ihψ => intro w; simp only [toFml, Fml.Sat, DFml.Sat, ihφ, ihψ]
  | dia R ws args ih =>
    intro w
    simp only [toFml, Fml.Sat, DFml.Sat, ← termSem_eq_sem, ih]
  | diff φ ih =>
    intro w
    rw [toFml, sat_dia_neg_diag]
    simp only [DFml.Sat, ih]

theorem dsatisfiable_iff_toFml (φ : DFml σ) : DSatisfiable.{u} φ ↔ Satisfiable.{u} (toFml φ) := by
  constructor
  · rintro ⟨W, hW, M, w, hw⟩
    exact ⟨W, hW, M, w, (sat_toFml M φ w).2 hw⟩
  · rintro ⟨W, hW, M, w, hw⟩
    exact ⟨W, hW, M, w, (sat_toFml M φ w).1 hw⟩

/-! ### Subformulas -/

/-- The subformulas of a formula, as a list. -/
def dsubs : DFml σ → List (DFml σ)
  | .prop P => [.prop P]
  | .neg φ => .neg φ :: dsubs φ
  | .conj φ ψ => .conj φ ψ :: (dsubs φ ++ dsubs ψ)
  | .dia R ws args => .dia R ws args :: (List.finRange _).flatMap fun j => dsubs (args j)
  | .diff φ => .diff φ :: dsubs φ

theorem self_mem_dsubs (φ : DFml σ) : φ ∈ dsubs φ := by
  cases φ <;> simp [dsubs]

theorem dsubs_trans (φ : DFml σ) : ∀ {ψ : DFml σ}, ψ ∈ dsubs φ → ∀ χ ∈ dsubs ψ, χ ∈ dsubs φ := by
  induction φ with
  | prop P =>
    intro ψ h χ hχ
    simp only [dsubs, List.mem_singleton] at h
    subst h
    exact hχ
  | neg φ ih =>
    intro ψ h χ hχ
    simp only [dsubs, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · simpa [dsubs] using hχ
    · exact Or.inr (ih h χ hχ)
  | conj φ ψ' ih1 ih2 =>
    intro ψ h χ hχ
    simp only [dsubs, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | h | h
    · simpa [dsubs] using hχ
    · exact Or.inr (Or.inl (ih1 h χ hχ))
    · exact Or.inr (Or.inr (ih2 h χ hχ))
  | dia R ws args ih =>
    intro ψ h χ hχ
    simp only [dsubs, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at h ⊢
    rcases h with rfl | ⟨j, h⟩
    · simpa [dsubs] using hχ
    · exact Or.inr ⟨j, ih j h χ hχ⟩
  | diff φ ih =>
    intro ψ h χ hχ
    simp only [dsubs, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · simpa [dsubs] using hχ
    · exact Or.inr (ih h χ hχ)

theorem mem_dsubs_neg {φ χ : DFml σ} (h : .neg χ ∈ dsubs φ) : χ ∈ dsubs φ :=
  dsubs_trans φ h χ (by simp [dsubs, self_mem_dsubs])

theorem mem_dsubs_conj_left {φ χ χ' : DFml σ} (h : .conj χ χ' ∈ dsubs φ) : χ ∈ dsubs φ :=
  dsubs_trans φ h χ (by simp [dsubs, self_mem_dsubs])

theorem mem_dsubs_conj_right {φ χ χ' : DFml σ} (h : .conj χ χ' ∈ dsubs φ) : χ' ∈ dsubs φ :=
  dsubs_trans φ h χ' (by simp [dsubs, self_mem_dsubs])

theorem mem_dsubs_diff {φ χ : DFml σ} (h : .diff χ ∈ dsubs φ) : χ ∈ dsubs φ :=
  dsubs_trans φ h χ (by simp [dsubs, self_mem_dsubs])

theorem mem_dsubs_arg {φ : DFml σ} {R : σ.Sym} {ws : List PML.Op}
    {args : Fin (σ.nargs R + 1) → DFml σ} (h : .dia R ws args ∈ dsubs φ)
    (j : Fin (σ.nargs R + 1)) : args j ∈ dsubs φ := by
  refine dsubs_trans φ h (args j) ?_
  simp only [dsubs, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and]
  exact Or.inr ⟨j, self_mem_dsubs _⟩

theorem length_dsubs_le (φ : DFml σ) : (dsubs φ).length ≤ φ.size := by
  induction φ with
  | prop P => simp [dsubs, DFml.size]
  | neg φ ih => simp only [dsubs, DFml.size, List.length_cons]; omega
  | conj φ ψ ih1 ih2 =>
    simp only [dsubs, DFml.size, List.length_cons, List.length_append]; omega
  | dia R ws args ih =>
    simp only [dsubs, DFml.size, List.length_cons, List.length_flatMap]
    have h1 : ((List.finRange _).map fun j => (dsubs (args j)).length).sum ≤
        ∑ j, (args j).size := by
      rw [← Fin.sum_univ_def]
      exact Finset.sum_le_sum fun j _ => ih j
    omega
  | diff φ ih => simp only [dsubs, DFml.size, List.length_cons]; omega

theorem size_le_of_mem_dsubs (φ : DFml σ) : ∀ {ψ : DFml σ}, ψ ∈ dsubs φ → ψ.size ≤ φ.size := by
  induction φ with
  | prop P =>
    intro ψ h
    simp only [dsubs, List.mem_singleton] at h
    subst h
    exact le_rfl
  | neg φ ih =>
    intro ψ h
    simp only [dsubs, List.mem_cons] at h
    rcases h with rfl | h
    · exact le_rfl
    · have := ih h; simp only [DFml.size]; omega
  | conj φ ψ' ih1 ih2 =>
    intro ψ h
    simp only [dsubs, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact le_rfl
    · have := ih1 h; simp only [DFml.size]; omega
    · have := ih2 h; simp only [DFml.size]; omega
  | dia R ws args ih =>
    intro ψ h
    simp only [dsubs, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at h
    rcases h with rfl | ⟨j, h⟩
    · exact le_rfl
    · have h1 := ih j h
      have h2 : (args j).size ≤ ∑ i, (args i).size :=
        Finset.single_le_sum (f := fun i => (args i).size) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
      simp only [DFml.size]
      omega
  | diff φ ih =>
    intro ψ h
    simp only [dsubs, List.mem_cons] at h
    rcases h with rfl | h
    · exact le_rfl
    · have := ih h; simp only [DFml.size]; omega

theorem compFree_of_mem_dsubs {φ : DFml σ} (hφ : φ.CompFree) :
    ∀ {ψ : DFml σ}, ψ ∈ dsubs φ → ψ.CompFree := by
  induction φ with
  | prop P =>
    intro ψ h
    simp only [dsubs, List.mem_singleton] at h
    subst h
    exact hφ
  | neg φ ih =>
    intro ψ h
    simp only [dsubs, List.mem_cons] at h
    rcases h with rfl | h
    · exact hφ
    · exact ih hφ h
  | conj φ ψ' ih1 ih2 =>
    intro ψ h
    simp only [dsubs, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact hφ
    · exact ih1 hφ.1 h
    · exact ih2 hφ.2 h
  | dia R ws args ih =>
    intro ψ h
    simp only [dsubs, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at h
    rcases h with rfl | ⟨j, h⟩
    · exact hφ
    · exact ih j (hφ.2 j) h
  | diff φ ih =>
    intro ψ h
    simp only [dsubs, List.mem_cons] at h
    rcases h with rfl | h
    · exact hφ
    · exact ih hφ h

end Diff

end PBML

end OpenProblems
