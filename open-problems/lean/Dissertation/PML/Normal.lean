import Dissertation.PML.Syntax

/-!
# Normal form of terms

Every word over `p, s, ¬` denotes a permutation `π` of the coordinates and a sign `b`:
`u ∈ ⟦ws R⟧ ↔ (u ∘ π ∈ R^𝔐 ↔ b)` (`mem_termSem`). Consequences:

* the manuscript's *native positions* (Theorem `mod:th:pos`): a diamond over `ws R` asks for a
  tuple of `R^𝔐` (or of its complement) with the current world at `π⁻¹ 0` and argument `j` at
  `π⁻¹ (j + 1)` (`Fml.sat_dia`);
* permutations commute with complement (Lemma 3.1 (2), p. 64): only the parity of the
  complements matters (`wordSign`).

The file also proves that truth is invariant under bijections of the domain (`Fml.sat_map`),
which makes satisfiability independent of the universe of domains (`satisfiable_ulift`).

**Not yet author-audited.**
-/

universe u v

namespace Dissertation

namespace PML

variable {σ : Sig} {W : Type u}

/-- The coordinate permutation of one operator. -/
def Op.perm (m : ℕ) : Op → Equiv.Perm (Fin (m + 2))
  | .p => finRotate (m + 2)
  | .s => swapLast m
  | .neg => Equiv.refl _

/-- The coordinate permutation of a word. -/
def wordPerm (m : ℕ) : List Op → Equiv.Perm (Fin (m + 2))
  | [] => Equiv.refl _
  | o :: ws => (wordPerm m ws).trans (o.perm m)

/-- The sign of a word: `false` iff it contains an odd number of complements. -/
def wordSign : List Op → Bool
  | [] => true
  | .neg :: ws => !wordSign ws
  | .p :: ws => wordSign ws
  | .s :: ws => wordSign ws

/-- **Normal form of terms.** -/
theorem mem_termSem (M : Model σ W) (R : σ.Sym) (ws : List Op) (u : Fin (σ.nargs R + 2) → W) :
    u ∈ termSem M R ws ↔ (u ∘ wordPerm (σ.nargs R) ws ∈ M.rel R ↔ wordSign ws = true) := by
  induction ws generalizing u with
  | nil => simp [termSem, wordPerm, wordSign]
  | cons o ws ih =>
    cases o with
    | p =>
      simp only [termSem, Set.mem_setOf_eq, ih, wordPerm, wordSign, Op.perm, Equiv.coe_trans]
      rfl
    | s =>
      simp only [termSem, Set.mem_setOf_eq, ih, wordPerm, wordSign, Op.perm, Equiv.coe_trans]
      rfl
    | neg =>
      simp only [termSem, Set.mem_compl_iff, ih, wordPerm, wordSign, Op.perm, Equiv.trans_refl]
      cases wordSign ws <;> simp

theorem wordSign_of_not_mem {ws : List Op} (h : Op.neg ∉ ws) : wordSign ws = true := by
  induction ws with
  | nil => rfl
  | cons o ws ih =>
    simp only [List.mem_cons, not_or] at h
    cases o with
    | p => exact ih h.2
    | s => exact ih h.2
    | neg => exact absurd rfl h.1

/-- **Native positions.** A diamond over `ws R` holds at `w` iff some tuple of `R^𝔐` (if the sign
of `ws` is positive) or of its complement has `w` at `π⁻¹ 0` and satisfies argument `j` at
`π⁻¹ (j + 1)`, where `π = wordPerm ws`. -/
theorem Fml.sat_dia (M : Model σ W) (R : σ.Sym) (ws : List Op)
    (args : Fin (σ.nargs R + 1) → Fml σ) (w : W) :
    (Fml.dia R ws args).Sat M w ↔ ∃ a : Fin (σ.nargs R + 2) → W,
      (a ∈ M.rel R ↔ wordSign ws = true) ∧ a ((wordPerm _ ws).symm 0) = w ∧
      ∀ j, (args j).Sat M (a ((wordPerm _ ws).symm j.succ)) := by
  simp only [Fml.Sat, mem_termSem]
  constructor
  · rintro ⟨b, hb, rfl, hargs⟩
    exact ⟨b ∘ wordPerm _ ws, hb, by simp, fun j => by simpa using hargs j⟩
  · rintro ⟨a, ha, rfl, hargs⟩
    refine ⟨a ∘ (wordPerm _ ws).symm, ?_, by simp, fun j => by simpa using hargs j⟩
    rwa [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

/-! ### Invariance under bijections -/

/-- The image of a model under a bijection of domains. -/
def Model.map {W' : Type v} (e : W ≃ W') (M : Model σ W) : Model σ W' where
  rel R := {b | e.symm ∘ b ∈ M.rel R}
  val P := {w | e.symm w ∈ M.val P}

theorem Fml.sat_map {W' : Type v} (e : W ≃ W') (M : Model σ W) :
    ∀ (φ : Fml σ) (w : W), φ.Sat (M.map e) (e w) ↔ φ.Sat M w := by
  intro φ
  induction φ with
  | prop P => intro w; simp [Fml.Sat, Model.map]
  | neg φ ih => intro w; simp only [Fml.Sat, ih]
  | conj φ ψ ihφ ihψ => intro w; simp only [Fml.Sat, ihφ, ihψ]
  | E φ ih =>
    intro w
    simp only [Fml.Sat]
    constructor
    · rintro ⟨v', hv'⟩
      exact ⟨e.symm v', (ih _).1 (by simpa using hv')⟩
    · rintro ⟨v, hv⟩
      exact ⟨e v, (ih v).2 hv⟩
  | dia R ws args ih =>
    intro w
    rw [Fml.sat_dia, Fml.sat_dia]
    constructor
    · rintro ⟨a, ha, h0, hargs⟩
      refine ⟨e.symm ∘ a, ?_, by simp [h0], fun j => ?_⟩
      · simpa [Model.map] using ha
      · have := hargs j
        rw [← e.apply_symm_apply (a _), ih] at this
        exact this
    · rintro ⟨a, ha, h0, hargs⟩
      refine ⟨e ∘ a, ?_, by simp [h0], fun j => ?_⟩
      · have hc : (⇑e.symm ∘ ⇑e ∘ a) = a := by
          rw [← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]
        simpa [Model.map, hc] using ha
      · exact (ih j _).2 (hargs j)

/-- Satisfiability does not depend on the universe of domains, upwards. -/
theorem satisfiable_ulift {φ : Fml σ} (h : Satisfiable.{0} φ) : Satisfiable.{u} φ := by
  obtain ⟨W, ⟨w₀⟩, M, w, hw⟩ := h
  exact ⟨ULift.{u} W, ⟨⟨w₀⟩⟩, M.map Equiv.ulift.symm, ⟨w⟩,
    (Fml.sat_map Equiv.ulift.symm M φ w).2 hw⟩

end PML

end Dissertation
