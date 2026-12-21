import Dissertation.SCL.Game

/-!
# Sanity checks for the formalized game semantics

These results check that the evaluation game of `Basic.lean` follows the dissertation's
conventions (Definitions 4.6–4.9). They prove nothing about the manuscripts.

* `holds_iff_sat`: on formulas without claim symbols, truth in the game is Tarski truth. The game
  of an FO formula is the usual Hintikka game (p. 93).
* `label_claim_undetermined`: `L C_L` is neither true nor false. Its only play loops forever, and
  an infinite play is won by nobody (p. 92).

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace SCL

open Formula

variable {τ : Vocab} {V : Type} {A : Type u}

/-- Formulas without claim symbols. -/
def Formula.ClaimFree : Formula τ V → Prop
  | rel _ _ => True
  | eq _ _ => True
  | neg φ => φ.ClaimFree
  | conj φ ψ => φ.ClaimFree ∧ ψ.ClaimFree
  | disj φ ψ => φ.ClaimFree ∧ ψ.ClaimFree
  | ex _ φ => φ.ClaimFree
  | all _ φ => φ.ClaimFree
  | claim _ => False
  | label _ φ => φ.ClaimFree

variable [DecidableEq V]

/-- Tarski truth; labels are ignored and claims are false (irrelevant on claim-free formulas). -/
def Formula.Sat (I : τ.Interp A) : Formula τ V → (V → A) → Prop
  | rel R xs, s => I R (s ∘ xs)
  | eq x y, s => s x = s y
  | neg φ, s => ¬ φ.Sat I s
  | conj φ ψ, s => φ.Sat I s ∧ ψ.Sat I s
  | disj φ ψ, s => φ.Sat I s ∨ ψ.Sat I s
  | ex x φ, s => ∃ a, φ.Sat I (Function.update s x a)
  | all x φ, s => ∀ a, φ.Sat I (Function.update s x a)
  | claim _, _ => False
  | label _ φ, s => φ.Sat I s

/-- One step of the attractor at a position of the Verifier, stated on `Pos V A`. -/
theorem mem_attr_ver_iff (I : τ.Interp A) (φ : Formula τ V) {c : Pos V A}
    (ho : owner I φ c = .ver) :
    c ∈ (arena I φ).attr .ver ↔ ∃ d : Pos V A, Move φ c d ∧ d ∈ (arena I φ).attr .ver :=
  (arena I φ).mem_attr_of_owner_eq ho

/-- One step of the attractor at a position of the Falsifier, stated on `Pos V A`. -/
theorem mem_attr_fal_iff (I : τ.Interp A) (φ : Formula τ V) {c : Pos V A}
    (ho : owner I φ c ≠ .ver) :
    c ∈ (arena I φ).attr .ver ↔ ∀ d : Pos V A, Move φ c d → d ∈ (arena I φ).attr .ver :=
  (arena I φ).mem_attr_of_owner_ne ho

/-- A position of polarity `pol` at a claim-free occurrence `ψ` is winning for the Verifier iff
`ψ` is true when `pol = +` and false when `pol = −`. -/
theorem mem_attr_iff_sat (I : τ.Interp A) (φ : Formula τ V) :
    ∀ (ψ : Formula τ V) (p : List Bool), φ.subAt p = some ψ → ψ.ClaimFree →
      ∀ (s : V → A) (pol : Bool),
        ((⟨p, s, pol⟩ : Pos V A) ∈ (arena I φ).attr .ver ↔ (ψ.Sat I s ↔ pol = true)) := by
  intro ψ
  induction ψ with
  | rel R xs =>
    intro p hs _ s pol
    have hmv : ∀ d : Pos V A, ¬ Move φ ⟨p, s, pol⟩ d := fun d h => by simp [Move, hs] at h
    by_cases hc : (I R (s ∘ xs) ↔ pol = true)
    · rw [mem_attr_fal_iff I φ (by simp [owner, hs, hc])]
      exact ⟨fun _ => hc, fun _ d hd => absurd hd (hmv d)⟩
    · rw [mem_attr_ver_iff I φ (by simp [owner, hs, hc])]
      exact ⟨fun ⟨d, hd, _⟩ => absurd hd (hmv d), fun h => absurd h hc⟩
  | eq x y =>
    intro p hs _ s pol
    have hmv : ∀ d : Pos V A, ¬ Move φ ⟨p, s, pol⟩ d := fun d h => by simp [Move, hs] at h
    by_cases hc : (s x = s y ↔ pol = true)
    · rw [mem_attr_fal_iff I φ (by simp [owner, hs, hc])]
      exact ⟨fun _ => hc, fun _ d hd => absurd hd (hmv d)⟩
    · rw [mem_attr_ver_iff I φ (by simp [owner, hs, hc])]
      exact ⟨fun ⟨d, hd, _⟩ => absurd hd (hmv d), fun h => absurd h hc⟩
  | neg χ ih =>
    intro p hs hcf s pol
    have hc : φ.subAt (p ++ [false]) = some χ := by rw [subAt_snoc_of_eq hs]; rfl
    have hmv : ∀ d : Pos V A, Move φ ⟨p, s, pol⟩ d ↔ d = ⟨p ++ [false], s, !pol⟩ := by
      intro d; simp [Move, hs]
    rw [mem_attr_ver_iff I φ (by simp [owner, hs])]
    simp only [hmv, exists_eq_left]
    rw [ih _ hc hcf s (!pol)]
    cases pol <;> simp [Formula.Sat]
  | conj χ₁ χ₂ ih₁ ih₂ =>
    intro p hs hcf s pol
    have hc₁ : φ.subAt (p ++ [false]) = some χ₁ := by rw [subAt_snoc_of_eq hs]; rfl
    have hc₂ : φ.subAt (p ++ [true]) = some χ₂ := by rw [subAt_snoc_of_eq hs]; rfl
    have hmv : ∀ d : Pos V A, Move φ ⟨p, s, pol⟩ d ↔ ∃ b, d = ⟨p ++ [b], s, pol⟩ := by
      intro d; simp only [Move, hs]
    have e₁ := ih₁ _ hc₁ hcf.1 s pol
    have e₂ := ih₂ _ hc₂ hcf.2 s pol
    cases pol
    · rw [mem_attr_ver_iff I φ (by simp [owner, hs])]
      simp only [hmv]
      constructor
      · rintro ⟨d, ⟨b, rfl⟩, hd⟩
        cases b
        · rw [e₁] at hd; simp only [Formula.Sat]; tauto
        · rw [e₂] at hd; simp only [Formula.Sat]; tauto
      · intro h
        by_cases h₁ : χ₁.Sat I s
        · exact ⟨_, ⟨true, rfl⟩, e₂.2 (by simp only [Formula.Sat] at h; tauto)⟩
        · exact ⟨_, ⟨false, rfl⟩, e₁.2 (by tauto)⟩
    · rw [mem_attr_fal_iff I φ (by simp [owner, hs])]
      simp only [hmv]
      constructor
      · intro h
        have h₁ := e₁.1 (h _ ⟨false, rfl⟩)
        have h₂ := e₂.1 (h _ ⟨true, rfl⟩)
        simp only [Formula.Sat]
        tauto
      · rintro h d ⟨b, rfl⟩
        simp only [Formula.Sat] at h
        cases b
        · exact e₁.2 (by tauto)
        · exact e₂.2 (by tauto)
  | disj χ₁ χ₂ ih₁ ih₂ =>
    intro p hs hcf s pol
    have hc₁ : φ.subAt (p ++ [false]) = some χ₁ := by rw [subAt_snoc_of_eq hs]; rfl
    have hc₂ : φ.subAt (p ++ [true]) = some χ₂ := by rw [subAt_snoc_of_eq hs]; rfl
    have hmv : ∀ d : Pos V A, Move φ ⟨p, s, pol⟩ d ↔ ∃ b, d = ⟨p ++ [b], s, pol⟩ := by
      intro d; simp only [Move, hs]
    have e₁ := ih₁ _ hc₁ hcf.1 s pol
    have e₂ := ih₂ _ hc₂ hcf.2 s pol
    cases pol
    · rw [mem_attr_fal_iff I φ (by simp [owner, hs])]
      simp only [hmv]
      constructor
      · intro h
        have h₁ := e₁.1 (h _ ⟨false, rfl⟩)
        have h₂ := e₂.1 (h _ ⟨true, rfl⟩)
        simp only [Formula.Sat]
        tauto
      · rintro h d ⟨b, rfl⟩
        simp only [Formula.Sat] at h
        cases b
        · exact e₁.2 (by tauto)
        · exact e₂.2 (by tauto)
    · rw [mem_attr_ver_iff I φ (by simp [owner, hs])]
      simp only [hmv]
      constructor
      · rintro ⟨d, ⟨b, rfl⟩, hd⟩
        cases b
        · rw [e₁] at hd; simp only [Formula.Sat]; tauto
        · rw [e₂] at hd; simp only [Formula.Sat]; tauto
      · intro h
        simp only [Formula.Sat] at h
        by_cases h₁ : χ₁.Sat I s
        · exact ⟨_, ⟨false, rfl⟩, e₁.2 (by tauto)⟩
        · exact ⟨_, ⟨true, rfl⟩, e₂.2 (by tauto)⟩
  | ex x χ ih =>
    intro p hs hcf s pol
    have hc : φ.subAt (p ++ [false]) = some χ := by rw [subAt_snoc_of_eq hs]; rfl
    have hmv : ∀ d : Pos V A, Move φ ⟨p, s, pol⟩ d ↔
        ∃ a, d = ⟨p ++ [false], Function.update s x a, pol⟩ := by
      intro d; simp only [Move, hs]
    cases pol
    · rw [mem_attr_fal_iff I φ (by simp [owner, hs])]
      simp only [hmv]
      constructor
      · intro h
        simp only [Formula.Sat, Bool.false_eq_true, iff_false, not_exists]
        intro a
        have := (ih _ hc hcf _ false).1 (h _ ⟨a, rfl⟩)
        simpa using this
      · rintro h d ⟨a, rfl⟩
        simp only [Formula.Sat, Bool.false_eq_true, iff_false, not_exists] at h
        exact (ih _ hc hcf _ false).2 (by simp [h a])
    · rw [mem_attr_ver_iff I φ (by simp [owner, hs])]
      simp only [hmv]
      constructor
      · rintro ⟨d, ⟨a, rfl⟩, hd⟩
        have := (ih _ hc hcf _ true).1 hd
        simp only [iff_true] at this
        simp only [Formula.Sat, iff_true]
        exact ⟨a, this⟩
      · intro h
        simp only [Formula.Sat, iff_true] at h
        obtain ⟨a, ha⟩ := h
        exact ⟨_, ⟨a, rfl⟩, (ih _ hc hcf _ true).2 (by simp [ha])⟩
  | all x χ ih =>
    intro p hs hcf s pol
    have hc : φ.subAt (p ++ [false]) = some χ := by rw [subAt_snoc_of_eq hs]; rfl
    have hmv : ∀ d : Pos V A, Move φ ⟨p, s, pol⟩ d ↔
        ∃ a, d = ⟨p ++ [false], Function.update s x a, pol⟩ := by
      intro d; simp only [Move, hs]
    cases pol
    · rw [mem_attr_ver_iff I φ (by simp [owner, hs])]
      simp only [hmv]
      constructor
      · rintro ⟨d, ⟨a, rfl⟩, hd⟩
        have := (ih _ hc hcf _ false).1 hd
        simp only [Bool.false_eq_true, iff_false] at this
        simp only [Formula.Sat, Bool.false_eq_true, iff_false, not_forall]
        exact ⟨a, this⟩
      · intro h
        simp only [Formula.Sat, Bool.false_eq_true, iff_false, not_forall] at h
        obtain ⟨a, ha⟩ := h
        exact ⟨_, ⟨a, rfl⟩, (ih _ hc hcf _ false).2 (by simp [ha])⟩
    · rw [mem_attr_fal_iff I φ (by simp [owner, hs])]
      simp only [hmv]
      constructor
      · intro h
        simp only [Formula.Sat, iff_true]
        intro a
        have := (ih _ hc hcf _ true).1 (h _ ⟨a, rfl⟩)
        simpa using this
      · rintro h d ⟨a, rfl⟩
        simp only [Formula.Sat, iff_true] at h
        exact (ih _ hc hcf _ true).2 (by simp [h a])
  | claim L =>
    intro p _ hcf
    exact hcf.elim
  | label L χ ih =>
    intro p hs hcf s pol
    have hc : φ.subAt (p ++ [false]) = some χ := by rw [subAt_snoc_of_eq hs]; rfl
    have hmv : ∀ d : Pos V A, Move φ ⟨p, s, pol⟩ d ↔ d = ⟨p ++ [false], s, pol⟩ := by
      intro d; simp [Move, hs]
    rw [mem_attr_ver_iff I φ (by simp [owner, hs])]
    simp only [hmv, exists_eq_left]
    rw [ih _ hc hcf s pol]
    rfl

/-- **Sanity check 1.** On claim-free formulas, game truth is Tarski truth. -/
theorem holds_iff_sat (I : τ.Interp A) {φ : Formula τ V} (hφ : φ.ClaimFree) (s : V → A) :
    Holds I φ s ↔ φ.Sat I s := by
  rw [holds_iff_mem_attr, mem_attr_iff_sat I φ φ [] rfl hφ s true]
  simp

/-- **Sanity check 2.** `L C_L` is neither true nor false. -/
theorem label_claim_undetermined (I : τ.Interp A) (L : ℕ) (s : V → A) :
    ¬ Holds I (label L (claim L) : Formula τ V) s ∧
      ¬ FalsifierWins I (label L (claim L) : Formula τ V) s := by
  let φ : Formula τ V := label L (claim L)
  have href : ref φ L [false] = some [] := by
    simp [φ, ref, Formula.subAt, isLabelOf]
  have hsub : φ.subAt [false] = some (claim L) := rfl
  -- every move from the cycle `{[], [false]}` stays on it, and there is always a move
  have hmoves : ∀ v w : Pos V A, (v.path = [] ∨ v.path = [false]) → Move φ v w →
      (w.path = [] ∨ w.path = [false]) := by
    rintro ⟨vp, va, vpol⟩ w hv hmv
    rcases hv with hv | hv <;> simp only at hv <;> subst hv
    · simp only [Move, subAt_nil, φ] at hmv
      subst hmv
      exact Or.inr rfl
    · simp only [Move, hsub, href] at hmv
      subst hmv
      exact Or.inl rfl
  have hexists : ∀ v : Pos V A, (v.path = [] ∨ v.path = [false]) → ∃ w, Move φ v w := by
    rintro ⟨vp, va, vpol⟩ hv
    rcases hv with hv | hv <;> simp only at hv <;> subst hv
    · exact ⟨⟨[false], va, vpol⟩, by simp [Move, φ]⟩
    · exact ⟨⟨[], va, vpol⟩, by simp only [Move, hsub, href]⟩
  have key : ∀ i, (arena I φ).attr i ⊆ {v | ¬ (v.path = [] ∨ v.path = [false])} := by
    intro i
    apply Arena.attr_subset_of_cpre_subset
    intro v hv hcyc
    rcases hv with ⟨_, w, hmv, hw⟩ | ⟨_, hall⟩
    · exact hw (hmoves v w hcyc hmv)
    · obtain ⟨w, hmv⟩ := hexists v hcyc
      exact hall w hmv (hmoves v w hcyc hmv)
  exact ⟨fun h => key .ver ((holds_iff_mem_attr I φ s).1 h) (Or.inl rfl),
    fun h => key .fal ((arena I φ).mem_attr_of_wins h) (Or.inl rfl)⟩

end SCL

end Dissertation
