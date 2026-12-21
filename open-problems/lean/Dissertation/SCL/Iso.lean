import Dissertation.SCL.Game

/-!
# Invariance of the game semantics under isomorphism

Truth in the evaluation game is preserved by bijections of the domain, also across universes.
This moves a finite model onto `Fin n`, and back.

**Not yet author-audited.**
-/

universe u v

namespace Dissertation

namespace SCL

open Formula

variable {τ : Vocab} {V : Type} {A : Type u} {B : Type v}

/-- The interpretation on `B` obtained by transporting `I` along `e`. -/
def transport (e : A ≃ B) (I : τ.Interp A) : τ.Interp B := fun R t => I R (e.symm ∘ t)

/-- Apply a map of domains to the assignment of a position. -/
def Pos.map (f : A → B) (c : Pos V A) : Pos V B := ⟨c.path, f ∘ c.asg, c.pol⟩

@[simp] theorem Pos.map_path (f : A → B) (c : Pos V A) : (c.map f).path = c.path := rfl
@[simp] theorem Pos.map_asg (f : A → B) (c : Pos V A) : (c.map f).asg = f ∘ c.asg := rfl
@[simp] theorem Pos.map_pol (f : A → B) (c : Pos V A) : (c.map f).pol = c.pol := rfl

theorem Pos.map_symm_map (e : A ≃ B) (c : Pos V A) : (c.map e).map e.symm = c := by
  apply Pos.ext
  · rfl
  · funext x; simp
  · rfl

theorem Pos.map_map_symm (e : A ≃ B) (d : Pos V B) : (d.map e.symm).map e = d := by
  apply Pos.ext
  · rfl
  · funext x; simp
  · rfl

theorem owner_map (e : A ≃ B) (I : τ.Interp A) (φ : Formula τ V) (c : Pos V A) :
    owner (transport e I) φ (c.map e) = owner I φ c := by
  rcases h : φ.subAt c.path with _ | ψ
  · simp only [owner, Pos.map_path, h]
  · cases ψ with
    | rel R xs =>
      have hP : transport e I R ((c.map e).asg ∘ xs) = I R (c.asg ∘ xs) := by
        simp only [transport, Pos.map_asg]
        congr 1
        funext i
        simp
      simp only [owner, Pos.map_path, h]
      rw [hP]
      rfl
    | eq x y =>
      have hP : ((c.map e).asg x = (c.map e).asg y) = (c.asg x = c.asg y) := by
        simp
      simp only [owner, Pos.map_path, h]
      rw [hP]
      rfl
    | _ => simp only [owner, Pos.map_path, h] <;> rfl

variable [DecidableEq V]

/-- Moves are preserved by any map of domains. -/
theorem move_map (f : A → B) {φ : Formula τ V} {c c' : Pos V A} (h : Move φ c c') :
    Move φ (c.map f) (c'.map f) := by
  rcases hs : φ.subAt c.path with _ | ψ
  · simp only [Move, Pos.map_path, hs] at h ⊢
    rw [h]
  · cases ψ with
    | rel R xs => simp [Move, hs] at h
    | eq x y => simp [Move, hs] at h
    | neg χ =>
      simp only [Move, Pos.map_path, hs] at h ⊢
      subst h; rfl
    | conj χ₁ χ₂ =>
      simp only [Move, Pos.map_path, hs] at h ⊢
      obtain ⟨b, rfl⟩ := h
      exact ⟨b, rfl⟩
    | disj χ₁ χ₂ =>
      simp only [Move, Pos.map_path, hs] at h ⊢
      obtain ⟨b, rfl⟩ := h
      exact ⟨b, rfl⟩
    | ex x χ =>
      simp only [Move, Pos.map_path, hs] at h ⊢
      obtain ⟨a, rfl⟩ := h
      exact ⟨f a, by simp only [Pos.map, Function.comp_update]⟩
    | all x χ =>
      simp only [Move, Pos.map_path, hs] at h ⊢
      obtain ⟨a, rfl⟩ := h
      exact ⟨f a, by simp only [Pos.map, Function.comp_update]⟩
    | claim L =>
      simp only [Move, Pos.map_path, hs] at h ⊢
      rcases hr : ref φ L c.path with _ | q
      · simp only [hr] at h ⊢
        rw [h]
      · simp only [hr] at h ⊢
        subst h; rfl
    | label L χ =>
      simp only [Move, Pos.map_path, hs] at h ⊢
      subst h; rfl

/-- Truth is preserved by transport along a bijection. -/
theorem holds_transport (e : A ≃ B) (I : τ.Interp A) (φ : Formula τ V) (s : V → A)
    (h : Holds I φ s) : Holds (transport e I) φ (e ∘ s) := by
  rw [holds_iff_mem_attr] at h ⊢
  refine Arena.attr_transfer (G := arena I φ) (H := arena (transport e I) φ)
    (Z := fun (c : Pos V A) (d : Pos V B) => d = c.map e) ?_ ?_ ?_
    ⟨[], s, true⟩ ⟨[], e ∘ s, true⟩ rfl h
  · rintro (c : Pos V A) d rfl
    exact (owner_map e I φ c).symm
  · rintro (c : Pos V A) d rfl (c' : Pos V A) hmv
    exact ⟨c'.map e, move_map e hmv, rfl⟩
  · rintro (c : Pos V A) d rfl (d' : Pos V B) hmv
    refine ⟨d'.map e.symm, ?_, (Pos.map_map_symm e d').symm⟩
    have := move_map e.symm hmv
    rw [Pos.map_symm_map] at this
    exact this

/-- Truth is invariant under transport along a bijection. -/
theorem holds_transport_iff (e : A ≃ B) (I : τ.Interp A) (φ : Formula τ V) (s : V → A) :
    Holds (transport e I) φ (e ∘ s) ↔ Holds I φ s := by
  refine ⟨fun h => ?_, holds_transport e I φ s⟩
  have key := holds_transport e.symm (transport e I) φ (e ∘ s) h
  have h1 : transport e.symm (transport e I) = I := by
    funext R t
    simp [transport, Function.comp_def]
  have h2 : e.symm ∘ (e ∘ s) = s := by
    funext x
    simp
  rwa [h1, h2] at key

end SCL

end Dissertation
