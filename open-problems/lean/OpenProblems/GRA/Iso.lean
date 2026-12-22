import OpenProblems.GRA.Tuples
import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Invariance under bijections

The relation denoted by a term is carried along a bijection of domains. In particular a term with
a model on a finite domain of at most `n` elements has a model on `Fin m` for some `0 < m ≤ n`.
-/

universe u v

namespace OpenProblems

open Dissertation

namespace GRA

variable {τ : Vocab} {A : Type u} {B : Type v}

/-- The structure carried along the bijection `f`. -/
def mapInterp (I : τ.Interp A) (f : A ≃ B) : τ.Interp B := fun R v => I R (f.symm ∘ v)

theorem exists_getLast?_snoc {X : Type*} {l : List X} {x : X} {P : X → Prop} :
    (∃ a, (l ++ [x]).getLast? = some a ∧ P a) ↔ P x := by
  rw [getLast?_snoc]
  constructor
  · rintro ⟨a, ha, hp⟩
    obtain rfl := Option.some.inj ha
    exact hp
  · intro hp
    exact ⟨x, rfl, hp⟩

theorem not_exists_getLast?_nil {X : Type*} {P : X → Prop} :
    ¬ ∃ a, ([] : List X).getLast? = some a ∧ P a := by
  simp

namespace Term

theorem holds_map_equiv (I : τ.Interp A) (f : A ≃ B) (T : Term τ) :
    ∀ l : List A, Holds (mapInterp I f) T (l.map f) ↔ Holds I T l := by
  induction T with
  | atom R =>
    intro l
    have hl : (l.map f).length = l.length := List.length_map _
    constructor
    · rintro ⟨h, hv⟩
      have h' : l.length = τ.arity R := hl ▸ h
      refine ⟨h', ?_⟩
      have e : (f.symm ∘ fun i : Fin (τ.arity R) => (l.map f).get (i.cast h.symm)) =
          fun i => l.get (i.cast h'.symm) := by
        funext i
        simp
      simp only [mapInterp] at hv
      rwa [e] at hv
    · rintro ⟨h', hv⟩
      have h : (l.map f).length = τ.arity R := hl.trans h'
      refine ⟨h, ?_⟩
      have e : (f.symm ∘ fun i : Fin (τ.arity R) => (l.map f).get (i.cast h.symm)) =
          fun i => l.get (i.cast h'.symm) := by
        funext i
        simp
      simp only [mapInterp]
      rwa [e]
  | diag =>
    intro l
    simp only [Holds]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨f.symm a, ?_⟩
      apply f.injective.list_map
      simp [ha]
    · rintro ⟨a, rfl⟩
      exact ⟨f a, rfl⟩
  | swap T ih =>
    intro l
    simp only [holds_swap_iff, List.length_map, ← map_sw, ih]
  | eq T ih =>
    intro l
    simp only [holds_eq_iff, List.length_map, ← map_sw, ih, f.injective.list_map.eq_iff]
  | subst T ih =>
    intro l
    rw [holds_subst_iff, holds_subst_iff]
    split_ifs
    · rcases eq_nil_or_snoc l with rfl | ⟨l', x, rfl⟩
      · simp
      · rw [List.map_append, List.map_singleton, exists_getLast?_snoc, exists_getLast?_snoc,
          ← ih]
        simp
    · exact ih l
  | neg T ih =>
    intro l
    simp only [Holds, List.length_map, ih]
  | join S T ihS ihT =>
    intro l
    simp only [Holds]
    constructor
    · rintro ⟨l₁, l₂, h, h₁, h₂⟩
      obtain ⟨m₁, m₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp h
      exact ⟨m₁, m₂, rfl, (ihS m₁).mp h₁, (ihT m₂).mp h₂⟩
    · rintro ⟨m₁, m₂, rfl, h₁, h₂⟩
      exact ⟨m₁.map f, m₂.map f, List.map_append, (ihS m₁).mpr h₁, (ihT m₂).mpr h₂⟩
  | proj T ih =>
    intro l
    rw [holds_proj_iff, holds_proj_iff]
    split_ifs
    · constructor
      · rintro ⟨a, ha⟩
        refine ⟨f.symm a, ?_⟩
        rw [← ih]
        simpa using ha
      · rintro ⟨a, ha⟩
        refine ⟨f a, ?_⟩
        have := (ih (l ++ [a])).mpr ha
        simpa using this
    · exact ih l
  | cyl T U ihT ihU =>
    intro l
    rw [holds_cyl_iff, holds_cyl_iff]
    split_ifs
    · rw [ihT]
      apply and_congr_right
      intro _
      rcases eq_nil_or_snoc l with rfl | ⟨l', x, rfl⟩
      · simp
      · rw [List.map_append, List.map_singleton, exists_getLast?_snoc, exists_getLast?_snoc,
          ← ihU [x]]
        rfl
    · rw [ihU]
      apply and_congr_right
      intro _
      rcases eq_nil_or_snoc l with rfl | ⟨l', x, rfl⟩
      · simp
      · rw [List.map_append, List.map_singleton, exists_getLast?_snoc, exists_getLast?_snoc,
          ← ihT [x]]
        rfl
    · exact Iff.rfl
  | inter S T ihS ihT =>
    intro l
    simp only [Holds, ihS, ihT]
  | test T P ihT ihP =>
    intro l
    have hP := ihP []
    simp only [List.map_nil] at hP
    simp only [Holds, ihT, hP]

end Term

open Term

/-- A model on a finite domain with at most `n` elements gives a model on `Fin m` with
`0 < m ≤ n`. -/
theorem hasModelOfSize_of_fintype {T : Term τ} {B : Type} [Fintype B] [Nonempty B]
    (J : τ.Interp B) (l : List B) (h : Holds J T l) {n : ℕ} (hn : Fintype.card B ≤ n) :
    HasModelOfSize T n :=
  ⟨Fintype.card B, Fintype.card_pos, hn, mapInterp J (Fintype.equivFin B),
    l.map (Fintype.equivFin B), (holds_map_equiv J (Fintype.equivFin B) T l).mpr h⟩

end GRA

end OpenProblems
