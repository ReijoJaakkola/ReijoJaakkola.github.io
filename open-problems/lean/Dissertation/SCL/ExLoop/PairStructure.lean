import Dissertation.SCL.ExLoop.Types

/-!
# Manuscript 011, §3: a structure from prescribed pair types

The small model of the manuscript is described by prescribing, for each pair of its elements, a
pair type realized in the original structure; the manuscript then says that "these prescriptions
define a relational structure". This file proves that statement. The prescriptions must be
realized, have the extended 1-types of the two elements in their components, be compatible with
swapping the elements, and record equality correctly (`PairData`). Then, on every assignment,
the atomic facts of the patterns of `φ` are exactly the prescribed ones (`PairData.atomEquiv`).

**Not yet author-audited.**
-/

universe u v

namespace Dissertation

namespace SCL

namespace ExLoop

open Formula Classical

variable {τ : Vocab} {φ : Formula τ (Fin 2)} {A : Type u} {I : τ.Interp A}

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by revert i; decide

/-- Prescribed pair types on a type `B`, together with a map `h : B → A` that gives each element
an extended 1-type. -/
structure PairData (φ : Formula τ (Fin 2)) (I : τ.Interp A) (B : Type v) where
  h : B → A
  tp : B → B → PType φ
  real : ∀ x y, ∃ σ : Fin 2 → A, ptype φ I σ = tp x y
  ext_fst : ∀ x y, (tp x y).2.1 = ext1 φ I (h x)
  ext_snd : ∀ x y, (tp x y).2.2.1 = ext1 φ I (h y)
  swap : ∀ x y, tp y x = swapT φ (tp x y)
  eq_bit : ∀ x y, (tp x y).2.2.2 = decide (x = y)

namespace PairData

variable {B : Type v} (D : PairData φ I B)

/-- The structure on `B`: a tuple satisfies `R` iff it arises from a pattern of `φ` under an
assignment whose prescribed pair type contains that atomic fact. -/
def interp : τ.Interp B := fun R z =>
  ∃ (s : Fin 2 → B) (g : Fin (τ.arity R) → Fin 2) (hg : (⟨R, g⟩ : Pattern τ) ∈ patFinset φ),
    z = s ∘ g ∧ (D.tp (s 0) (s 1)).1 ⟨⟨R, g⟩, hg⟩ = true

theorem ext1_eq {σ : Fin 2 → A} {s : Fin 2 → B} (h : ptype φ I σ = D.tp (s 0) (s 1)) :
    ∀ r, ext1 φ I (σ r) = ext1 φ I (D.h (s r)) := by
  have h0 := congrArg (fun t => t.2.1) h
  have h1 := congrArg (fun t => t.2.2.1) h
  simp only [ptype] at h0 h1
  rw [D.ext_fst] at h0
  rw [D.ext_snd] at h1
  intro r
  rcases fin2_cases r with rfl | rfl
  · exact h0
  · exact h1

theorem ext1_fst_apply (a : A) (pr : Pat φ) :
    (ext1 φ I a).1 pr = decide (I pr.1.1 fun _ => a) := rfl

theorem eq_iff_of_ptype {σ : Fin 2 → A} {s : Fin 2 → B} (h : ptype φ I σ = D.tp (s 0) (s 1)) :
    (σ 0 = σ 1 ↔ s 0 = s 1) := by
  have := congrArg (fun t => t.2.2.2) h
  simp only [ptype] at this
  rw [D.eq_bit] at this
  simpa using this

/-- On a tuple with only one element `w`, the prescribed fact is the unary fact of `h w`. -/
theorem val_const {R : τ.Sym} {s : Fin 2 → B} {g : Fin (τ.arity R) → Fin 2}
    (hg : (⟨R, g⟩ : Pattern τ) ∈ patFinset φ) {w : B} (hw : ∀ k, s (g k) = w) :
    (D.tp (s 0) (s 1)).1 ⟨⟨R, g⟩, hg⟩ = decide (I R fun _ => D.h w) := by
  obtain ⟨σ, hσ⟩ := D.real (s 0) (s 1)
  have hext := D.ext1_eq hσ
  rw [← hσ]
  change decide (I R (σ ∘ g)) = decide (I R fun _ => D.h w)
  by_cases hc : ∃ c, ∀ k, g k = c
  · obtain ⟨c, hc⟩ := hc
    have e1 : σ ∘ g = fun _ => σ c := funext fun k => by simp [hc k]
    have e2 : (fun _ : Fin (τ.arity R) => D.h (s c)) = fun _ => D.h w :=
      funext fun k => by rw [← hw k, hc k]
    have := congrFun (congrArg Prod.fst (hext c)) ⟨⟨R, g⟩, hg⟩
    simp only [ext1_fst_apply] at this
    rw [e1, this, e2]
  · push Not at hc
    obtain ⟨k₀, hk₀⟩ := hc 1
    obtain ⟨k₁, hk₁⟩ := hc 0
    have hk₀' : g k₀ = 0 := (fin2_cases (g k₀)).resolve_right hk₀
    have hk₁' : g k₁ = 1 := (fin2_cases (g k₁)).resolve_left hk₁
    have hs0 : s 0 = w := by rw [← hw k₀, hk₀']
    have hs1 : s 1 = w := by rw [← hw k₁, hk₁']
    have hσeq : σ 0 = σ 1 := (D.eq_iff_of_ptype hσ).2 (hs0.trans hs1.symm)
    have e1 : σ ∘ g = fun _ => σ 0 := funext fun k => by
      rcases fin2_cases (g k) with h | h <;> simp [h, hσeq]
    have := congrFun (congrArg Prod.fst (hext 0)) ⟨⟨R, g⟩, hg⟩
    simp only [ext1_fst_apply] at this
    rw [e1, this, hs0]

/-- **The prescriptions are consistent**: two descriptions of the same tuple prescribe the same
atomic fact. -/
theorem val_eq_of_comp_eq {R : τ.Sym} {s s' : Fin 2 → B} {g g' : Fin (τ.arity R) → Fin 2}
    (hg : (⟨R, g⟩ : Pattern τ) ∈ patFinset φ) (hg' : (⟨R, g'⟩ : Pattern τ) ∈ patFinset φ)
    (hz : s ∘ g = s' ∘ g') :
    (D.tp (s 0) (s 1)).1 ⟨⟨R, g⟩, hg⟩ = (D.tp (s' 0) (s' 1)).1 ⟨⟨R, g'⟩, hg'⟩ := by
  have hz' : ∀ k, s (g k) = s' (g' k) := fun k => congrFun hz k
  by_cases hc : ∃ w, ∀ k, s (g k) = w
  · obtain ⟨w, hw⟩ := hc
    have hw' : ∀ k, s' (g' k) = w := fun k => (hz' k).symm.trans (hw k)
    rw [D.val_const hg hw, D.val_const hg' hw']
  · push Not at hc
    obtain ⟨k₀, hk₀⟩ := hc (s 1)
    obtain ⟨k₁, hk₁⟩ := hc (s 0)
    have hg0 : g k₀ = 0 := by
      rcases fin2_cases (g k₀) with h | h
      · exact h
      · rw [h] at hk₀; exact absurd rfl hk₀
    have hg1 : g k₁ = 1 := by
      rcases fin2_cases (g k₁) with h | h
      · rw [h] at hk₁; exact absurd rfl hk₁
      · exact h
    have hs01 : s 0 ≠ s 1 := by rw [hg0] at hk₀; exact hk₀
    have e0 : s' (g' k₀) = s 0 := by rw [← hz' k₀, hg0]
    have e1 : s' (g' k₁) = s 1 := by rw [← hz' k₁, hg1]
    have hinj : ∀ i j : Fin 2, s i = s j → i = j := by
      intro i j hij
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · rfl
      · exact absurd hij hs01
      · exact absurd hij.symm hs01
      · rfl
    rcases fin2_cases (g' k₀) with h0 | h0 <;> rcases fin2_cases (g' k₁) with h1 | h1
    · rw [h0] at e0; rw [h1] at e1; exact absurd (e0.symm.trans e1) hs01
    · rw [h0] at e0; rw [h1] at e1
      have hss : s' = s := funext fun r => by
        rcases fin2_cases r with rfl | rfl
        · exact e0
        · exact e1
      subst hss
      have hgg : g = g' := funext fun k => hinj _ _ (hz' k)
      subst hgg
      rfl
    · rw [h0] at e0; rw [h1] at e1
      have hss : s' = s ∘ Fin.rev := funext fun r => by
        rcases fin2_cases r with rfl | rfl
        · exact e1
        · exact e0
      subst hss
      have hgg : g = Fin.rev ∘ g' := funext fun k => hinj _ _ (hz' k)
      subst hgg
      change _ = (D.tp (s 1) (s 0)).1 _
      rw [D.swap (s 0) (s 1)]
      rfl
    · rw [h0] at e0; rw [h1] at e1; exact absurd (e0.symm.trans e1) hs01

theorem interp_iff {R : τ.Sym} (s : Fin 2 → B) {g : Fin (τ.arity R) → Fin 2}
    (hg : (⟨R, g⟩ : Pattern τ) ∈ patFinset φ) :
    D.interp R (s ∘ g) ↔ (D.tp (s 0) (s 1)).1 ⟨⟨R, g⟩, hg⟩ = true := by
  constructor
  · rintro ⟨s', g', hg', hz, hv⟩
    rw [D.val_eq_of_comp_eq hg hg' hz]
    exact hv
  · intro hv
    exact ⟨s, g, hg, rfl, hv⟩

/-- **Atomic facts are the prescribed ones.** If the pair type of `σ` in `A` is the type
prescribed for `s` in `B`, the atoms of `φ` have the same truth values under `σ` and `s`. -/
theorem atomEquiv {σ : Fin 2 → A} {s : Fin 2 → B} (h : ptype φ I σ = D.tp (s 0) (s 1)) :
    AtomEquiv φ I σ D.interp s := by
  refine ⟨fun p R ys hs => ?_, fun p x y _ => ?_⟩
  · have hmem : (⟨R, ys⟩ : Pattern τ) ∈ patFinset φ := (Pat.ofAtom hs).2
    rw [D.interp_iff s hmem, ← h]
    simp [ptype, atype]
  · have h01 := D.eq_iff_of_ptype h
    rcases fin2_eq_or_eq_rev x y with rfl | rfl
    · simp
    · rw [fin2_eq_rev_iff σ x, fin2_eq_rev_iff s x]
      exact h01

end PairData

end ExLoop

end SCL

end Dissertation
