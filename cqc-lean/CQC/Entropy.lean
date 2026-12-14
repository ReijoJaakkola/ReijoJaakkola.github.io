import CQC.Imports

/-!
# Polymatroid-type set functions and Shannon-type inequalities (Section 2)

We work with an abstract set function `h : Finset α → ℝ` on finite sets of observation labels.
Entropy vectors of finite random variables (and their positive multiples and limits, i.e. the
cone `C` of the paper) satisfy the Shannon inequalities, which we package as `IsPoly`.

`H h A B` is the conditional entropy `H(A | B)` and `MI h A B C` is `I(A ; B | C)`.
-/

open Finset

namespace CQC

section Basic

variable {α : Type*} [DecidableEq α]

/-- Set functions satisfying the Shannon inequalities: monotone and submodular. -/
structure IsPoly (h : Finset α → ℝ) : Prop where
  mono : ∀ ⦃s t : Finset α⦄, s ⊆ t → h s ≤ h t
  submod : ∀ s t : Finset α, h (s ∪ t) + h (s ∩ t) ≤ h s + h t

/-- Conditional entropy `H(A | B) = h(A ∪ B) - h(B)`. -/
def H (h : Finset α → ℝ) (A B : Finset α) : ℝ := h (A ∪ B) - h B

/-- Conditional mutual information `I(A ; B | C)`. -/
def MI (h : Finset α → ℝ) (A B C : Finset α) : ℝ :=
  h (A ∪ C) + h (B ∪ C) - h (A ∪ B ∪ C) - h C

variable {h : Finset α → ℝ}

namespace IsPoly

variable (hp : IsPoly h)
include hp

/-- Elemental monotonicity, in the form used by the certificate generator. -/
theorem mono' (S X : Finset α) : h S ≤ h (X ∪ S) := hp.mono subset_union_right

/-- Elemental submodularity, in the form used by the certificate generator. -/
theorem sub' (S X Y : Finset α) : h (X ∪ Y ∪ S) + h S ≤ h (X ∪ S) + h (Y ∪ S) := by
  have h1 := hp.submod (X ∪ S) (Y ∪ S)
  have h2 : h S ≤ h ((X ∪ S) ∩ (Y ∪ S)) :=
    hp.mono (subset_inter subset_union_right subset_union_right)
  have h3 : X ∪ S ∪ (Y ∪ S) = X ∪ Y ∪ S := by ext; simp only [mem_union]; tauto
  rw [h3] at h1
  linarith

end IsPoly

/-- Normalise unions (associativity/commutativity/idempotency) everywhere, after unfolding
`H` and `MI`, so that `linarith` sees syntactically equal atoms. -/
macro "ac_norm" : tactic =>
  `(tactic| simp only [H, MI, Finset.union_assoc, Finset.union_comm, Finset.union_left_comm,
      Finset.union_empty, Finset.empty_union, Finset.union_self, Finset.union_left_idem,
      Finset.union_right_idem] at *)

end Basic

section Lemmas

variable {α : Type*} [DecidableEq α] {h : Finset α → ℝ}

theorem H_empty_left (A : Finset α) : H h ∅ A = 0 := by simp [H]

theorem H_zero_of_subset {A B : Finset α} (hAB : A ⊆ B) : H h A B = 0 := by
  simp [H, union_eq_right.mpr hAB]

theorem H_congr_left {A A' B : Finset α} (hA : A = A') : H h A B = H h A' B := by rw [hA]

/-- Transfer of conditional entropies along a function agreeing on all relevant sets. -/

theorem H_congr_of_agree {h' : Finset α → ℝ} {P : α → Prop}
    (hag : ∀ T : Finset α, (∀ x ∈ T, P x) → h' T = h T) {A B : Finset α}
    (hA : ∀ x ∈ A, P x) (hB : ∀ x ∈ B, P x) : H h' A B = H h A B := by
  have hAB : ∀ x ∈ A ∪ B, P x := by
    intro x hx; rcases mem_union.mp hx with h1 | h1
    · exact hA x h1
    · exact hB x h1
  simp only [H, hag _ hAB, hag _ hB]

theorem MI_congr_of_agree {h' : Finset α → ℝ} {P : α → Prop}
    (hag : ∀ T : Finset α, (∀ x ∈ T, P x) → h' T = h T) {A B C : Finset α}
    (hA : ∀ x ∈ A, P x) (hB : ∀ x ∈ B, P x) (hC : ∀ x ∈ C, P x) :
    MI h' A B C = MI h A B C := by
  have u2 : ∀ {S T : Finset α}, (∀ x ∈ S, P x) → (∀ x ∈ T, P x) → ∀ x ∈ S ∪ T, P x := by
    intro S T hS hT x hx; rcases mem_union.mp hx with h1 | h1
    · exact hS x h1
    · exact hT x h1
  simp only [MI, hag _ (u2 hA hC), hag _ (u2 hB hC), hag _ (u2 (u2 hA hB) hC), hag _ hC]


theorem MI_chain0 (A B C : Finset α) : MI h A (B ∪ C) ∅ = MI h A B ∅ + MI h A C B := by
  ac_norm; ring


theorem MI_identity7 (X V W : Finset α) :
    MI h X V W = MI h X V ∅ + MI h V W X - MI h V W ∅ := by
  ac_norm; ring


theorem H_union_eq (A B : Finset α) : H h (A ∪ B) ∅ = H h A ∅ + H h B ∅ - MI h A B ∅ := by
  ac_norm; ring


theorem MI_eq_H (A B C : Finset α) : MI h A B C = H h A C - H h A (B ∪ C) := by
  ac_norm; ring


theorem H_eq_sub_MI (A B : Finset α) : H h A B = H h A ∅ - MI h A B ∅ := by
  ac_norm; ring


theorem MI_comm (A B C : Finset α) : MI h A B C = MI h B A C := by
  ac_norm; ring


theorem H_swap_identity (D A Z : Finset α) :
    H h D (A ∪ Z) = H h D Z - H h A Z + H h A (Z ∪ D) := by
  ac_norm; ring


theorem H_chain (A B C : Finset α) : H h (A ∪ B) C = H h A C + H h B (A ∪ C) := by
  ac_norm; ring

/-- The identity `H(D) = H(X) - H(X | D) + H(D | X)`. -/

theorem H_swap0 (D X : Finset α) : H h D ∅ = H h X ∅ - H h X D + H h D X := by
  ac_norm; ring

/-- Consequence of the extension identities: `H(A | B) = I(U;V) - I(B;V)`. -/

theorem AK_formula {A U V B : Finset α} (hA : H h A U = 0) (hU : H h U A = H h U V)
    (hB : H h B A = H h B V) : H h A B = MI h U V ∅ - MI h B V ∅ := by
  ac_norm; linarith

namespace IsPoly

variable (hp : IsPoly h)
include hp

theorem H_nonneg (A B : Finset α) : 0 ≤ H h A B := by
  have e1 := hp.mono' (B) (A)
  ac_norm; linarith

theorem MI_nonneg (A B C : Finset α) : 0 ≤ MI h A B C := by
  have e1 := hp.sub' (C) (A) (B)
  ac_norm; linarith

/-- Inequality (1): `H(A|C) ≤ H(B|C) + H(A|B)`. -/

theorem H_trans (A B C : Finset α) : H h A C ≤ H h B C + H h A B := by
  have e1 := hp.sub' (B) (A) (C)
  have e2 := hp.mono' (A ∪ C) (B)
  ac_norm; linarith

/-- Conditioning reduces entropy. -/

theorem H_anti {A B B' : Finset α} (hB : B ⊆ B') : H h A B' ≤ H h A B := by
  have e1 := hp.sub' B A (B' \ B)
  have h1 : (B' \ B) ∪ B = B' := sdiff_union_of_subset hB
  have h2 : A ∪ (B' \ B) ∪ B = A ∪ B' := by rw [union_assoc, h1]
  rw [h1, h2] at e1
  simp only [H]; linarith

theorem H_mono {A A' B : Finset α} (hA : A ⊆ A') : H h A B ≤ H h A' B := by
  have := hp.mono (union_subset_union hA (subset_refl B))
  simp only [H]; linarith

theorem H_le_H_empty (A B : Finset α) : H h A B ≤ H h A ∅ := hp.H_anti (empty_subset B)

theorem H_union_le (A P B : Finset α) : H h (A ∪ P) B ≤ H h A B + H h P B := by
  have e1 := hp.sub' (B) (A) (P)
  ac_norm; linarith

/-- Inequality (2). -/

theorem H_remove (A C L G : Finset α) :
    H h A C ≤ H h A (C ∪ L) + MI h L G ∅ + H h (A ∪ C) G := by
  have e1 := hp.sub' (∅) (C) (L)
  have e2 := hp.sub' (A ∪ C) (L) (G)
  have e3 := hp.mono' (L ∪ G) (C)
  have e4 := hp.mono' (C ∪ L ∪ G) (A)
  ac_norm; linarith

/-- Inequality (3). -/

theorem MI_le3 (A P B Q C : Finset α) :
    MI h A B C ≤ MI h P Q C + H h A P + H h B Q := by
  have e1 := hp.sub' (P) (A) (C)
  have e2 := hp.sub' (Q) (B) (C)
  have e3 := hp.sub' (A ∪ C) (P) (B)
  have e4 := hp.sub' (B ∪ C) (P) (Q)
  have e5 := hp.mono' (P ∪ B ∪ C) (A)
  have e6 := hp.mono' (P ∪ Q ∪ C) (B)
  ac_norm; linarith

theorem H_le_quad (A B C D : Finset α) :
    H h A C ≤ H h A B + MI h B D C + H h A D := by
  have e1 := hp.sub' (B) (A) (C)
  have e2 := hp.sub' (A ∪ C) (B) (D)
  have e3 := hp.sub' (D) (A) (C)
  have e4 := hp.mono' (B ∪ C ∪ D) (A)
  ac_norm; linarith

theorem MI_le_H (A B C : Finset α) : MI h A B C ≤ H h A C := by
  have e1 := hp.mono' (B ∪ C) (A)
  ac_norm; linarith

theorem MI_mono_left (A P B : Finset α) : MI h A B ∅ ≤ MI h (A ∪ P) B ∅ := by
  have e1 := hp.sub' (A) (P) (B)
  ac_norm; linarith

theorem MI_le_chain (A B C : Finset α) : MI h A B ∅ ≤ MI h A C ∅ + MI h A B C := by
  have e1 := hp.sub' (B) (A) (C)
  ac_norm; linarith

theorem MI_le_var (A P B : Finset α) : MI h A B ∅ ≤ MI h P B ∅ + H h A P := by
  have e1 := hp.sub' (A) (P) (B)
  have e2 := hp.mono' (P ∪ B) (A)
  ac_norm; linarith

theorem H_ge_split (Y W C : Finset α) : H h Y W - H h C ∅ ≤ H h Y (W ∪ C) := by
  have e1 := hp.sub' (∅) (W) (C)
  have e2 := hp.mono' (Y ∪ W) (C)
  ac_norm; linarith

theorem H_le_via (Y C D X : Finset α) :
    H h Y C ≤ H h D C + H h X D + H h Y (C ∪ X) := by
  have e1 := hp.mono' (Y ∪ C) (X)
  have e2 := hp.sub' (D) (C) (X)
  have e3 := hp.mono' (C ∪ X) (D)
  ac_norm; linarith

theorem H_pair_le (A B C E : Finset α) :
    H h (A ∪ B) C ≤ H h E ∅ + H h A (C ∪ E) + H h B (C ∪ E) := by
  have e1 := hp.sub' (∅) (C) (E)
  have e2 := hp.mono' (A ∪ B ∪ C) (E)
  have e3 := hp.sub' (C ∪ E) (A) (B)
  ac_norm; linarith

theorem H_step (A P C : Finset α) : H h A C ≤ H h P C + H h A (C ∪ P) := by
  have e1 := hp.mono' (A ∪ C) (P)
  ac_norm; linarith

theorem H_common (A B C : Finset α) : H h (A ∪ B) (A ∪ C) ≤ H h B C := by
  have e1 := hp.sub' (C) (A) (B)
  ac_norm; linarith

theorem MI_mono_right (A B P : Finset α) : MI h A B ∅ ≤ MI h A (B ∪ P) ∅ := by
  have e1 := hp.sub' (B) (A) (P)
  ac_norm; linarith

theorem H_chain3 (A C P1 P2 P3 : Finset α) :
    H h A C ≤ H h P1 C + H h P2 (C ∪ P1) + H h P3 (C ∪ P1 ∪ P2) +
      H h A (C ∪ P1 ∪ P2 ∪ P3) := by
  have s1 := hp.H_step A P1 C
  have s2 := hp.H_step A P2 (C ∪ P1)
  have s3 := hp.H_step A P3 (C ∪ P1 ∪ P2)
  linarith

theorem H_chain4 (A C P1 P2 P3 P4 : Finset α) :
    H h A C ≤ H h P1 C + H h P2 (C ∪ P1) + H h P3 (C ∪ P1 ∪ P2) +
      H h P4 (C ∪ P1 ∪ P2 ∪ P3) + H h A (C ∪ P1 ∪ P2 ∪ P3 ∪ P4) := by
  have s1 := hp.H_step A P1 C
  have s2 := hp.H_step A P2 (C ∪ P1)
  have s3 := hp.H_step A P3 (C ∪ P1 ∪ P2)
  have s4 := hp.H_step A P4 (C ∪ P1 ∪ P2 ∪ P3)
  linarith

end IsPoly

end Lemmas

end CQC
