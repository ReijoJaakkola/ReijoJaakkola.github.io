import CQC.Binary4
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Section 9, part 5: the negative direction

`hom(F_Q, G_D)` is at least `#Q(D)` (canonical homomorphisms), and at most `c_Q #Q(D)` with `c_Q`
depending only on `Q` and the tags (rigidity). With the direct power `Dⁿ`
(`#Q(Dⁿ) = #Q(D)ⁿ`), a strict inequality `#Q₂(D) < #Q₁(D)` on a set database becomes
`hom(F_{Q₂}, G_{Dⁿ}) < hom(F_{Q₁}, G_{Dⁿ})` for large `n` (`bin_neg`).
-/

open Finset

namespace CQC

section Bounds

variable {s : ℕ} {Dom : Type} [Fintype Dom] [DecidableEq Dom] {A : ℕ} {ar : ℕ → ℕ}
  {D : DB ℕ Dom}

theorem recon_tv {r : ℕ} (hM : 0 < maxSz s) (hr : r < A) (d : Fin (ar r) → Dom)
    (hd : D r (List.ofFn d) = 1) (c : TP s r (ar r) → Fin (maxSz s))
    (τ : TagIdx (ar r)) (u : ℕ) (hu : u + 1 < tagSz s (τ.ty r)) :
    (Sum.elim (fun j => ((Sum.inl (d j) : SVx A ar D), (⟨0, hM⟩ : Fin (maxSz s))))
      (recon hM hr d hd c)) (tv s τ ⟨u + 1, hu⟩) = (svOf hr d hd τ, c ⟨τ, ⟨u, by omega⟩⟩) := by
  rw [tv_succ]
  rfl

theorem recon_att {r : ℕ} (hM : 0 < maxSz s) (hr : r < A) (d : Fin (ar r) → Dom)
    (hd : D r (List.ofFn d) = 1) (c : TP s r (ar r) → Fin (maxSz s)) (τ : TagIdx (ar r))
    (h0 : 0 < tagSz s (τ.ty r)) :
    (Sum.elim (fun j => ((Sum.inl (d j) : SVx A ar D), (⟨0, hM⟩ : Fin (maxSz s))))
      (recon hM hr d hd c)) (tv s τ ⟨0, h0⟩) = (svOf hr d hd τ, ⟨0, hM⟩) := by
  rw [tv_zero]
  rcases τ with ⟨⟩ | j | j <;> rfl

variable (hL6 : Lemma6 s) (hty : ∀ v : SVx A ar D, v.ty < s)

include hL6 hty in
/-- **Upper bound** for the homomorphisms of a fragment with fixed arguments. -/
theorem frag_upper {r : ℕ} (hr : r < A) (hk : 0 < ar r) (hM : 0 < maxSz s)
    (hts : ∀ τ : TagIdx (ar r), τ.ty r < s) (a : Fin (ar r) → HV s A ar D) :
    (∑ g : FPriv s r (ar r) → HV s A ar D, (frag s r (ar r)).weight (hostDB s A ar D) (Sum.elim a g)
      ≤ maxSz s ^ Fintype.card (TP s r (ar r))) ∧
    ((∑ g : FPriv s r (ar r) → HV s A ar D,
      (frag s r (ar r)).weight (hostDB s A ar D) (Sum.elim a g)) ≠ 0 →
        ∃ (d : Fin (ar r) → Dom) (_ : D r (List.ofFn d) = 1),
          ∀ j, a j = (Sum.inl (d j), ⟨0, hM⟩)) := by
  classical
  set V := univ.filter fun g : FPriv s r (ar r) → HV s A ar D =>
    (frag s r (ar r)).weight (hostDB s A ar D) (Sum.elim a g) ≠ 0
  have h1 : ∑ g : FPriv s r (ar r) → HV s A ar D,
      (frag s r (ar r)).weight (hostDB s A ar D) (Sum.elim a g) ≤ V.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter_add_sum_filter_not univ
      (fun g => (frag s r (ar r)).weight (hostDB s A ar D) (Sum.elim a g) ≠ 0)]
    have : ∑ g ∈ univ.filter (fun g => ¬ (frag s r (ar r)).weight (hostDB s A ar D)
        (Sum.elim a g) ≠ 0), (frag s r (ar r)).weight (hostDB s A ar D) (Sum.elim a g) = 0 :=
      Finset.sum_eq_zero fun g hg => by simpa using (mem_filter.mp hg).2
    rw [this, add_zero]
    exact Finset.sum_le_sum fun g _ => frag_weight_le_one _
  constructor
  · refine le_trans h1 ?_
    have hcard : Fintype.card (TP s r (ar r) → Fin (maxSz s)) =
        maxSz s ^ Fintype.card (TP s r (ar r)) := by simp
    rw [← hcard, ← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (fun g p => (g (Sum.inr (Sum.inr p))).2)
    · intro g _; exact mem_coe.mpr (mem_univ _)
    · intro g hg g' hg' he
      obtain ⟨d₁, hd₁, ha₁, hg₁⟩ := frag_valid hL6 hty hr hk hM hts a g (mem_filter.mp hg).2
      obtain ⟨d₂, hd₂, ha₂, hg₂⟩ := frag_valid hL6 hty hr hk hM hts a g' (mem_filter.mp hg').2
      have hdd : d₁ = d₂ := funext fun j => by
        have := (ha₁ j).symm.trans (ha₂ j)
        simpa using this
      subst hdd
      rw [hg₁, hg₂]
      simp only at he
      rw [he]
  · intro hne
    obtain ⟨g₀, -, hg₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨d, hd, ha, -⟩ := frag_valid hL6 hty hr hk hM hts a g₀ hg₀
    exact ⟨d, hd, ha⟩

include hL6 hty in
/-- **Lower bound**: the canonical homomorphism of the fragment of a fact. -/
theorem frag_lower {r : ℕ} (hr : r < A) (hM : 0 < maxSz s) (hts : ∀ τ : TagIdx (ar r), τ.ty r < s)
    (d : Fin (ar r) → Dom) (hd : D r (List.ofFn d) = 1) :
    1 ≤ ∑ g : FPriv s r (ar r) → HV s A ar D, (frag s r (ar r)).weight (hostDB s A ar D)
      (Sum.elim (fun j => (Sum.inl (d j), ⟨0, hM⟩)) g) := by
  classical
  let c₀ : TP s r (ar r) → Fin (maxSz s) := fun p => ⟨p.2.1 + 1, by
    have h1 := p.2.2
    have h2 := tagSz_le_maxSz (hts p.1)
    omega⟩
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (recon hM hr d hd c₀)))
  rw [frag_weight_eq_one]
  intro a ha u v huv
  rcases mem_frag s ha with ⟨j, hj⟩ | ⟨τ, u', v', hadj', hj⟩
  · rcases hj with rfl | rfl | rfl | rfl <;>
      (simp only [List.cons.injEq, and_true] at huv; obtain ⟨rfl, rfl⟩ := huv;
        simp [hadj, recon, svOf, incid])
  · subst hj
    simp only [List.cons.injEq, and_true] at huv
    obtain ⟨rfl, rfl⟩ := huv
    have hval : ∀ w : Fin (tagSz s (τ.ty r)),
        (Sum.elim (fun j => ((Sum.inl (d j) : SVx A ar D), (⟨0, hM⟩ : Fin (maxSz s))))
          (recon hM hr d hd c₀)) (tv s τ w) = (svOf hr d hd τ, ⟨w.1, by
            have := tagSz_le_maxSz (hts τ); omega⟩) := by
      intro w
      rcases w with ⟨_ | w, hw⟩
      · exact recon_att hM hr d hd c₀ τ hw
      · rw [recon_tv hM hr d hd c₀ τ w hw]
    rw [hval, hval]
    simp only [hadj, decide_true, Bool.true_and, Bool.or_eq_true]
    left
    rw [svOf_ty]
    exact hadj'

end Bounds

end CQC
