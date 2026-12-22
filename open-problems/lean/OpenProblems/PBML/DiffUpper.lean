import OpenProblems.PBML.DiffElim

/-!
# The difference modality: the upper bound for `PML(p, s) + ⟨d⟩`

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`), paragraph *The difference modality* at the end
of the section of Theorem `mod:th:eq`: satisfiability of `PML(p, s) + ⟨d⟩`, of unrestricted arity
and with any number of relation symbols, is decided by the procedure of Theorem `mod:th:pos`
extended by guesses for the difference diamonds (`DiffElim.lean`).

* `sat_iff_elim`: a formula `φ` of `PML(p, s) + ⟨d⟩` is satisfiable iff for some guess `g` the
  types surviving deletion pass the final checks. Guesses range over a finite type, and the
  deletion and the final checks are finite tests on the guess and on sets of subformulas.
* Soundness is `dsatisfiable_of_final` (`DiffElim.lean`).
* Completeness (`final_of_sat`): a model supplies a guess (`gOf`). The class of each argument `ψ`
  of a difference diamond is read off the set of worlds satisfying `ψ` (`clsOf`), and the type
  chosen for a singleton argument is the type of its unique world. The realized types are types
  for this guess (`isType_tp`) and are closed under witnesses (`supported_tp`), so they survive.
  The final checks hold on all survivors: by the exclusions, no surviving type contains an
  argument of class `zero`, and only the chosen type, which has one copy, contains an argument of
  class `one`. An argument of class `many` holds in two worlds of the model; their types are
  distinct, or they share a type that is chosen for no singleton argument (a type containing a
  singleton argument is realized by one world only) and hence has two copies.
* Counting: at most `2^|φ|` candidate types (`card_cand_le`), hence at most `2^|φ|` deletion
  rounds and surviving types (`card_survivors_le`); at most `3^|φ| · 2^(|φ|·|φ|)` guesses
  (`card_guess_le`); each witness search ranges over at most `2^(|φ|·|φ|)` tuples of types
  (`card_tuples_le`).
* `small_model`: a satisfiable formula of `PML(p, s) + ⟨d⟩` has a model with at most twice as many
  worlds as surviving types (`model_of_final`), hence at most `2 · 2^|φ|` worlds.

The lower bound of the paragraph is `diff_lower` (`DiffLower.lean`).

Differences from the manuscript's wording:
* The model of the survivors gives one copy to every type chosen for a singleton argument and two
  copies to every other surviving type, and the final checks count the worlds of exactly this
  model (`count`).
* The check that each chosen singleton type survives is kept, although the count check of class
  `one` implies it together with the exclusions (`chosen_of_card`).
* The soundness proof uses neither the exclusions nor that check. The completeness proof uses the
  exclusions: they let the guess of a model pass the count checks on all survivors, which may
  include types the model does not realize.
-/

universe u

namespace OpenProblems

open Dissertation

namespace PBML

namespace Diff

open PML (Sig Model)

open Classical

variable {σ : Sig}

/-! ### Completeness: the guess and the types of a model -/

section Complete

variable {W : Type u} (M : Model σ W) (φ : DFml σ)

/-- The type of a world. -/
noncomputable def tp (v : W) : Finset (DFml σ) := (cl φ).filter fun χ => χ.Sat M v

theorem tp_subset (v : W) : tp M φ v ⊆ cl φ := Finset.filter_subset _ _

theorem mem_tp {χ : DFml σ} (hχ : χ ∈ cl φ) (v : W) : χ ∈ tp M φ v ↔ χ.Sat M v := by
  simp only [tp, Finset.mem_filter, hχ, true_and]

/-- The class of the set of worlds satisfying `ψ`. -/
noncomputable def clsOf (ψ : DFml σ) : Cls :=
  if ∃ v, ψ.Sat M v then (if ∃! v, ψ.Sat M v then .one else .many) else .zero

theorem two_of_not_unique {p : W → Prop} (h : ∃ v, p v) (hu : ¬∃! v, p v) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ p v₁ ∧ p v₂ := by
  obtain ⟨v₁, h₁⟩ := h
  by_contra H
  apply hu
  refine ⟨v₁, h₁, fun y hy => ?_⟩
  by_contra hne
  exact H ⟨y, v₁, hne, hy, h₁⟩

theorem clsOf_spec (ψ : DFml σ) :
    (clsOf M ψ = .zero ∧ ¬∃ v, ψ.Sat M v) ∨ (clsOf M ψ = .one ∧ ∃! v, ψ.Sat M v) ∨
      (clsOf M ψ = .many ∧ ∃ v₁ v₂, v₁ ≠ v₂ ∧ ψ.Sat M v₁ ∧ ψ.Sat M v₂) := by
  unfold clsOf
  by_cases h1 : ∃ v, ψ.Sat M v
  · by_cases h2 : ∃! v, ψ.Sat M v
    · exact Or.inr (Or.inl ⟨by simp only [h1, h2, ↓reduceIte], h2⟩)
    · exact Or.inr (Or.inr ⟨by simp only [h1, h2, ↓reduceIte], two_of_not_unique h1 h2⟩)
  · exact Or.inl ⟨by simp only [h1, ↓reduceIte], h1⟩

variable {M}

theorem unique_of_clsOf_one {ψ : DFml σ} (h : clsOf M ψ = .one) : ∃! v, ψ.Sat M v := by
  rcases clsOf_spec M ψ with ⟨h1, -⟩ | ⟨-, hu⟩ | ⟨h1, -⟩
  · cases h.symm.trans h1
  · exact hu
  · cases h.symm.trans h1

variable (M)

/-- The guess of a model: the class of each argument of a difference diamond, and the type of
the unique world of each singleton argument (the empty set for the other arguments). -/
noncomputable def gOf : Guess φ :=
  (fun a => clsOf M a.1, fun a =>
    if h : ∃! v, a.1.Sat M v then
      ⟨tp M φ h.exists.choose, Finset.mem_powerset.2 (tp_subset M φ _)⟩
    else ⟨∅, Finset.empty_mem_powerset _⟩)

variable {M φ}

theorem gOf_chosen {a : Args φ} (h : ∃! v, a.1.Sat M v) {v : W} (hv : a.1.Sat M v) :
    ((gOf M φ).2 a).1 = tp M φ v := by
  simp only [gOf]
  split_ifs
  exact congrArg (tp M φ) (h.unique (Exists.choose_spec _) hv)

variable (M φ)

/-- The types realized in a model. -/
noncomputable def famOf : Finset (Finset (DFml σ)) :=
  (cl φ).powerset.filter fun t => ∃ v, tp M φ v = t

theorem tp_mem_famOf (v : W) : tp M φ v ∈ famOf M φ :=
  Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (tp_subset M φ v), v, rfl⟩

/-- The type of a world is a type for the guess of the model. -/
theorem isType_tp (v : W) : IsType φ (gOf M φ) (tp M φ v) where
  sub := tp_subset M φ v
  neg χ hχ := by
    rw [mem_tp M φ hχ, mem_tp M φ (mem_cl.2 (mem_dsubs_neg (mem_cl.1 hχ)))]
    rfl
  conj χ ψ hχ := by
    rw [mem_tp M φ hχ, mem_tp M φ (mem_cl.2 (mem_dsubs_conj_left (mem_cl.1 hχ))),
      mem_tp M φ (mem_cl.2 (mem_dsubs_conj_right (mem_cl.1 hχ)))]
    rfl
  excl_zero a ha hmem := by
    rw [mem_tp M φ (dargs_subset a.2)] at hmem
    rcases clsOf_spec M a.1 with ⟨-, h0⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h0 ⟨v, hmem⟩
    · cases ha.symm.trans h1
    · cases ha.symm.trans h1
  excl_one a ha hmem := by
    rw [mem_tp M φ (dargs_subset a.2)] at hmem
    exact (gOf_chosen (unique_of_clsOf_one (ψ := a.1) ha) hmem).symm
  label a := by
    rw [mem_tp M φ (mem_dargs.1 a.2), mem_tp M φ (dargs_subset a.2)]
    show (∃ y, y ≠ v ∧ a.1.Sat M y) ↔ (clsOf M a.1).label (a.1.Sat M v)
    rcases clsOf_spec M a.1 with ⟨hc, h0⟩ | ⟨hc, v₀, hv₀, huniq⟩ | ⟨hc, v₁, v₂, hne, h₁, h₂⟩
    · rw [hc]
      show (∃ y, y ≠ v ∧ a.1.Sat M y) ↔ False
      rw [iff_false]
      rintro ⟨y, -, hy⟩
      exact h0 ⟨y, hy⟩
    · rw [hc]
      show (∃ y, y ≠ v ∧ a.1.Sat M y) ↔ ¬a.1.Sat M v
      constructor
      · rintro ⟨y, hne, hy⟩ hv
        exact hne ((huniq y hy).trans (huniq v hv).symm)
      · intro hv
        exact ⟨v₀, fun h => hv (h ▸ hv₀), hv₀⟩
    · rw [hc]
      show (∃ y, y ≠ v ∧ a.1.Sat M y) ↔ True
      rw [iff_true]
      by_cases h : v₁ = v
      · exact ⟨v₂, fun h' => hne (h.trans h'.symm), h₂⟩
      · exact ⟨v₁, h, h₁⟩

/-- The types realized in a model of `PML(p, s) + ⟨d⟩` have witnesses among the realized
types: the tuples of the model. -/
theorem supported_tp (hφ : φ.CompFree) (v : W) : Supported φ (famOf M φ) (tp M φ v) := by
  intro R ws args hmem
  have hd : DFml.dia R ws args ∈ cl φ := tp_subset M φ v hmem
  have hsign := PML.wordSign_of_not_mem (compFree_of_mem_dsubs hφ (mem_cl.1 hd)).1
  rw [mem_tp M φ hd, DFml.sat_dia] at hmem
  obtain ⟨a, ha, h0, hargs⟩ := hmem
  have haR : a ∈ M.rel R := ha.2 hsign
  refine ⟨fun i => tp M φ (a i), fun i => tp_mem_famOf M φ (a i), ?_, ?_, fun j => ?_⟩
  · intro ws' args' hd' hall
    have hsign' := PML.wordSign_of_not_mem (compFree_of_mem_dsubs hφ (mem_cl.1 hd')).1
    rw [mem_tp M φ hd', DFml.sat_dia]
    exact ⟨a, iff_of_true haR hsign', rfl, fun j =>
      (mem_tp M φ (mem_cl.2 (mem_dsubs_arg (mem_cl.1 hd') j)) _).1 (hall j)⟩
  · show tp M φ (a _) = tp M φ v
    rw [h0]
  · exact (mem_tp M φ (mem_cl.2 (mem_dsubs_arg (mem_cl.1 hd) j)) _).2 (hargs j)

variable {M φ}

/-- **Completeness.** The guess of a model of `φ` passes the final checks on the survivors. -/
theorem final_of_sat (hφ : φ.CompFree) {w : W} (hw : φ.Sat M w) :
    Final φ (gOf M φ) (survivors φ (gOf M φ)) := by
  have hfam : famOf M φ ⊆ survivors φ (gOf M φ) := subset_survivors fun t ht => by
    obtain ⟨v, rfl⟩ := (Finset.mem_filter.1 ht).2
    exact ⟨isType_tp M φ v, supported_tp M φ hφ v⟩
  have hsurv : ∀ t ∈ survivors φ (gOf M φ), IsType φ (gOf M φ) t := fun t ht =>
    (survivors_spec φ _ t ht).1
  refine ⟨⟨tp M φ w, hfam (tp_mem_famOf M φ w), (mem_tp M φ (self_mem_cl φ) w).2 hw⟩, ?_, ?_⟩
  · intro a ha
    have hu := unique_of_clsOf_one (ψ := a.1) ha
    rw [gOf_chosen hu hu.exists.choose_spec]
    exact hfam (tp_mem_famOf M φ _)
  · intro a
    show (clsOf M a.1).Fits (count (gOf M φ) (survivors φ (gOf M φ)) a.1)
    rcases clsOf_spec M a.1 with ⟨hc, -⟩ | ⟨hc, hu⟩ | ⟨hc, v₁, v₂, hne, h₁, h₂⟩
    · rw [hc]
      show count _ _ _ = 0
      rw [count_eq_zero_iff]
      intro t ht hmem
      exact (hsurv t ht).excl_zero a hc hmem
    · rw [hc]
      show count _ _ _ = 1
      obtain ⟨v₀, hv₀⟩ := hu.exists
      rw [count_eq_one_iff]
      refine ⟨tp M φ v₀, hfam (tp_mem_famOf M φ v₀),
        (mem_tp M φ (dargs_subset a.2) v₀).2 hv₀, ?_, fun t ht hmem => ?_⟩
      · rw [← gOf_chosen hu hv₀]
        exact copies_eq_one hc
      · rw [(hsurv t ht).excl_one a hc hmem, gOf_chosen hu hv₀]
    · rw [hc]
      show 2 ≤ count _ _ _
      rw [two_le_count_iff]
      by_cases ht : tp M φ v₁ = tp M φ v₂
      · refine Or.inl ⟨tp M φ v₁, hfam (tp_mem_famOf M φ v₁),
          (mem_tp M φ (dargs_subset a.2) v₁).2 h₁, copies_eq_two ?_⟩
        rintro ⟨b, hb, hbt⟩
        have hub := unique_of_clsOf_one (ψ := b.1) hb
        obtain ⟨u₀, hu₀⟩ := hub.exists
        have hb1 : b.1 ∈ tp M φ v₁ := by
          rw [← hbt, gOf_chosen hub hu₀]
          exact (mem_tp M φ (dargs_subset b.2) u₀).2 hu₀
        have hb2 : b.1 ∈ tp M φ v₂ := ht ▸ hb1
        exact hne (hub.unique ((mem_tp M φ (dargs_subset b.2) v₁).1 hb1)
          ((mem_tp M φ (dargs_subset b.2) v₂).1 hb2))
      · exact Or.inr ⟨tp M φ v₁, hfam (tp_mem_famOf M φ v₁), tp M φ v₂,
          hfam (tp_mem_famOf M φ v₂), ht, (mem_tp M φ (dargs_subset a.2) v₁).2 h₁,
          (mem_tp M φ (dargs_subset a.2) v₂).2 h₂⟩

end Complete

/-! ### The decision characterization -/

/-- **The upper bound of the paragraph *The difference modality*.** A formula of
`PML(p, s) + ⟨d⟩` is satisfiable iff for some guess, the types surviving deletion pass the final
checks. -/
theorem sat_iff_elim {φ : DFml σ} (hφ : φ.CompFree) :
    DSatisfiable.{u} φ ↔ ∃ g : Guess φ, Final φ g (survivors φ g) := by
  constructor
  · rintro ⟨W, _, M, w, hw⟩
    exact ⟨gOf M φ, final_of_sat hφ hw⟩
  · rintro ⟨g, hg⟩
    exact dsatisfiable_of_final hφ hg

/-! ### Counting -/

theorem card_typ_le (φ : DFml σ) : Fintype.card (Typ φ) ≤ 2 ^ φ.size := by
  rw [Fintype.card_coe, Finset.card_powerset]
  exact Nat.pow_le_pow_right (by omega) (card_cl_le φ)

theorem card_args_le (φ : DFml σ) : Fintype.card (Args φ) ≤ φ.size := by
  rw [Fintype.card_coe]
  exact (Finset.card_filter_le _ _).trans (card_cl_le φ)

/-- At most `2^|φ|` candidate types, hence at most `2^|φ|` deletion rounds. -/
theorem card_cand_le (φ : DFml σ) (g : Guess φ) : (cand φ g).card ≤ 2 ^ φ.size :=
  calc (cand φ g).card ≤ (cl φ).powerset.card := Finset.card_filter_le _ _
    _ = 2 ^ (cl φ).card := Finset.card_powerset _
    _ ≤ 2 ^ φ.size := Nat.pow_le_pow_right (by omega) (card_cl_le φ)

/-- At most `2^|φ|` surviving types. -/
theorem card_survivors_le (φ : DFml σ) (g : Guess φ) : (survivors φ g).card ≤ 2 ^ φ.size :=
  (Finset.card_le_card (survivors_subset_cand φ g)).trans (card_cand_le φ g)

/-- At most `3^|φ| · 2^(|φ|·|φ|)` guesses. -/
theorem card_guess_le (φ : DFml σ) :
    Fintype.card (Guess φ) ≤ 3 ^ φ.size * 2 ^ (φ.size * φ.size) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, card_cls]
  have hA := card_args_le φ
  have hT := card_typ_le φ
  calc 3 ^ Fintype.card (Args φ) * Fintype.card (Typ φ) ^ Fintype.card (Args φ)
      ≤ 3 ^ φ.size * (2 ^ φ.size) ^ φ.size := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hA)
        calc Fintype.card (Typ φ) ^ Fintype.card (Args φ)
            ≤ (2 ^ φ.size) ^ Fintype.card (Args φ) := Nat.pow_le_pow_left hT _
          _ ≤ (2 ^ φ.size) ^ φ.size := Nat.pow_le_pow_right (Nat.two_pow_pos _) hA
    _ = 3 ^ φ.size * 2 ^ (φ.size * φ.size) := by rw [← Nat.pow_mul]

/-- Each witness search ranges over at most `2^(|φ|·|φ|)` tuples of types. -/
theorem card_tuples_le {φ : DFml σ} {g : Guess φ} {S : Finset (Finset (DFml σ))}
    (hS : S ⊆ cand φ g) {R : σ.Sym} {ws : List PML.Op} {args : Fin (σ.nargs R + 1) → DFml σ}
    (hd : DFml.dia R ws args ∈ cl φ) :
    (Fintype.piFinset fun _ : Fin (σ.nargs R + 2) => S).card ≤ 2 ^ (φ.size * φ.size) := by
  rw [Fintype.card_piFinset_const]
  have hr : σ.nargs R + 2 ≤ φ.size :=
    (DFml.nargs_add_two_le_size R ws args).trans (size_le_of_mem_dsubs φ (mem_cl.1 hd))
  calc S.card ^ (σ.nargs R + 2) ≤ (2 ^ φ.size) ^ (σ.nargs R + 2) :=
        Nat.pow_le_pow_left ((Finset.card_le_card hS).trans (card_cand_le φ g)) _
    _ ≤ (2 ^ φ.size) ^ φ.size := Nat.pow_le_pow_right (Nat.two_pow_pos _) hr
    _ = 2 ^ (φ.size * φ.size) := (Nat.pow_mul 2 _ _).symm

/-! ### Small models -/

/-- The model of the survivors has at most twice as many worlds as there are surviving types. -/
theorem model_of_final {φ : DFml σ} (hφ : φ.CompFree) {g : Guess φ}
    (hg : Final φ g (survivors φ g)) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (M : Model σ W) (w : W),
      Fintype.card W ≤ 2 * (survivors φ g).card ∧ φ.Sat M w := by
  obtain ⟨x, hx⟩ := sat_of_final hφ hg
  exact ⟨World g (survivors φ g), inferInstance, ⟨x⟩, canon φ g (survivors φ g), x,
    card_world_le g _, hx⟩

/-- **Small models.** A satisfiable formula of `PML(p, s) + ⟨d⟩` has a model with at most
`2 · 2^|φ|` worlds. -/
theorem small_model {φ : DFml σ} (hφ : φ.CompFree) (h : DSatisfiable.{u} φ) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (M : Model σ W) (w : W),
      Fintype.card W ≤ 2 * 2 ^ φ.size ∧ φ.Sat M w := by
  obtain ⟨g, hg⟩ := (sat_iff_elim hφ).1 h
  obtain ⟨W, hW, hne, M, w, hcard, hw⟩ := model_of_final hφ hg
  exact ⟨W, hW, hne, M, w, hcard.trans (Nat.mul_le_mul_left 2 (card_survivors_le φ g)), hw⟩

end Diff

end PBML

end OpenProblems
