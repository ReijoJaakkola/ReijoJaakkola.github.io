import OpenProblems.PBML.DiffSyntax

/-!
# The difference modality: type elimination for `PML(p, s) + ⟨d⟩`

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`), paragraph *The difference modality* at the end
of the section of Theorem `mod:th:eq`: the procedure of Theorem `mod:th:pos` (formalized in
`Dissertation.PML.Elim`), extended by guesses for the difference diamonds, for `PML(p, s) + ⟨d⟩`
of unrestricted arity. This file holds the procedure and its soundness; completeness, the decision
characterization, the bounds and the small models are in `DiffUpper.lean`.

* A type is a set of subformulas of the input `φ` (`cl φ`).
* A *guess* (`Guess φ`) gives every argument `ψ` of a difference diamond of `φ` a class `zero`,
  `one` or `many` (no, exactly one, at least two worlds satisfy `ψ`) and a type, read only for
  the class `one`: the type of the unique world satisfying `ψ`.
* A *type for the guess* (`IsType`) respects negation and conjunction, contains no argument of
  class `zero`, contains an argument of class `one` only if it is the type chosen for that
  argument (the exclusions), and contains `⟨d⟩ψ` iff respectively never, iff it does not contain
  `ψ`, or always (the labels, `Cls.label`).
* `Allowed`, `Supported`, `delStep` and `survivors` are the allowed-tuple elimination of
  Theorem `mod:th:pos`, as in `Dissertation.PML.Elim`: a tuple of types is allowed for `R` if every
  diamond over `R` whose arguments hold at their native positions holds at its native source, and
  deletion removes the types with a true diamond lacking an allowed witness tuple among the
  remaining types.
* The model of a family `S` of types has one copy of each type chosen for a singleton argument
  and two copies of every other type of `S` (`copies`, `World`); `count g S ψ` is the number of
  its worlds whose type contains `ψ`. The final checks (`Final`): some type contains the input,
  each chosen singleton type is in `S`, and `count g S ψ` lies in the guessed class of every
  argument `ψ` (`Cls.Fits`). All checks are finite tests on the guess and on the types.

Soundness (`canon_truth`, `sat_of_final`): lifting all allowed tuples to all copies realizes the
diamonds of the types (a witness tuple keeps the given world at its source and uses copy `0`
elsewhere), and the count checks realize the labels of the difference diamonds
(`exists_ne_iff_label`). The soundness proof uses neither the exclusions nor the check on the
chosen types, which follows from the count checks and the exclusions (`chosen_of_card`); the
completeness proof uses the exclusions, because the counts are taken over all surviving types.
-/

universe u

namespace OpenProblems

open Dissertation

namespace PBML

namespace Diff

open PML (Sig Model)

open Classical

variable {σ : Sig}

/-! ### Subformulas and guesses -/

/-- The subformulas of `φ`, as a finite set. -/
noncomputable def cl (φ : DFml σ) : Finset (DFml σ) := (dsubs φ).toFinset

theorem mem_cl {φ χ : DFml σ} : χ ∈ cl φ ↔ χ ∈ dsubs φ := List.mem_toFinset

theorem self_mem_cl (φ : DFml σ) : φ ∈ cl φ := mem_cl.2 (self_mem_dsubs φ)

theorem card_cl_le (φ : DFml σ) : (cl φ).card ≤ φ.size :=
  (List.toFinset_card_le _).trans (length_dsubs_le φ)

/-- The arguments of the difference diamonds of `φ`. -/
noncomputable def dargs (φ : DFml σ) : Finset (DFml σ) :=
  (cl φ).filter fun ψ => DFml.diff ψ ∈ cl φ

theorem mem_dargs {φ ψ : DFml σ} : ψ ∈ dargs φ ↔ DFml.diff ψ ∈ cl φ := by
  simp only [dargs, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  exact mem_cl.2 (mem_dsubs_diff (mem_cl.1 h))

theorem dargs_subset {φ ψ : DFml σ} (h : ψ ∈ dargs φ) : ψ ∈ cl φ := (Finset.mem_filter.1 h).1

/-- The arguments of difference diamonds, as a finite type. -/
abbrev Args (φ : DFml σ) : Type := {ψ // ψ ∈ dargs φ}

/-- The sets of subformulas, as a finite type. -/
abbrev Typ (φ : DFml σ) : Type := {t // t ∈ (cl φ).powerset}

/-- The cardinality classes of the set of worlds satisfying an argument of `⟨d⟩`: empty, a
singleton, or at least two worlds. -/
inductive Cls : Type
  | zero
  | one
  | many
  deriving DecidableEq

instance : Fintype Cls :=
  ⟨⟨{Cls.zero, Cls.one, Cls.many}, by decide⟩, fun c => by cases c <;> decide⟩

theorem card_cls : Fintype.card Cls = 3 := rfl

/-- A guess: a class for every argument of a difference diamond, and a type for every argument
(read only for the arguments of class `one`). -/
abbrev Guess (φ : DFml σ) : Type := (Args φ → Cls) × (Args φ → Typ φ)

/-- The truth value prescribed for `⟨d⟩ψ` by the class of `ψ`, given the truth value `p` of `ψ`:
false, `¬p`, or true. -/
def Cls.label : Cls → Prop → Prop
  | .zero, _ => False
  | .one, p => ¬p
  | .many, _ => True

/-- A number of worlds fits a class. -/
def Cls.Fits : Cls → ℕ → Prop
  | .zero, n => n = 0
  | .one, n => n = 1
  | .many, n => 2 ≤ n

/-- A *type for the guess `g`*: a set of subformulas respecting negation and conjunction, the
exclusions of `g` and the labels of the difference diamonds prescribed by `g`. -/
structure IsType (φ : DFml σ) (g : Guess φ) (t : Finset (DFml σ)) : Prop where
  sub : t ⊆ cl φ
  neg : ∀ χ, DFml.neg χ ∈ cl φ → (DFml.neg χ ∈ t ↔ χ ∉ t)
  conj : ∀ χ ψ, DFml.conj χ ψ ∈ cl φ → (DFml.conj χ ψ ∈ t ↔ χ ∈ t ∧ ψ ∈ t)
  /-- No type contains an argument of class `zero`. -/
  excl_zero : ∀ a : Args φ, g.1 a = .zero → a.1 ∉ t
  /-- Only the chosen type contains an argument of class `one`. -/
  excl_one : ∀ a : Args φ, g.1 a = .one → a.1 ∈ t → t = (g.2 a).1
  /-- `⟨d⟩ψ` is false, equivalent to `¬ψ`, or true. -/
  label : ∀ a : Args φ, (DFml.diff a.1 ∈ t ↔ (g.1 a).label (a.1 ∈ t))

/-- A tuple of types (in the native order of `R`) is *allowed for `R`*: for every diamond over
`R`, if its arguments hold at their native positions then its native source contains it. -/
def Allowed (φ : DFml σ) (R : σ.Sym) (u : Fin (σ.nargs R + 2) → Finset (DFml σ)) : Prop :=
  ∀ ws args, DFml.dia R ws args ∈ cl φ →
    (∀ j : Fin (σ.nargs R + 1), args j ∈ u ((PML.wordPerm _ ws).symm j.succ)) →
      DFml.dia R ws args ∈ u ((PML.wordPerm _ ws).symm 0)

/-- Every true diamond of `t` has an allowed witness tuple of types from `S`. -/
def Supported (φ : DFml σ) (S : Finset (Finset (DFml σ))) (t : Finset (DFml σ)) : Prop :=
  ∀ R ws args, DFml.dia R ws args ∈ t →
    ∃ u : Fin (σ.nargs R + 2) → Finset (DFml σ), (∀ i, u i ∈ S) ∧ Allowed φ R u ∧
      u ((PML.wordPerm _ ws).symm 0) = t ∧
      ∀ j : Fin (σ.nargs R + 1), args j ∈ u ((PML.wordPerm _ ws).symm j.succ)

/-- The candidate types for the guess `g`. -/
noncomputable def cand (φ : DFml σ) (g : Guess φ) : Finset (Finset (DFml σ)) :=
  (cl φ).powerset.filter (IsType φ g)

/-- One deletion round: keep the types supported by the current family. -/
noncomputable def delStep (φ : DFml σ) (S : Finset (Finset (DFml σ))) :
    Finset (Finset (DFml σ)) :=
  S.filter (Supported φ S)

/-- The types surviving `|cand φ g|` deletion rounds. -/
noncomputable def survivors (φ : DFml σ) (g : Guess φ) : Finset (Finset (DFml σ)) :=
  (delStep φ)^[(cand φ g).card] (cand φ g)

/-! ### The fixed point -/

theorem Supported.mono {φ : DFml σ} {S S' : Finset (Finset (DFml σ))} (hSS' : S ⊆ S')
    {t : Finset (DFml σ)} (h : Supported φ S t) : Supported φ S' t := by
  intro R ws args hmem
  obtain ⟨u, hu, rest⟩ := h R ws args hmem
  exact ⟨u, fun i => hSS' (hu i), rest⟩

theorem delStep_subset (φ : DFml σ) (S : Finset (Finset (DFml σ))) : delStep φ S ⊆ S :=
  Finset.filter_subset _ _

theorem iterate_subset_cand (φ : DFml σ) (g : Guess φ) :
    ∀ k, (delStep φ)^[k] (cand φ g) ⊆ cand φ g
  | 0 => subset_rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (delStep_subset φ _).trans (iterate_subset_cand φ g k)

theorem survivors_subset_cand (φ : DFml σ) (g : Guess φ) : survivors φ g ⊆ cand φ g :=
  iterate_subset_cand φ g _

/-- Every family of types for `g` closed under witnesses survives every round. -/
theorem subset_iterate {φ : DFml σ} {g : Guess φ} {S : Finset (Finset (DFml σ))}
    (hS : ∀ t ∈ S, IsType φ g t ∧ Supported φ S t) :
    ∀ k, S ⊆ (delStep φ)^[k] (cand φ g)
  | 0 => fun t ht => Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hS t ht).1.sub, (hS t ht).1⟩
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    intro t ht
    exact Finset.mem_filter.2 ⟨subset_iterate hS k ht, (hS t ht).2.mono (subset_iterate hS k)⟩

theorem subset_survivors {φ : DFml σ} {g : Guess φ} {S : Finset (Finset (DFml σ))}
    (hS : ∀ t ∈ S, IsType φ g t ∧ Supported φ S t) : S ⊆ survivors φ g :=
  subset_iterate hS _

/-- The survivors are types for `g` and are closed under witnesses. -/
theorem survivors_spec (φ : DFml σ) (g : Guess φ) :
    ∀ t ∈ survivors φ g, IsType φ g t ∧ Supported φ (survivors φ g) t := by
  intro t ht
  refine ⟨(Finset.mem_filter.1 (survivors_subset_cand φ g ht)).2, ?_⟩
  have hfix := PML.Elim.iterate_fixed (delStep φ) (delStep_subset φ) (cand φ g)
  have ht' : t ∈ delStep φ (survivors φ g) := by
    rw [survivors, hfix]; exact ht
  exact (Finset.mem_filter.1 ht').2

/-! ### Copies and counts -/

/-- The number of copies of a type: one for a type chosen for an argument of class `one`, two
otherwise. -/
noncomputable def copies {φ : DFml σ} (g : Guess φ) (t : Finset (DFml σ)) : ℕ :=
  if ∃ a : Args φ, g.1 a = .one ∧ (g.2 a).1 = t then 1 else 2

theorem one_le_copies {φ : DFml σ} (g : Guess φ) (t : Finset (DFml σ)) : 1 ≤ copies g t := by
  unfold copies; split_ifs <;> omega

theorem copies_le_two {φ : DFml σ} (g : Guess φ) (t : Finset (DFml σ)) : copies g t ≤ 2 := by
  unfold copies; split_ifs <;> omega

theorem copies_eq_one {φ : DFml σ} {g : Guess φ} {a : Args φ} (h : g.1 a = .one) :
    copies g (g.2 a).1 = 1 := by
  unfold copies
  split_ifs with hc
  · rfl
  · exact absurd ⟨a, h, rfl⟩ hc

theorem copies_eq_two {φ : DFml σ} {g : Guess φ} {t : Finset (DFml σ)}
    (h : ¬∃ a : Args φ, g.1 a = .one ∧ (g.2 a).1 = t) : copies g t = 2 := by
  unfold copies
  simp only [h, ↓reduceIte]

/-- The types of `S` containing `ψ`. -/
noncomputable def holders (S : Finset (Finset (DFml σ))) (ψ : DFml σ) : Finset (Finset (DFml σ)) :=
  S.filter fun t => ψ ∈ t

theorem mem_holders {S : Finset (Finset (DFml σ))} {ψ : DFml σ} {t : Finset (DFml σ)} :
    t ∈ holders S ψ ↔ t ∈ S ∧ ψ ∈ t :=
  Finset.mem_filter

/-- The number of worlds of the model of `S` whose type contains `ψ`. -/
noncomputable def count {φ : DFml σ} (g : Guess φ) (S : Finset (Finset (DFml σ)))
    (ψ : DFml σ) : ℕ :=
  ∑ t ∈ holders S ψ, copies g t

section Count

variable {φ : DFml σ} {g : Guess φ} {S : Finset (Finset (DFml σ))} {ψ : DFml σ}

theorem count_eq_zero_iff : count g S ψ = 0 ↔ ∀ t ∈ S, ψ ∉ t := by
  unfold count
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h t ht hψ
    have h0 := h t (mem_holders.2 ⟨ht, hψ⟩)
    have h1 := one_le_copies g t
    omega
  · intro h t ht
    exact absurd (mem_holders.1 ht).2 (h t (mem_holders.1 ht).1)

theorem count_eq_one_iff : count g S ψ = 1 ↔
    ∃ t₀ ∈ S, ψ ∈ t₀ ∧ copies g t₀ = 1 ∧ ∀ t ∈ S, ψ ∈ t → t = t₀ := by
  unfold count
  constructor
  · intro h
    have hcard : (holders S ψ).card ≤ 1 := by
      have h1 : ∑ _t ∈ holders S ψ, 1 ≤ ∑ t ∈ holders S ψ, copies g t :=
        Finset.sum_le_sum fun t _ => one_le_copies g t
      rw [Finset.sum_const, smul_eq_mul, mul_one] at h1
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      rw [h0, Finset.sum_empty] at h
      omega
    · obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.1 h1
      have hmem : t₀ ∈ holders S ψ := by rw [ht₀]; exact Finset.mem_singleton_self t₀
      rw [ht₀, Finset.sum_singleton] at h
      refine ⟨t₀, (mem_holders.1 hmem).1, (mem_holders.1 hmem).2, h, fun t ht hψ => ?_⟩
      have : t ∈ holders S ψ := mem_holders.2 ⟨ht, hψ⟩
      rw [ht₀] at this
      exact Finset.mem_singleton.1 this
  · rintro ⟨t₀, ht₀, hψ, h1, huniq⟩
    have : holders S ψ = {t₀} := by
      ext t
      rw [mem_holders, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, hψt⟩
        exact huniq t ht hψt
      · rintro rfl
        exact ⟨ht₀, hψ⟩
    rw [this, Finset.sum_singleton, h1]

theorem two_le_count_iff : 2 ≤ count g S ψ ↔
    (∃ t ∈ S, ψ ∈ t ∧ copies g t = 2) ∨
      (∃ t₁ ∈ S, ∃ t₂ ∈ S, t₁ ≠ t₂ ∧ ψ ∈ t₁ ∧ ψ ∈ t₂) := by
  unfold count
  constructor
  · intro h
    rcases Nat.lt_or_ge 1 (holders S ψ).card with hc | hc
    · obtain ⟨t₁, h₁, t₂, h₂, hne⟩ := Finset.one_lt_card.1 hc
      exact Or.inr ⟨t₁, (mem_holders.1 h₁).1, t₂, (mem_holders.1 h₂).1, hne,
        (mem_holders.1 h₁).2, (mem_holders.1 h₂).2⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with h0 | h1
      · rw [Finset.card_eq_zero] at h0
        rw [h0, Finset.sum_empty] at h
        omega
      · obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h1
        have hmem : t ∈ holders S ψ := by rw [ht]; exact Finset.mem_singleton_self t
        rw [ht, Finset.sum_singleton] at h
        exact Or.inl ⟨t, (mem_holders.1 hmem).1, (mem_holders.1 hmem).2,
          le_antisymm (copies_le_two g t) h⟩
  · rintro (⟨t, ht, hψ, h2⟩ | ⟨t₁, ht₁, t₂, ht₂, hne, hψ₁, hψ₂⟩)
    · calc 2 = copies g t := h2.symm
        _ ≤ ∑ t ∈ holders S ψ, copies g t :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_holders.2 ⟨ht, hψ⟩)
    · have hsub : ({t₁, t₂} : Finset (Finset (DFml σ))) ⊆ holders S ψ := by
        intro t ht
        rcases Finset.mem_insert.1 ht with rfl | ht
        · exact mem_holders.2 ⟨ht₁, hψ₁⟩
        · rw [Finset.mem_singleton.1 ht]
          exact mem_holders.2 ⟨ht₂, hψ₂⟩
      have h1 := one_le_copies g t₁
      have h2 := one_le_copies g t₂
      calc 2 ≤ copies g t₁ + copies g t₂ := by omega
        _ = ∑ t ∈ {t₁, t₂}, copies g t := (Finset.sum_pair hne).symm
        _ ≤ ∑ t ∈ holders S ψ, copies g t := Finset.sum_le_sum_of_subset hsub

end Count

/-- The final checks: some type contains the input, each chosen singleton type is present, and
the number of worlds containing each argument of a difference diamond fits its class. -/
structure Final (φ : DFml σ) (g : Guess φ) (S : Finset (Finset (DFml σ))) : Prop where
  root : ∃ t ∈ S, φ ∈ t
  chosen : ∀ a : Args φ, g.1 a = .one → (g.2 a).1 ∈ S
  card : ∀ a : Args φ, (g.1 a).Fits (count g S a.1)

/-- On a family of types for `g`, the check on the chosen types follows from the count checks
and the exclusions. -/
theorem chosen_of_card {φ : DFml σ} {g : Guess φ} {S : Finset (Finset (DFml σ))}
    (hS : ∀ t ∈ S, IsType φ g t) (hc : ∀ a : Args φ, (g.1 a).Fits (count g S a.1))
    (a : Args φ) (ha : g.1 a = .one) : (g.2 a).1 ∈ S := by
  have h1 : count g S a.1 = 1 := by
    have h := hc a
    rw [ha] at h
    exact h
  obtain ⟨t₀, ht₀, hψ, -, -⟩ := count_eq_one_iff.1 h1
  rw [← (hS t₀ ht₀).excl_one a ha hψ]
  exact ht₀

/-! ### Soundness: one or two copies per type -/

/-- The worlds of the model of a family `S`: the copies `0` and, for a type with two copies, `1`
of each type of `S`. -/
abbrev World {φ : DFml σ} (g : Guess φ) (S : Finset (Finset (DFml σ))) : Type :=
  {p : {t // t ∈ S} × Fin 2 // p.2.val < copies g p.1.1}

variable {φ : DFml σ} {g : Guess φ} {S : Finset (Finset (DFml σ))}

/-- The type of a world. -/
def wty (x : World g S) : Finset (DFml σ) := x.1.1.1

theorem wty_mem (x : World g S) : wty x ∈ S := x.1.1.2

/-- The copy `i` of a type. -/
def mkW {t : Finset (DFml σ)} (ht : t ∈ S) (i : Fin 2) (hi : i.val < copies g t) : World g S :=
  ⟨(⟨t, ht⟩, i), hi⟩

/-- The copy `0` of a type. -/
def mk0 {t : Finset (DFml σ)} (ht : t ∈ S) : World g S := mkW ht 0 (one_le_copies g t)

/-- The model of a family of types: `R` holds of the tuples whose types are allowed for `R`, at
every choice of copies. -/
def canon (φ : DFml σ) (g : Guess φ) (S : Finset (Finset (DFml σ))) : Model σ (World g S) where
  rel R := {b | Allowed φ R fun i => wty (b i)}
  val P := {x | DFml.prop P ∈ wty x}

theorem card_world_le (g : Guess φ) (S : Finset (Finset (DFml σ))) :
    Fintype.card (World g S) ≤ 2 * S.card := by
  calc Fintype.card (World g S) ≤ Fintype.card ({t // t ∈ S} × Fin 2) :=
        Fintype.card_subtype_le _
    _ = 2 * S.card := by rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]

/-- **The count checks realize the difference labels.** If the number of worlds containing `ψ`
fits the class `c`, then some world other than `x` contains `ψ` iff the label prescribed by `c`
holds at `x`. -/
theorem exists_ne_iff_label {ψ : DFml σ} {c : Cls} (h : c.Fits (count g S ψ)) (x : World g S) :
    (∃ y : World g S, y ≠ x ∧ ψ ∈ wty y) ↔ c.label (ψ ∈ wty x) := by
  cases c with
  | zero =>
    have h0 := count_eq_zero_iff.1 h
    simp only [Cls.label, iff_false, not_exists, not_and]
    intro y _ hy
    exact h0 _ (wty_mem y) hy
  | one =>
    obtain ⟨t₀, ht₀, hψ, h1, huniq⟩ := count_eq_one_iff.1 h
    have hlt : (0 : Fin 2).val < copies g t₀ := by rw [h1]; decide
    have key : ∀ y : World g S, ψ ∈ wty y ↔ y = mkW ht₀ 0 hlt := by
      intro y
      constructor
      · intro hy
        have hty : wty y = t₀ := huniq _ (wty_mem y) hy
        have hi : y.1.2.val < 1 := by
          have h' := y.2
          rw [show y.1.1.1 = t₀ from hty, h1] at h'
          exact h'
        apply Subtype.ext
        apply Prod.ext
        · exact Subtype.ext hty
        · apply Fin.ext
          show y.1.2.val = 0
          omega
      · rintro rfl
        exact hψ
    show (∃ y : World g S, y ≠ x ∧ ψ ∈ wty y) ↔ ¬ψ ∈ wty x
    rw [key x]
    constructor
    · rintro ⟨y, hne, hy⟩ hx
      exact hne (((key y).1 hy).trans hx.symm)
    · intro hx
      exact ⟨mkW ht₀ 0 hlt, fun h => hx h.symm, (key _).2 rfl⟩
  | many =>
    show (∃ y : World g S, y ≠ x ∧ ψ ∈ wty y) ↔ True
    rw [iff_true]
    obtain ⟨y₁, y₂, hne, h₁, h₂⟩ : ∃ y₁ y₂ : World g S, y₁ ≠ y₂ ∧ ψ ∈ wty y₁ ∧ ψ ∈ wty y₂ := by
      rcases two_le_count_iff.1 h with ⟨t, ht, hψ, h2⟩ | ⟨t₁, ht₁, t₂, ht₂, hne, hψ₁, hψ₂⟩
      · refine ⟨mkW ht 0 (by rw [h2]; decide), mkW ht 1 (by rw [h2]; decide), ?_, hψ, hψ⟩
        intro h
        have h01 : (0 : Fin 2) = 1 := congrArg (fun y : World g S => y.1.2) h
        exact absurd h01 (by decide)
      · exact ⟨mk0 ht₁, mk0 ht₂, fun h => hne (congrArg wty h), hψ₁, hψ₂⟩
    by_cases hx : y₁ = x
    · exact ⟨y₂, fun h => hne (hx.trans h.symm), h₂⟩
    · exact ⟨y₁, hx, h₁⟩

/-- **Truth lemma** for the model of a family of types closed under witnesses that passes the
count checks. -/
theorem canon_truth (hφ : φ.CompFree) (hS : ∀ t ∈ S, IsType φ g t ∧ Supported φ S t)
    (hF : ∀ a : Args φ, (g.1 a).Fits (count g S a.1)) :
    ∀ χ : DFml σ, χ ∈ cl φ → ∀ x : World g S, (χ.Sat (canon φ g S) x ↔ χ ∈ wty x) := by
  intro χ
  induction χ with
  | prop P => intro _ x; exact Iff.rfl
  | neg χ ih =>
    intro hχ x
    have hχ' : χ ∈ cl φ := mem_cl.2 (mem_dsubs_neg (mem_cl.1 hχ))
    show ¬χ.Sat _ x ↔ _
    rw [ih hχ' x, (hS _ (wty_mem x)).1.neg χ hχ]
  | conj χ ψ ihχ ihψ =>
    intro hχ x
    have h1 : χ ∈ cl φ := mem_cl.2 (mem_dsubs_conj_left (mem_cl.1 hχ))
    have h2 : ψ ∈ cl φ := mem_cl.2 (mem_dsubs_conj_right (mem_cl.1 hχ))
    show χ.Sat _ x ∧ ψ.Sat _ x ↔ _
    rw [ihχ h1 x, ihψ h2 x, (hS _ (wty_mem x)).1.conj χ ψ hχ]
  | dia R ws args ih =>
    intro hχ x
    have hsign : PML.wordSign ws = true :=
      PML.wordSign_of_not_mem (compFree_of_mem_dsubs hφ (mem_cl.1 hχ)).1
    have harg : ∀ j, args j ∈ cl φ := fun j => mem_cl.2 (mem_dsubs_arg (mem_cl.1 hχ) j)
    rw [DFml.sat_dia]
    constructor
    · rintro ⟨a, ha, h0, hargs⟩
      have ha' : Allowed φ R fun i => wty (a i) := ha.2 hsign
      rw [← h0]
      exact ha' ws args hχ fun j => (ih j (harg j) _).1 (hargs j)
    · intro hmem
      obtain ⟨u, huS, hu, hu0, huargs⟩ := (hS _ (wty_mem x)).2 R ws args hmem
      let a : Fin (σ.nargs R + 2) → World g S :=
        Function.update (fun i => mk0 (huS i)) ((PML.wordPerm _ ws).symm 0) x
      have hty : ∀ i, wty (a i) = u i := by
        intro i
        by_cases hi : i = (PML.wordPerm _ ws).symm 0
        · subst hi
          simp only [a, Function.update_self]
          exact hu0.symm
        · simp only [a, Function.update_of_ne hi]
          rfl
      have hfun : (fun i => wty (a i)) = u := funext hty
      refine ⟨a, iff_of_true ?_ hsign, Function.update_self _ _ _, fun j => ?_⟩
      · show Allowed φ R fun i => wty (a i)
        rw [hfun]
        exact hu
      · rw [ih j (harg j), hty]
        exact huargs j
  | diff ψ ih =>
    intro hχ x
    have hψ : ψ ∈ cl φ := mem_cl.2 (mem_dsubs_diff (mem_cl.1 hχ))
    let a : Args φ := ⟨ψ, mem_dargs.2 hχ⟩
    have hl : DFml.diff ψ ∈ wty x ↔ (g.1 a).label (ψ ∈ wty x) := (hS _ (wty_mem x)).1.label a
    have hc : (g.1 a).Fits (count g S ψ) := hF a
    show (∃ v, v ≠ x ∧ ψ.Sat _ v) ↔ _
    simp only [ih hψ]
    rw [hl]
    exact exists_ne_iff_label hc x

/-- **Soundness.** If the survivors for some guess pass the final checks, the input is satisfied
in the model of the survivors, with at most two worlds per surviving type. -/
theorem sat_of_final (hφ : φ.CompFree) (hF : Final φ g (survivors φ g)) :
    ∃ x : World g (survivors φ g), φ.Sat (canon φ g (survivors φ g)) x := by
  obtain ⟨t₀, ht₀, h0⟩ := hF.root
  exact ⟨mk0 ht₀, (canon_truth hφ (survivors_spec φ g) hF.card φ (self_mem_cl φ) _).2 h0⟩

theorem dsatisfiable_of_final (hφ : φ.CompFree) (hF : Final φ g (survivors φ g)) :
    DSatisfiable.{u} φ := by
  obtain ⟨x, hx⟩ := sat_of_final hφ hF
  exact dsatisfiable_ulift ⟨World g (survivors φ g), ⟨x⟩, canon φ g (survivors φ g), x, hx⟩

end Diff

end PBML

end OpenProblems
