import Dissertation.SCL.Complement.Defs
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Range

/-!
# Manuscript 010, complementing verifiability: correctness

`psi_correct`: on every finite non-empty structure, the sentence `psi φ` (`Defs.lean`) holds
exactly when the sentence `φ` does not. Hence `negClosedFin`: SCL is closed under negation on
finite structures (dissertation p. 101), and the manuscript's theorem `determined_equivalent`
(Question 4) holds with no hypothesis.

**The proof.** Write `W` for the Verifier's winning region of the evaluation game of `φ` and
`S_o` for its stages. Fix a position `x` with `x ∈ cpre S_o \ S_o` and put `T = cpre S_o`. Then
every race against `x` is an exact test for `T` (`holds_raceT_iff`, `holds_raceF_false_iff`), and
`third c c'` says that the position at `c'` is not in `cpre T` (`holds_third_iff`). So
`closedF c` says `cpre T ⊆ T` at the positions with a valid path.

* Soundness (`not_holds_of_psiBig`, no finiteness). If `closedF c` holds then `W ⊆ T`
  (`cpre_subset_of_closedF`), and the race against the root says that the root is not in `T`.
  If `noAcc` holds then `W` is empty (`attr_subset_of_noAcc`).
* Completeness (`holds_psiBig_of_not`, finite structures). If `W` meets a valid path, take `x` of
  maximal rank (`exists_max_rank`: ranks are invariant under agreement on the variables of atoms,
  of which there are finitely many classes). Then `T` contains every valid position of `W`, so
  `closedF` holds, and the root is not in `T` because it is not in `W`. Otherwise `noAcc` holds.

This replaces the manuscript's route through LFP (Theorem 4.21 and Immerman's theorem): that
route is not checked here. The stage comparison it needs is done directly in SCL, by the race.
-/

universe u

namespace Dissertation

namespace SCL

namespace Complement

open Formula Determined

variable {τ : Vocab} {A : Type u} (I : τ.Interp A) {φ : Formula τ ℕ}

/-! ### Controlled predecessors at the nodes of `φ` -/

section Cpre

theorem mem_cpre_ver_iff {X : Set (Pos ℕ A)} {y : Pos ℕ A} (ho : owner I φ y = .ver) :
    y ∈ (arena I φ).cpre .ver X ↔ ∃ w, Move φ y w ∧ w ∈ X := by
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd ho h
  · intro h
    exact Or.inl ⟨ho, h⟩

theorem mem_cpre_fal_iff {X : Set (Pos ℕ A)} {y : Pos ℕ A} (ho : owner I φ y = .fal) :
    y ∈ (arena I φ).cpre .ver X ↔ ∀ w, Move φ y w → w ∈ X := by
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd (ho.symm.trans h) (by decide)
    · exact h
  · intro h
    exact Or.inr ⟨fun h' => absurd (ho.symm.trans h') (by decide), h⟩

theorem mem_cpre_deadEnd_iff {X : Set (Pos ℕ A)} {y : Pos ℕ A} (hd : ∀ w, ¬ Move φ y w) :
    y ∈ (arena I φ).cpre .ver X ↔ owner I φ y = .fal := by
  constructor
  · rintro (⟨-, w, hw, -⟩ | ⟨ho, -⟩)
    · exact absurd hw (hd w)
    · cases h : owner I φ y with
      | ver => exact absurd h ho
      | fal => rfl
  · intro ho
    exact Or.inr ⟨fun h' => absurd (ho.symm.trans h') (by decide), fun w hw => absurd hw (hd w)⟩

theorem not_mem_cpre_unary {X : Set (Pos ℕ A)} {y w₀ : Pos ℕ A} (ho : owner I φ y = .ver)
    (hmv : ∀ w, Move φ y w ↔ w = w₀) : y ∉ (arena I φ).cpre .ver X ↔ w₀ ∉ X := by
  rw [mem_cpre_ver_iff I ho]
  constructor
  · intro h hw
    exact h ⟨w₀, (hmv w₀).2 rfl, hw⟩
  · rintro h ⟨w, hm, hw⟩
    rw [(hmv w).1 hm] at hw
    exact h hw

theorem not_mem_cpre_bin_ver {X : Set (Pos ℕ A)} {y : Pos ℕ A} {p : List Bool} {g : ℕ → A}
    {pol : Bool} (ho : owner I φ y = .ver)
    (hmv : ∀ w, Move φ y w ↔ ∃ bb : Bool, w = (⟨p ++ [bb], g, pol⟩ : Pos ℕ A)) :
    y ∉ (arena I φ).cpre .ver X ↔
      (⟨p ++ [false], g, pol⟩ : Pos ℕ A) ∉ X ∧ (⟨p ++ [true], g, pol⟩ : Pos ℕ A) ∉ X := by
  rw [mem_cpre_ver_iff I ho]
  constructor
  · intro h
    exact ⟨fun hw => h ⟨_, (hmv _).2 ⟨false, rfl⟩, hw⟩,
      fun hw => h ⟨_, (hmv _).2 ⟨true, rfl⟩, hw⟩⟩
  · rintro ⟨h0, h1⟩ ⟨w, hm, hw⟩
    obtain ⟨bb, rfl⟩ := (hmv w).1 hm
    cases bb
    · exact h0 hw
    · exact h1 hw

theorem not_mem_cpre_bin_fal {X : Set (Pos ℕ A)} {y : Pos ℕ A} {p : List Bool} {g : ℕ → A}
    {pol : Bool} (ho : owner I φ y = .fal)
    (hmv : ∀ w, Move φ y w ↔ ∃ bb : Bool, w = (⟨p ++ [bb], g, pol⟩ : Pos ℕ A)) :
    y ∉ (arena I φ).cpre .ver X ↔
      (⟨p ++ [false], g, pol⟩ : Pos ℕ A) ∉ X ∨ (⟨p ++ [true], g, pol⟩ : Pos ℕ A) ∉ X := by
  rw [mem_cpre_fal_iff I ho]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    apply h
    intro w hm
    obtain ⟨bb, rfl⟩ := (hmv w).1 hm
    cases bb
    · exact h'.1
    · exact h'.2
  · rintro (h | h) hall
    · exact h (hall _ ((hmv _).2 ⟨false, rfl⟩))
    · exact h (hall _ ((hmv _).2 ⟨true, rfl⟩))

theorem not_mem_cpre_quant_ver {X : Set (Pos ℕ A)} {y : Pos ℕ A} {p : List Bool} {g : ℕ → A}
    {pol : Bool} {x : ℕ} (ho : owner I φ y = .ver)
    (hmv : ∀ w, Move φ y w ↔ ∃ a', w = (⟨p ++ [false], Function.update g x a', pol⟩ : Pos ℕ A)) :
    y ∉ (arena I φ).cpre .ver X ↔
      ∀ a', (⟨p ++ [false], Function.update g x a', pol⟩ : Pos ℕ A) ∉ X := by
  rw [mem_cpre_ver_iff I ho]
  constructor
  · intro h a' hw
    exact h ⟨_, (hmv _).2 ⟨a', rfl⟩, hw⟩
  · rintro h ⟨w, hm, hw⟩
    obtain ⟨a', rfl⟩ := (hmv w).1 hm
    exact h a' hw

theorem not_mem_cpre_quant_fal {X : Set (Pos ℕ A)} {y : Pos ℕ A} {p : List Bool} {g : ℕ → A}
    {pol : Bool} {x : ℕ} (ho : owner I φ y = .fal)
    (hmv : ∀ w, Move φ y w ↔ ∃ a', w = (⟨p ++ [false], Function.update g x a', pol⟩ : Pos ℕ A)) :
    y ∉ (arena I φ).cpre .ver X ↔
      ∃ a', (⟨p ++ [false], Function.update g x a', pol⟩ : Pos ℕ A) ∉ X := by
  rw [mem_cpre_fal_iff I ho]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    apply h
    intro w hm
    obtain ⟨a', rfl⟩ := (hmv w).1 hm
    exact h' a'
  · rintro ⟨a', h⟩ hall
    exact h (hall _ ((hmv _).2 ⟨a', rfl⟩))

theorem not_mem_cpre_empty {y : Pos ℕ A} (hm : ∃ w, Move φ y w) :
    y ∉ (arena I φ).cpre .ver ∅ := by
  rintro (⟨-, w, -, hw⟩ | ⟨-, hall⟩)
  · exact hw
  · obtain ⟨w, hw⟩ := hm
    exact hall w hw

theorem mem_of_mem_cpre_none {X : Set (Pos ℕ A)} {p : List Bool} {g : ℕ → A} {pol : Bool}
    (hs : φ.subAt p = none) (hw : (⟨p, g, pol⟩ : Pos ℕ A) ∈ (arena I φ).cpre .ver X) :
    (⟨p, g, pol⟩ : Pos ℕ A) ∈ X := by
  have ho : owner I φ (⟨p, g, pol⟩ : Pos ℕ A) = .ver := by unfold owner; simp [hs]
  obtain ⟨w, hm, hw'⟩ := (mem_cpre_ver_iff I ho).1 hw
  have hw0 : w = ⟨p, g, pol⟩ := by simpa only [Move, hs] using hm
  rwa [hw0] at hw'

/-- A position that is not an atom has a move. -/
theorem exists_move [Nonempty A] {p : List Bool} {ν : Formula τ ℕ} (hs : φ.subAt p = some ν)
    (hr : ∀ R xs, ν ≠ rel R xs) (he : ∀ x y, ν ≠ eq x y) (g : ℕ → A) (pol : Bool) :
    ∃ w, Move φ (⟨p, g, pol⟩ : Pos ℕ A) w := by
  obtain ⟨a⟩ := ‹Nonempty A›
  cases ν with
  | rel R xs => exact absurd rfl (hr R xs)
  | eq x y => exact absurd rfl (he x y)
  | neg χ => exact ⟨⟨p ++ [false], g, !pol⟩, by simp only [Move, hs]⟩
  | conj χ₁ χ₂ => exact ⟨⟨p ++ [false], g, pol⟩, by simp only [Move, hs]; exact ⟨false, rfl⟩⟩
  | disj χ₁ χ₂ => exact ⟨⟨p ++ [false], g, pol⟩, by simp only [Move, hs]; exact ⟨false, rfl⟩⟩
  | ex x χ =>
    exact ⟨⟨p ++ [false], Function.update g x a, pol⟩, by simp only [Move, hs]; exact ⟨a, rfl⟩⟩
  | all x χ =>
    exact ⟨⟨p ++ [false], Function.update g x a, pol⟩, by simp only [Move, hs]; exact ⟨a, rfl⟩⟩
  | claim L =>
    cases hr' : ref φ L p with
    | none => exact ⟨⟨p, g, pol⟩, by simp only [Move, hs, hr']⟩
    | some q => exact ⟨⟨q, g, pol⟩, by simp only [Move, hs, hr']⟩
  | label L χ => exact ⟨⟨p ++ [false], g, pol⟩, by simp only [Move, hs]⟩

theorem owner_rel_fal {p : List Bool} {R : τ.Sym} {xs : Fin (τ.arity R) → ℕ}
    (hs : φ.subAt p = some (rel R xs)) (g : ℕ → A) (pol : Bool) :
    owner I φ ⟨p, g, pol⟩ = .fal ↔ (I R (g ∘ xs) ↔ pol = true) := by
  unfold owner
  simp only [hs]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

theorem owner_eq_fal {p : List Bool} {x y : ℕ} (hs : φ.subAt p = some (eq x y)) (g : ℕ → A)
    (pol : Bool) : owner I φ ⟨p, g, pol⟩ = .fal ↔ (g x = g y ↔ pol = true) := by
  unfold owner
  simp only [hs]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

end Cpre

/-! ### The pieces of the complement -/

section Pieces

theorem mem_ctrlsL {c : Ctrl} : c ∈ ctrlsL φ ↔ (φ.subAt c.1).isSome := by
  rw [← mem_paths_iff]
  obtain ⟨p, pol⟩ := c
  simp only [ctrlsL, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨q, hq, h | h⟩ <;>
    · simp only [Prod.mk.injEq] at h
      rw [h.1]
      exact hq
  · intro h
    exact ⟨p, h, by cases pol <;> simp⟩

theorem holds_trueF (S : ℕ → A) : Holds I (trueF : Formula τ ℕ) S := by
  rw [holds_iff_sat I trueF_claimFree]
  simp [trueF, Formula.Sat]

theorem holds_notAcc_rel {p : List Bool} {R : τ.Sym} {xs : Fin (τ.arity R) → ℕ}
    (hs : φ.subAt p = some (rel R xs)) (β : ℕ → ℕ) (pol : Bool) (S : ℕ → A) :
    Holds I (notAcc φ β (p, pol)) S ↔ ¬ (I R ((S ∘ β) ∘ xs) ↔ pol = true) := by
  simp only [notAcc, hs]
  cases pol
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [holds_iff_sat I (φ := rel R (β ∘ xs)) trivial]
    simp [Formula.Sat, Function.comp_assoc]
  · simp only [↓reduceIte]
    rw [holds_iff_sat I (φ := neg (rel R (β ∘ xs))) trivial]
    simp [Formula.Sat, Function.comp_assoc]

theorem holds_notAcc_eq {p : List Bool} {x y : ℕ} (hs : φ.subAt p = some (eq x y))
    (β : ℕ → ℕ) (pol : Bool) (S : ℕ → A) :
    Holds I (notAcc φ β (p, pol)) S ↔ ¬ ((S ∘ β) x = (S ∘ β) y ↔ pol = true) := by
  simp only [notAcc, hs]
  cases pol
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [holds_iff_sat I (φ := eq (β x) (β y)) trivial]
    simp [Formula.Sat]
  · simp only [↓reduceIte]
    rw [holds_iff_sat I (φ := neg (eq (β x) (β y))) trivial]
    simp [Formula.Sat]

theorem holds_noAcc_iff (S : ℕ → A) :
    Holds I (noAcc φ) S ↔ ∀ c' ∈ ctrlsL φ, ∀ S₁ : ℕ → A, (∀ y, y ∉ b1vars φ → S₁ y = S y) →
      Holds I (notAcc φ (b1 φ) c') S₁ := by
  have hd : ∀ d ∈ (ctrlsL φ).map (fun c' => allList (b1vars φ) (notAcc φ (b1 φ) c')),
      d.LabelClosed := by
    intro d hd
    obtain ⟨c', -, rfl⟩ := List.mem_map.1 hd
    exact labelClosed_allList (labelClosed_of_claimFree (notAcc_claimFree _ _)) _
  rw [noAcc, holds_conjList I (labelClosed_of_claimFree trueF_claimFree) S _ hd]
  constructor
  · intro h c' hc' S₁ hS₁
    have h' := h.2 _ (List.mem_map.2 ⟨c', hc', rfl⟩)
    rw [holds_allList I (labelClosed_of_claimFree (notAcc_claimFree _ _))] at h'
    exact h' S₁ hS₁
  · intro h
    refine ⟨holds_trueF I S, fun d hd => ?_⟩
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hd
    rw [holds_allList I (labelClosed_of_claimFree (notAcc_claimFree _ _))]
    exact h c' hc'

theorem holds_closedF_iff (c : Ctrl) (S₀ : ℕ → A) :
    Holds I (closedF φ c) S₀ ↔ ∀ c' ∈ ctrlsL φ, ∀ S₁ : ℕ → A,
      (∀ y, y ∉ b1vars φ → S₁ y = S₀ y) →
        Holds I (raceF φ c' c false (b1 φ) (b0 φ)) S₁ ∨ Holds I (third φ c c') S₁ := by
  have hd : ∀ d ∈ (ctrlsL φ).map (fun c' => allList (b1vars φ)
      (disj (raceF φ c' c false (b1 φ) (b0 φ)) (third φ c c'))), d.LabelClosed := by
    intro d hd
    obtain ⟨c', -, rfl⟩ := List.mem_map.1 hd
    exact labelClosed_allList (labelClosed_disj labelClosed_raceF (labelClosed_third c c')) _
  rw [closedF, holds_conjList I (labelClosed_of_claimFree trueF_claimFree) S₀ _ hd]
  constructor
  · intro h c' hc' S₁ hS₁
    have h' := h.2 _ (List.mem_map.2 ⟨c', hc', rfl⟩)
    rw [holds_allList I (labelClosed_disj labelClosed_raceF (labelClosed_third c c'))] at h'
    exact (holds_disj I labelClosed_raceF (labelClosed_third c c') S₁).1 (h' S₁ hS₁)
  · intro h
    refine ⟨holds_trueF I S₀, fun d hd => ?_⟩
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hd
    rw [holds_allList I (labelClosed_disj labelClosed_raceF (labelClosed_third c c'))]
    intro S₁ hS₁
    exact (holds_disj I labelClosed_raceF (labelClosed_third c c') S₁).2 (h c' hc' S₁ hS₁)

theorem holds_psiBig_iff (S : ℕ → A) :
    Holds I (psiBig φ) S ↔ Holds I (noAcc φ) S ∨ ∃ c ∈ ctrlsL φ, ∃ S₀ : ℕ → A,
      (∀ y, y ∉ b0vars φ → S₀ y = S y) ∧ Holds I (closedF φ c) S₀ ∧
        Holds I (raceF φ c ([], true) true (b0 φ) (b0 φ)) S₀ := by
  have hlc : ∀ c : Ctrl,
      (conj (closedF φ c) (raceF φ c ([], true) true (b0 φ) (b0 φ))).LabelClosed :=
    fun c => labelClosed_conj (labelClosed_closedF c) labelClosed_raceF
  have hd : ∀ d ∈ (ctrlsL φ).map (fun c => exList (b0vars φ)
      (conj (closedF φ c) (raceF φ c ([], true) true (b0 φ) (b0 φ)))), d.LabelClosed := by
    intro d hd
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hd
    exact labelClosed_exList (hlc c) _
  have hff : (falseF : Formula τ ℕ).LabelClosed :=
    labelClosed_of_claimFree (φ := (falseF : Formula τ ℕ)) (trueF_claimFree (τ := τ))
  have hnff : ¬ Holds I (falseF : Formula τ ℕ) S := by
    rw [holds_iff_sat I (φ := (falseF : Formula τ ℕ)) (trueF_claimFree (τ := τ))]
    simp [falseF, trueF, Formula.Sat]
  rw [psiBig, holds_disj I (labelClosed_of_claimFree noAcc_claimFree)
    (labelClosed_disjList hff _ hd) S, holds_disjList I hff S _ hd]
  apply or_congr_right
  constructor
  · rintro (h | ⟨d, hd', h⟩)
    · exact absurd h hnff
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd'
      rw [holds_exList I (hlc c)] at h
      obtain ⟨S₀, hS₀, h⟩ := h
      rw [holds_conj I (labelClosed_closedF c) labelClosed_raceF] at h
      exact ⟨c, hc, S₀, hS₀, h⟩
  · rintro ⟨c, hc, S₀, hS₀, h⟩
    refine Or.inr ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, ?_⟩
    rw [holds_exList I (hlc c)]
    refine ⟨S₀, hS₀, ?_⟩
    rw [holds_conj I (labelClosed_closedF c) labelClosed_raceF]
    exact h

end Pieces

/-! ### Races against a position of exact stage -/

section Exact

variable [Nonempty A] {a b : A}

/-- From a position `x ∈ cpre S_o \ S_o`, scheduled first with `t = true`, the race is won by the
Verifier exactly when the other position is not in `cpre S_o`. -/
theorem holds_raceT_iff (hab : a ≠ b) {c d : Ctrl} (hc : (φ.subAt c.1).isSome)
    (hd : (φ.subAt d.1).isSome) {β : ℕ → ℕ}
    (hβ : ∀ v ∈ atomVars φ, β v ∉ zr :: orr :: regList φ φ) {S : ℕ → A} {o : Ordinal.{u}}
    (hx : (⟨c.1, S ∘ b0 φ, c.2⟩ : Pos ℕ A) ∈ (arena I φ).cpre .ver ((arena I φ).stage .ver o))
    (hxo : (⟨c.1, S ∘ b0 φ, c.2⟩ : Pos ℕ A) ∉ (arena I φ).stage .ver o) :
    Holds I (raceF φ c d true (b0 φ) β) S ↔
      (⟨d.1, S ∘ β, d.2⟩ : Pos ℕ A) ∉ (arena I φ).cpre .ver ((arena I φ).stage .ver o) :=
  ⟨fun h hy => not_holds_raceF_of_stage I (c₁ := c) (c₂ := d) (t := true) (β₁ := b0 φ)
      (β₂ := β) (fun v _ => b0_not_inner v) hβ hc hd S o hy (fun _ => hxo)
      (fun h' => absurd h' (by decide)) h,
    fun hy => holds_raceF_of_stage I (c₁ := c) (c₂ := d) (t := true) (β₁ := b0 φ) (β₂ := β) hab
      (fun v _ => b0_not_inner v) hβ hc hd S o hx (fun h' => absurd h' (by decide))
      (fun _ => hy)⟩

/-- With the position `y` at `c'` scheduled first and `t = false`, the race against a position
`x ∈ cpre S_o \ S_o` is won by the Verifier exactly when `y ∈ cpre S_o`. -/
theorem holds_raceF_false_iff (hab : a ≠ b) {c c' : Ctrl} (hc : (φ.subAt c.1).isSome)
    (hc' : (φ.subAt c'.1).isSome) {S : ℕ → A} {o : Ordinal.{u}}
    (hx : (⟨c.1, S ∘ b0 φ, c.2⟩ : Pos ℕ A) ∈ (arena I φ).cpre .ver ((arena I φ).stage .ver o))
    (hxo : (⟨c.1, S ∘ b0 φ, c.2⟩ : Pos ℕ A) ∉ (arena I φ).stage .ver o) :
    Holds I (raceF φ c' c false (b1 φ) (b0 φ)) S ↔
      (⟨c'.1, S ∘ b1 φ, c'.2⟩ : Pos ℕ A) ∈ (arena I φ).cpre .ver ((arena I φ).stage .ver o) :=
  ⟨fun h => by
      by_contra hy
      exact not_holds_raceF_of_stage I (c₁ := c') (c₂ := c) (t := false) (β₁ := b1 φ)
        (β₂ := b0 φ) (fun v _ => b1_not_inner v) (fun v _ => b0_not_inner v) hc' hc S o hx
        (fun h' => absurd h' (by decide)) (fun _ => hy) h,
    fun hy => holds_raceF_of_stage I (c₁ := c') (c₂ := c) (t := false) (β₁ := b1 φ)
      (β₂ := b0 φ) hab (fun v _ => b1_not_inner v) (fun v _ => b0_not_inner v) hc' hc S o hy
      (fun _ => hxo) (fun h' => absurd h' (by decide))⟩

/-- **`third` decides `cpre T`.** For a position `x ∈ cpre S_o \ S_o` and `T = cpre S_o`,
`third c c'` holds exactly when the position at `c'` is not in `cpre T`. -/
theorem holds_third_iff (hab : a ≠ b) {c c' : Ctrl} (hc : (φ.subAt c.1).isSome)
    (hc' : (φ.subAt c'.1).isSome) {S : ℕ → A} {o : Ordinal.{u}}
    (hx : (⟨c.1, S ∘ b0 φ, c.2⟩ : Pos ℕ A) ∈ (arena I φ).cpre .ver ((arena I φ).stage .ver o))
    (hxo : (⟨c.1, S ∘ b0 φ, c.2⟩ : Pos ℕ A) ∉ (arena I φ).stage .ver o) :
    Holds I (third φ c c') S ↔ (⟨c'.1, S ∘ b1 φ, c'.2⟩ : Pos ℕ A) ∉
      (arena I φ).cpre .ver ((arena I φ).cpre .ver ((arena I φ).stage .ver o)) := by
  have hR : ∀ (d : Ctrl) (β : ℕ → ℕ) (S' : ℕ → A), (φ.subAt d.1).isSome →
      (∀ v ∈ atomVars φ, β v ∉ zr :: orr :: regList φ φ) →
      (∀ v ∈ atomVars φ, S' (b0 φ v) = S (b0 φ v)) →
      (Holds I (raceF φ c d true (b0 φ) β) S' ↔ (⟨d.1, S' ∘ β, d.2⟩ : Pos ℕ A) ∉
        (arena I φ).cpre .ver ((arena I φ).stage .ver o)) := by
    intro d β S' hd hβ hS'
    have hag : AtomAgree φ (⟨c.1, S ∘ b0 φ, c.2⟩ : Pos ℕ A) ⟨c.1, S' ∘ b0 φ, c.2⟩ :=
      ⟨rfl, rfl, fun v hv => (hS' v hv).symm⟩
    exact holds_raceT_iff I hab hc hd hβ ((cpre_stage_atomAgree I hag .ver o).1 hx)
      (fun h => hxo ((stage_atomAgree I hag .ver o).2 h))
  have hR0 : ∀ d : Ctrl, (φ.subAt d.1).isSome →
      (Holds I (raceF φ c d true (b0 φ) (b1 φ)) S ↔ (⟨d.1, S ∘ b1 φ, d.2⟩ : Pos ℕ A) ∉
        (arena I φ).cpre .ver ((arena I φ).stage .ver o)) :=
    fun d hd => hR d (b1 φ) S hd (fun v _ => b1_not_inner v) (fun _ _ => rfl)
  have hQ : ∀ (x : ℕ) (q : List Bool) (pol : Bool), (φ.subAt q).isSome → ∀ a' : A,
      (Holds I (raceF φ c (q, pol) true (b0 φ) (Function.update (b1 φ) x (sp φ)))
        (Function.update S (sp φ) a') ↔
        (⟨q, Function.update (S ∘ b1 φ) x a', pol⟩ : Pos ℕ A) ∉
          (arena I φ).cpre .ver ((arena I φ).stage .ver o)) := by
    intro x q pol hq a'
    rw [hR (q, pol) (Function.update (b1 φ) x (sp φ)) (Function.update S (sp φ) a') hq
      (fun v _ => upd_not_inner x v) (fun v hv => Function.update_of_ne (b0_ne_sp hv) _ _)]
    have hag : AtomAgree φ
        (⟨q, Function.update S (sp φ) a' ∘ Function.update (b1 φ) x (sp φ), pol⟩ : Pos ℕ A)
        ⟨q, Function.update (S ∘ b1 φ) x a', pol⟩ := by
      refine ⟨rfl, rfl, fun v hv => ?_⟩
      by_cases hvx : v = x
      · subst hvx
        simp only [Function.comp_apply, Function.update_self]
      · simp only [Function.comp_apply, Function.update_of_ne hvx,
          Function.update_of_ne (b1_ne_sp hv)]
    exact not_congr (cpre_stage_atomAgree I hag .ver o)
  obtain ⟨p, pol⟩ := c'
  dsimp only at hc' ⊢
  cases hs : φ.subAt p with
  | none => simp [hs] at hc'
  | some ν =>
    cases ν with
    | rel R xs =>
      have hdead : ∀ w, ¬ Move φ (⟨p, S ∘ b1 φ, pol⟩ : Pos ℕ A) w := fun w hm => by
        simp only [Move, hs] at hm
      rw [show third φ c (p, pol) = notAcc φ (b1 φ) (p, pol) by simp only [third, hs],
        holds_notAcc_rel I hs]
      exact not_congr ((owner_rel_fal I hs (S ∘ b1 φ) pol).symm.trans
        (mem_cpre_deadEnd_iff I hdead).symm)
    | eq x y =>
      have hdead : ∀ w, ¬ Move φ (⟨p, S ∘ b1 φ, pol⟩ : Pos ℕ A) w := fun w hm => by
        simp only [Move, hs] at hm
      rw [show third φ c (p, pol) = notAcc φ (b1 φ) (p, pol) by simp only [third, hs],
        holds_notAcc_eq I hs]
      exact not_congr ((owner_eq_fal I hs (S ∘ b1 φ) pol).symm.trans
        (mem_cpre_deadEnd_iff I hdead).symm)
    | neg χ =>
      have hd : (φ.subAt (p ++ [false])).isSome := by rw [subAt_child (b := false) hs rfl]; rfl
      simp only [third, hs]
      rw [hR0 (p ++ [false], !pol) hd]
      exact (not_mem_cpre_unary I (y := ⟨p, S ∘ b1 φ, pol⟩) (w₀ := ⟨p ++ [false], S ∘ b1 φ, !pol⟩)
        (by unfold owner; simp [hs]) (fun w => by simp only [Move, hs])).symm
    | conj χ₁ χ₂ =>
      have hd0 : (φ.subAt (p ++ [false])).isSome := by rw [subAt_child (b := false) hs rfl]; rfl
      have hd1 : (φ.subAt (p ++ [true])).isSome := by rw [subAt_child (b := true) hs rfl]; rfl
      have hmv : ∀ w, Move φ (⟨p, S ∘ b1 φ, pol⟩ : Pos ℕ A) w ↔
          ∃ bb : Bool, w = (⟨p ++ [bb], S ∘ b1 φ, pol⟩ : Pos ℕ A) := fun w => by
        simp only [Move, hs]
      simp only [third, hs]
      cases pol
      · simp only [Bool.false_eq_true, ↓reduceIte, binop]
        rw [holds_conj I labelClosed_raceF labelClosed_raceF, hR0 (p ++ [false], false) hd0,
          hR0 (p ++ [true], false) hd1]
        exact (not_mem_cpre_bin_ver I (by unfold owner; simp [hs]) hmv).symm
      · simp only [↓reduceIte, binop]
        rw [holds_disj I labelClosed_raceF labelClosed_raceF, hR0 (p ++ [false], true) hd0,
          hR0 (p ++ [true], true) hd1]
        exact (not_mem_cpre_bin_fal I (by unfold owner; simp [hs]) hmv).symm
    | disj χ₁ χ₂ =>
      have hd0 : (φ.subAt (p ++ [false])).isSome := by rw [subAt_child (b := false) hs rfl]; rfl
      have hd1 : (φ.subAt (p ++ [true])).isSome := by rw [subAt_child (b := true) hs rfl]; rfl
      have hmv : ∀ w, Move φ (⟨p, S ∘ b1 φ, pol⟩ : Pos ℕ A) w ↔
          ∃ bb : Bool, w = (⟨p ++ [bb], S ∘ b1 φ, pol⟩ : Pos ℕ A) := fun w => by
        simp only [Move, hs]
      simp only [third, hs]
      cases pol
      · simp only [Bool.false_eq_true, ↓reduceIte, binop]
        rw [holds_disj I labelClosed_raceF labelClosed_raceF, hR0 (p ++ [false], false) hd0,
          hR0 (p ++ [true], false) hd1]
        exact (not_mem_cpre_bin_fal I (by unfold owner; simp [hs]) hmv).symm
      · simp only [↓reduceIte, binop]
        rw [holds_conj I labelClosed_raceF labelClosed_raceF, hR0 (p ++ [false], true) hd0,
          hR0 (p ++ [true], true) hd1]
        exact (not_mem_cpre_bin_ver I (by unfold owner; simp [hs]) hmv).symm
    | ex x χ =>
      have hd : (φ.subAt (p ++ [false])).isSome := by rw [subAt_child (b := false) hs rfl]; rfl
      have hmv : ∀ w, Move φ (⟨p, S ∘ b1 φ, pol⟩ : Pos ℕ A) w ↔
          ∃ a', w = (⟨p ++ [false], Function.update (S ∘ b1 φ) x a', pol⟩ : Pos ℕ A) := fun w => by
        simp only [Move, hs]
      simp only [third, hs]
      cases pol
      · simp only [Bool.false_eq_true, ↓reduceIte, quant]
        rw [holds_ex I labelClosed_raceF]
        simp only [hQ x (p ++ [false]) false hd]
        exact (not_mem_cpre_quant_fal I (by unfold owner; simp [hs]) hmv).symm
      · simp only [↓reduceIte, quant]
        rw [holds_all I labelClosed_raceF]
        simp only [hQ x (p ++ [false]) true hd]
        exact (not_mem_cpre_quant_ver I (by unfold owner; simp [hs]) hmv).symm
    | all x χ =>
      have hd : (φ.subAt (p ++ [false])).isSome := by rw [subAt_child (b := false) hs rfl]; rfl
      have hmv : ∀ w, Move φ (⟨p, S ∘ b1 φ, pol⟩ : Pos ℕ A) w ↔
          ∃ a', w = (⟨p ++ [false], Function.update (S ∘ b1 φ) x a', pol⟩ : Pos ℕ A) := fun w => by
        simp only [Move, hs]
      simp only [third, hs]
      cases pol
      · simp only [Bool.false_eq_true, ↓reduceIte, quant]
        rw [holds_all I labelClosed_raceF]
        simp only [hQ x (p ++ [false]) false hd]
        exact (not_mem_cpre_quant_ver I (by unfold owner; simp [hs]) hmv).symm
      · simp only [↓reduceIte, quant]
        rw [holds_ex I labelClosed_raceF]
        simp only [hQ x (p ++ [false]) true hd]
        exact (not_mem_cpre_quant_fal I (by unfold owner; simp [hs]) hmv).symm
    | claim L =>
      have ho : owner I φ (⟨p, S ∘ b1 φ, pol⟩ : Pos ℕ A) = .ver := by unfold owner; simp [hs]
      simp only [third, hs]
      cases hr : ref φ L p with
      | none =>
        simp only [Option.getD_none]
        rw [hR0 (p, pol) hc']
        exact (not_mem_cpre_unary I (y := ⟨p, S ∘ b1 φ, pol⟩) (w₀ := ⟨p, S ∘ b1 φ, pol⟩) ho
          (fun w => by simp only [Move, hs, hr])).symm
      | some q =>
        obtain ⟨-, -, χ, hq⟩ := ref_spec hr
        have hqv : (φ.subAt q).isSome := by rw [hq]; rfl
        simp only [Option.getD_some]
        rw [hR0 (q, pol) hqv]
        exact (not_mem_cpre_unary I (y := ⟨p, S ∘ b1 φ, pol⟩) (w₀ := ⟨q, S ∘ b1 φ, pol⟩) ho
          (fun w => by simp only [Move, hs, hr])).symm
    | label L χ =>
      have hd : (φ.subAt (p ++ [false])).isSome := by rw [subAt_child (b := false) hs rfl]; rfl
      simp only [third, hs]
      rw [hR0 (p ++ [false], pol) hd]
      exact (not_mem_cpre_unary I (y := ⟨p, S ∘ b1 φ, pol⟩) (w₀ := ⟨p ++ [false], S ∘ b1 φ, pol⟩)
        (by unfold owner; simp [hs]) (fun w => by simp only [Move, hs])).symm

/-- **`closedF` gives a closed set.** If `closedF c` holds for a position `x` at `c` with
`x ∈ cpre S_o \ S_o`, then `cpre T ⊆ T` for `T = cpre S_o`. -/
theorem cpre_subset_of_closedF (hab : a ≠ b) {c : Ctrl} (hc : (φ.subAt c.1).isSome)
    {S₀ : ℕ → A} {o : Ordinal.{u}}
    (hx : (⟨c.1, S₀ ∘ b0 φ, c.2⟩ : Pos ℕ A) ∈ (arena I φ).cpre .ver ((arena I φ).stage .ver o))
    (hxo : (⟨c.1, S₀ ∘ b0 φ, c.2⟩ : Pos ℕ A) ∉ (arena I φ).stage .ver o)
    (hcl : Holds I (closedF φ c) S₀) :
    (arena I φ).cpre .ver ((arena I φ).cpre .ver ((arena I φ).stage .ver o)) ⊆
      (arena I φ).cpre .ver ((arena I φ).stage .ver o) := by
  intro w hw
  obtain ⟨p, g, pol⟩ := w
  cases hs : φ.subAt p with
  | none => exact mem_of_mem_cpre_none I hs hw
  | some ν =>
    have hc' : (φ.subAt ((p, pol) : Ctrl).1).isSome := by simp [hs]
    obtain ⟨S₁, hS₁out, hS₁⟩ := exists_load (b1_injective (φ := φ)) (atomVars φ) S₀ g
    have hagy : AtomAgree φ (⟨p, S₁ ∘ b1 φ, pol⟩ : Pos ℕ A) ⟨p, g, pol⟩ :=
      ⟨rfl, rfl, fun v hv => hS₁ v hv⟩
    have hagx : AtomAgree φ (⟨c.1, S₀ ∘ b0 φ, c.2⟩ : Pos ℕ A) ⟨c.1, S₁ ∘ b0 φ, c.2⟩ :=
      ⟨rfl, rfl, fun v hv => (hS₁out _ (b0_not_mem_b1vars hv)).symm⟩
    have hx₁ := (cpre_stage_atomAgree I hagx .ver o).1 hx
    have hxo₁ : (⟨c.1, S₁ ∘ b0 φ, c.2⟩ : Pos ℕ A) ∉ (arena I φ).stage .ver o :=
      fun h => hxo ((stage_atomAgree I hagx .ver o).2 h)
    rcases (holds_closedF_iff I c S₀).1 hcl (p, pol) (mem_ctrlsL.2 hc') S₁ hS₁out with h | h
    · exact (cpre_stage_atomAgree I hagy .ver o).1
        ((holds_raceF_false_iff I hab hc hc' hx₁ hxo₁).1 h)
    · exfalso
      have h1 := cpre_stage_atomAgree I hagy .ver (Order.succ o)
      rw [Arena.stage_succ] at h1
      exact (holds_third_iff I hab hc hc' hx₁ hxo₁).1 h (h1.2 hw)

end Exact

/-! ### Soundness -/

section Sound

variable [Nonempty A]

/-- **`noAcc` empties the winning region.** -/
theorem attr_subset_of_noAcc {S : ℕ → A} (h : Holds I (noAcc φ) S) :
    (arena I φ).attr .ver ⊆ ∅ := by
  have hsub : (arena I φ).cpre .ver ((arena I φ).stage .ver 0) ⊆ (arena I φ).stage .ver 0 := by
    intro w hw
    obtain ⟨p, g, pol⟩ := w
    cases hs : φ.subAt p with
    | none => exact mem_of_mem_cpre_none I hs hw
    | some ν =>
      exfalso
      rw [Arena.stage_zero] at hw
      have hc' : (φ.subAt ((p, pol) : Ctrl).1).isSome := by simp [hs]
      obtain ⟨S₁, hS₁out, hS₁⟩ := exists_load (b1_injective (φ := φ)) (atomVars φ) S g
      have hagy : AtomAgree φ (⟨p, S₁ ∘ b1 φ, pol⟩ : Pos ℕ A) ⟨p, g, pol⟩ :=
        ⟨rfl, rfl, fun v hv => hS₁ v hv⟩
      have hna := (holds_noAcc_iff I S).1 h (p, pol) (mem_ctrlsL.2 hc') S₁ hS₁out
      cases ν
      case rel R xs =>
        have ho := (mem_cpre_deadEnd_iff I (y := ⟨p, g, pol⟩)
          (fun w hm => by simp only [Move, hs] at hm)).1 hw
        rw [← owner_atomAgree I hagy, owner_rel_fal I hs] at ho
        exact (holds_notAcc_rel I hs (b1 φ) pol S₁).1 hna ho
      case eq x y =>
        have ho := (mem_cpre_deadEnd_iff I (y := ⟨p, g, pol⟩)
          (fun w hm => by simp only [Move, hs] at hm)).1 hw
        rw [← owner_atomAgree I hagy, owner_eq_fal I hs] at ho
        exact (holds_notAcc_eq I hs (b1 φ) pol S₁).1 hna ho
      all_goals exact not_mem_cpre_empty I (exists_move hs (by simp) (by simp) g pol) hw
  have h' := (arena I φ).attr_subset_of_cpre_subset .ver hsub
  rwa [Arena.stage_zero] at h'

/-- **Soundness** (no finiteness): if `psiBig φ` holds, `φ` does not. -/
theorem not_holds_of_psiBig {a b : A} (hab : a ≠ b) (hφ : φ.IsSentence) {S : ℕ → A}
    (h : Holds I (psiBig φ) S) (s : ℕ → A) : ¬ Holds I φ s := by
  intro hs
  rcases (holds_psiBig_iff I S).1 h with h | ⟨c, hc, S₀, -, hcl, hrace⟩
  · exact attr_subset_of_noAcc I h ((holds_iff_mem_attr I φ s).1 hs)
  · have hr : (⟨[], S₀ ∘ b0 φ, true⟩ : Pos ℕ A) ∈ (arena I φ).attr .ver :=
      (holds_iff_mem_attr I φ _).1 ((holds_sentence hφ s _).1 hs)
    have hc' : (φ.subAt c.1).isSome := mem_ctrlsL.1 hc
    have hroot : (φ.subAt ([] : List Bool)).isSome := rfl
    have hlose : ∀ o : Ordinal.{u},
        (⟨[], S₀ ∘ b0 φ, true⟩ : Pos ℕ A) ∈ (arena I φ).cpre .ver ((arena I φ).stage .ver o) →
        (⟨c.1, S₀ ∘ b0 φ, c.2⟩ : Pos ℕ A) ∉ (arena I φ).stage .ver o → False :=
      fun o hy hx => not_holds_raceF_of_stage I (c₁ := c) (c₂ := ([], true)) (t := true)
        (β₁ := b0 φ) (β₂ := b0 φ) (fun v _ => b0_not_inner v) (fun v _ => b0_not_inner v)
        hc' hroot S₀ o hy (fun _ => hx) (fun h' => absurd h' (by decide)) hrace
    obtain ⟨o₁, hr₁, -⟩ := (arena I φ).exists_exact_stage hr
    have hxW : (⟨c.1, S₀ ∘ b0 φ, c.2⟩ : Pos ℕ A) ∈ (arena I φ).attr .ver := by
      by_contra hxW
      exact hlose o₁ hr₁ fun h' => hxW ((arena I φ).stage_subset_attr .ver o₁ h')
    obtain ⟨o, hx, hxo⟩ := (arena I φ).exists_exact_stage hxW
    exact hlose o ((arena I φ).attr_subset_of_cpre_subset .ver
      (cpre_subset_of_closedF I hab hc' hx hxo hcl) hr) hxo

end Sound

/-! ### Completeness on finite structures -/

section Complete

/-- A position's class modulo agreement on the variables of atoms. -/
def key (φ : Formula τ ℕ) (w : Pos ℕ A) : List Bool × Bool × (Fin (atomVars φ).length → A) :=
  (w.path, w.pol, fun i => w.asg ((atomVars φ)[i.1]'i.2))

theorem atomAgree_of_key {w w' : Pos ℕ A} (h : key φ w = key φ w') : AtomAgree φ w w' := by
  simp only [key, Prod.mk.injEq] at h
  obtain ⟨hp, hpol, hasg⟩ := h
  refine ⟨hp, hpol, fun v hv => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  exact congrFun hasg ⟨i, hi⟩

theorem rank_atomAgree {w w' : Pos ℕ A} (h : AtomAgree φ w w') :
    (arena I φ).rank .ver w = (arena I φ).rank .ver w' := by
  unfold Arena.rank
  congr 1
  ext a
  exact stage_atomAgree I h .ver a

/-- The positions of the winning region at valid paths. -/
def winValid (I : τ.Interp A) (φ : Formula τ ℕ) : Set (Pos ℕ A) :=
  {w | w ∈ (arena I φ).attr .ver ∧ (φ.subAt w.path).isSome}

/-- **A position of maximal rank.** On a finite structure, the ranks of the positions of the
winning region at valid paths have a maximum. -/
theorem exists_max_rank [Finite A]
    (hne : ∃ w ∈ (arena I φ).attr .ver, (φ.subAt w.path).isSome) :
    ∃ x ∈ (arena I φ).attr .ver, (φ.subAt x.path).isSome ∧ ∀ w ∈ (arena I φ).attr .ver,
      (φ.subAt w.path).isSome → (arena I φ).rank .ver w ≤ (arena I φ).rank .ver x := by
  classical
  have hfin : (key φ '' winValid I φ).Finite := by
    have : Finite {p // p ∈ φ.paths} := (List.finite_toSet φ.paths).to_subtype
    refine (Set.finite_range fun q : {p // p ∈ φ.paths} × Bool × (Fin (atomVars φ).length → A) =>
      ((q.1.1, q.2.1, q.2.2) : List Bool × Bool × (Fin (atomVars φ).length → A))).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(⟨w.path, mem_paths_iff.2 hw.2⟩, w.pol, fun i => w.asg ((atomVars φ)[i.1]'i.2)), rfl⟩
  let F : List Bool × Bool × (Fin (atomVars φ).length → A) → Ordinal.{u} := fun k =>
    if h : ∃ w ∈ winValid I φ, key φ w = k then (arena I φ).rank .ver h.choose else 0
  have hF : ∀ w ∈ winValid I φ, F (key φ w) = (arena I φ).rank .ver w := by
    intro w hw
    have h : ∃ w' ∈ winValid I φ, key φ w' = key φ w := ⟨w, hw, rfl⟩
    show (if h : ∃ w' ∈ winValid I φ, key φ w' = key φ w then
      (arena I φ).rank .ver h.choose else 0) = _
    rw [dite_eq_left h]
    exact rank_atomAgree I (atomAgree_of_key h.choose_spec.2)
  obtain ⟨w₀, hw₀W, hw₀v⟩ := hne
  obtain ⟨k, ⟨x, hx, rfl⟩, hk⟩ :=
    Set.exists_max_image (key φ '' winValid I φ) F hfin ⟨_, w₀, ⟨hw₀W, hw₀v⟩, rfl⟩
  refine ⟨x, hx.1, hx.2, fun w hwW hwv => ?_⟩
  have h' := hk _ ⟨w, ⟨hwW, hwv⟩, rfl⟩
  rwa [hF w ⟨hwW, hwv⟩, hF x hx] at h'

/-- **Completeness** on finite structures: if `φ` holds nowhere, `psiBig φ` holds. -/
theorem holds_psiBig_of_not [Finite A] [Nonempty A] {a b : A} (hab : a ≠ b) (S : ℕ → A)
    (hn : ∀ s, ¬ Holds I φ s) : Holds I (psiBig φ) S := by
  rw [holds_psiBig_iff I S]
  by_cases hne : ∃ w ∈ (arena I φ).attr .ver, (φ.subAt w.path).isSome
  · right
    obtain ⟨⟨p, g, pol⟩, hxW, hxv, hmax⟩ := exists_max_rank I hne
    obtain ⟨S₀, hS₀out, hS₀⟩ := exists_load (b0_injective (φ := φ)) (atomVars φ) S g
    have hc : (φ.subAt ((p, pol) : Ctrl).1).isSome := hxv
    have hagx : AtomAgree φ (⟨p, g, pol⟩ : Pos ℕ A)
        ⟨((p, pol) : Ctrl).1, S₀ ∘ b0 φ, ((p, pol) : Ctrl).2⟩ :=
      ⟨rfl, rfl, fun v hv => (hS₀ v hv).symm⟩
    obtain ⟨o, hx, hxo⟩ := (arena I φ).exists_exact_stage ((attr_atomAgree I hagx .ver).1 hxW)
    have hTW : (arena I φ).cpre .ver ((arena I φ).stage .ver o) ⊆ (arena I φ).attr .ver :=
      (arena I φ).cpre_stage_subset_attr .ver o
    have hT : ∀ w ∈ (arena I φ).attr .ver, (φ.subAt w.path).isSome →
        w ∈ (arena I φ).cpre .ver ((arena I φ).stage .ver o) := by
      intro w hwW hwv
      have h2 : (arena I φ).rank .ver w ≤
          (arena I φ).rank .ver ⟨((p, pol) : Ctrl).1, S₀ ∘ b0 φ, ((p, pol) : Ctrl).2⟩ :=
        (hmax w hwW hwv).trans_eq (rank_atomAgree I hagx)
      have h3 : (arena I φ).rank .ver ⟨((p, pol) : Ctrl).1, S₀ ∘ b0 φ, ((p, pol) : Ctrl).2⟩ ≤
          Order.succ o :=
        (arena I φ).rank_le_of_mem_stage (by rw [Arena.stage_succ]; exact hx)
      rw [← Arena.stage_succ]
      exact (arena I φ).stage_mono .ver (h2.trans h3) ((arena I φ).mem_stage_rank hwW)
    refine ⟨(p, pol), mem_ctrlsL.2 hc, S₀, hS₀out, ?_, ?_⟩
    · rw [holds_closedF_iff I]
      intro c' hc' S₁ hS₁out
      have hc'v : (φ.subAt c'.1).isSome := mem_ctrlsL.1 hc'
      have hagx₁ : AtomAgree φ
          (⟨((p, pol) : Ctrl).1, S₀ ∘ b0 φ, ((p, pol) : Ctrl).2⟩ : Pos ℕ A)
          ⟨((p, pol) : Ctrl).1, S₁ ∘ b0 φ, ((p, pol) : Ctrl).2⟩ :=
        ⟨rfl, rfl, fun v hv => (hS₁out _ (b0_not_mem_b1vars hv)).symm⟩
      have hx₁ := (cpre_stage_atomAgree I hagx₁ .ver o).1 hx
      have hxo₁ : (⟨((p, pol) : Ctrl).1, S₁ ∘ b0 φ, ((p, pol) : Ctrl).2⟩ : Pos ℕ A) ∉
          (arena I φ).stage .ver o :=
        fun h => hxo ((stage_atomAgree I hagx₁ .ver o).2 h)
      by_cases hyW : (⟨c'.1, S₁ ∘ b1 φ, c'.2⟩ : Pos ℕ A) ∈ (arena I φ).attr .ver
      · exact Or.inl ((holds_raceF_false_iff I hab hc hc'v hx₁ hxo₁).2 (hT _ hyW hc'v))
      · refine Or.inr ((holds_third_iff I hab hc hc'v hx₁ hxo₁).2 fun hy => hyW ?_)
        rw [← (arena I φ).cpre_attr .ver]
        exact (arena I φ).cpre_mono .ver hTW hy
    · have hroot : (φ.subAt ([] : List Bool)).isSome := rfl
      refine (holds_raceT_iff I hab hc (d := ([], true)) hroot (fun v _ => b0_not_inner v) hx
        hxo).2 fun hr => ?_
      exact hn (S₀ ∘ b0 φ) ((holds_iff_mem_attr I φ _).2 (hTW hr))
  · left
    rw [holds_noAcc_iff I S]
    intro c' hc' S₁ _
    obtain ⟨p, pol⟩ := c'
    have hc'v : (φ.subAt p).isSome := mem_ctrlsL.1 hc'
    have hwin : ∀ w : Pos ℕ A, w.path = p → (∀ w', ¬ Move φ w w') → owner I φ w = .fal →
        False := by
      intro w hwp hd ho
      apply hne
      refine ⟨w, (arena I φ).mem_attr_of_deadEnd hd
        (fun h => absurd (ho.symm.trans h) (by decide)), ?_⟩
      rw [hwp]
      exact hc'v
    cases hs : φ.subAt p with
    | none => simp [hs] at hc'v
    | some ν =>
      cases ν
      case rel R xs =>
        rw [holds_notAcc_rel I hs]
        intro hl
        exact hwin ⟨p, S₁ ∘ b1 φ, pol⟩ rfl (fun w hm => by simp only [Move, hs] at hm)
          ((owner_rel_fal I hs _ _).2 hl)
      case eq x y =>
        rw [holds_notAcc_eq I hs]
        intro hl
        exact hwin ⟨p, S₁ ∘ b1 φ, pol⟩ rfl (fun w hm => by simp only [Move, hs] at hm)
          ((owner_eq_fal I hs _ _).2 hl)
      all_goals
        simp only [notAcc, hs]
        exact holds_trueF I S₁

end Complete

/-! ### The theorem -/

/-- **Complementing verifiability** (manuscript 010; dissertation p. 101). On every finite
non-empty structure, `psi φ` holds exactly when the sentence `φ` does not. -/
theorem psi_correct [Fintype τ.Sym] [Finite A] [Nonempty A] (hφ : φ.IsSentence) (s : ℕ → A) :
    Holds I (psi φ) s ↔ ¬ Holds I φ s := by
  have htwo : (two : Formula τ ℕ).ClaimFree := trivial
  rw [psi, holds_disj I (labelClosed_of_claimFree (deltaC_claimFree φ))
      (labelClosed_conj (labelClosed_of_claimFree htwo) labelClosed_psiBig),
    holds_conj I (labelClosed_of_claimFree htwo) labelClosed_psiBig,
    holds_iff_sat I (deltaC_claimFree φ), holds_iff_sat I htwo]
  by_cases hsub : ∀ a b : A, a = b
  · have h2 : ¬ (two : Formula τ ℕ).Sat I s := by
      simp only [two, Formula.Sat, not_exists, not_not]
      intro a b
      exact hsub _ _
    rw [deltaC_sat_iff I hsub s s]
    exact ⟨fun h => h.elim id fun h' => absurd h'.1 h2, Or.inl⟩
  · push Not at hsub
    obtain ⟨a, b, hab⟩ := hsub
    have h2 : (two : Formula τ ℕ).Sat I s := by
      simp only [two, Formula.Sat]
      refine ⟨a, b, ?_⟩
      rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self,
        Function.update_self]
      exact hab
    constructor
    · rintro (h | ⟨-, h⟩)
      · exact absurd h (deltaC_not_sat I φ hab s)
      · exact not_holds_of_psiBig I hab hφ h s
    · intro hn
      exact Or.inr ⟨h2, holds_psiBig_of_not I hab s fun s' hs' =>
        hn ((holds_sentence hφ s' s).1 hs')⟩

/-- **Closure of SCL under negation on finite structures** (dissertation p. 101), proved. -/
theorem negClosedFin [Fintype τ.Sym] : NegClosedFin.{u} τ := by
  intro φ hφ
  refine ⟨psi φ, psi_isSentence φ, ?_⟩
  intro A _ _ I s
  exact psi_correct I hφ s

end Complement

namespace Determined

variable {τ : Vocab}

/-- **Question 4 (p. 149), manuscript 010, with no hypothesis.** Every SCL sentence over a
finite relational vocabulary has an SCL sentence `θ` that is equivalent to it on finite non-empty
structures and whose evaluation game is won by one of the two players on every finite non-empty
structure. -/
theorem determined_equivalent [Fintype τ.Sym] (φ : Formula τ ℕ) (hφ : φ.IsSentence) :
    ∃ θ : Formula τ ℕ, θ.IsSentence ∧
      ∀ (A : Type u) [Finite A] [Nonempty A] (I : τ.Interp A) (s : ℕ → A),
        (Holds I θ s ↔ Holds I φ s) ∧ (Holds I θ s ∨ FalsifierWins I θ s) :=
  determined_equivalent_of Complement.negClosedFin.{0} φ hφ

end Determined

end SCL

end Dissertation
