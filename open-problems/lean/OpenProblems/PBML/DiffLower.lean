import OpenProblems.PBML.DiffSyntax
import OpenProblems.PBML.Fragments

/-!
# The difference modality: the reduction from `ML + ⟨E⟩`

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`), paragraph *The difference modality* at the end
of the section of Theorem `mod:th:eq`: the lower bound for `PML(p, s) + ⟨d⟩` comes from
`ML + ⟨E⟩`, because `⟨E⟩ψ` is equivalent to `ψ ∨ ⟨d⟩ψ` (`sat_dor_diff`). Replacing every
`⟨E⟩ψ` by `ψ ∨ ⟨d⟩ψ` copies `ψ` and can blow up nested global operators, so the paragraph
introduces a fresh label for every subformula and asserts its defining equivalence globally. This
file formalizes that translation; the hardness of `ML + ⟨E⟩` itself is not stated here.

* The source is `Dissertation.PML.Fml` (`PML(p, s, ¬) + ⟨E⟩`). Its formulas with all words empty
  (`Plain`) form `ML + ⟨E⟩` over the given signature; over a binary signature this is modal logic
  with the global modality.
* The occurrence at path `q` gets the label `2 ι(q) + 1`, and the proposition `P` of the input
  becomes `2P`, so labels are fresh (`lab`). With `ι = pathIdx φ`, the index of `q` among the
  occurrences of `φ` (`pathIdx_lt`), every label is an odd number below `2 |φ|` (`props_red`).
* `defs ι q χ` lists the defining equivalences of the labels of the occurrences in `χ` (sitting at
  `q`): the label of `⟨E⟩χ` is equivalent to `ℓ ∨ ⟨d⟩ℓ` for the label `ℓ` of `χ`, the label of
  `⟨ws R⟩(χ₀, …, χ_m)` to the diamond `⟨ws R⟩` of the labels of the `χⱼ`, and so on.
* `glob θ = θ ∧ [d]θ` with `[d]θ = ¬⟨d⟩¬θ` holds iff `θ` holds everywhere (`sat_glob`).
* `red φ` is the conjunction of the root label and of all `glob` of the defining equivalences. It
  is defined by structural recursion on `φ`.

Results:

* `red_sat_iff`: `red φ` is satisfiable iff `φ` is, for every `φ`, on the same domains
  (`red_sat_iff_on`, so finite satisfiability is preserved as well). A model of `φ` gives the
  labels their intended meaning (`withLab`); a model of `red φ`, read with `P` as `2P`, is a model
  of `φ` (`unlab`).
* `red_compFree`, `red_plain`: `red` maps `PML(p, s) + ⟨E⟩` into `PML(p, s) + ⟨d⟩`, and formulas
  with empty words to formulas with empty words.
* `size_red_le`: `|red φ| ≤ 55 |φ|`; `props_red`: the propositions of `red φ` are `2P` for the
  propositions `P` of `φ` and odd numbers below `2 |φ|`.
* `diff_lower`: the summary for `ML + ⟨E⟩`.

Differences from the manuscript's wording: labels are given to occurrences (paths) rather than to
distinct subformulas, and they are introduced for every input, not only when global operators are
nested.
-/

universe u

namespace OpenProblems

open Dissertation

namespace PBML

namespace Diff

open PML (Sig Model)

variable {σ : Sig}

/-! ### Derived connectives -/

/-- `θ` holds at every world: `θ ∧ [d]θ`, with `[d]θ = ¬⟨d⟩¬θ`. -/
def glob (θ : DFml σ) : DFml σ := .conj θ (.neg (.diff (.neg θ)))

/-- Disjunction. -/
def dor (θ χ : DFml σ) : DFml σ := .neg (.conj (.neg θ) (.neg χ))

/-- Equivalence. -/
def diffIff (θ χ : DFml σ) : DFml σ := .conj (.neg (.conj θ (.neg χ))) (.neg (.conj χ (.neg θ)))

/-- The conjunction of `θ` and the members of a list. -/
def bigAnd : DFml σ → List (DFml σ) → DFml σ
  | θ, [] => θ
  | θ, χ :: l => .conj θ (bigAnd χ l)

section Sat

variable {W : Type u} (M : Model σ W)

theorem sat_glob (θ : DFml σ) (w : W) : (glob θ).Sat M w ↔ ∀ y, θ.Sat M y := by
  simp only [glob, DFml.Sat, not_exists, not_and, not_not]
  constructor
  · rintro ⟨hw, h⟩ y
    by_cases hy : y = w
    · exact hy ▸ hw
    · exact h y hy
  · intro h
    exact ⟨h w, fun y _ => h y⟩

theorem sat_dor (θ χ : DFml σ) (w : W) : (dor θ χ).Sat M w ↔ θ.Sat M w ∨ χ.Sat M w := by
  simp only [dor, DFml.Sat]
  tauto

theorem sat_diffIff (θ χ : DFml σ) (w : W) :
    (diffIff θ χ).Sat M w ↔ (θ.Sat M w ↔ χ.Sat M w) := by
  simp only [diffIff, DFml.Sat]
  tauto

/-- **`⟨E⟩θ` is `θ ∨ ⟨d⟩θ`**: some world satisfies `θ` iff the current world does or some other
world does. -/
theorem sat_dor_diff (θ : DFml σ) (w : W) : (dor θ (.diff θ)).Sat M w ↔ ∃ v, θ.Sat M v := by
  rw [sat_dor]
  constructor
  · rintro (hw | ⟨v, -, hv⟩)
    · exact ⟨w, hw⟩
    · exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    by_cases hvw : v = w
    · exact Or.inl (hvw ▸ hv)
    · exact Or.inr ⟨v, hvw, hv⟩

theorem sat_bigAnd : ∀ (θ : DFml σ) (l : List (DFml σ)) (w : W),
    (bigAnd θ l).Sat M w ↔ θ.Sat M w ∧ ∀ χ ∈ l, χ.Sat M w
  | θ, [], w => by simp [bigAnd]
  | θ, χ :: l, w => by
    simp only [bigAnd, DFml.Sat, sat_bigAnd χ l w, List.mem_cons, forall_eq_or_imp]

/-- The interpretation of a word depends only on the relations. -/
theorem termSem_congr {M' : Model σ W} (h : ∀ R, M'.rel R = M.rel R) (R : σ.Sym)
    (ws : List PML.Op) : PML.termSem M' R ws = PML.termSem M R ws := by
  ext b
  rw [PML.mem_termSem, PML.mem_termSem, h]

end Sat

/-! ### The translation -/

/-- The label of the occurrence at path `q`, for an indexing `ι` of paths: the proposition
`2 ι(q) + 1`. -/
def lab (ι : List ℕ → ℕ) (q : List ℕ) : DFml σ := .prop (2 * ι q + 1)

/-- The defining equivalences of the labels of the occurrences in `χ`, where `χ` sits at path
`q`. The proposition `P` of the input is renamed `2P`. -/
def defs (ι : List ℕ → ℕ) : List ℕ → PML.Fml σ → List (DFml σ)
  | q, .prop P => [diffIff (lab ι q) (.prop (2 * P))]
  | q, .neg χ => diffIff (lab ι q) (.neg (lab ι (q ++ [0]))) :: defs ι (q ++ [0]) χ
  | q, .conj χ ψ => diffIff (lab ι q) (.conj (lab ι (q ++ [0])) (lab ι (q ++ [1]))) ::
      (defs ι (q ++ [0]) χ ++ defs ι (q ++ [1]) ψ)
  | q, .dia R ws args => diffIff (lab ι q) (.dia R ws fun j => lab ι (q ++ [j.val])) ::
      (List.finRange _).flatMap fun j => defs ι (q ++ [j.val]) (args j)
  | q, .E χ => diffIff (lab ι q) (dor (lab ι (q ++ [0])) (.diff (lab ι (q ++ [0])))) ::
      defs ι (q ++ [0]) χ

/-- The index of a path among the occurrences of `φ`. -/
def pathIdx (φ : PML.Fml σ) (q : List ℕ) : ℕ := φ.paths.idxOf q

/-- **The reduction**: the label of the root, and every defining equivalence asserted
globally. -/
def red (φ : PML.Fml σ) : DFml σ :=
  bigAnd (lab (pathIdx φ) []) ((defs (pathIdx φ) [] φ).map glob)

theorem pathIdx_injOn (φ : PML.Fml σ) : Set.InjOn (pathIdx φ) {q | q ∈ φ.paths} := by
  intro q₁ h₁ q₂ _ h
  exact (List.idxOf_inj h₁).1 h

/-- The labels are small: the occurrence at `q` has index below `|φ|`. -/
theorem pathIdx_lt {φ : PML.Fml σ} {q : List ℕ} (h : q ∈ φ.paths) : pathIdx φ q < φ.size :=
  (List.idxOf_lt_length_of_mem h).trans_le (PML.Fml.length_paths_le φ)

/-! ### From a model of the labels to a model of the input -/

section Unlab

variable {W : Type u}

/-- The model of the input read off a model of the labels: the same relations, and `P` read as
`2P`. -/
def unlab (N : Model σ W) : Model σ W where
  rel := N.rel
  val P := N.val (2 * P)

theorem sat_of_defs (ι : List ℕ → ℕ) (N : Model σ W) :
    ∀ (χ : PML.Fml σ) (q : List ℕ), (∀ θ ∈ defs ι q χ, ∀ y, θ.Sat N y) →
      ∀ y, ((lab ι q).Sat N y ↔ χ.Sat (unlab N) y) := by
  intro χ
  induction χ with
  | prop P =>
    intro q h y
    simp only [defs, List.mem_singleton, forall_eq] at h
    exact (sat_diffIff N _ _ y).1 (h y)
  | neg χ ih =>
    intro q h y
    simp only [defs, List.mem_cons, forall_eq_or_imp] at h
    rw [(sat_diffIff N _ _ y).1 (h.1 y)]
    simp only [DFml.Sat, PML.Fml.Sat, ih (q ++ [0]) h.2 y]
  | conj χ ψ ihχ ihψ =>
    intro q h y
    simp only [defs, List.mem_cons, forall_eq_or_imp, List.mem_append] at h
    rw [(sat_diffIff N _ _ y).1 (h.1 y)]
    simp only [DFml.Sat, PML.Fml.Sat, ihχ (q ++ [0]) (fun θ hθ => h.2 θ (Or.inl hθ)) y,
      ihψ (q ++ [1]) (fun θ hθ => h.2 θ (Or.inr hθ)) y]
  | dia R ws args ih =>
    intro q h y
    simp only [defs, List.mem_cons, forall_eq_or_imp] at h
    have h1 : ∀ (j : Fin (σ.nargs R + 1)) z,
        (lab ι (q ++ [j.val])).Sat N z ↔ (args j).Sat (unlab N) z := fun j z =>
      ih j (q ++ [j.val])
        (fun θ hθ => h.2 θ (List.mem_flatMap.2 ⟨j, List.mem_finRange j, hθ⟩)) z
    rw [(sat_diffIff N _ _ y).1 (h.1 y)]
    simp only [DFml.Sat, PML.Fml.Sat, h1, termSem_congr N (M' := unlab N) (fun _ => rfl)]
  | E χ ih =>
    intro q h y
    simp only [defs, List.mem_cons, forall_eq_or_imp] at h
    rw [(sat_diffIff N _ _ y).1 (h.1 y), sat_dor_diff]
    simp only [PML.Fml.Sat, ih (q ++ [0]) h.2]

/-- A model of the translation is, read with `P` as `2P`, a model of the input. -/
theorem sat_of_red {φ : PML.Fml σ} (ι : List ℕ → ℕ) {N : Model σ W} {w : W}
    (h : (bigAnd (lab ι []) ((defs ι [] φ).map glob)).Sat N w) : φ.Sat (unlab N) w := by
  rw [sat_bigAnd] at h
  have hdefs : ∀ θ ∈ defs ι [] φ, ∀ y, θ.Sat N y := fun θ hθ =>
    (sat_glob N θ w).1 (h.2 _ (List.mem_map_of_mem hθ))
  exact (sat_of_defs ι N φ [] hdefs w).1 h.1

end Unlab

/-! ### From a model of the input to a model of the labels -/

section WithLab

variable {W : Type u}

/-- The labelled model of a model `M` of `φ`: the relations of `M`, the proposition `2P` read as
`P`, and `2i + 1` read as the occurrences of `φ` of index `i`. -/
def withLab (ι : List ℕ → ℕ) (φ : PML.Fml σ) (M : Model σ W) : Model σ W where
  rel := M.rel
  val k := if k % 2 = 0 then M.val (k / 2) else
    {x | ∃ q χ, ι q = k / 2 ∧ φ.subAt q = some χ ∧ χ.Sat M x}

theorem val_withLab_even (ι : List ℕ → ℕ) (φ : PML.Fml σ) (M : Model σ W) (P : ℕ) :
    (withLab ι φ M).val (2 * P) = M.val P := by
  have h1 : 2 * P % 2 = 0 := by omega
  have h2 : 2 * P / 2 = P := by omega
  simp only [withLab, h1, h2, ↓reduceIte]

theorem val_withLab_odd (ι : List ℕ → ℕ) (φ : PML.Fml σ) (M : Model σ W) (i : ℕ) :
    (withLab ι φ M).val (2 * i + 1) =
      {x | ∃ q χ, ι q = i ∧ φ.subAt q = some χ ∧ χ.Sat M x} := by
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  simp only [withLab, h1, h2, one_ne_zero, ↓reduceIte]

/-- In the labelled model, the label of an occurrence holds exactly where the occurrence does. -/
theorem sat_lab_withLab {ι : List ℕ → ℕ} {φ χ : PML.Fml σ} (hι : Set.InjOn ι {q | q ∈ φ.paths})
    (M : Model σ W) {q : List ℕ} (hq : φ.subAt q = some χ) (x : W) :
    (lab ι q).Sat (withLab ι φ M) x ↔ χ.Sat M x := by
  show x ∈ (withLab ι φ M).val (2 * ι q + 1) ↔ χ.Sat M x
  rw [val_withLab_odd, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q', χ', hι', hq', hx⟩
    have hp' : q' ∈ φ.paths := PML.Fml.mem_paths_iff.2 (by simp [hq'])
    have hp : q ∈ φ.paths := PML.Fml.mem_paths_iff.2 (by simp [hq])
    obtain rfl := hι hp' hp hι'
    rw [hq] at hq'
    cases hq'
    exact hx
  · intro hx
    exact ⟨q, χ, rfl, hq, hx⟩

theorem defs_sat {ι : List ℕ → ℕ} {φ : PML.Fml σ} (hι : Set.InjOn ι {q | q ∈ φ.paths})
    (M : Model σ W) : ∀ (χ : PML.Fml σ) (q : List ℕ), φ.subAt q = some χ →
      ∀ θ ∈ defs ι q χ, ∀ y, θ.Sat (withLab ι φ M) y := by
  intro χ
  induction χ with
  | prop P =>
    intro q hq θ hθ y
    simp only [defs, List.mem_singleton] at hθ
    subst hθ
    rw [sat_diffIff, sat_lab_withLab hι M hq]
    show y ∈ M.val P ↔ y ∈ (withLab ι φ M).val (2 * P)
    rw [val_withLab_even]
  | neg χ ih =>
    intro q hq θ hθ y
    simp only [defs, List.mem_cons] at hθ
    rcases hθ with rfl | hθ
    · rw [sat_diffIff, sat_lab_withLab hι M hq]
      simp only [DFml.Sat, PML.Fml.Sat, sat_lab_withLab hι M (PML.Fml.subAt_neg_child hq)]
    · exact ih _ (PML.Fml.subAt_neg_child hq) θ hθ y
  | conj χ ψ ihχ ihψ =>
    intro q hq θ hθ y
    simp only [defs, List.mem_cons, List.mem_append] at hθ
    rcases hθ with rfl | hθ | hθ
    · rw [sat_diffIff, sat_lab_withLab hι M hq]
      simp only [DFml.Sat, PML.Fml.Sat, sat_lab_withLab hι M (PML.Fml.subAt_conj_left hq),
        sat_lab_withLab hι M (PML.Fml.subAt_conj_right hq)]
    · exact ihχ _ (PML.Fml.subAt_conj_left hq) θ hθ y
    · exact ihψ _ (PML.Fml.subAt_conj_right hq) θ hθ y
  | dia R ws args ih =>
    intro q hq θ hθ y
    simp only [defs, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at hθ
    rcases hθ with rfl | ⟨j, hθ⟩
    · rw [sat_diffIff, sat_lab_withLab hι M hq]
      have h1 : ∀ (j : Fin (σ.nargs R + 1)) z,
          (lab ι (q ++ [j.val])).Sat (withLab ι φ M) z ↔ (args j).Sat M z := fun j z =>
        sat_lab_withLab hι M (PML.Fml.subAt_dia_child hq j) z
      simp only [DFml.Sat, PML.Fml.Sat, h1, termSem_congr M (M' := withLab ι φ M) (fun _ => rfl)]
    · exact ih j _ (PML.Fml.subAt_dia_child hq j) θ hθ y
  | E χ ih =>
    intro q hq θ hθ y
    simp only [defs, List.mem_cons] at hθ
    rcases hθ with rfl | hθ
    · rw [sat_diffIff, sat_lab_withLab hι M hq, sat_dor_diff]
      simp only [PML.Fml.Sat, sat_lab_withLab hι M (PML.Fml.subAt_E_child hq)]
    · exact ih _ (PML.Fml.subAt_E_child hq) θ hθ y

/-- A model of the input gives a model of the translation on the same domain. -/
theorem red_of_sat {ι : List ℕ → ℕ} {φ : PML.Fml σ} (hι : Set.InjOn ι {q | q ∈ φ.paths})
    {M : Model σ W} {w : W} (h : φ.Sat M w) :
    (bigAnd (lab ι []) ((defs ι [] φ).map glob)).Sat (withLab ι φ M) w := by
  rw [sat_bigAnd]
  refine ⟨(sat_lab_withLab hι M (PML.Fml.subAt_nil φ) w).2 h, fun θ hθ => ?_⟩
  obtain ⟨θ', hθ', rfl⟩ := List.mem_map.1 hθ
  exact (sat_glob _ θ' w).2 (defs_sat hι M φ [] (PML.Fml.subAt_nil φ) θ' hθ')

end WithLab

/-- **The reduction preserves satisfiability on every domain.** -/
theorem red_sat_iff_on (φ : PML.Fml σ) (W : Type u) :
    (∃ (N : Model σ W) (w : W), (red φ).Sat N w) ↔ ∃ (M : Model σ W) (w : W), φ.Sat M w := by
  constructor
  · rintro ⟨N, w, hw⟩
    exact ⟨unlab N, w, sat_of_red _ hw⟩
  · rintro ⟨M, w, hw⟩
    exact ⟨withLab (pathIdx φ) φ M, w, red_of_sat (pathIdx_injOn φ) hw⟩

/-- **The reduction preserves satisfiability.** -/
theorem red_sat_iff (φ : PML.Fml σ) : DSatisfiable.{u} (red φ) ↔ PML.Satisfiable.{u} φ := by
  constructor
  · rintro ⟨W, hW, N, w, hw⟩
    exact ⟨W, hW, unlab N, w, sat_of_red _ hw⟩
  · rintro ⟨W, hW, M, w, hw⟩
    exact ⟨W, hW, withLab (pathIdx φ) φ M, w, red_of_sat (pathIdx_injOn φ) hw⟩

/-! ### The target fragment -/

/-- All words of the formula are empty. -/
def DFml.Plain : DFml σ → Prop
  | .prop _ => True
  | .neg φ => φ.Plain
  | .conj φ ψ => φ.Plain ∧ ψ.Plain
  | .dia _ ws args => ws = [] ∧ ∀ j, (args j).Plain
  | .diff φ => φ.Plain

theorem DFml.Plain.compFree : ∀ {φ : DFml σ}, φ.Plain → φ.CompFree
  | .prop _, _ => trivial
  | .neg φ, h => DFml.Plain.compFree (φ := φ) h
  | .conj _ _, h => ⟨DFml.Plain.compFree h.1, DFml.Plain.compFree h.2⟩
  | .dia _ _ args, h => ⟨by simp [h.1], fun j => DFml.Plain.compFree (h.2 j)⟩
  | .diff φ, h => DFml.Plain.compFree (φ := φ) h

theorem compFree_diffIff {θ χ : DFml σ} (h1 : θ.CompFree) (h2 : χ.CompFree) :
    (diffIff θ χ).CompFree :=
  ⟨⟨h1, h2⟩, ⟨h2, h1⟩⟩

theorem compFree_dor {θ χ : DFml σ} (h1 : θ.CompFree) (h2 : χ.CompFree) : (dor θ χ).CompFree :=
  ⟨h1, h2⟩

theorem plain_diffIff {θ χ : DFml σ} (h1 : θ.Plain) (h2 : χ.Plain) : (diffIff θ χ).Plain :=
  ⟨⟨h1, h2⟩, ⟨h2, h1⟩⟩

theorem plain_dor {θ χ : DFml σ} (h1 : θ.Plain) (h2 : χ.Plain) : (dor θ χ).Plain :=
  ⟨h1, h2⟩

theorem compFree_bigAnd_glob {θ : DFml σ} {l : List (DFml σ)} (hθ : θ.CompFree)
    (hl : ∀ χ ∈ l, χ.CompFree) : (bigAnd θ (l.map glob)).CompFree := by
  induction l generalizing θ with
  | nil => exact hθ
  | cons χ l ih =>
    have hχ := hl χ List.mem_cons_self
    exact ⟨hθ, ih ⟨hχ, hχ⟩ fun χ' h' => hl χ' (List.mem_cons_of_mem _ h')⟩

theorem plain_bigAnd_glob {θ : DFml σ} {l : List (DFml σ)} (hθ : θ.Plain)
    (hl : ∀ χ ∈ l, χ.Plain) : (bigAnd θ (l.map glob)).Plain := by
  induction l generalizing θ with
  | nil => exact hθ
  | cons χ l ih =>
    have hχ := hl χ List.mem_cons_self
    exact ⟨hθ, ih ⟨hχ, hχ⟩ fun χ' h' => hl χ' (List.mem_cons_of_mem _ h')⟩

theorem compFree_defs (ι : List ℕ → ℕ) :
    ∀ (χ : PML.Fml σ) (q : List ℕ), χ.CompFree → ∀ θ ∈ defs ι q χ, θ.CompFree := by
  intro χ
  induction χ with
  | prop P =>
    intro q _ θ hθ
    simp only [defs, List.mem_singleton] at hθ
    subst hθ
    exact compFree_diffIff trivial trivial
  | neg χ ih =>
    intro q h θ hθ
    simp only [defs, List.mem_cons] at hθ
    rcases hθ with rfl | hθ
    · exact compFree_diffIff trivial trivial
    · exact ih _ h θ hθ
  | conj χ ψ ihχ ihψ =>
    intro q h θ hθ
    simp only [defs, List.mem_cons, List.mem_append] at hθ
    rcases hθ with rfl | hθ | hθ
    · exact compFree_diffIff trivial ⟨trivial, trivial⟩
    · exact ihχ _ h.1 θ hθ
    · exact ihψ _ h.2 θ hθ
  | dia R ws args ih =>
    intro q h θ hθ
    simp only [defs, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at hθ
    rcases hθ with rfl | ⟨j, hθ⟩
    · exact compFree_diffIff trivial ⟨h.1, fun _ => trivial⟩
    · exact ih j _ (h.2 j) θ hθ
  | E χ ih =>
    intro q h θ hθ
    simp only [defs, List.mem_cons] at hθ
    rcases hθ with rfl | hθ
    · exact compFree_diffIff trivial (compFree_dor trivial trivial)
    · exact ih _ h θ hθ

theorem plain_defs (ι : List ℕ → ℕ) :
    ∀ (χ : PML.Fml σ) (q : List ℕ), Plain χ → ∀ θ ∈ defs ι q χ, θ.Plain := by
  intro χ
  induction χ with
  | prop P =>
    intro q _ θ hθ
    simp only [defs, List.mem_singleton] at hθ
    subst hθ
    exact plain_diffIff trivial trivial
  | neg χ ih =>
    intro q h θ hθ
    simp only [defs, List.mem_cons] at hθ
    rcases hθ with rfl | hθ
    · exact plain_diffIff trivial trivial
    · exact ih _ h θ hθ
  | conj χ ψ ihχ ihψ =>
    intro q h θ hθ
    simp only [defs, List.mem_cons, List.mem_append] at hθ
    rcases hθ with rfl | hθ | hθ
    · exact plain_diffIff trivial ⟨trivial, trivial⟩
    · exact ihχ _ h.1 θ hθ
    · exact ihψ _ h.2 θ hθ
  | dia R ws args ih =>
    intro q h θ hθ
    have hws : ws = [] := nil_of_wordsIn_false h.1
    simp only [defs, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at hθ
    rcases hθ with rfl | ⟨j, hθ⟩
    · exact plain_diffIff trivial ⟨hws, fun _ => trivial⟩
    · exact ih j _ (h.2 j) θ hθ
  | E χ ih =>
    intro q h θ hθ
    simp only [defs, List.mem_cons] at hθ
    rcases hθ with rfl | hθ
    · exact plain_diffIff trivial (plain_dor trivial trivial)
    · exact ih _ h θ hθ

/-- `red` maps `PML(p, s) + ⟨E⟩` into `PML(p, s) + ⟨d⟩`. -/
theorem red_compFree {φ : PML.Fml σ} (hφ : φ.CompFree) : (red φ).CompFree :=
  compFree_bigAnd_glob trivial (compFree_defs _ φ [] hφ)

/-- `red` maps formulas with empty words to formulas with empty words. -/
theorem red_plain {φ : PML.Fml σ} (hφ : Plain φ) : (red φ).Plain :=
  plain_bigAnd_glob trivial (plain_defs _ φ [] hφ)

/-! ### Length -/

/-- The length contributed by a list of equivalences asserted globally inside `bigAnd`. -/
def cost : List (DFml σ) → ℕ
  | [] => 0
  | θ :: l => (glob θ).size + 1 + cost l

theorem cost_append (l₁ l₂ : List (DFml σ)) : cost (l₁ ++ l₂) = cost l₁ + cost l₂ := by
  induction l₁ with
  | nil => simp [cost]
  | cons θ l ih => simp only [List.cons_append, cost, ih]; omega

theorem cost_flatMap {α : Type} (f : α → List (DFml σ)) :
    ∀ l : List α, cost (l.flatMap f) = (l.map fun a => cost (f a)).sum
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, cost_append, cost_flatMap f l, List.map_cons, List.sum_cons]

theorem size_bigAnd_glob : ∀ (θ : DFml σ) (l : List (DFml σ)),
    (bigAnd θ (l.map glob)).size = θ.size + cost l
  | θ, [] => by simp [bigAnd, cost]
  | θ, χ :: l => by
    simp only [List.map_cons, bigAnd, DFml.size, size_bigAnd_glob _ l, cost]
    omega

theorem size_glob (θ : DFml σ) : (glob θ).size = 2 * θ.size + 4 := by
  simp only [glob, DFml.size]; omega

theorem size_diffIff (θ χ : DFml σ) : (diffIff θ χ).size = 2 * θ.size + 2 * χ.size + 7 := by
  simp only [diffIff, DFml.size]; omega

theorem size_lab (ι : List ℕ → ℕ) (q : List ℕ) : (lab ι q : DFml σ).size = 1 := rfl

theorem cost_defs_le (ι : List ℕ → ℕ) :
    ∀ (χ : PML.Fml σ) (q : List ℕ), cost (defs ι q χ) + 4 ≤ 55 * χ.size := by
  intro χ
  induction χ with
  | prop P =>
    intro q
    simp only [defs, cost, size_glob, size_diffIff, size_lab, DFml.size, PML.Fml.size]
    omega
  | neg χ ih =>
    intro q
    have := ih (q ++ [0])
    simp only [defs, cost, size_glob, size_diffIff, size_lab, DFml.size, PML.Fml.size]
    omega
  | conj χ ψ ihχ ihψ =>
    intro q
    have h1 := ihχ (q ++ [0])
    have h2 := ihψ (q ++ [1])
    simp only [defs, cost, cost_append, size_glob, size_diffIff, size_lab, DFml.size,
      PML.Fml.size]
    omega
  | dia R ws args ih =>
    intro q
    have h1 : ∑ j, (cost (defs ι (q ++ [j.val]) (args j)) + 4) ≤ ∑ j, 55 * (args j).size :=
      Finset.sum_le_sum fun j _ => ih j _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    simp only [defs, cost, cost_flatMap, size_glob, size_diffIff, size_lab, DFml.size,
      PML.Fml.size, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [← Fin.sum_univ_def]
    omega
  | E χ ih =>
    intro q
    have := ih (q ++ [0])
    simp only [defs, cost, size_glob, size_diffIff, size_lab, dor, DFml.size, PML.Fml.size]
    omega

/-- **Length of the reduction**: `|red φ| ≤ 55 |φ|`. -/
theorem size_red_le (φ : PML.Fml σ) : (red φ).size ≤ 55 * φ.size := by
  have := cost_defs_le (pathIdx φ) φ []
  rw [red, size_bigAnd_glob, size_lab]
  omega

/-! ### Proposition symbols of the translation -/

/-- The proposition symbols of a formula. -/
def DFml.props : DFml σ → List ℕ
  | .prop P => [P]
  | .neg φ => φ.props
  | .conj φ ψ => φ.props ++ ψ.props
  | .dia _ _ args => (List.finRange _).flatMap fun j => (args j).props
  | .diff φ => φ.props

/-- The propositions expected in the translation of `φ`: `2P` for a proposition `P` of `φ`, and
the label `2 ι(q) + 1` of an occurrence `q` of `φ`. -/
def LabOK (ι : List ℕ → ℕ) (φ : PML.Fml σ) (k : ℕ) : Prop :=
  (∃ q P, φ.subAt q = some (.prop P) ∧ k = 2 * P) ∨ (∃ q ∈ φ.paths, k = 2 * ι q + 1)

theorem labOK_lab {ι : List ℕ → ℕ} {φ χ : PML.Fml σ} {q : List ℕ} (hq : φ.subAt q = some χ) :
    ∀ k ∈ (lab ι q : DFml σ).props, LabOK ι φ k := by
  intro k hk
  simp only [lab, DFml.props, List.mem_singleton] at hk
  exact Or.inr ⟨q, PML.Fml.mem_paths_iff.2 (by simp [hq]), hk⟩

theorem mem_props_diffIff {θ χ : DFml σ} {k : ℕ} :
    k ∈ (diffIff θ χ).props ↔ k ∈ θ.props ∨ k ∈ χ.props := by
  simp only [diffIff, DFml.props, List.mem_append]
  tauto

theorem mem_props_dor {θ χ : DFml σ} {k : ℕ} :
    k ∈ (dor θ χ).props ↔ k ∈ θ.props ∨ k ∈ χ.props := by
  simp only [dor, DFml.props, List.mem_append]

theorem mem_props_glob {θ : DFml σ} {k : ℕ} : k ∈ (glob θ).props ↔ k ∈ θ.props := by
  simp only [glob, DFml.props, List.mem_append, or_self]

theorem mem_props_bigAnd_glob : ∀ (θ : DFml σ) (l : List (DFml σ)) (k : ℕ),
    k ∈ (bigAnd θ (l.map glob)).props → k ∈ θ.props ∨ ∃ χ ∈ l, k ∈ χ.props
  | θ, [], k, h => Or.inl h
  | θ, χ :: l, k, h => by
    simp only [List.map_cons, bigAnd, DFml.props, List.mem_append] at h
    rcases h with h | h
    · exact Or.inl h
    · rcases mem_props_bigAnd_glob (glob χ) l k h with h' | ⟨χ', hχ', h'⟩
      · exact Or.inr ⟨χ, List.mem_cons_self, mem_props_glob.1 h'⟩
      · exact Or.inr ⟨χ', List.mem_cons_of_mem _ hχ', h'⟩

theorem labOK_defs (ι : List ℕ → ℕ) (φ : PML.Fml σ) :
    ∀ (χ : PML.Fml σ) (q : List ℕ), φ.subAt q = some χ →
      ∀ θ ∈ defs ι q χ, ∀ k ∈ θ.props, LabOK ι φ k := by
  intro χ
  induction χ with
  | prop P =>
    intro q hq θ hθ k hk
    simp only [defs, List.mem_singleton] at hθ
    subst hθ
    rcases mem_props_diffIff.1 hk with hk | hk
    · exact labOK_lab hq k hk
    · simp only [DFml.props, List.mem_singleton] at hk
      exact Or.inl ⟨q, P, hq, hk⟩
  | neg χ ih =>
    intro q hq θ hθ k hk
    simp only [defs, List.mem_cons] at hθ
    rcases hθ with rfl | hθ
    · rcases mem_props_diffIff.1 hk with hk | hk
      · exact labOK_lab hq k hk
      · exact labOK_lab (PML.Fml.subAt_neg_child hq) k hk
    · exact ih _ (PML.Fml.subAt_neg_child hq) θ hθ k hk
  | conj χ ψ ihχ ihψ =>
    intro q hq θ hθ k hk
    simp only [defs, List.mem_cons, List.mem_append] at hθ
    rcases hθ with rfl | hθ | hθ
    · rcases mem_props_diffIff.1 hk with hk | hk
      · exact labOK_lab hq k hk
      · simp only [DFml.props, List.mem_append] at hk
        rcases hk with hk | hk
        · exact labOK_lab (PML.Fml.subAt_conj_left hq) k hk
        · exact labOK_lab (PML.Fml.subAt_conj_right hq) k hk
    · exact ihχ _ (PML.Fml.subAt_conj_left hq) θ hθ k hk
    · exact ihψ _ (PML.Fml.subAt_conj_right hq) θ hθ k hk
  | dia R ws args ih =>
    intro q hq θ hθ k hk
    simp only [defs, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at hθ
    rcases hθ with rfl | ⟨j, hθ⟩
    · rcases mem_props_diffIff.1 hk with hk | hk
      · exact labOK_lab hq k hk
      · simp only [DFml.props, List.mem_flatMap, List.mem_finRange, true_and] at hk
        obtain ⟨j, hk⟩ := hk
        exact labOK_lab (PML.Fml.subAt_dia_child hq j) k hk
    · exact ih j _ (PML.Fml.subAt_dia_child hq j) θ hθ k hk
  | E χ ih =>
    intro q hq θ hθ k hk
    simp only [defs, List.mem_cons] at hθ
    rcases hθ with rfl | hθ
    · rcases mem_props_diffIff.1 hk with hk | hk
      · exact labOK_lab hq k hk
      · rcases mem_props_dor.1 hk with hk | hk
        · exact labOK_lab (PML.Fml.subAt_E_child hq) k hk
        · exact labOK_lab (PML.Fml.subAt_E_child hq) k hk
    · exact ih _ (PML.Fml.subAt_E_child hq) θ hθ k hk

/-- **The labels are short.** Every proposition of `red φ` is `2P` for a proposition `P` of `φ`,
or an odd number below `2 |φ|`. -/
theorem props_red (φ : PML.Fml σ) : ∀ k ∈ (red φ).props,
    (∃ q P, φ.subAt q = some (.prop P) ∧ k = 2 * P) ∨ (k % 2 = 1 ∧ k < 2 * φ.size) := by
  intro k hk
  have h : LabOK (pathIdx φ) φ k := by
    rcases mem_props_bigAnd_glob (lab (pathIdx φ) []) (defs (pathIdx φ) [] φ) k hk with
      hk | ⟨θ, hθ, hk⟩
    · exact labOK_lab (PML.Fml.subAt_nil φ) k hk
    · exact labOK_defs _ φ φ [] (PML.Fml.subAt_nil φ) θ hθ k hk
  rcases h with h | ⟨q, hq, rfl⟩
  · exact Or.inl h
  · have := pathIdx_lt hq
    exact Or.inr ⟨by omega, by omega⟩

/-- **The lower bound of the paragraph *The difference modality*.** For a formula `φ` of
`ML + ⟨E⟩` (all words empty) over any signature, in particular over a binary one, `red φ` is a
formula of `PML(p, s) + ⟨d⟩` over the same signature with all words empty, it has length at most
`55 |φ|`, its propositions are those of `φ` doubled and odd numbers below `2 |φ|`, and it is
satisfiable iff `φ` is. -/
theorem diff_lower (φ : PML.Fml σ) (hφ : Plain φ) :
    (red φ).Plain ∧ (red φ).CompFree ∧ (red φ).size ≤ 55 * φ.size ∧
      (∀ k ∈ (red φ).props,
        (∃ q P, φ.subAt q = some (.prop P) ∧ k = 2 * P) ∨ (k % 2 = 1 ∧ k < 2 * φ.size)) ∧
      (DSatisfiable.{u} (red φ) ↔ PML.Satisfiable.{u} φ) :=
  ⟨red_plain hφ, (red_plain hφ).compFree, size_red_le φ, props_red φ, red_sat_iff φ⟩

end Diff

end PBML

end OpenProblems
