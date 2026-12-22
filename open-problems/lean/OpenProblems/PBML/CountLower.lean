import OpenProblems.PBML.Graded
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Theorem `mod:th:count`, lower bound: the reduction from `ALCQIO`

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`), Theorem `mod:th:count`, paragraph "Lower bound".
The source problem is concept satisfiability with respect to general inclusions for the
description logic `ALCQI` with nominals (`ALCQIO`, Tobies). The reduction targets graded
`PML(p, s, ¬)` with binary accessibility relations only:

* role names `r` become binary symbols `some r`; an inverse role `r⁻` becomes `s r` (the swap of a
  binary relation is its converse); qualified number restrictions `(≥ n R. C)` become graded
  diamonds `⟨≥ n R⟩C` (`trC`); concept names `A` become propositions `2A`;
* a fresh binary symbol `U = none`; at the evaluation point `[¬U]⊥` makes every world a
  `U`-successor (`noNotU`); each inclusion `C ⊑ D` is imposed there as `[U](C → D)` (`incl`);
* each nominal `o` becomes a proposition `P_o = 2o + 1` with `⟨=1 U⟩P_o`, that is
  `⟨≥1 U⟩P_o ∧ ¬⟨≥2 U⟩P_o`, at that point (`nomAx`). Distinct nominals may name the same element,
  as in the source semantics.

The concept is required at the evaluation point (`red`).

`count_lower`: the output uses binary relations and the words `[]`, `[¬]`, `[s]` only; its length
with unary thresholds is at most `20 (n + 1)` for an input of length `n` with unary numbers; and
the reduction preserves satisfiability in both directions. The other constructors of `ALCQIO`
(`⊔`, `∃`, `∀`, `≤ n`, `⊤`, `⊥`) are abbreviations of linear size in terms of those used here:
`(≤ n R. C) = ¬(≥ n + 1 R. C)`. The NExpTime-hardness of the source problem is not stated.
-/

universe u

namespace OpenProblems

open Dissertation

namespace PBML

open PML (Sig Model)

namespace ALCQIO

/-- Roles: role names and their inverses. -/
inductive Role : Type
  | name (r : ℕ)
  | inv (r : ℕ)

/-- Concepts of `ALCQIO` over concept names, role names and nominals from `ℕ`. -/
inductive Concept : Type
  | atom (A : ℕ)
  | nom (o : ℕ)
  | neg (C : Concept)
  | conj (C D : Concept)
  /-- The qualified number restriction `(≥ n R. C)`. -/
  | atLeast (n : ℕ) (R : Role) (C : Concept)

/-- An interpretation on the domain `Δ`. -/
structure Interp (Δ : Type u) where
  conc : ℕ → Set Δ
  role : ℕ → Set (Δ × Δ)
  nom : ℕ → Δ

variable {Δ : Type u}

/-- The interpretation of a role. -/
def Role.sem (I : Interp Δ) : Role → Set (Δ × Δ)
  | .name r => I.role r
  | .inv r => {p | (p.2, p.1) ∈ I.role r}

/-- The interpretation of a concept. -/
def Concept.sem (I : Interp Δ) : Concept → Set Δ
  | .atom A => I.conc A
  | .nom o => {I.nom o}
  | .neg C => (C.sem I)ᶜ
  | .conj C D => C.sem I ∩ D.sem I
  | .atLeast n R C => {d | (n : ℕ∞) ≤ {e | (d, e) ∈ R.sem I ∧ e ∈ C.sem I}.encard}

/-- The length of a concept, with numbers in unary. -/
def Concept.size : Concept → ℕ
  | .atom _ => 1
  | .nom _ => 1
  | .neg C => C.size + 1
  | .conj C D => C.size + D.size + 1
  | .atLeast n _ C => n + C.size + 2

/-- The nominal occurrences of a concept. -/
def Concept.noms : Concept → List ℕ
  | .atom _ => []
  | .nom o => [o]
  | .neg C => C.noms
  | .conj C D => C.noms ++ D.noms
  | .atLeast _ _ C => C.noms

/-- A TBox: a finite list of general concept inclusions `C ⊑ D`. -/
abbrev TBox := List (Concept × Concept)

/-- Concept satisfiability with respect to a TBox: some interpretation satisfies every inclusion
and gives the concept a non-empty extension. -/
def Satisfiable (C₀ : Concept) (T : TBox) : Prop :=
  ∃ (Δ : Type u) (I : Interp Δ), (∀ p ∈ T, p.1.sem I ⊆ p.2.sem I) ∧ (C₀.sem I).Nonempty

/-- The length of an instance. -/
def insize (C₀ : Concept) (T : TBox) : ℕ :=
  C₀.size + (T.map fun p => p.1.size + p.2.size + 1).sum

theorem Concept.one_le_size : ∀ C : Concept, 1 ≤ C.size
  | .atom _ => le_rfl
  | .nom _ => le_rfl
  | .neg _ => by simp [Concept.size]
  | .conj _ _ => by simp [Concept.size]
  | .atLeast _ _ _ => by simp [Concept.size]

theorem length_noms_le : ∀ C : Concept, C.noms.length ≤ C.size
  | .atom _ => by simp [Concept.noms]
  | .nom _ => by simp [Concept.noms, Concept.size]
  | .neg C => by have := length_noms_le C; simp only [Concept.noms, Concept.size]; omega
  | .conj C D => by
    have := length_noms_le C
    have := length_noms_le D
    simp only [Concept.noms, Concept.size, List.length_append]; omega
  | .atLeast n _ C => by
    have := length_noms_le C
    simp only [Concept.noms, Concept.size]; omega

end ALCQIO

open ALCQIO

/-! ### The translation -/

/-- The target signature: binary symbols `some r` for the role names and `none` for `U`. -/
abbrev sigC : Sig := ⟨Option ℕ, fun _ => 0⟩

@[simp] theorem sigC_nargs (x : Option ℕ) : sigC.nargs x = 0 := rfl

/-- The symbol of a role. -/
def ALCQIO.Role.sym : Role → Option ℕ
  | .name r => some r
  | .inv r => some r

/-- The word of a role: empty for a role name, `s` for an inverse. -/
def ALCQIO.Role.word : Role → List PML.Op
  | .name _ => []
  | .inv _ => [.s]

/-- The translation of concepts. -/
def trC : Concept → GFml sigC
  | .atom A => .prop (2 * A)
  | .nom o => .prop (2 * o + 1)
  | .neg C => .neg (trC C)
  | .conj C D => .conj (trC C) (trC D)
  | .atLeast n R C => .gdia n R.sym R.word fun _ => trC C

/-- `⊤`. -/
def gTop : GFml sigC := .neg (.conj (.prop 0) (.neg (.prop 0)))

/-- `[¬U]⊥ = ¬⟨≥1 ¬U⟩⊤`. -/
def noNotU : GFml sigC := .neg (.gdia 1 none [.neg] fun _ => gTop)

/-- `[U](C → D) = ¬⟨≥1 U⟩¬(C → D)`. -/
def incl (p : Concept × Concept) : GFml sigC :=
  .neg (.gdia 1 none [] fun _ => .neg (.neg (.conj (trC p.1) (.neg (trC p.2)))))

/-- `⟨=1 U⟩P_o = ⟨≥1 U⟩P_o ∧ ¬⟨≥2 U⟩P_o`. -/
def nomAx (o : ℕ) : GFml sigC :=
  .conj (.gdia 1 none [] fun _ => .prop (2 * o + 1))
    (.neg (.gdia 2 none [] fun _ => .prop (2 * o + 1)))

/-- A finite conjunction. -/
def gconj : List (GFml sigC) → GFml sigC
  | [] => gTop
  | φ :: l => .conj φ (gconj l)

/-- The nominals of an instance. -/
def allNoms (C₀ : Concept) (T : TBox) : List ℕ :=
  C₀.noms ++ T.flatMap fun p => p.1.noms ++ p.2.noms

/-- **The reduction.** -/
def red (C₀ : Concept) (T : TBox) : GFml sigC :=
  .conj (trC C₀) (.conj noNotU (.conj (gconj (T.map incl)) (gconj ((allNoms C₀ T).map nomAx))))

/-! ### Semantics -/

section Sem

variable {W : Type u}

theorem pair_eq (b : Fin 2 → W) : ![b 0, b 1] = b := by
  funext i
  fin_cases i <;> rfl

/-- A binary graded diamond counts successors. -/
theorem encard_pairs (A : Set (Fin 2 → W)) (x : W) (Q : W → Prop) :
    {b : Fin 2 → W | b ∈ A ∧ b 0 = x ∧ ∀ j : Fin 1, Q (b j.succ)}.encard =
      {e | ![x, e] ∈ A ∧ Q e}.encard := by
  have hinj : Function.Injective fun e : W => ![x, e] := by
    intro e e' h
    simpa using congrFun h 1
  have hset : {b : Fin 2 → W | b ∈ A ∧ b 0 = x ∧ ∀ j : Fin 1, Q (b j.succ)} =
      (fun e => ![x, e]) '' {e | ![x, e] ∈ A ∧ Q e} := by
    ext b
    constructor
    · rintro ⟨hA, h0, hQ⟩
      have hb : ![x, b 1] = b := by rw [← h0]; exact pair_eq b
      refine ⟨b 1, ?_, hb⟩
      show ![x, b 1] ∈ A ∧ Q (b 1)
      rw [hb]
      exact ⟨hA, hQ 0⟩
    · rintro ⟨e, ⟨hA, hQ⟩, rfl⟩
      refine ⟨hA, rfl, fun j => ?_⟩
      fin_cases j
      exact hQ
  rw [hset, hinj.encard_image]

theorem swap_pair (x e : W) : ![x, e] ∘ PML.swapLast 0 = ![e, x] := by
  funext i
  fin_cases i <;> simp [PML.swapLast, Equiv.swap_apply_def]

/-- A model and an interpretation on the same domain agree on roles and concept names. -/
structure Corr (M : Model sigC W) (I : Interp W) : Prop where
  role : ∀ r x e, ![x, e] ∈ M.rel (some r) ↔ (x, e) ∈ I.role r
  conc : ∀ A x, x ∈ M.val (2 * A) ↔ x ∈ I.conc A

/-- `P_o` holds exactly at the element named by `o`. -/
def NomOK (M : Model sigC W) (I : Interp W) (o : ℕ) : Prop :=
  ∀ x, x ∈ M.val (2 * o + 1) ↔ x = I.nom o

theorem mem_termSem_role {M : Model sigC W} {I : Interp W} (h : Corr M I) (R : Role) (x e : W) :
    ![x, e] ∈ PML.termSem M R.sym R.word ↔ (x, e) ∈ R.sem I := by
  cases R with
  | name r => exact h.role r x e
  | inv r =>
    simp only [Role.sym, Role.word, PML.termSem, Set.mem_setOf_eq, Role.sem]
    rw [swap_pair]
    exact h.role r e x

/-- **Concept lemma**: the translation agrees with the interpretation. -/
theorem sat_trC {M : Model sigC W} {I : Interp W} (h : Corr M I) :
    ∀ C : Concept, (∀ o ∈ C.noms, NomOK M I o) → ∀ x, (trC C).Sat M x ↔ x ∈ C.sem I
  | .atom A, _, x => h.conc A x
  | .nom o, hn, x => hn o (by simp [Concept.noms]) x
  | .neg C, hn, x => by
    simp only [trC, GFml.Sat, Concept.sem, Set.mem_compl_iff]
    rw [sat_trC h C hn x]
  | .conj C D, hn, x => by
    simp only [trC, GFml.Sat, Concept.sem, Set.mem_inter_iff]
    rw [sat_trC h C (fun o ho => hn o (List.mem_append_left _ ho)) x,
      sat_trC h D (fun o ho => hn o (List.mem_append_right _ ho)) x]
  | .atLeast n R C, hn, x => by
    have key : {b : Fin 2 → W | b ∈ PML.termSem M R.sym R.word ∧ b 0 = x ∧
        ∀ j : Fin 1, (trC C).Sat M (b j.succ)}.encard =
          {e | (x, e) ∈ R.sem I ∧ e ∈ C.sem I}.encard := by
      rw [encard_pairs]
      congr 1
      ext e
      simp only [Set.mem_setOf_eq]
      rw [mem_termSem_role h R x e, sat_trC h C hn e]
    show (n : ℕ∞) ≤ Set.encard {b : Fin 2 → W | b ∈ PML.termSem M R.sym R.word ∧ b 0 = x ∧
        ∀ j : Fin 1, (trC C).Sat M (b j.succ)} ↔ _
    rw [key]
    rfl

theorem sat_gTop (M : Model sigC W) (x : W) : gTop.Sat M x := by
  simp [gTop, GFml.Sat]

theorem sat_gconj (M : Model sigC W) (x : W) :
    ∀ l : List (GFml sigC), (gconj l).Sat M x ↔ ∀ φ ∈ l, φ.Sat M x
  | [] => by simp [gconj, sat_gTop]
  | φ :: l => by simp [gconj, GFml.Sat, sat_gconj M x l]

/-- `[¬U]⊥` holds at `w` iff every world is a `U`-successor of `w`. -/
theorem sat_noNotU (M : Model sigC W) (w : W) :
    noNotU.Sat M w ↔ ∀ v, ![w, v] ∈ M.rel none := by
  have key : {b : Fin 2 → W | b ∈ PML.termSem M none [.neg] ∧ b 0 = w ∧
      ∀ j : Fin 1, gTop.Sat M (b j.succ)}.encard = {v | ![w, v] ∉ M.rel none}.encard := by
    rw [encard_pairs]
    congr 1
    ext v
    simp [PML.termSem, sat_gTop]
  show ¬ ((1 : ℕ) : ℕ∞) ≤ Set.encard {b : Fin 2 → W | b ∈ PML.termSem M none [.neg] ∧ b 0 = w ∧
      ∀ j : Fin 1, gTop.Sat M (b j.succ)} ↔ _
  rw [key, Nat.cast_one, Set.one_le_encard_iff_nonempty, Set.not_nonempty_iff_eq_empty,
    Set.eq_empty_iff_forall_notMem]
  simp

/-- With all worlds `U`-successors of `w`, the `U`-diamonds at `w` count worlds. -/
theorem encard_U {M : Model sigC W} {w : W} (hU : ∀ v, ![w, v] ∈ M.rel none) (Q : W → Prop) :
    {b : Fin 2 → W | b ∈ PML.termSem M none [] ∧ b 0 = w ∧ ∀ j : Fin 1, Q (b j.succ)}.encard =
      {v | Q v}.encard := by
  rw [encard_pairs]
  congr 1
  ext v
  simp only [Set.mem_setOf_eq, PML.termSem, hU v, true_and]

theorem sat_incl {M : Model sigC W} {w : W} (hU : ∀ v, ![w, v] ∈ M.rel none)
    (p : Concept × Concept) :
    (incl p).Sat M w ↔ ∀ v, (trC p.1).Sat M v → (trC p.2).Sat M v := by
  have key := encard_U hU fun v => (GFml.neg (.neg (.conj (trC p.1) (.neg (trC p.2))))).Sat M v
  show ¬ ((1 : ℕ) : ℕ∞) ≤ Set.encard {b : Fin 2 → W | b ∈ PML.termSem M none [] ∧ b 0 = w ∧
      ∀ j : Fin 1, (GFml.neg (.neg (.conj (trC p.1) (.neg (trC p.2))))).Sat M (b j.succ)} ↔ _
  rw [key, Nat.cast_one, Set.one_le_encard_iff_nonempty, Set.not_nonempty_iff_eq_empty,
    Set.eq_empty_iff_forall_notMem]
  simp [GFml.Sat]

theorem sat_nomAx {M : Model sigC W} {w : W} (hU : ∀ v, ![w, v] ∈ M.rel none) (o : ℕ) :
    (nomAx o).Sat M w ↔ (M.val (2 * o + 1)).encard = 1 := by
  have key := encard_U hU fun v => (GFml.prop (σ := sigC) (2 * o + 1)).Sat M v
  show ((1 : ℕ) : ℕ∞) ≤ Set.encard {b : Fin 2 → W | b ∈ PML.termSem M none [] ∧ b 0 = w ∧
      ∀ j : Fin 1, (GFml.prop (σ := sigC) (2 * o + 1)).Sat M (b j.succ)} ∧
    ¬ ((2 : ℕ) : ℕ∞) ≤ Set.encard {b : Fin 2 → W | b ∈ PML.termSem M none [] ∧ b 0 = w ∧
      ∀ j : Fin 1, (GFml.prop (σ := sigC) (2 * o + 1)).Sat M (b j.succ)} ↔ _
  rw [key]
  have hset : {v | (GFml.prop (σ := sigC) (2 * o + 1)).Sat M v} = M.val (2 * o + 1) := rfl
  rw [hset]
  generalize (M.val (2 * o + 1)).encard = k
  constructor
  · rintro ⟨h1, h2⟩
    induction k using ENat.recTopCoe with
    | top => exact absurd le_top h2
    | coe k =>
      have e1 : 1 ≤ k := Nat.cast_le.1 h1
      have e2 : ¬ 2 ≤ k := fun h => h2 (Nat.cast_le.2 h)
      have e3 : k = 1 := by omega
      rw [e3, Nat.cast_one]
  · rintro rfl
    norm_num

end Sem

/-! ### Correctness -/

section Correct

variable {W : Type u}

open Classical in
/-- The interpretation read off a model: `o` names the element of `P_o` if there is one. -/
noncomputable def interpOf (M : Model sigC W) (w : W) : Interp W where
  conc A := M.val (2 * A)
  role r := {p | ![p.1, p.2] ∈ M.rel (some r)}
  nom o := if h : (M.val (2 * o + 1)).Nonempty then h.some else w

theorem corr_interpOf (M : Model sigC W) (w : W) : Corr M (interpOf M w) where
  role _ _ _ := Iff.rfl
  conc _ _ := Iff.rfl

open Classical in
theorem nomOK_interpOf (M : Model sigC W) (w : W) {o : ℕ} (h : (M.val (2 * o + 1)).encard = 1) :
    NomOK M (interpOf M w) o := by
  obtain ⟨a, ha⟩ := Set.encard_eq_one.1 h
  have hne : (M.val (2 * o + 1)).Nonempty := ⟨a, by rw [ha]; rfl⟩
  have hsome : hne.some = a := (Set.eq_singleton_iff_unique_mem.1 ha).2 _ hne.some_mem
  have hnom : (interpOf M w).nom o = a := by
    show (if h : (M.val (2 * o + 1)).Nonempty then h.some else w) = a
    rw [dite_eq_left hne, hsome]
  intro x
  rw [hnom, ha]
  rfl

/-- The relations of the model of an interpretation: `U` is total. -/
def relOf (I : Interp W) : Option ℕ → Set (Fin 2 → W)
  | none => Set.univ
  | some r => {b | (b 0, b 1) ∈ I.role r}

/-- The valuation of the model of an interpretation: `P_o` is the element named by `o`. -/
def valOf (I : Interp W) (P : ℕ) : Set W :=
  if P % 2 = 0 then I.conc (P / 2) else {I.nom (P / 2)}

/-- The model of an interpretation. -/
def modelOf (I : Interp W) : Model sigC W where
  rel R := relOf I R
  val P := valOf I P

theorem valOf_even (I : Interp W) (A : ℕ) : valOf I (2 * A) = I.conc A := by
  have h1 : 2 * A % 2 = 0 := by omega
  have h2 : 2 * A / 2 = A := by omega
  unfold valOf
  rw [ite_eq_left h1, h2]

theorem valOf_odd (I : Interp W) (o : ℕ) : valOf I (2 * o + 1) = {I.nom o} := by
  have h1 : ¬ (2 * o + 1) % 2 = 0 := by omega
  have h2 : (2 * o + 1) / 2 = o := by omega
  unfold valOf
  rw [ite_eq_right h1, h2]

theorem corr_modelOf (I : Interp W) : Corr (modelOf I) I where
  role _ _ _ := Iff.rfl
  conc A x := by
    show x ∈ valOf I (2 * A) ↔ _
    rw [valOf_even]

theorem nomOK_modelOf (I : Interp W) (o : ℕ) : NomOK (modelOf I) I o := by
  intro x
  show x ∈ valOf I (2 * o + 1) ↔ _
  rw [valOf_odd]
  rfl

theorem sat_red_of_sat {C₀ : Concept} {T : TBox} (h : ALCQIO.Satisfiable.{u} C₀ T) :
    GSatisfiable.{u} (red C₀ T) := by
  obtain ⟨Δ, I, hT, d, hd⟩ := h
  have hc := corr_modelOf I
  have hn : ∀ o, NomOK (modelOf I) I o := nomOK_modelOf I
  have hU : ∀ v, ![d, v] ∈ (modelOf I).rel none := fun v => trivial
  refine ⟨Δ, ⟨d⟩, modelOf I, d, (sat_trC hc C₀ (fun o _ => hn o) d).2 hd,
    (sat_noNotU _ d).2 hU, (sat_gconj _ d _).2 fun φ hφ => ?_, (sat_gconj _ d _).2 fun φ hφ => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hφ
    rw [sat_incl hU]
    intro v h1
    rw [sat_trC hc p.1 (fun o _ => hn o)] at h1
    rw [sat_trC hc p.2 (fun o _ => hn o)]
    exact hT p hp h1
  · obtain ⟨o, -, rfl⟩ := List.mem_map.1 hφ
    rw [sat_nomAx hU]
    have : (modelOf I).val (2 * o + 1) = {I.nom o} := by
      ext x
      exact (hn o x).trans Iff.rfl
    rw [this, Set.encard_singleton]

theorem sat_of_sat_red {C₀ : Concept} {T : TBox} (h : GSatisfiable.{u} (red C₀ T)) :
    ALCQIO.Satisfiable.{u} C₀ T := by
  obtain ⟨W, -, M, w, h0, hU, hTs, hNs⟩ := h
  rw [sat_noNotU] at hU
  have hc := corr_interpOf M w
  have hn : ∀ o ∈ allNoms C₀ T, NomOK M (interpOf M w) o := by
    intro o ho
    have := (sat_gconj M w _).1 hNs (nomAx o) (List.mem_map.2 ⟨o, ho, rfl⟩)
    exact nomOK_interpOf M w ((sat_nomAx hU o).1 this)
  refine ⟨W, interpOf M w, fun p hp x hx => ?_, w, ?_⟩
  · have hpn : ∀ o ∈ p.1.noms ++ p.2.noms, NomOK M (interpOf M w) o := fun o ho =>
      hn o (List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, ho⟩))
    have hincl := (sat_incl hU p).1 ((sat_gconj M w _).1 hTs (incl p) (List.mem_map.2 ⟨p, hp, rfl⟩))
    rw [← sat_trC hc p.1 (fun o ho => hpn o (List.mem_append_left _ ho))] at hx
    exact (sat_trC hc p.2 (fun o ho => hpn o (List.mem_append_right _ ho)) x).1 (hincl x hx)
  · exact (sat_trC hc C₀ (fun o ho => hn o (List.mem_append_left _ ho)) w).1 h0

end Correct

/-! ### Size and fragment -/

/-- The words used by the output: `[]`, `[¬]` and `[s]`. -/
def GoodWords : GFml sigC → Prop
  | .prop _ => True
  | .neg φ => GoodWords φ
  | .conj φ ψ => GoodWords φ ∧ GoodWords ψ
  | .gdia _ _ ws args => (ws = [] ∨ ws = [.neg] ∨ ws = [.s]) ∧ ∀ j, GoodWords (args j)

theorem usize_trC : ∀ C : Concept, (trC C).usize ≤ C.size
  | .atom _ => by simp [trC, GFml.usize, Concept.size]
  | .nom _ => by simp [trC, GFml.usize, Concept.size]
  | .neg C => by have := usize_trC C; simp only [trC, GFml.usize, Concept.size]; omega
  | .conj C D => by
    have := usize_trC C
    have := usize_trC D
    simp only [trC, GFml.usize, Concept.size]; omega
  | .atLeast n R C => by
    have := usize_trC C
    have hw : R.word.length ≤ 1 := by cases R <;> simp [Role.word]
    simp only [trC, GFml.usize, Concept.size, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, sigC_nargs]
    omega


theorem usize_incl (p : Concept × Concept) : (incl p).usize ≤ p.1.size + p.2.size + 9 := by
  have h1 := usize_trC p.1
  have h2 := usize_trC p.2
  simp only [incl, GFml.usize, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    one_mul, List.length_nil]
  omega

theorem usize_nomAx (o : ℕ) : (nomAx o).usize = 9 := by
  simp [nomAx, GFml.usize]

theorem length_allNoms (C₀ : Concept) (T : TBox) : (allNoms C₀ T).length ≤ insize C₀ T := by
  have h1 := length_noms_le C₀
  have h2 : ∀ (T : TBox), (T.flatMap fun p => p.1.noms ++ p.2.noms).length ≤
      (T.map fun p => p.1.size + p.2.size + 1).sum := by
    intro T
    induction T with
    | nil => simp
    | cons p T ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      have := length_noms_le p.1
      have := length_noms_le p.2
      omega
  have := h2 T
  simp only [allNoms, insize, List.length_append]
  omega

theorem sum_incl_le (T : TBox) :
    ((T.map incl).map GFml.usize).sum ≤ 9 * (T.map fun p => p.1.size + p.2.size + 1).sum := by
  induction T with
  | nil => simp
  | cons p T ih =>
    simp only [List.map_cons, List.sum_cons]
    have := usize_incl p
    omega

theorem usize_gconj_sum : ∀ l : List (GFml sigC), (gconj l).usize ≤ (l.map GFml.usize).sum + l.length + 5
  | [] => by simp [gconj, gTop, GFml.usize]
  | φ :: l => by
    have := usize_gconj_sum l
    simp only [gconj, GFml.usize, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem usize_red (C₀ : Concept) (T : TBox) : (red C₀ T).usize ≤ 20 * (insize C₀ T + 1) := by
  have h0 := usize_trC C₀
  have h1 := usize_gconj_sum (T.map incl)
  have h2 := sum_incl_le T
  have h3 := usize_gconj_sum ((allNoms C₀ T).map nomAx)
  have h4 : (((allNoms C₀ T).map nomAx).map GFml.usize).sum = 9 * (allNoms C₀ T).length := by
    simp only [List.map_map]
    have : (GFml.usize ∘ nomAx) = fun _ => 9 := funext usize_nomAx
    rw [this]
    simp [mul_comm]
  have h5 := length_allNoms C₀ T
  have h6 : (T.map incl).length ≤ (T.map fun p => p.1.size + p.2.size + 1).sum := by
    rw [List.length_map]
    clear h0 h1 h2 h3 h4 h5
    induction T with
    | nil => simp
    | cons p T ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have hnoU : noNotU.usize = 9 := by simp [noNotU, gTop, GFml.usize]
  have hC₀ := Concept.one_le_size C₀
  simp only [List.length_map] at h3
  simp only [red, GFml.usize, hnoU]
  unfold insize at h5 h6 ⊢
  omega

theorem binary_trC : ∀ C : Concept, (trC C).Binary ∧ GoodWords (trC C)
  | .atom _ => ⟨trivial, trivial⟩
  | .nom _ => ⟨trivial, trivial⟩
  | .neg C => binary_trC C
  | .conj C D => ⟨⟨(binary_trC C).1, (binary_trC D).1⟩, ⟨(binary_trC C).2, (binary_trC D).2⟩⟩
  | .atLeast n R C => by
    refine ⟨⟨rfl, fun _ => (binary_trC C).1⟩, ⟨?_, fun _ => (binary_trC C).2⟩⟩
    cases R <;> simp [Role.word]

theorem binary_gconj : ∀ l : List (GFml sigC), (∀ φ ∈ l, φ.Binary ∧ GoodWords φ) →
    (gconj l).Binary ∧ GoodWords (gconj l)
  | [], _ => ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  | φ :: l, h => by
    have h1 := h φ List.mem_cons_self
    have h2 := binary_gconj l fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

theorem binary_red (C₀ : Concept) (T : TBox) : (red C₀ T).Binary ∧ GoodWords (red C₀ T) := by
  have hT := binary_gconj (T.map incl) (by
    intro φ hφ
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hφ
    have h1 := binary_trC p.1
    have h2 := binary_trC p.2
    exact ⟨⟨rfl, fun _ => ⟨h1.1, h2.1⟩⟩, ⟨Or.inl rfl, fun _ => ⟨h1.2, h2.2⟩⟩⟩)
  have hN := binary_gconj ((allNoms C₀ T).map nomAx) (by
    intro φ hφ
    obtain ⟨o, -, rfl⟩ := List.mem_map.1 hφ
    exact ⟨⟨⟨rfl, fun _ => trivial⟩, ⟨rfl, fun _ => trivial⟩⟩,
      ⟨⟨Or.inl rfl, fun _ => trivial⟩, ⟨Or.inl rfl, fun _ => trivial⟩⟩⟩)
  have h0 := binary_trC C₀
  exact ⟨⟨h0.1, ⟨rfl, fun _ => ⟨trivial, trivial⟩⟩, hT.1, hN.1⟩,
    ⟨h0.2, ⟨Or.inr (Or.inl rfl), fun _ => ⟨trivial, trivial⟩⟩, hT.2, hN.2⟩⟩

/-- **Theorem `mod:th:count`, lower bound.** The reduction maps an `ALCQIO` instance `(C₀, T)` to
a formula of graded `PML(p, s, ¬)` with binary accessibility relations and the words `[]`, `[¬]`,
`[s]` only, of length at most `20 (n + 1)` with unary thresholds, where `n` is the length of the
instance with unary numbers, and `C₀` is satisfiable with respect to `T` iff the formula is
satisfiable. -/
theorem count_lower (C₀ : Concept) (T : TBox) :
    (red C₀ T).Binary ∧ GoodWords (red C₀ T) ∧ (red C₀ T).usize ≤ 20 * (insize C₀ T + 1) ∧
      (ALCQIO.Satisfiable.{u} C₀ T ↔ GSatisfiable.{u} (red C₀ T)) :=
  ⟨(binary_red C₀ T).1, (binary_red C₀ T).2, usize_red C₀ T, sat_red_of_sat, sat_of_sat_red⟩

end PBML

end OpenProblems
