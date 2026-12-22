import OpenProblems.AlgUpper.Defs
import Mathlib.Tactic.IntervalCases

/-!
# 001, upper bound: 2-types of a structure and the base equations

Basic facts about the complete atomic 2-types `tpOf S M a b` and the profiles `prof S M a` of a
structure, and `lower_holds_iff`: the base equations (arity at most two) hold in a structure exactly
when, at every element, the binary equations hold on every 2-type of its profile support, the unary
equations hold on its unary type and each projection `P = ∃Q` with binary `Q` is decided by its
support; and the nullary equations hold for the nullary values and the realized unary types
(Section "The upper bound", paragraph "Completion and bounds": binary equations are pointwise on
a complete atomic 2-type, and a projected binary witness condition is tested by the support).
-/

noncomputable section

open Classical

namespace OpenProblems

namespace AlgUpper

variable {S : Sys}

section Types

theorem Ty.rev_rev (τ : Ty S) : τ.rev.rev = τ := rfl

theorem Ty.diag_dia (υ : UT S) : (Ty.diag υ).dia = true := rfl

theorem Ty.diag_s (υ : UT S) : (Ty.diag υ).s = υ := rfl

theorem Ty.rev_diag (υ : UT S) : (Ty.diag υ).rev = Ty.diag υ := rfl

theorem Ty.rev_dia (τ : Ty S) : τ.rev.dia = τ.dia := rfl

theorem Ty.rev_s (τ : Ty S) : τ.rev.s = τ.t := rfl

theorem Ty.rev_t (τ : Ty S) : τ.rev.t = τ.s := rfl

theorem Ty.rev_r12 (τ : Ty S) (p : ℕ) : τ.rev.r12 p = τ.r21 p := rfl

theorem Ty.rev_r21 (τ : Ty S) (p : ℕ) : τ.rev.r21 p = τ.r12 p := rfl

theorem Ty.rev_injective : Function.Injective (Ty.rev : Ty S → Ty S) := fun _ _ h =>
  congrArg Ty.rev h

theorem Ty.rev_inj {τ σ : Ty S} : τ.rev = σ.rev ↔ τ = σ := Ty.rev_injective.eq_iff

theorem Ty.diag_injective : Function.Injective (Ty.diag : UT S → Ty S) := fun _ _ h => by
  have := congrArg Ty.s h
  simpa [Ty.diag_s] using this

end Types

section Structures

variable {A : Type*} (M : ℕ → List A → Prop)

theorem tpOf_dia (a b : A) : (tpOf S M a b).dia = decide (a = b) := rfl

theorem tpOf_s (a b : A) : (tpOf S M a b).s = utOf S M a := rfl

theorem tpOf_t (a b : A) : (tpOf S M a b).t = utOf S M b := rfl

theorem tpOf_self (a : A) : tpOf S M a a = Ty.diag (utOf S M a) := by
  simp only [tpOf, Ty.diag, decide_true]
  rfl

theorem tpOf_rev (a b : A) : (tpOf S M a b).rev = tpOf S M b a := by
  simp only [tpOf, Ty.rev]
  congr 1
  exact decide_eq_decide.mpr eq_comm

theorem tpOf_dia_false {a b : A} (h : a ≠ b) : (tpOf S M a b).dia = false := by
  simp [tpOf, h]

theorem tpOf_dia_true_iff {a b : A} : (tpOf S M a b).dia = true ↔ a = b := by
  simp [tpOf]

theorem r12_tpOf {p : ℕ} (hp : p ∈ S.B2) (a b : A) :
    (tpOf S M a b).r12 p = decide (M p [a, b]) := by
  simp [Ty.r12, hp, tpOf]

theorem r21_tpOf {p : ℕ} (hp : p ∈ S.B2) (a b : A) :
    (tpOf S M a b).r21 p = decide (M p [b, a]) := by
  simp [Ty.r21, hp, tpOf]

theorem u_utOf {p : ℕ} (hp : p ∈ S.U1) (a : A) : (utOf S M a).u p = decide (M p [a]) := by
  simp [UT.u, hp, utOf]

theorem d_utOf {p : ℕ} (hp : p ∈ S.B2) (a : A) : (utOf S M a).d p = decide (M p [a, a]) := by
  simp [UT.d, hp, utOf]

theorem prof_ne_zero_iff (a : A) (τ : Ty S) : prof S M a τ ≠ 0 ↔ ∃ b, tpOf S M a b = τ := by
  rw [prof, Set.encard_ne_zero]
  rfl

theorem prof_eq_zero_iff (a : A) (τ : Ty S) : prof S M a τ = 0 ↔ ∀ b, tpOf S M a b ≠ τ := by
  have := prof_ne_zero_iff M a τ
  constructor
  · intro h b hb
    exact this.mpr ⟨b, hb⟩ h
  · intro h
    by_contra h'
    obtain ⟨b, hb⟩ := this.mp h'
    exact h b hb

theorem s_of_prof_ne_zero {a : A} {τ : Ty S} (h : prof S M a τ ≠ 0) : τ.s = utOf S M a := by
  obtain ⟨b, rfl⟩ := (prof_ne_zero_iff M a τ).mp h
  rfl

/-- A diagonal type is realized at `a` at most once. -/
theorem prof_le_one_of_dia {a : A} {τ : Ty S} (h : τ.dia = true) : prof S M a τ ≤ 1 := by
  rw [prof, Set.encard_le_one_iff]
  intro b c hb hc
  have hb' : a = b := (tpOf_dia_true_iff M).mp (by rw [hb]; exact h)
  have hc' : a = c := (tpOf_dia_true_iff M).mp (by rw [hc]; exact h)
  rw [← hb', ← hc']

theorem prof_diag (a : A) : prof S M a (Ty.diag (utOf S M a)) = 1 := by
  rw [prof, Set.encard_eq_one]
  refine ⟨a, Set.ext fun b => ?_⟩
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    have : (tpOf S M a b).dia = true := by rw [h]; rfl
    exact ((tpOf_dia_true_iff M).mp this).symm
  · intro h
    subst h
    exact tpOf_self M _

end Structures

section Membership

theorem mem_flatMap_preds {e : Eqn} (he : e ∈ S.eqs) {p : ℕ} (hp : p ∈ e.preds) :
    p ∈ (S.eqs.flatMap Eqn.preds).toFinset := by
  simp only [List.mem_toFinset, List.mem_flatMap]
  exact ⟨e, he, hp⟩

theorem mem_U1 {e : Eqn} (he : e ∈ S.eqs) {p : ℕ} (hp : p ∈ e.preds) (h : S.ar p = 1) :
    p ∈ S.U1 := Finset.mem_filter.mpr ⟨mem_flatMap_preds he hp, h⟩

theorem mem_B2 {e : Eqn} (he : e ∈ S.eqs) {p : ℕ} (hp : p ∈ e.preds) (h : S.ar p = 2) :
    p ∈ S.B2 := Finset.mem_filter.mpr ⟨mem_flatMap_preds he hp, h⟩

theorem mem_N0 {e : Eqn} (he : e ∈ S.eqs) {p : ℕ} (hp : p ∈ e.preds) (h : S.ar p = 0) :
    p ∈ S.N0 := by
  refine Finset.mem_filter.mpr ⟨?_, h⟩
  simp only [Sys.preds, List.mem_toFinset, List.mem_append, List.mem_flatMap]
  exact Or.inl ⟨e, he, hp⟩

theorem mem_N0_nul {pb : ℕ × Bool} (h : pb ∈ S.nul) (hS : S.WF) : pb.1 ∈ S.N0 := by
  refine Finset.mem_filter.mpr ⟨?_, hS.2 pb h⟩
  simp only [Sys.preds, List.mem_toFinset, List.mem_append, List.mem_map]
  exact Or.inr ⟨pb, h, rfl⟩

end Membership

section Lists

variable {A : Type*}

theorem forall_len0 {P : List A → Prop} : (∀ l : List A, l.length = 0 → P l) ↔ P [] :=
  ⟨fun h => h [] rfl, fun h l hl => by rw [List.length_eq_zero_iff.mp hl]; exact h⟩

theorem forall_len1 {P : List A → Prop} : (∀ l : List A, l.length = 1 → P l) ↔ ∀ a, P [a] := by
  constructor
  · intro h a
    exact h [a] rfl
  · intro h l hl
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
    exact h a

theorem forall_len2 {P : List A → Prop} :
    (∀ l : List A, l.length = 2 → P l) ↔ ∀ a b, P [a, b] := by
  constructor
  · intro h a b
    exact h [a, b] rfl
  · intro h l hl
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
    exact h a b

theorem forall_pair_len2 {P : List A → A → A → Prop} :
    (∀ (l : List A) (a b : A), l.length + 2 = 2 → P l a b) ↔ ∀ a b, P [] a b := by
  constructor
  · intro h a b
    exact h [] a b rfl
  · intro h l a b hl
    rw [List.length_eq_zero_iff.mp (by omega : l.length = 0)]
    exact h a b

end Lists

section Lower

variable {A : Type*} (M : ℕ → List A → Prop)

/-- The nullary values of a structure. -/
def nulvOf (p : ℕ) : Bool := decide (M p [])

/-- The unary types realized in a structure. -/
def realizedOf (S : Sys) (υ : UT S) : Prop := ∃ a, utOf S M a = υ

theorem bool_eq_iff {x y : Prop} : decide x = decide y ↔ (x ↔ y) := decide_eq_decide

/-- For a single base equation, `Holds` is equivalent to the type-level checks. -/
theorem eqn_lower_iff {e : Eqn} (he : e ∈ S.eqs) (hwf : e.WF S.ar) (hh : e.height S.ar ≤ 2) :
    e.Holds S.ar M ↔
      (∀ a, e.unOK S (utOf S M a) ∧ e.projOK S (utOf S M a) (fun τ => prof S M a τ ≠ 0) ∧
        ∀ b, e.binOK S (tpOf S M a b)) ∧ e.nulOK S (nulvOf M) (realizedOf M S) := by
  have mU : ∀ p ∈ e.preds, S.ar p = 1 → p ∈ S.U1 := fun p hp h => mem_U1 he hp h
  have mB : ∀ p ∈ e.preds, S.ar p = 2 → p ∈ S.B2 := fun p hp h => mem_B2 he hp h
  cases e with
  | copy p q =>
    simp only [Eqn.WF] at hwf
    simp only [Eqn.height] at hh
    simp only [Eqn.Holds, Eqn.unOK, Eqn.projOK, Eqn.binOK, Eqn.nulOK, and_true, true_and]
    have hp : p ∈ [p, q] := by simp
    have hq : q ∈ [p, q] := by simp
    interval_cases h : S.ar p
    · simp only [forall_len0, nulvOf, bool_eq_iff]
      constructor
      · intro H
        exact ⟨fun a => ⟨by omega, fun _ h => by omega⟩, fun _ => H⟩
      · intro H
        exact H.2 (by trivial)
    · rw [forall_len1]
      constructor
      · intro H
        refine ⟨fun a => ⟨fun _ => ?_, fun _ h' => by omega⟩, fun h' => by omega⟩
        rw [u_utOf M (mU p hp h) a, u_utOf M (mU q hq (by omega)) a, bool_eq_iff]
        exact H a
      · intro H a
        have := (H.1 a).1 rfl
        rwa [u_utOf M (mU p hp h) a, u_utOf M (mU q hq (by omega)) a, bool_eq_iff] at this
    · rw [forall_len2]
      constructor
      · intro H
        refine ⟨fun a => ⟨fun h' => by omega, fun b _ => ?_⟩, fun h' => by omega⟩
        rw [r12_tpOf M (mB p hp h), r12_tpOf M (mB q hq (by omega)), bool_eq_iff]
        exact H a b
      · intro H a b
        have := (H.1 a).2 b rfl
        rwa [r12_tpOf M (mB p hp h), r12_tpOf M (mB q hq (by omega)), bool_eq_iff] at this
  | neg p q =>
    simp only [Eqn.WF] at hwf
    simp only [Eqn.height] at hh
    simp only [Eqn.Holds, Eqn.unOK, Eqn.projOK, Eqn.binOK, Eqn.nulOK, and_true, true_and]
    have hp : p ∈ [p, q] := by simp
    have hq : q ∈ [p, q] := by simp
    interval_cases h : S.ar p
    · simp only [forall_len0, nulvOf]
      constructor
      · intro H
        refine ⟨fun a => ⟨by omega, fun _ h => by omega⟩, fun _ => ?_⟩
        by_cases hq' : M q [] <;> simp [hq', H]
      · intro H
        have := H.2 (by trivial)
        by_cases hq' : M q [] <;> simp_all
    · rw [forall_len1]
      constructor
      · intro H
        refine ⟨fun a => ⟨fun _ => ?_, fun _ h' => by omega⟩, fun h' => by omega⟩
        rw [u_utOf M (mU p hp h) a, u_utOf M (mU q hq (by omega)) a]
        by_cases hq' : M q [a] <;> simp [hq', H a]
      · intro H a
        have := (H.1 a).1 rfl
        rw [u_utOf M (mU p hp h) a, u_utOf M (mU q hq (by omega)) a] at this
        by_cases hq' : M q [a] <;> simp_all
    · rw [forall_len2]
      constructor
      · intro H
        refine ⟨fun a => ⟨fun h' => by omega, fun b _ => ?_⟩, fun h' => by omega⟩
        rw [r12_tpOf M (mB p hp h), r12_tpOf M (mB q hq (by omega))]
        by_cases hq' : M q [a, b] <;> simp [hq', H a b]
      · intro H a b
        have := (H.1 a).2 b rfl
        rw [r12_tpOf M (mB p hp h), r12_tpOf M (mB q hq (by omega))] at this
        by_cases hq' : M q [a, b] <;> simp_all
  | inter p q r =>
    simp only [Eqn.WF] at hwf
    simp only [Eqn.height] at hh
    simp only [Eqn.Holds, Eqn.unOK, Eqn.projOK, Eqn.binOK, Eqn.nulOK, and_true, true_and]
    have hp : p ∈ [p, q, r] := by simp
    have hq : q ∈ [p, q, r] := by simp
    have hr : r ∈ [p, q, r] := by simp
    interval_cases h : S.ar p
    · simp only [forall_len0, nulvOf]
      constructor
      · intro H
        refine ⟨fun a => ⟨by omega, fun _ h => by omega⟩, fun _ => ?_⟩
        by_cases hq' : M q [] <;> by_cases hr' : M r [] <;> simp [hq', hr', H]
      · intro H
        have := H.2 (by trivial)
        by_cases hq' : M q [] <;> by_cases hr' : M r [] <;> simp_all
    · rw [forall_len1]
      constructor
      · intro H
        refine ⟨fun a => ⟨fun _ => ?_, fun _ h' => by omega⟩, fun h' => by omega⟩
        rw [u_utOf M (mU p hp h) a, u_utOf M (mU q hq (by omega)) a,
          u_utOf M (mU r hr (by omega)) a]
        by_cases hq' : M q [a] <;> by_cases hr' : M r [a] <;> simp [hq', hr', H a]
      · intro H a
        have := (H.1 a).1 rfl
        rw [u_utOf M (mU p hp h) a, u_utOf M (mU q hq (by omega)) a,
          u_utOf M (mU r hr (by omega)) a] at this
        by_cases hq' : M q [a] <;> by_cases hr' : M r [a] <;> simp_all
    · rw [forall_len2]
      constructor
      · intro H
        refine ⟨fun a => ⟨fun h' => by omega, fun b _ => ?_⟩, fun h' => by omega⟩
        rw [r12_tpOf M (mB p hp h), r12_tpOf M (mB q hq (by omega)),
          r12_tpOf M (mB r hr (by omega))]
        by_cases hq' : M q [a, b] <;> by_cases hr' : M r [a, b] <;> simp [hq', hr', H a b]
      · intro H a b
        have := (H.1 a).2 b rfl
        rw [r12_tpOf M (mB p hp h), r12_tpOf M (mB q hq (by omega)),
          r12_tpOf M (mB r hr (by omega))] at this
        by_cases hq' : M q [a, b] <;> by_cases hr' : M r [a, b] <;> simp_all
  | swap p q =>
    simp only [Eqn.WF] at hwf
    simp only [Eqn.height] at hh
    have h2 : S.ar p = 2 := by omega
    have hp : p ∈ [p, q] := by simp
    have hq : q ∈ [p, q] := by simp
    constructor
    · intro H
      refine ⟨fun a => ⟨trivial, trivial, fun b _ => ?_⟩, trivial⟩
      rw [r12_tpOf M (mB p hp h2), r21_tpOf M (mB q hq (by omega)), bool_eq_iff]
      exact H [] a b (by simp [h2])
    · rintro ⟨H, -⟩ l a b hl
      have hl0 : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst hl0
      have := (H a).2.2 b h2
      rwa [r12_tpOf M (mB p hp h2), r21_tpOf M (mB q hq (by omega)), bool_eq_iff] at this
  | eq p q =>
    simp only [Eqn.WF] at hwf
    simp only [Eqn.height] at hh
    have h2 : S.ar p = 2 := by omega
    have hp : p ∈ [p, q] := by simp
    have hq : q ∈ [p, q] := by simp
    constructor
    · intro H
      refine ⟨fun a => ⟨trivial, trivial, fun b _ => ?_⟩, trivial⟩
      rw [r12_tpOf M (mB p hp h2), r12_tpOf M (mB q hq (by omega)), tpOf_dia]
      have := H [] a b (by simp [h2])
      by_cases hq' : M q [a, b] <;> by_cases hab : a = b <;> simp_all
    · rintro ⟨H, -⟩ l a b hl
      have hl0 : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst hl0
      have := (H a).2.2 b h2
      rw [r12_tpOf M (mB p hp h2), r12_tpOf M (mB q hq (by omega)), tpOf_dia] at this
      show M p [a, b] ↔ M q [a, b] ∧ a = b
      by_cases hq' : M q [a, b] <;> by_cases hab : a = b <;> simp_all
  | proj p q =>
    simp only [Eqn.WF] at hwf
    simp only [Eqn.height] at hh
    have hp : p ∈ [p, q] := by simp
    have hq : q ∈ [p, q] := by simp
    rcases Nat.lt_or_ge (S.ar p) 1 with h0 | h1
    · have hp0 : S.ar p = 0 := by omega
      have hq1 : S.ar q = 1 := by omega
      have key : (M p [] ↔ ∃ a, M q [a]) ↔
          (nulvOf M p = true ↔ ∃ υ, realizedOf M S υ ∧ υ.u q = true) := by
        have e2 : (∃ a, M q [a]) ↔ ∃ υ, realizedOf M S υ ∧ υ.u q = true := by
          constructor
          · rintro ⟨a, ha⟩
            exact ⟨_, ⟨a, rfl⟩, by rw [u_utOf M (mU q hq hq1)]; simpa using ha⟩
          · rintro ⟨_, ⟨a, rfl⟩, ha⟩
            rw [u_utOf M (mU q hq hq1)] at ha
            exact ⟨a, by simpa using ha⟩
        rw [e2]
        simp [nulvOf]
      constructor
      · intro H
        exact ⟨fun a => ⟨trivial, fun h => by omega, fun b => trivial⟩,
          fun _ => key.mp (H [] (by simp [hp0]))⟩
      · rintro ⟨-, H⟩ l hl
        have hl0 : l = [] := List.length_eq_zero_iff.mp (by omega)
        subst hl0
        exact key.mpr (H hq1)
    · have hp1 : S.ar p = 1 := by omega
      have hq2 : S.ar q = 2 := by omega
      have key : ∀ a, (M p [a] ↔ ∃ b, M q [a, b]) ↔
          ((utOf S M a).u p = true ↔ ∃ τ, prof S M a τ ≠ 0 ∧ τ.r12 q = true) := by
        intro a
        have e2 : (∃ b, M q [a, b]) ↔ ∃ τ, prof S M a τ ≠ 0 ∧ τ.r12 q = true := by
          constructor
          · rintro ⟨b, hb⟩
            exact ⟨tpOf S M a b, (prof_ne_zero_iff M a _).mpr ⟨b, rfl⟩,
              by rw [r12_tpOf M (mB q hq hq2)]; simpa using hb⟩
          · rintro ⟨τ, hτ, hτq⟩
            obtain ⟨b, rfl⟩ := (prof_ne_zero_iff M a τ).mp hτ
            rw [r12_tpOf M (mB q hq hq2)] at hτq
            exact ⟨b, by simpa using hτq⟩
        rw [e2, u_utOf M (mU p hp hp1)]
        simp
      constructor
      · intro H
        exact ⟨fun a => ⟨trivial, fun _ => (key a).mp (H [a] (by simp [hp1])), fun b => trivial⟩,
          fun h => by omega⟩
      · rintro ⟨H, -⟩ l hl
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by omega : l.length = 1)
        exact (key a).mpr ((H a).2.1 hq2)

/-- Higher-arity equations impose no type-level check. -/
theorem eqn_checks_of_high {e : Eqn} (hwf : e.WF S.ar) (hh : 3 ≤ e.height S.ar) (υ : UT S)
    (P : Ty S → Prop) (τ : Ty S) (ν : ℕ → Bool) (R : UT S → Prop) :
    e.unOK S υ ∧ e.projOK S υ P ∧ e.binOK S τ ∧ e.nulOK S ν R := by
  cases e with
  | copy p q =>
    simp only [Eqn.height] at hh
    simp only [Eqn.unOK, Eqn.projOK, Eqn.binOK, Eqn.nulOK]
    exact ⟨fun h => by omega, trivial, fun h => by omega, fun h => by omega⟩
  | neg p q =>
    simp only [Eqn.height] at hh
    simp only [Eqn.unOK, Eqn.projOK, Eqn.binOK, Eqn.nulOK]
    exact ⟨fun h => by omega, trivial, fun h => by omega, fun h => by omega⟩
  | inter p q r =>
    simp only [Eqn.height] at hh
    simp only [Eqn.unOK, Eqn.projOK, Eqn.binOK, Eqn.nulOK]
    exact ⟨fun h => by omega, trivial, fun h => by omega, fun h => by omega⟩
  | swap p q =>
    simp only [Eqn.height] at hh
    simp only [Eqn.unOK, Eqn.projOK, Eqn.binOK, Eqn.nulOK]
    exact ⟨trivial, trivial, fun h => by omega, trivial⟩
  | eq p q =>
    simp only [Eqn.height] at hh
    simp only [Eqn.unOK, Eqn.projOK, Eqn.binOK, Eqn.nulOK]
    exact ⟨trivial, trivial, fun h => by omega, trivial⟩
  | proj p q =>
    simp only [Eqn.height] at hh
    simp only [Eqn.unOK, Eqn.projOK, Eqn.binOK, Eqn.nulOK]
    exact ⟨trivial, fun h => by omega, trivial, fun h => by omega⟩

/-- **Base equations as type-level checks.** -/
theorem lower_holds_iff (hS : S.WF) :
    (∀ e ∈ S.lower, e.Holds S.ar M) ↔
      (∀ a, BaseOK S (utOf S M a) (fun τ => prof S M a τ ≠ 0)) ∧
        ∀ e ∈ S.eqs, e.nulOK S (nulvOf M) (realizedOf M S) := by
  have hl : ∀ e, e ∈ S.lower ↔ e ∈ S.eqs ∧ e.height S.ar ≤ 2 := by
    intro e
    simp [Sys.lower, List.mem_filter]
  constructor
  · intro H
    refine ⟨fun a e he => ?_, fun e he => ?_⟩
    · by_cases hh : e.height S.ar ≤ 2
      · have := (eqn_lower_iff M he (hS.1 e he) hh).mp (H e ((hl e).mpr ⟨he, hh⟩))
        refine ⟨(this.1 a).1, (this.1 a).2.1, fun τ hτ => ?_⟩
        obtain ⟨b, rfl⟩ := (prof_ne_zero_iff M a τ).mp hτ
        exact (this.1 a).2.2 b
      · have := eqn_checks_of_high (hS.1 e he) (by omega)
        exact ⟨(this (utOf S M a) (fun _ => True) (Ty.diag (utOf S M a)) (nulvOf M)
          (realizedOf M S)).1, (this (utOf S M a) _ (Ty.diag (utOf S M a)) (nulvOf M)
          (realizedOf M S)).2.1, fun τ _ => (this (utOf S M a) (fun _ => True) τ (nulvOf M)
          (realizedOf M S)).2.2.1⟩
    · by_cases hh : e.height S.ar ≤ 2
      · exact ((eqn_lower_iff M he (hS.1 e he) hh).mp (H e ((hl e).mpr ⟨he, hh⟩))).2
      · obtain ⟨-, -, -, h⟩ := eqn_checks_of_high (hS.1 e he) (by omega) (S := S)
          ⟨fun _ => false, fun _ => false⟩ (fun _ => True)
          ⟨false, ⟨fun _ => false, fun _ => false⟩, ⟨fun _ => false, fun _ => false⟩,
            fun _ => false, fun _ => false⟩ (nulvOf M) (realizedOf M S)
        exact h
  · rintro ⟨H1, H2⟩ e he
    rw [hl] at he
    refine (eqn_lower_iff M he.1 (hS.1 e he.1) he.2).mpr ⟨fun a => ?_, H2 e he.1⟩
    obtain ⟨h1, h2, h3⟩ := H1 a e he.1
    exact ⟨h1, h2, fun b => h3 _ ((prof_ne_zero_iff M a _).mpr ⟨b, rfl⟩)⟩

end Lower

end AlgUpper

end OpenProblems
