import Dissertation.SCL.Control
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fin.Rev

/-!
# Manuscript 011, §1: extended types and the winning information

Fix a formula `φ` of SCL with the two variables `Fin 2` (`0` is `x`, `1` is `y`) and a
structure `(A, I)`. A position is a control state together with the pair `(s 0, s 1)` of register
values.

* `Pat φ`: the atomic patterns of `φ`, closed under every renaming `Fin 2 → Fin 2` of the
  variables (swaps and identifications). There are at most `4 · size φ` of them.
* `ext1 a`: the *extended 1-type* of an element: its unary atomic facts and one winning bit per
  quantifier occurrence and polarity, for the register that is not overwritten there.
* `ptype s`: the *pair type* of an assignment: its atomic facts, the two extended 1-types and
  whether the two values are equal.
* `mem_W_congr_ptype` (the lemma of §1): whether the Verifier wins at a position is determined by
  the control state and the pair type.

Deviation from the manuscript: the manuscript records bits for the polarity `+` only. We record
both polarities, which costs a factor `2` in the exponent bound and makes the lemma hold at every
position (positions of polarity `−` at quantifiers are unreachable in strong negation normal form).

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace SCL

namespace ExLoop

open Formula Classical

variable {τ : Vocab}

/-- Relation symbols with a variable at each argument place. -/
abbrev Pattern (τ : Vocab) := (R : τ.Sym) × (Fin (τ.arity R) → Fin 2)

/-- The pattern of an atom at a path, renamed by `f`. -/
def patOf (φ : Formula τ (Fin 2)) (x : List Bool × (Fin 2 → Fin 2)) : Option (Pattern τ) :=
  match φ.subAt x.1 with
  | some (rel R ys) => some ⟨R, x.2 ∘ ys⟩
  | _ => none

/-- The patterns of `φ`. -/
noncomputable def patFinset (φ : Formula τ (Fin 2)) : Finset (Pattern τ) :=
  ((φ.paths.toFinset ×ˢ (Finset.univ : Finset (Fin 2 → Fin 2))).image (patOf φ)).eraseNone

theorem mem_patFinset {φ : Formula τ (Fin 2)} {pr : Pattern τ} :
    pr ∈ patFinset φ ↔ ∃ p ys, ∃ f : Fin 2 → Fin 2, φ.subAt p = some (rel pr.1 ys) ∧ pr.2 = f ∘ ys := by
  obtain ⟨R, z⟩ := pr
  simp only [patFinset, Finset.mem_eraseNone, Finset.mem_image, Finset.mem_product,
    List.mem_toFinset, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨p, f, hp, hpat⟩
    unfold patOf at hpat
    cases hs : φ.subAt p with
    | none => simp [hs] at hpat
    | some ψ =>
      simp only [hs] at hpat
      cases ψ <;> simp only [reduceCtorEq] at hpat
      rename_i R' ys
      simp only [Option.some.injEq, Sigma.mk.injEq] at hpat
      obtain ⟨rfl, hz⟩ := hpat
      exact ⟨p, ys, f, hs, (eq_of_heq hz).symm⟩
  · rintro ⟨p, ys, f, hs, hz⟩
    refine ⟨p, f, mem_paths_iff.2 (by simp [hs]), ?_⟩
    simp [patOf, hs, hz]

theorem card_patFinset_le (φ : Formula τ (Fin 2)) : (patFinset φ).card ≤ 4 * φ.size := by
  calc (patFinset φ).card
      ≤ ((φ.paths.toFinset ×ˢ (Finset.univ : Finset (Fin 2 → Fin 2))).image (patOf φ)).card :=
        Finset.card_eraseNone_le _
    _ ≤ (φ.paths.toFinset ×ˢ (Finset.univ : Finset (Fin 2 → Fin 2))).card := Finset.card_image_le
    _ = φ.paths.toFinset.card * 4 := by simp [Finset.card_product]
    _ ≤ φ.paths.length * 4 := Nat.mul_le_mul_right _ (List.toFinset_card_le _)
    _ = 4 * φ.size := by rw [length_paths, Nat.mul_comm]

/-- The patterns of `φ` as a type. -/
abbrev Pat (φ : Formula τ (Fin 2)) := {pr // pr ∈ patFinset φ}

/-- Renaming the variables of a pattern stays among the patterns. -/
def Pat.rename {φ : Formula τ (Fin 2)} (g : Fin 2 → Fin 2) (pr : Pat φ) : Pat φ :=
  ⟨⟨pr.1.1, g ∘ pr.1.2⟩, by
    obtain ⟨p, ys, f, hs, hz⟩ := mem_patFinset.1 pr.2
    exact mem_patFinset.2 ⟨p, ys, g ∘ f, hs, by simp only [hz]; rfl⟩⟩

/-- The pattern of an atom of `φ` itself. -/
def Pat.ofAtom {φ : Formula τ (Fin 2)} {p : List Bool} {R : τ.Sym} {ys : Fin (τ.arity R) → Fin 2}
    (hs : φ.subAt p = some (rel R ys)) : Pat φ :=
  ⟨⟨R, ys⟩, mem_patFinset.2 ⟨p, ys, id, hs, rfl⟩⟩

/-- Quantifier occurrences of `φ`. -/
noncomputable def qFinset (φ : Formula τ (Fin 2)) : Finset (List Bool) :=
  φ.paths.toFinset.filter (IsQuant φ)

theorem mem_qFinset {φ : Formula τ (Fin 2)} {p : List Bool} : p ∈ qFinset φ ↔ IsQuant φ p := by
  simp only [qFinset, Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
  rintro ⟨x, χ, h | h⟩ <;> exact mem_paths_iff.2 (by simp [h])

theorem card_qFinset_le (φ : Formula τ (Fin 2)) : (qFinset φ).card ≤ φ.size :=
  (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans (length_paths φ).le)

/-- Quantifier occurrences as a type. -/
abbrev QIdx (φ : Formula τ (Fin 2)) := {p // p ∈ qFinset φ}

/-- The variable bound at a quantifier occurrence (junk `0` elsewhere). -/
def qvar (φ : Formula τ (Fin 2)) (p : List Bool) : Fin 2 :=
  match φ.subAt p with
  | some (ex x _) => x
  | some (all x _) => x
  | _ => 0

theorem qvar_of_ex {φ : Formula τ (Fin 2)} {p : List Bool} {x : Fin 2} {χ : Formula τ (Fin 2)}
    (h : φ.subAt p = some (ex x χ)) : qvar φ p = x := by simp [qvar, h]

theorem qvar_of_all {φ : Formula τ (Fin 2)} {p : List Bool} {x : Fin 2} {χ : Formula τ (Fin 2)}
    (h : φ.subAt p = some (all x χ)) : qvar φ p = x := by simp [qvar, h]

theorem fin2_eq_or_eq_rev (x y : Fin 2) : y = x ∨ y = x.rev := by
  revert x y; decide

theorem fin2_rev_ne (x : Fin 2) : x.rev ≠ x := by revert x; decide

theorem fin2_eq_rev_iff {α : Type*} (s : Fin 2 → α) : ∀ x : Fin 2, (s x = s x.rev ↔ s 0 = s 1)
  | ⟨0, _⟩ => Iff.rfl
  | ⟨1, _⟩ => eq_comm

/-! ### The winning information of a structure -/

variable (φ : Formula τ (Fin 2)) {A : Type u} (I : τ.Interp A)

/-- The Verifier's winning positions. -/
noncomputable def W : Set (Pos (Fin 2) A) := (arena I φ).attr .ver

/-- Ranks of positions. -/
noncomputable def rk (c : Pos (Fin 2) A) : Ordinal.{u} := (arena I φ).rank .ver c

/-- Extended 1-types. -/
abbrev Ext1 := (Pat φ → Bool) × (QIdx φ × Bool → Bool)

/-- The extended 1-type of `a`: unary atomic facts and the winning bits at quantifier occurrences
with `a` in the register that is not overwritten. -/
noncomputable def ext1 (a : A) : Ext1 φ :=
  (fun pr => decide (I pr.1.1 fun _ => a),
   fun qp => decide ((⟨qp.1.1, fun _ => a, qp.2⟩ : Pos (Fin 2) A) ∈ W φ I))

/-- Pair types: atomic facts, the two extended 1-types and equality. -/
abbrev PType := (Pat φ → Bool) × Ext1 φ × Ext1 φ × Bool

/-- The atomic facts of an assignment. -/
noncomputable def atype (s : Fin 2 → A) : Pat φ → Bool := fun pr => decide (I pr.1.1 (s ∘ pr.1.2))

/-- The pair type of an assignment. -/
noncomputable def ptype (s : Fin 2 → A) : PType φ :=
  (atype φ I s, ext1 φ I (s 0), ext1 φ I (s 1), decide (s 0 = s 1))

/-! Named instances keep type-class search small on products of these types. -/

noncomputable instance instFintypeExt1 : Fintype (Ext1 φ) :=
  inferInstanceAs (Fintype ((Pat φ → Bool) × (QIdx φ × Bool → Bool)))

noncomputable instance instFintypePType : Fintype (PType φ) :=
  inferInstanceAs (Fintype ((Pat φ → Bool) × Ext1 φ × Ext1 φ × Bool))

/-- Swapping the two variables in a pair type. -/
def swapT (t : PType φ) : PType φ := (fun pr => t.1 (pr.rename Fin.rev), t.2.2.1, t.2.1, t.2.2.2)

theorem ptype_swap (s : Fin 2 → A) : ptype φ I (s ∘ Fin.rev) = swapT φ (ptype φ I s) := by
  simp only [ptype, swapT, atype, Pat.rename, Function.comp_apply]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext pr; rfl
  · rfl
  · rfl
  · simp only [Fin.rev]
    by_cases h : s 0 = s 1
    · simp [h]
    · have h' : ¬ s 1 = s 0 := fun h'' => h h''.symm
      simp [h, h']

theorem swapT_swapT (t : PType φ) : swapT φ (swapT φ t) = t := by
  obtain ⟨a, e0, e1, b⟩ := t
  simp only [swapT, Pat.rename]
  congr 1
  funext pr
  congr 1
  apply Subtype.ext
  simp only
  congr 1
  funext k
  simp

variable {φ I}

/-! ### Winning bits at quantifier occurrences -/

theorem quant_owner_moves {q : List Bool} (hq : IsQuant φ q) {s s' : Fin 2 → A}
    (hs : s (qvar φ q).rev = s' (qvar φ q).rev) (pol : Bool) :
    owner I φ ⟨q, s, pol⟩ = owner I φ ⟨q, s', pol⟩ ∧
    ∀ d, Move φ ⟨q, s, pol⟩ d ↔ Move φ ⟨q, s', pol⟩ d := by
  have hupd : ∀ a : A, Function.update s (qvar φ q) a = Function.update s' (qvar φ q) a := by
    intro a
    funext z
    rcases fin2_eq_or_eq_rev (qvar φ q) z with rfl | rfl
    · simp
    · simp [Function.update_of_ne (fin2_rev_ne _), hs]
  obtain ⟨x, χ, h | h⟩ := hq
  · have hx := qvar_of_ex h
    refine ⟨by simp [owner, h], fun d => ?_⟩
    simp only [Move, h]
    rw [hx] at hupd
    simp only [hupd]
  · have hx := qvar_of_all h
    refine ⟨by simp [owner, h], fun d => ?_⟩
    simp only [Move, h]
    rw [hx] at hupd
    simp only [hupd]

/-- At a quantifier occurrence only the surviving register matters. -/
theorem mem_W_quant_congr {q : List Bool} (hq : IsQuant φ q) {s s' : Fin 2 → A}
    (hs : s (qvar φ q).rev = s' (qvar φ q).rev) (pol : Bool) :
    (⟨q, s, pol⟩ : Pos (Fin 2) A) ∈ W φ I ↔ (⟨q, s', pol⟩ : Pos (Fin 2) A) ∈ W φ I :=
  (arena I φ).mem_attr_congr (quant_owner_moves (I := I) hq hs pol).1
    (quant_owner_moves (I := I) hq hs pol).2

theorem rk_quant_congr {q : List Bool} (hq : IsQuant φ q) {s s' : Fin 2 → A}
    (hs : s (qvar φ q).rev = s' (qvar φ q).rev) (pol : Bool) :
    rk φ I ⟨q, s, pol⟩ = rk φ I ⟨q, s', pol⟩ :=
  (arena I φ).rank_congr (quant_owner_moves (I := I) hq hs pol).1
    (quant_owner_moves (I := I) hq hs pol).2

/-- The winning bit of `a` at a quantifier occurrence. -/
theorem mem_W_quant_iff_bit {q : List Bool} (hq : IsQuant φ q) (s : Fin 2 → A) (pol : Bool) :
    (⟨q, s, pol⟩ : Pos (Fin 2) A) ∈ W φ I ↔
      (ext1 φ I (s (qvar φ q).rev)).2 (⟨q, mem_qFinset.2 hq⟩, pol) = true := by
  simp only [ext1, decide_eq_true_eq]
  exact mem_W_quant_congr (I := I) (s' := fun _ => s (qvar φ q).rev) hq rfl pol

/-! ### The lemma of §1: winning is determined by the pair type -/

theorem atomEquiv_of_ptype {s s' : Fin 2 → A} (h : ptype φ I s = ptype φ I s') :
    AtomEquiv φ I s I s' := by
  simp only [ptype, Prod.mk.injEq] at h
  obtain ⟨hat, _, _, heq⟩ := h
  refine ⟨fun p R ys hs => ?_, fun p x y _ => ?_⟩
  · have := congrFun hat (Pat.ofAtom hs)
    simp only [atype, Pat.ofAtom] at this
    exact decide_eq_decide.mp this
  · rcases fin2_eq_or_eq_rev x y with rfl | rfl
    · simp
    · have h01 : (s 0 = s 1 ↔ s' 0 = s' 1) := by simpa using heq
      rw [fin2_eq_rev_iff s x, fin2_eq_rev_iff s' x]
      exact h01

/-- **Lemma (manuscript 011, §1).** Whether the Verifier wins at a position depends only on its
control state and the pair type of its assignment. -/
theorem mem_W_congr_ptype {s s' : Fin 2 → A} (h : ptype φ I s = ptype φ I s') (p : List Bool)
    (pol : Bool) :
    (⟨p, s, pol⟩ : Pos (Fin 2) A) ∈ W φ I → (⟨p, s', pol⟩ : Pos (Fin 2) A) ∈ W φ I := by
  intro hW
  have hx := (arena I φ).mem_attrUntil_of_mem_attr {c | IsQuant φ c.path} hW
  refine local_transfer (atomEquiv_of_ptype h) hx ?_
  rintro y ⟨hyq, hyW, _⟩ hya _
  obtain ⟨yp, ya, ypol⟩ := y
  simp only at hyq hya
  subst hya
  change (⟨yp, ya, ypol⟩ : Pos (Fin 2) A) ∈ W φ I at hyW
  change (⟨yp, s', ypol⟩ : Pos (Fin 2) A) ∈ W φ I
  rw [mem_W_quant_iff_bit hyq] at hyW ⊢
  simp only [ptype, Prod.mk.injEq] at h
  obtain ⟨_, h0, h1, _⟩ := h
  have hext : ∀ r : Fin 2, ext1 φ I (ya r) = ext1 φ I (s' r) := by
    intro r
    rcases fin2_eq_or_eq_rev 0 r with rfl | rfl
    · exact h0
    · exact h1
  rw [hext] at hyW
  exact hyW

theorem mem_W_iff_of_ptype {s s' : Fin 2 → A} (h : ptype φ I s = ptype φ I s') (p : List Bool)
    (pol : Bool) :
    (⟨p, s, pol⟩ : Pos (Fin 2) A) ∈ W φ I ↔ (⟨p, s', pol⟩ : Pos (Fin 2) A) ∈ W φ I :=
  ⟨mem_W_congr_ptype h p pol, mem_W_congr_ptype h.symm p pol⟩

end ExLoop

end SCL

end Dissertation
