import Dissertation.UGF1.Tables
import Mathlib.Data.Finset.Prod

/-!
# UGF₁ (manuscript 005): eliminating pairs of types

The type elimination of 005, §3.1–3.2, for a left and a right normal form.

**How the joint vocabulary is represented.** 005 picks the fresh predicates of the two sides
disjoint, and works over `σ_L ∪ σ_R`. Here both normal forms live in `extV τ ℕ`, whose fresh
symbols are named by formulas, and the two sides may name the same formula. So a joint model is
a *pair* of `extV τ ℕ`-structures on one domain that agree on the common original symbols
`σ₀ = inl '' S0` (`Joint`). A compatible table is likewise a pair of tables on the same positions
(`Compat`): 005's "merging an admissible left table and an admissible right table" after
Definition `int:def:compatible`.

* `Setup`: the two normal forms, their vocabularies `σL`, `σR`, the common original symbols `S0`,
  and the size `w` of the variable pool used by the separators.
* `piL`, `piR`: the admissible 1-types `Π_L`, `Π_R`.
* `Z0`, `Compat`, `Active`, `Wit`, `leftDef`, `defective`: Definitions `int:def:admissible` and
  `int:def:compatible`.
* `Zr i`: the rounds of §3.2; `Zs`: the fixed point `Z*` (`not_defective_Zs`).
* `Passes`: the test of Lemma `int:lem:fixed`.
* `passes_of_joint`: **Lemma `int:lem:fixed`, (⇒)**.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace UGF

open Fml

open scoped Classical

variable {τ : Vocab}

/-- Pairs `(π, π')` of a left and a right 1-type. -/
abbrev Pair (τ : Vocab) := Finset (extV τ ℕ).Sym × Finset (extV τ ℕ).Sym

/-- The data of a type elimination. -/
structure Setup (τ : Vocab) where
  σL : Finset (extV τ ℕ).Sym
  σR : Finset (extV τ ℕ).Sym
  S0 : Finset τ.Sym
  nL : NF (extV τ ℕ) ℕ
  nR : NF (extV τ ℕ) ℕ
  w : ℕ

/-- The converse of a set of pairs. -/
noncomputable def swapZ (Z : Finset (Pair τ)) : Finset (Pair τ) := Z.image Prod.swap

theorem mem_swapZ {Z : Finset (Pair τ)} {p : Pair τ} : p ∈ swapZ Z ↔ p.swap ∈ Z := by
  simp only [swapZ, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa using hq
  · intro h
    exact ⟨p.swap, h, Prod.swap_swap p⟩

namespace Setup

variable (S : Setup τ)

/-- Left and right exchanged. -/
def swap : Setup τ := ⟨S.σR, S.σL, S.S0, S.nR, S.nL, S.w⟩

/-- The common symbols `σ₀`. -/
noncomputable def σ0 : Finset (extV τ ℕ).Sym := S.S0.image Sum.inl

theorem mem_σ0 {R : (extV τ ℕ).Sym} : R ∈ S.σ0 ↔ ∃ R₀ ∈ S.S0, Sum.inl R₀ = R := by
  simp [σ0]

/-- The conditions on a setup. -/
structure OK : Prop where
  ar : ∀ R, 0 < τ.arity R
  L : NFok S.nL S.σL
  R : NFok S.nR S.σR
  h0L : S.σ0 ⊆ S.σL
  h0R : S.σ0 ⊆ S.σR
  TL : S.nL.T ≠ []
  TR : S.nR.T ≠ []
  w1 : 1 ≤ S.w
  wL : ∀ r ∈ S.nL.I, r.β.freeVars.card ≤ S.w
  wR : ∀ r ∈ S.nR.I, r.β.freeVars.card ≤ S.w

variable {S}

theorem OK.swap (h : S.OK) : S.swap.OK :=
  ⟨h.ar, h.R, h.L, h.h0R, h.h0L, h.TR, h.TL, h.w1, h.wR, h.wL⟩

theorem OK.arν (h : S.OK) : ∀ R, 0 < (extV τ ℕ).arity R := extV_arity_pos h.ar

variable (S)

/-- The admissible 1-types over `σ` for `n`. -/
noncomputable def piOf (σ : Finset (extV τ ℕ).Sym) (n : NF (extV τ ℕ) ℕ) :
    Finset (Finset (extV τ ℕ).Sym) :=
  σ.powerset.filter fun π => Adm n (oneT π)

/-- `Π_L`. -/
noncomputable def piL : Finset (Finset (extV τ ℕ).Sym) := piOf S.σL S.nL

/-- `Π_R`. -/
noncomputable def piR : Finset (Finset (extV τ ℕ).Sym) := piOf S.σR S.nR

theorem mem_piOf {σ : Finset (extV τ ℕ).Sym} {n : NF (extV τ ℕ) ℕ} {π : Finset (extV τ ℕ).Sym} :
    π ∈ piOf σ n ↔ π ⊆ σ ∧ Adm n (oneT π) := by
  simp [piOf]

/-- `Z₀`: the pairs of admissible 1-types that agree on `σ₀`. -/
noncomputable def Z0 : Finset (Pair τ) :=
  (S.piL ×ˢ S.piR).filter fun p => p.1 ∩ S.σ0 = p.2 ∩ S.σ0

theorem mem_Z0 {p : Pair τ} :
    p ∈ S.Z0 ↔ (p.1 ∈ S.piL ∧ p.2 ∈ S.piR) ∧ p.1 ∩ S.σ0 = p.2 ∩ S.σ0 := by
  simp [Z0]

theorem Z0_agree {p : Pair τ} (hp : p ∈ S.Z0) {R : (extV τ ℕ).Sym} (hR : R ∈ S.σ0) :
    R ∈ p.1 ↔ R ∈ p.2 := by
  have h := ((S.mem_Z0).1 hp).2
  constructor
  · intro h1
    have : R ∈ p.1 ∩ S.σ0 := Finset.mem_inter.2 ⟨h1, hR⟩
    rw [h] at this
    exact (Finset.mem_inter.1 this).1
  · intro h1
    have : R ∈ p.2 ∩ S.σ0 := Finset.mem_inter.2 ⟨h1, hR⟩
    rw [← h] at this
    exact (Finset.mem_inter.1 this).1

theorem swapZ_Z0 : swapZ S.Z0 = S.swap.Z0 := by
  ext p
  rw [mem_swapZ, mem_Z0, mem_Z0]
  simp only [Prod.fst_swap, Prod.snd_swap]
  exact ⟨fun h => ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩, fun h => ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩⟩

/-- A chase requirement is active at a 1-type (Definition `int:def:admissible`). -/
def Active (r : ExReq (extV τ ℕ) ℕ) (π : Finset (extV τ ℕ).Sym) : Prop :=
  Sat (tI (oneT π)) r.α fun _ => 0

/-- A table witnesses a chase requirement at its first position (Definition
`int:def:admissible`): some assignment of the variables of `β ∧ ψ` onto the positions, mapping
`x` to the first position, makes `β ∧ ψ` true. -/
def Wit (r : ExReq (extV τ ℕ) ℕ) {k : ℕ} (t : Tab (extV τ ℕ) (k + 1)) : Prop :=
  ∃ s : ℕ → Fin (k + 1), (∀ x ∈ r.xs, s x = 0) ∧ Onto s r.β.freeVars ∧
    Sat (tI t) (conj r.β r.ψ) s

/-- **Definition `int:def:compatible`**, as a pair of tables. Both are admissible, they agree on
the common symbols, and their 1-types at each position form a pair in `Z`. -/
structure Compat (Z : Finset (Pair τ)) {k : ℕ} (tL tR : Tab (extV τ ℕ) (k + 1)) : Prop where
  subL : tL ⊆ atoms S.σL (k + 1)
  subR : tR ⊆ atoms S.σR (k + 1)
  admL : Adm S.nL tL
  admR : Adm S.nR tR
  agree : ∀ p : Σ R : (extV τ ℕ).Sym, Fin ((extV τ ℕ).arity R) → Fin (k + 1),
    p.1 ∈ S.σ0 → (p ∈ tL ↔ p ∈ tR)
  types : ∀ j, (typ S.σL tL j, typ S.σR tR j) ∈ Z

theorem compat_swap {Z : Finset (Pair τ)} {k : ℕ} {tL tR : Tab (extV τ ℕ) (k + 1)} :
    S.swap.Compat (swapZ Z) tL tR ↔ S.Compat Z tR tL := by
  constructor
  · intro h
    exact ⟨h.subR, h.subL, h.admR, h.admL, fun p hp => (h.agree p hp).symm,
      fun j => mem_swapZ.1 (h.types j)⟩
  · intro h
    exact ⟨h.subR, h.subL, h.admR, h.admL, fun p hp => (h.agree p hp).symm,
      fun j => mem_swapZ.2 (h.types j)⟩

/-- A left chase requirement active at `p.1` has no compatible witness with first types `p`. -/
def leftDef (Z : Finset (Pair τ)) (p : Pair τ) : Prop :=
  ∃ r ∈ S.nL.I, Active r p.1 ∧
    ¬ ∃ (k : ℕ) (tL tR : Tab (extV τ ℕ) (k + 1)), S.Compat Z tL tR ∧ typ S.σL tL 0 = p.1 ∧
      typ S.σR tR 0 = p.2 ∧ Wit r tL

/-- **Definition `int:def:compatible`**: a defective pair. -/
def defective (Z : Finset (Pair τ)) (p : Pair τ) : Prop :=
  S.leftDef Z p ∨ S.swap.leftDef (swapZ Z) p.swap

/-! ### Rounds and the fixed point -/

/-- The rounds `Z_i` of §3.2. -/
noncomputable def Zr : ℕ → Finset (Pair τ)
  | 0 => S.Z0
  | i + 1 => (Zr i).filter fun p => ¬ S.defective (Zr i) p

/-- The fixed point `Z*`. -/
noncomputable def Zs : Finset (Pair τ) := S.Zr S.Z0.card

theorem Zr_succ (i : ℕ) :
    S.Zr (i + 1) = (S.Zr i).filter fun p => ¬ S.defective (S.Zr i) p := rfl

theorem Zr_succ_subset (i : ℕ) : S.Zr (i + 1) ⊆ S.Zr i := Finset.filter_subset _ _

theorem Zr_subset_Z0 : ∀ i, S.Zr i ⊆ S.Z0
  | 0 => le_rfl
  | i + 1 => (S.Zr_succ_subset i).trans (Zr_subset_Z0 i)

theorem Zs_subset_Z0 : S.Zs ⊆ S.Z0 := S.Zr_subset_Z0 _

theorem Zr_stable {i : ℕ} (h : S.Zr (i + 1) = S.Zr i) : ∀ j, S.Zr (i + j) = S.Zr i
  | 0 => rfl
  | j + 1 => by
    rw [← Nat.add_assoc, Zr_succ, Zr_stable h j, ← Zr_succ, h]

/-- After `|Z₀|` rounds nothing changes: there are at most `|Z₀|` nontrivial rounds. -/
theorem Zs_fixed : S.Zr (S.Z0.card + 1) = S.Zs := by
  by_contra hne
  have hstrict : ∀ i ≤ S.Z0.card, S.Zr (i + 1) ⊂ S.Zr i := by
    intro i hi
    refine Finset.ssubset_iff_subset_ne.2 ⟨S.Zr_succ_subset i, fun h => hne ?_⟩
    have h1 := S.Zr_stable h (S.Z0.card + 1 - i)
    have h2 := S.Zr_stable h (S.Z0.card - i)
    rw [show i + (S.Z0.card + 1 - i) = S.Z0.card + 1 by omega] at h1
    rw [show i + (S.Z0.card - i) = S.Z0.card by omega] at h2
    rw [h1, Zs, h2]
  have hcard : ∀ i ≤ S.Z0.card + 1, (S.Zr i).card + i ≤ S.Z0.card := by
    intro i hi
    induction i with
    | zero => simp [Zr]
    | succ i ih =>
      have h1 := Finset.card_lt_card (hstrict i (by omega))
      have h2 := ih (by omega)
      omega
  have := hcard (S.Z0.card + 1) le_rfl
  omega

/-- No pair of the fixed point is defective in it. -/
theorem not_defective_Zs {p : Pair τ} (hp : p ∈ S.Zs) : ¬ S.defective S.Zs p := by
  intro hd
  have h := S.Zs_fixed
  rw [Zr_succ] at h
  have : p ∈ (S.Zr S.Z0.card).filter fun p => ¬ S.defective (S.Zr S.Z0.card) p := by
    rw [h]
    exact hp
  exact (Finset.mem_filter.1 this).2 hd

/-! ### The test -/

/-- **The test of Lemma `int:lem:fixed`.** Every existential requirement of either side is
satisfied by some 1-type of `dom Z*` (left) or `ran Z*` (right). -/
def Passes : Prop :=
  (∀ t ∈ S.nL.T, ∃ p ∈ S.Zs, Sat (tI (oneT p.1)) t.lam fun _ => 0) ∧
    (∀ t ∈ S.nR.T, ∃ p ∈ S.Zs, Sat (tI (oneT p.2)) t.lam fun _ => 0)

/-- A joint model: a model of the left and a model of the right normal form on the same domain,
agreeing on `σ₀`. -/
def Joint {A : Type u} (JL JR : (extV τ ℕ).Interp A) : Prop :=
  S.nL.HoldsAll JL ∧ S.nR.HoldsAll JR ∧ ∀ R ∈ S.σ0, JL R = JR R

theorem joint_swap {A : Type u} {JL JR : (extV τ ℕ).Interp A} :
    S.swap.Joint JR JL ↔ S.Joint JL JR := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, fun R hR => (h3 R hR).symm⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, fun R hR => (h3 R hR).symm⟩

/-! ### Lemma `int:lem:fixed`, (⇒) -/

variable {S}

section Realized

variable {A : Type u} {JL JR : (extV τ ℕ).Interp A}

theorem tp_mem_piL (hS : S.OK) (hJ : S.nL.HoldsAll JL) (a : A) : tp1 JL S.σL a ∈ S.piL :=
  mem_piOf.2 ⟨tp_subset _ _ _, adm_tp hS.L hJ a⟩

theorem tp_mem_piR (hS : S.OK) (hJ : S.nR.HoldsAll JR) (a : A) : tp1 JR S.σR a ∈ S.piR :=
  mem_piOf.2 ⟨tp_subset _ _ _, adm_tp hS.R hJ a⟩

theorem rp_mem_Z0 (hS : S.OK) (hJ : S.Joint JL JR) (a : A) :
    (tp1 JL S.σL a, tp1 JR S.σR a) ∈ S.Z0 := by
  refine S.mem_Z0.2 ⟨⟨tp_mem_piL hS hJ.1 a, tp_mem_piR hS hJ.2.1 a⟩, ?_⟩
  show tp1 JL S.σL a ∩ S.σ0 = tp1 JR S.σR a ∩ S.σ0
  ext R
  rw [Finset.mem_inter, Finset.mem_inter, mem_tp, mem_tp]
  constructor
  · rintro ⟨⟨-, h⟩, hR⟩
    exact ⟨⟨hS.h0R hR, hJ.2.2 R hR ▸ h⟩, hR⟩
  · rintro ⟨⟨-, h⟩, hR⟩
    exact ⟨⟨hS.h0L hR, (hJ.2.2 R hR).symm ▸ h⟩, hR⟩

/-- The witness of an active chase requirement, as a pair of realized tables. -/
theorem exists_realized_witness (hS : S.OK) (hJ : S.nL.HoldsAll JL) {r : ExReq _ ℕ}
    (hr : r ∈ S.nL.I) (a : A) (hact : Active r (tp1 JL S.σL a)) :
    ∃ (k : ℕ) (b : Fin (k + 1) → A), Function.Injective b ∧ b 0 = a ∧
      Wit r (realTable JL S.σL b) ∧ k + 1 ≤ r.β.freeVars.card := by
  obtain ⟨-, hd, hαa, hαf, hβa, hβf, -, -, -⟩ := hS.L.good.2.1 r hr
  have hgood := hS.L.good.2.1 r hr
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (hS.L.I1 r hr)
  have hsyα := (hS.L.symsI hr).1
  have hα : Sat JL r.α fun _ => a :=
    (sat_local_one (X := r.α.freeVars) ⟨x, by rw [hαf, hx]; exact Finset.mem_singleton_self x⟩
      hαa.isQF (atomsSat_wAtom_of_atomic hαa) hsyα a).2 hact
  obtain ⟨t, ht⟩ := holds_exReq_iff.1 (hJ.2.1 r hr) _ hα
  have hxX : x ∈ r.β.freeVars := by
    rw [hβf, hx]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self x)
  obtain ⟨k, b, e, hb, he, hex, hbe, hk⟩ := exists_enum (upd r.ys t fun _ => a) hxX
  have hxy : x ∉ r.ys := Finset.disjoint_left.1 hd (by rw [hx]; exact Finset.mem_singleton_self x)
  have hb0 : b 0 = a := by
    rw [← hex, hbe x hxX, upd_of_not_mem hxy]
  refine ⟨k, b, hb, hb0, ⟨e, fun x' hx' => ?_, he, ?_⟩, hk⟩
  · rw [hx, Finset.mem_singleton] at hx'
    rw [hx']
    exact hex
  · have hok := ExReq.matOK hgood
    rw [← sat_local hb he hok.qf hok.atoms (ExReq.mat_syms ⟨(hS.L.symsI hr).2.1,
      (hS.L.symsI hr).2.2⟩)]
    exact (sat_congr _ fun v hv => (hbe v (hok.fv hv)).symm).1 ht

theorem not_leftDef_of_joint (hS : S.OK) (hJ : S.Joint JL JR) {Z : Finset (Pair τ)}
    (hZ : ∀ a, (tp1 JL S.σL a, tp1 JR S.σR a) ∈ Z) (a : A) :
    ¬ S.leftDef Z (tp1 JL S.σL a, tp1 JR S.σR a) := by
  rintro ⟨r, hr, hact, hno⟩
  obtain ⟨k, b, hb, hb0, hw, -⟩ := exists_realized_witness hS hJ.1 hr a hact
  refine hno ⟨k, realTable JL S.σL b, realTable JR S.σR b, ⟨realTable_subset b,
    realTable_subset b, adm_realTable hS.L hJ.1 hb, adm_realTable hS.R hJ.2.1 hb, ?_, ?_⟩,
    ?_, ?_, hw⟩
  · intro p hp
    rw [mem_realTable, mem_realTable, hJ.2.2 p.1 hp]
    exact ⟨fun h => ⟨⟨hS.h0R hp, h.1.2⟩, h.2⟩, fun h => ⟨⟨hS.h0L hp, h.1.2⟩, h.2⟩⟩
  · intro j
    rw [typ_realTable, typ_realTable]
    exact hZ (b j)
  · rw [typ_realTable, hb0]
  · rw [typ_realTable, hb0]

theorem rp_mem_Zr (hS : S.OK) (hJ : S.Joint JL JR) :
    ∀ i a, (tp1 JL S.σL a, tp1 JR S.σR a) ∈ S.Zr i
  | 0, a => rp_mem_Z0 hS hJ a
  | i + 1, a => by
    rw [Zr_succ, Finset.mem_filter]
    refine ⟨rp_mem_Zr hS hJ i a, ?_⟩
    rintro (h | h)
    · exact not_leftDef_of_joint hS hJ (rp_mem_Zr hS hJ i) a h
    · exact not_leftDef_of_joint (S := S.swap) hS.swap (S.joint_swap.2 hJ)
        (fun b => mem_swapZ.2 (rp_mem_Zr hS hJ i b)) a h

/-- **005, Lemma `int:lem:fixed`, (⇒).** A joint model of the two normal forms passes the
test. -/
theorem passes_of_joint (hS : S.OK) (hJ : S.Joint JL JR) (a0 : A) : S.Passes := by
  constructor
  · intro t ht
    obtain ⟨hla, hlf⟩ := hS.L.good.1 t ht
    obtain ⟨s, hs⟩ := (holds_tReq_iff hlf.subset fun _ => a0).1 (hJ.1.1 t ht)
    have h1 : Sat JL t.lam fun _ => s t.z :=
      (sat_congr _ fun v hv => by rw [hlf, Finset.mem_singleton] at hv; rw [hv]).1 hs
    refine ⟨_, rp_mem_Zr hS hJ _ (s t.z), ?_⟩
    exact (sat_local_one ⟨t.z, by rw [hlf]; exact Finset.mem_singleton_self _⟩ hla.isQF
      (atomsSat_wAtom_of_atomic hla) (hS.L.symsT ht) _).1 h1
  · intro t ht
    obtain ⟨hla, hlf⟩ := hS.R.good.1 t ht
    obtain ⟨s, hs⟩ := (holds_tReq_iff hlf.subset fun _ => a0).1 (hJ.2.1.1 t ht)
    have h1 : Sat JR t.lam fun _ => s t.z :=
      (sat_congr _ fun v hv => by rw [hlf, Finset.mem_singleton] at hv; rw [hv]).1 hs
    refine ⟨_, rp_mem_Zr hS hJ _ (s t.z), ?_⟩
    exact (sat_local_one ⟨t.z, by rw [hlf]; exact Finset.mem_singleton_self _⟩ hla.isQF
      (atomsSat_wAtom_of_atomic hla) (hS.R.symsT ht) _).1 h1

end Realized

end Setup

end UGF

end Dissertation
