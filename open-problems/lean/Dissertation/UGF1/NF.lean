import Dissertation.UGF1.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union

/-!
# UGF₁ (manuscript 005): the normal form

Manuscript 005 uses a Scott normal form (Lemma `int:lem:nf`), "a special case of the Scott normal
form of [dissertation §2.7]". We use the dissertation's normal form as proved for 004: `nfOf`,
`completeness`, `soundness`, `nfOf_good` (FoSSaCS Lemma 6 as corrected by the dissertation's
Lemma 2.27). This file adds what 005 needs.

* `nfOf_single`: on one-dimensional input every existential and universal requirement has a single
  variable `x̄ = {x}`. So the requirements have 005's three shapes: existential constraints
  `∃z λ(z)`, chase constraints `∀x(α(x) → ∃ȳ(β ∧ ψ))`, and universal constraints
  `∀x(κ(x) → (θ(x) → ∀ȳ(γ → χ)))`, i.e. `∀xȳ ¬(κ ∧ θ ∧ γ ∧ ¬χ)` (`UnReq.mat`).
* `runs φ`: the finitely many runs, namely the admissible guesses on the closed subformulas of
  `φ`. `nfOf_congr` and `bval_congr` show that only these guesses matter. `exists_run` and
  `sound_of_run` are conditions (i) and (ii) of Lemma `int:lem:nf` for this finite family.
* `holds_*_iff`: semantics of the requirements in the form the type elimination uses.

**Deviation from 005's Lemma `int:lem:nf`, in inessential details.** For a closed block guessed
true, 005 adds `∃x η'(x)` (with defining constraints for the fresh predicate `P_η`, or the matrix
itself when `ȳ` is empty). The dissertation's form names the block by a unary `λ_θ` and adds
`∃y₁ λ_θ(y₁)` and `∀y₁(λ_θ(y₁) → ∃(ȳ∖y₁)(α ∧ ψ'))`. Both outputs have 005's shape, and the type
elimination uses only the shape and conditions (i), (ii).

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace UGF

open Fml

open scoped Classical

/-! ### Semantics of the requirements -/

section Semantics

variable {σ : Vocab} {V : Type} [DecidableEq V] {A : Type u} {J : σ.Interp A}

/-- The violation `κ ∧ θ ∧ γ ∧ ¬χ` of a universal requirement. -/
def UnReq.mat (r : UnReq σ V) : Fml σ V := conj r.κ (conj r.θ (conj r.γ (neg r.χ)))

theorem sat_unReq_mat {r : UnReq σ V} {s : V → A} :
    Sat J r.mat s ↔ Sat J r.κ s ∧ Sat J r.θ s ∧ Sat J r.γ s ∧ ¬ Sat J r.χ s := by
  simp only [UnReq.mat, sat_conj, sat_neg]

theorem holds_gall_iff {xs : Finset V} {α φ : Fml σ V} :
    (∀ s, Sat J (gall xs α φ) s) ↔ ∀ s, Sat J α s → Sat J φ s := by
  constructor
  · intro h s hα
    have := sat_gall.1 (h s) s
    rw [upd_self] at this
    exact this hα
  · intro h s
    exact sat_gall.2 fun t ht => h _ ht

theorem holds_exReq_iff {r : ExReq σ V} :
    (∀ s, Sat J r.toFml s) ↔ ∀ s, Sat J r.α s → ∃ t, Sat J (conj r.β r.ψ) (upd r.ys t s) := by
  rw [ExReq.toFml, holds_gall_iff]
  simp only [sat_ex]

theorem holds_unReq_iff {r : UnReq σ V} (hd : Disjoint r.xs r.ys) (hκ : r.κ.freeVars ⊆ r.xs)
    (hθ : r.θ.freeVars ⊆ r.xs) : (∀ s, Sat J r.toFml s) ↔ ∀ s, ¬ Sat J r.mat s := by
  constructor
  · intro h s hm
    rw [sat_unReq_mat] at hm
    obtain ⟨hκ', hθ', hγ, hχ⟩ := hm
    have h1 := sat_gall.1 (h s) s
    rw [upd_self] at h1
    have h3 := sat_gall.1 (sat_imp.1 (h1 hκ') hθ') s
    rw [upd_self] at h3
    exact hχ (h3 hγ)
  · intro h s
    refine sat_gall.2 fun t1 hκ' => sat_imp.2 fun hθ' => sat_gall.2 fun t2 hγ => ?_
    by_contra hχ
    have hag : ∀ v ∈ r.xs, upd r.xs t1 s v = upd r.ys t2 (upd r.xs t1 s) v := fun v hv =>
      (upd_of_not_mem (Finset.disjoint_left.1 hd hv)).symm
    apply h (upd r.ys t2 (upd r.xs t1 s))
    rw [sat_unReq_mat]
    exact ⟨(sat_congr _ fun v hv => hag v (hκ hv)).1 hκ',
      (sat_congr _ fun v hv => hag v (hθ hv)).1 hθ', hγ, hχ⟩

theorem holds_tReq_iff {t : TReq σ V} (hz : t.lam.freeVars ⊆ {t.z}) (s0 : V → A) :
    (∀ s, Sat J t.toFml s) ↔ ∃ s, Sat J t.lam s := by
  simp only [TReq.toFml, sat_ex, sat_conj, and_self]
  constructor
  · intro h
    obtain ⟨t', ht'⟩ := h s0
    exact ⟨_, ht'⟩
  · rintro ⟨s', hs'⟩ s
    refine ⟨s', (sat_congr _ fun v hv => ?_).1 hs'⟩
    rw [upd_of_mem (hz hv)]

end Semantics

/-! ### One variable in `x̄` -/

section Single

variable {τ : Vocab} {V : Type} [DecidableEq V] [Inhabited V]

theorem own_single (g : Fml τ V → Prop) (c : Option (Fml τ V)) {ys : Finset V} {α ψ : Fml τ V}
    (h1 : (ex ys (conj α ψ)).freeVars.card ≤ 1) :
    (∀ r ∈ (own g c ys α ψ).I, r.xs.card = 1) ∧ (∀ r ∈ (own g c ys α ψ).J, r.xs.card = 1) := by
  unfold own
  by_cases hθ : (ex ys (conj α ψ)).freeVars = ∅
  · rw [if_pos hθ]
    split_ifs
    · simp [ownIs]
    · simp [ownJs]
  · rw [if_neg hθ]
    have hc : (ex ys (conj α ψ)).freeVars.card = 1 :=
      le_antisymm h1 (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hθ))
    simp [ownI, ownJ, hc]

theorem reqs_single (g : Fml τ V → Prop) :
    ∀ (c : Option (Fml τ V)) (χ : Fml τ V), χ.IsGF → χ.OneDim →
      (∀ r ∈ (reqs g c χ).I, r.xs.card = 1) ∧ (∀ r ∈ (reqs g c χ).J, r.xs.card = 1)
  | _, rel _ _, _, _ => by simp [reqs, NF.empty]
  | _, eq _ _, _, _ => by simp [reqs, NF.empty]
  | c, neg χ, hgf, h1 =>
    reqs_single g c χ (by cases hgf; assumption)
      (h1.of_mem_sub (Set.mem_insert_of_mem _ (self_mem_sub χ)))
  | c, conj χ ψ, hgf, h1 => by
    have ⟨hg1, hg2⟩ : χ.IsGF ∧ ψ.IsGF := by cases hgf; constructor <;> assumption
    obtain ⟨a1, a2⟩ := reqs_single g c χ hg1
      (h1.of_mem_sub (Set.mem_insert_of_mem _ (Or.inl (self_mem_sub χ))))
    obtain ⟨b1, b2⟩ := reqs_single g c ψ hg2
      (h1.of_mem_sub (Set.mem_insert_of_mem _ (Or.inr (self_mem_sub ψ))))
    simp only [reqs, NF.app, List.mem_append]
    exact ⟨fun r hr => hr.elim (a1 r) (b1 r), fun r hr => hr.elim (a2 r) (b2 r)⟩
  | c, ex ys (conj α ψ), hgf, h1 => by
    have hψ : ψ.IsGF := by
      cases hgf with
      | ex _ h _ _ => exact h
    obtain ⟨a1, a2⟩ := own_single g c (h1 ys (conj α ψ) (self_mem_sub _))
    obtain ⟨b1, b2⟩ := reqs_single g (some α) ψ hψ (h1.of_mem_sub mem_sub_body.2)
    simp only [reqs, NF.app, List.mem_append]
    exact ⟨fun r hr => hr.elim (a1 r) (b1 r), fun r hr => hr.elim (a2 r) (b2 r)⟩
  | _, ex _ (rel _ _), _, _ => by simp [reqs, NF.empty]
  | _, ex _ (eq _ _), _, _ => by simp [reqs, NF.empty]
  | _, ex _ (neg _), _, _ => by simp [reqs, NF.empty]
  | _, ex _ (ex _ _), _, _ => by simp [reqs, NF.empty]

/-- **One variable in `x̄`.** On one-dimensional GF input every existential and universal
requirement of the normal form has exactly one variable `x̄`. -/
theorem nfOf_single (g : Fml τ V → Prop) {φ : Fml τ V} (hgf : φ.IsGF) (h1 : φ.OneDim) :
    (∀ r ∈ (nfOf g φ).I, r.xs.card = 1) ∧ (∀ r ∈ (nfOf g φ).J, r.xs.card = 1) := by
  obtain ⟨a1, a2⟩ := reqs_single g none φ hgf h1
  simp only [nfOf, List.mem_cons, forall_eq_or_imp]
  exact ⟨⟨by simp [padI], a1⟩, ⟨by simp [padJ], a2⟩⟩

end Single

/-! ### Only the guesses on closed subformulas matter -/

section Congr

variable {τ : Vocab} {V : Type} [DecidableEq V] [Inhabited V]

/-- Two guesses agree on the closed subformulas of `χ`. -/
def GAgree (g g' : Fml τ V → Prop) (χ : Fml τ V) : Prop :=
  ∀ θ ∈ χ.sub, θ.IsSentence → (g θ ↔ g' θ)

theorem GAgree.mono {g g' : Fml τ V → Prop} {χ ψ : Fml τ V} (h : GAgree g g' χ)
    (hψ : ψ ∈ χ.sub) : GAgree g g' ψ := fun θ hθ => h θ (sub_trans hψ hθ)

theorem flat_congr {g g' : Fml τ V → Prop} (u : V) :
    ∀ χ : Fml τ V, GAgree g g' χ → flat g u χ = flat g' u χ
  | rel _ _, _ => rfl
  | eq _ _, _ => rfl
  | neg χ, h => by
    simp only [flat]
    rw [flat_congr u χ (h.mono (Set.mem_insert_of_mem _ (self_mem_sub χ)))]
  | conj χ ψ, h => by
    simp only [flat]
    rw [flat_congr u χ (h.mono (Set.mem_insert_of_mem _ (Or.inl (self_mem_sub χ)))),
      flat_congr u ψ (h.mono (Set.mem_insert_of_mem _ (Or.inr (self_mem_sub ψ))))]
  | ex ys χ, h => by
    simp only [flat]
    by_cases hθ : (ex ys χ).freeVars = ∅
    · rw [if_pos hθ, if_pos hθ]
      have hg := h (ex ys χ) (self_mem_sub _) hθ
      by_cases hgt : g (ex ys χ)
      · rw [if_pos hgt, if_pos (hg.1 hgt)]
      · rw [if_neg hgt, if_neg (fun h' => hgt (hg.2 h'))]
    · rw [if_neg hθ, if_neg hθ]

theorem own_congr {g g' : Fml τ V → Prop} (c : Option (Fml τ V)) (ys : Finset V)
    (α ψ : Fml τ V) (h : GAgree g g' (ex ys (conj α ψ))) :
    own g c ys α ψ = own g' c ys α ψ := by
  have hf : ∀ u, flat g u ψ = flat g' u ψ := fun u => flat_congr u ψ (h.mono mem_sub_body.2)
  unfold own ownIs ownJs ownI ownJ
  by_cases hθ : (ex ys (conj α ψ)).freeVars = ∅
  · rw [if_pos hθ, if_pos hθ]
    have hg := h (ex ys (conj α ψ)) (self_mem_sub _) hθ
    by_cases hgt : g (ex ys (conj α ψ))
    · rw [if_pos hgt, if_pos (hg.1 hgt), hf]
    · rw [if_neg hgt, if_neg (fun h' => hgt (hg.2 h')), hf]
  · rw [if_neg hθ, if_neg hθ, hf]

theorem reqs_congr {g g' : Fml τ V → Prop} :
    ∀ (c : Option (Fml τ V)) (χ : Fml τ V), GAgree g g' χ → reqs g c χ = reqs g' c χ
  | _, rel _ _, _ => rfl
  | _, eq _ _, _ => rfl
  | c, neg χ, h => by
    simp only [reqs]
    exact reqs_congr c χ (h.mono (Set.mem_insert_of_mem _ (self_mem_sub χ)))
  | c, conj χ ψ, h => by
    simp only [reqs]
    rw [reqs_congr c χ (h.mono (Set.mem_insert_of_mem _ (Or.inl (self_mem_sub χ)))),
      reqs_congr c ψ (h.mono (Set.mem_insert_of_mem _ (Or.inr (self_mem_sub ψ))))]
  | c, ex ys (conj α ψ), h => by
    simp only [reqs]
    rw [own_congr c ys α ψ h, reqs_congr (some α) ψ (h.mono mem_sub_body.2)]
  | _, ex _ (rel _ _), _ => rfl
  | _, ex _ (eq _ _), _ => rfl
  | _, ex _ (neg _), _ => rfl
  | _, ex _ (ex _ _), _ => rfl

theorem nfOf_congr {g g' : Fml τ V → Prop} {φ : Fml τ V} (h : GAgree g g' φ) :
    nfOf g φ = nfOf g' φ := by
  simp only [nfOf, reqs_congr none φ h]

theorem bval_congr {g g' : Fml τ V → Prop} :
    ∀ χ : Fml τ V, χ.IsSentence → GAgree g g' χ → (bval g χ ↔ bval g' χ)
  | rel _ _, _, _ => Iff.rfl
  | eq _ _, _, _ => Iff.rfl
  | neg χ, hs, h => by
    simp only [bval]
    rw [bval_congr χ hs (h.mono (Set.mem_insert_of_mem _ (self_mem_sub χ)))]
  | conj χ ψ, hs, h => by
    have hs' : χ.freeVars ∪ ψ.freeVars = ∅ := hs
    rw [Finset.union_eq_empty] at hs'
    simp only [bval]
    rw [bval_congr χ hs'.1 (h.mono (Set.mem_insert_of_mem _ (Or.inl (self_mem_sub χ)))),
      bval_congr ψ hs'.2 (h.mono (Set.mem_insert_of_mem _ (Or.inr (self_mem_sub ψ))))]
  | ex ys χ, hs, h => h (ex ys χ) (self_mem_sub _) hs

/-- The closed subformulas of `φ`. -/
noncomputable def closedSubs (φ : Fml τ V) : Finset (Fml τ V) := φ.subF.filter Fml.IsSentence

/-- The guess given by a finite set of sentences. -/
def gOf (G : Finset (Fml τ V)) : Fml τ V → Prop := fun θ => θ ∈ G

/-- **The runs** of the normal form on `φ`: the admissible guesses on the closed subformulas. -/
noncomputable def runs (φ : Fml τ V) : Finset (Finset (Fml τ V)) :=
  (closedSubs φ).powerset.filter fun G => bval (gOf G) φ

/-- **005, Lemma `int:lem:nf` (i)** for the finite family of runs: a model of `φ` expands to a
model of the normal form of some run. -/
theorem exists_run (hτ : ∀ R, 0 < τ.arity R) {φ : Fml τ V} (hs : φ.IsSentence) {A : Type u}
    (I : τ.Interp A) (s0 : V → A) (h : Sat I φ s0) :
    ∃ G ∈ runs φ, (nfOf (gOf G) φ).HoldsAll (intended I s0) := by
  set G := (closedSubs φ).filter fun θ => Sat I θ s0 with hGdef
  have hG : GAgree (gOf G) (guessOf I s0) φ := by
    intro θ hθ hθs
    simp only [gOf, hGdef, closedSubs, Finset.mem_filter, Fml.mem_subF, guessOf]
    exact ⟨fun h => h.2, fun h => ⟨⟨hθ, hθs⟩, h⟩⟩
  obtain ⟨hb, hh, -⟩ := completeness I s0 hτ hs h
  refine ⟨G, ?_, ?_⟩
  · simp only [runs, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.filter_subset _ _, (bval_congr φ hs hG).2 hb⟩
  · rw [nfOf_congr hG]
    exact hh

/-- **005, Lemma `int:lem:nf` (ii)** for a run: the reduct of a model of its normal form is a
model of `φ`. -/
theorem sound_of_run (hτ : ∀ R, 0 < τ.arity R) {φ : Fml τ V} (hgf : φ.IsGF)
    (hs : φ.IsSentence) {G : Finset (Fml τ V)} (hG : G ∈ runs φ) {B : Type u}
    {J : (extV τ V).Interp B} (h : (nfOf (gOf G) φ).HoldsAll J) (s : V → B) :
    Sat (reduct J) φ s :=
  soundness hτ hgf hs (Finset.mem_filter.1 hG).2 h s

end Congr

/-! ### The normal-form data the type elimination works with -/

section OK

variable {σ : Vocab} {V : Type} [DecidableEq V]

/-- The symbols occurring in normal-form data. -/
noncomputable def NF.symsF (n : NF σ V) : Finset σ.Sym :=
  n.T.toFinset.biUnion (fun t => t.lam.symsF) ∪
    n.I.toFinset.biUnion (fun r => r.α.symsF ∪ r.β.symsF ∪ r.ψ.symsF) ∪
    n.J.toFinset.biUnion (fun r => r.κ.symsF ∪ r.θ.symsF ∪ r.γ.symsF ∪ r.χ.symsF)

/-- Normal-form data for the type elimination: FoSSaCS-good requirements with one variable `x̄`,
whose symbols lie in `S`. -/
structure NFok (n : NF σ V) (S : Finset σ.Sym) : Prop where
  good : n.Good
  I1 : ∀ r ∈ n.I, r.xs.card = 1
  J1 : ∀ r ∈ n.J, r.xs.card = 1
  syms : n.symsF ⊆ S

variable {n : NF σ V} {S : Finset σ.Sym}

theorem coe_subset_of_symsF {φ : Fml σ V} {S' : Finset σ.Sym} (h : φ.symsF ⊆ S') :
    φ.syms ⊆ ↑S' := fun R hR => h (Fml.mem_symsF.2 hR)

theorem NFok.symsT (h : NFok n S) {t : TReq σ V} (ht : t ∈ n.T) : t.lam.syms ⊆ ↑S :=
  coe_subset_of_symsF fun R hR => h.syms (by
    simp only [NF.symsF, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
    exact Or.inl (Or.inl ⟨t, ht, hR⟩))

theorem NFok.symsI (h : NFok n S) {r : ExReq σ V} (hr : r ∈ n.I) :
    r.α.syms ⊆ ↑S ∧ r.β.syms ⊆ ↑S ∧ r.ψ.syms ⊆ ↑S := by
  have key : r.α.symsF ∪ r.β.symsF ∪ r.ψ.symsF ⊆ S := fun R hR => h.syms (by
    simp only [NF.symsF, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
    exact Or.inl (Or.inr ⟨r, hr, by simpa only [Finset.mem_union] using hR⟩))
  refine ⟨coe_subset_of_symsF fun R hR => key ?_, coe_subset_of_symsF fun R hR => key ?_,
    coe_subset_of_symsF fun R hR => key ?_⟩ <;> simp [hR]

theorem NFok.symsJ (h : NFok n S) {r : UnReq σ V} (hr : r ∈ n.J) :
    r.κ.syms ⊆ ↑S ∧ r.θ.syms ⊆ ↑S ∧ r.γ.syms ⊆ ↑S ∧ r.χ.syms ⊆ ↑S := by
  have key : r.κ.symsF ∪ r.θ.symsF ∪ r.γ.symsF ∪ r.χ.symsF ⊆ S := fun R hR => h.syms (by
    simp only [NF.symsF, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
    exact Or.inr ⟨r, hr, by simpa only [Finset.mem_union] using hR⟩)
  refine ⟨coe_subset_of_symsF fun R hR => key ?_, coe_subset_of_symsF fun R hR => key ?_,
    coe_subset_of_symsF fun R hR => key ?_, coe_subset_of_symsF fun R hR => key ?_⟩ <;>
    simp [hR]

theorem NFok.mono {S' : Finset σ.Sym} (h : NFok n S) (hS : S ⊆ S') : NFok n S' :=
  ⟨h.good, h.I1, h.J1, h.syms.trans hS⟩

end OK

theorem nfOf_ok {τ : Vocab} {V : Type} [DecidableEq V] [Inhabited V] (hτ : ∀ R, 0 < τ.arity R)
    (g : Fml τ V → Prop) {φ : Fml τ V} (hu : φ.IsUGF1) (hs : φ.IsSentence) :
    NFok (nfOf g φ) (nfOf g φ).symsF :=
  ⟨nfOf_good hτ g hu.1 hs, (nfOf_single g hu.1.1 hu.2).1, (nfOf_single g hu.1.1 hu.2).2,
    le_rfl⟩

end UGF

end Dissertation
