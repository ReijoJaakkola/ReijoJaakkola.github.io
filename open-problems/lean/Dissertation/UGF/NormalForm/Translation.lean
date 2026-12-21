import Dissertation.UGF.Uniform
import Mathlib.Data.Fintype.EquivFin

/-!
# The normal form (FoSSaCS Lemma 6): the translation and its semantics

FoSSaCS proves Lemma 6 with a nondeterministic procedure. It repeatedly picks an innermost
existential subformula `θ = ∃ȳ(α ∧ ψ)`. If `θ` has free variables, it replaces `θ` by a fresh
atom `R_θ(x̄)` and adds the defining requirements. If `θ` is a sentence, it guesses `θ`'s truth
value. Here the procedure is applied to all occurrences at once, parametrized by the guesses
`g` (a run):

* `flat g u χ` replaces every maximal existential subformula `θ` of `χ` by its name. A
  non-sentence becomes `R_θ(Free θ)`. A sentence becomes `u = u` (if `g θ`) or `¬ u = u`.
* `reqs g c χ` collects the requirements of every existential occurrence in `χ`. Here `c` is the
  guard of the nearest enclosing quantifier. For `θ = ∃ȳ(α ∧ ψ)` with `X = Free θ ≠ ∅`:
  - `∀X(R_θ → ∃ȳ(α ∧ flat ψ))`;
  - `∀X(κ → (¬R_θ → ∀ȳ(α → ¬flat ψ)))`, where `κ` is the enclosing guard if `|X| ≥ 2` and `x = x`
    if `X = {x}`.

  For a sentence `θ` and `y₁ ∈ ȳ`, a true guess gives `∃y₁ λ_θ(y₁)` and
  `∀y₁(λ_θ(y₁) → ∃(ȳ∖y₁)(α ∧ flat ψ))`, where `λ_θ := R_θ` is unary. A false guess gives
  `∀y₁(y₁=y₁ → (y₁=y₁ → ∀(ȳ∖y₁)(α → ¬flat ψ)))`.
* A run is admissible if the Boolean value `bval g φ` of the top level is true.

The choice of `κ` follows the dissertation (Lemma 2.27, p. 54), not FoSSaCS. FoSSaCS uses the
enclosing guard also when `|X| = 1`, and then `Free κ ⊆ Free γ` can fail (see `STATUS.md`).

This file proves the two semantic conditions of Lemma 6:
* `completeness`: if `A ⊨ φ`, then for the guesses read off `A`, an expansion of `A` satisfies all
  requirements, and the run is admissible;
* `soundness`: if some structure satisfies all requirements of an admissible run, then its
  reduct satisfies `φ`.

The syntactic conditions (normal form, uniformity, polynomial size) are in `Shape.lean`.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace UGF

open Fml

open scoped Classical

variable {τ : Vocab} {V : Type} [DecidableEq V]

/-- The vocabulary with one fresh symbol `R_θ` for each formula `θ`, of arity `max 1 |Free θ|`. -/
abbrev extV (τ : Vocab) (V : Type) [DecidableEq V] : Vocab where
  Sym := τ.Sym ⊕ Fml τ V
  arity := fun
    | .inl R => τ.arity R
    | .inr θ => max 1 θ.freeVars.card

theorem extV_arity_pos (hτ : ∀ R, 0 < τ.arity R) : ∀ R, 0 < (extV τ V).arity R
  | .inl R => show 0 < τ.arity R from hτ R
  | .inr θ => show 0 < max 1 θ.freeVars.card from lt_of_lt_of_le Nat.one_pos (le_max_left _ _)

/-- An original formula, read in the extended vocabulary. -/
def Fml.lift : Fml τ V → Fml (extV τ V) V
  | rel R xs => rel (Sum.inl R) xs
  | eq x y => eq x y
  | neg φ => neg φ.lift
  | conj φ ψ => conj φ.lift ψ.lift
  | ex ys φ => ex ys φ.lift

/-- The reduct of an interpretation of the extended vocabulary. -/
def reduct {B : Type u} (J : (extV τ V).Interp B) : τ.Interp B := fun R t => J (Sum.inl R) t

theorem sat_lift {B : Type u} {J : (extV τ V).Interp B} :
    ∀ (φ : Fml τ V) (s : V → B), Sat J φ.lift s ↔ Sat (reduct J) φ s
  | rel _ _, _ => Iff.rfl
  | eq _ _, _ => Iff.rfl
  | neg φ, s => by simp only [lift, sat_neg, sat_lift φ s]
  | conj φ ψ, s => by simp only [lift, sat_conj, sat_lift φ s, sat_lift ψ s]
  | ex ys φ, s => by simp only [lift, sat_ex, sat_lift φ]

theorem freeVars_lift : ∀ φ : Fml τ V, φ.lift.freeVars = φ.freeVars
  | rel _ _ => rfl
  | eq _ _ => rfl
  | neg φ => freeVars_lift φ
  | conj φ ψ => by simp only [lift, freeVars, freeVars_lift φ, freeVars_lift ψ]
  | ex ys φ => by simp only [lift, freeVars, freeVars_lift φ]

/-- An expansion of an interpretation by interpretations of the fresh symbols. -/
def expand {A : Type u} (I : τ.Interp A)
    (F : ∀ θ : Fml τ V, (Fin (max 1 θ.freeVars.card) → A) → Prop) : (extV τ V).Interp A :=
  fun R => match R with
    | .inl R => I R
    | .inr θ => F θ

theorem reduct_expand {A : Type u} (I : τ.Interp A)
    (F : ∀ θ : Fml τ V, (Fin (max 1 θ.freeVars.card) → A) → Prop) :
    reduct (expand I F) = I := rfl

theorem upd_self {B : Type u} (ys : Finset V) (s : V → B) : upd ys s s = s := by
  funext v
  by_cases h : v ∈ ys <;> simp [h]

/-! ### Naming tuples of variables -/

/-- An enumeration of a finite set of variables (padded with `d`). -/
noncomputable def enumV (F : Finset V) (d : V) : Fin (max 1 F.card) → V := fun i =>
  if h : i.1 < F.card then (F.equivFin.symm ⟨i.1, h⟩).1 else d

theorem lt_card_of_nonempty {F : Finset V} (hF : F.Nonempty) (i : Fin (max 1 F.card)) :
    i.1 < F.card :=
  lt_of_lt_of_le i.2 (max_le hF.card_pos le_rfl)

theorem enumV_mem {F : Finset V} (hF : F.Nonempty) (d : V) (i : Fin (max 1 F.card)) :
    enumV F d i ∈ F := by
  simp only [enumV, dif_pos (lt_card_of_nonempty hF i)]
  exact (F.equivFin.symm _).2

theorem enumV_surj {F : Finset V} (d : V) {v : V} (hv : v ∈ F) : ∃ i, enumV F d i = v := by
  refine ⟨⟨(F.equivFin ⟨v, hv⟩).1, lt_of_lt_of_le (F.equivFin ⟨v, hv⟩).2 (le_max_right _ _)⟩, ?_⟩
  simp only [enumV, dif_pos (F.equivFin ⟨v, hv⟩).2, Fin.eta, Equiv.symm_apply_apply]

theorem image_enumV {F : Finset V} (hF : F.Nonempty) (d : V) :
    Finset.univ.image (enumV F d) = F := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ enumV_mem hF d i, fun hv => enumV_surj d hv⟩

theorem enumV_of_empty {F : Finset V} (hF : F = ∅) (d : V) (i : Fin (max 1 F.card)) :
    enumV F d i = d := by
  subst hF
  simp [enumV]

theorem image_enumV_empty {F : Finset V} (hF : F = ∅) (d : V) :
    Finset.univ.image (enumV F d) = {d} := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, enumV_of_empty hF, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    exact h.symm
  · intro h
    exact ⟨⟨0, lt_of_lt_of_le Nat.one_pos (le_max_left _ _)⟩, h.symm⟩

theorem enumV_congr {F : Finset V} (hF : F.Nonempty) (d d' : V) : enumV F d = enumV F d' := by
  funext i
  simp only [enumV, dif_pos (lt_card_of_nonempty hF i)]

/-- The assignment read off a tuple indexed by an enumeration of `F`. -/
noncomputable def ofTuple {A : Type u} (F : Finset V) (a0 : A) (c : Fin (max 1 F.card) → A) :
    V → A := fun v =>
  if h : v ∈ F then
    c ⟨(F.equivFin ⟨v, h⟩).1, lt_of_lt_of_le (F.equivFin ⟨v, h⟩).2 (le_max_right _ _)⟩
  else a0

theorem ofTuple_enumV {A : Type u} {F : Finset V} (a0 : A) (d : V) (s : V → A) {v : V}
    (hv : v ∈ F) : ofTuple F a0 (s ∘ enumV F d) v = s v := by
  simp only [ofTuple, dif_pos hv, Function.comp_apply, enumV, dif_pos (F.equivFin ⟨v, hv⟩).2,
    Fin.eta, Equiv.symm_apply_apply]

/-- A default element of a finite set of variables. -/
noncomputable def pick [Inhabited V] (F : Finset V) : V :=
  if h : F.Nonempty then h.choose else default

theorem pick_mem [Inhabited V] {F : Finset V} (h : F.Nonempty) : pick F ∈ F := by
  simp only [pick, dif_pos h]
  exact h.choose_spec

/-- The atom naming `θ`: `R_θ(Free θ)`, or `λ_θ(d)` if `θ` is a sentence. -/
noncomputable def name (θ : Fml τ V) (d : V) : Fml (extV τ V) V :=
  rel (Sum.inr θ) (enumV θ.freeVars d)

/-! ### The translation -/

/-- Replace every maximal existential subformula by its name. Sentences become `u = u` or
`¬ u = u` according to the guess. -/
noncomputable def flat (g : Fml τ V → Prop) (u : V) : Fml τ V → Fml (extV τ V) V
  | rel R xs => rel (Sum.inl R) xs
  | eq x y => eq x y
  | neg φ => neg (flat g u φ)
  | conj φ ψ => conj (flat g u φ) (flat g u ψ)
  | ex ys φ =>
    if (ex ys φ).freeVars = ∅ then (if g (ex ys φ) then eq u u else neg (eq u u))
    else name (ex ys φ) u

/-- The Boolean value of a sentence under the guesses. -/
def bval (g : Fml τ V → Prop) : Fml τ V → Prop
  | rel _ _ => False
  | eq _ _ => True
  | neg φ => ¬ bval g φ
  | conj φ ψ => bval g φ ∧ bval g ψ
  | ex ys φ => g (ex ys φ)

/-- Componentwise concatenation of normal-form data. -/
def NF.app {σ : Vocab} (a b : NF σ V) : NF σ V := ⟨a.T ++ b.T, a.I ++ b.I, a.J ++ b.J⟩

/-- Empty normal-form data. -/
def NF.empty {σ : Vocab} : NF σ V := ⟨[], [], []⟩

/-- The outer guard of the universal requirement of a non-sentence `θ` with `X = Free θ`. -/
noncomputable def kappa [Inhabited V] (c : Option (Fml τ V)) (X : Finset V) :
    Fml (extV τ V) V :=
  match c with
  | some α' => if 2 ≤ X.card then α'.lift else eq (pick X) (pick X)
  | none => eq (pick X) (pick X)

section Own

variable [Inhabited V] (g : Fml τ V → Prop) (c : Option (Fml τ V)) (ys : Finset V)
  (α ψ : Fml τ V)

/-- `∃y₁ λ_θ(y₁)` for a sentence `θ` guessed true. -/
noncomputable def ownT : TReq (extV τ V) V :=
  ⟨pick ys, name (ex ys (conj α ψ)) (pick ys)⟩

/-- `∀y₁(λ_θ(y₁) → ∃(ȳ∖y₁)(α ∧ flat ψ))` for a sentence `θ` guessed true. -/
noncomputable def ownIs : ExReq (extV τ V) V :=
  ⟨{pick ys}, ys \ {pick ys}, name (ex ys (conj α ψ)) (pick ys), α.lift,
    flat g (pick α.freeVars) ψ⟩

/-- `∀y₁(y₁=y₁ → (y₁=y₁ → ∀(ȳ∖y₁)(α → ¬flat ψ)))` for a sentence `θ` guessed false. -/
noncomputable def ownJs : UnReq (extV τ V) V :=
  ⟨{pick ys}, ys \ {pick ys}, eq (pick ys) (pick ys), eq (pick ys) (pick ys), α.lift,
    neg (flat g (pick α.freeVars) ψ)⟩

/-- `∀X(R_θ(X) → ∃ȳ(α ∧ flat ψ))` for a non-sentence `θ`. -/
noncomputable def ownI : ExReq (extV τ V) V :=
  ⟨(ex ys (conj α ψ)).freeVars, ys, name (ex ys (conj α ψ)) (pick ys), α.lift,
    flat g (pick α.freeVars) ψ⟩

/-- `∀X(κ → (¬R_θ(X) → ∀ȳ(α → ¬flat ψ)))` for a non-sentence `θ`. -/
noncomputable def ownJ : UnReq (extV τ V) V :=
  ⟨(ex ys (conj α ψ)).freeVars, ys, kappa c (ex ys (conj α ψ)).freeVars,
    neg (name (ex ys (conj α ψ)) (pick ys)), α.lift, neg (flat g (pick α.freeVars) ψ)⟩

/-- The requirements of the occurrence `∃ȳ(α ∧ ψ)` with enclosing guard `c`. -/
noncomputable def own : NF (extV τ V) V :=
  if (ex ys (conj α ψ)).freeVars = ∅ then
    if g (ex ys (conj α ψ)) then ⟨[ownT ys α ψ], [ownIs g ys α ψ], []⟩
    else ⟨[], [], [ownJs g ys α ψ]⟩
  else ⟨[], [ownI g ys α ψ], [ownJ g c ys α ψ]⟩

end Own

/-- The requirements of all existential occurrences. -/
noncomputable def reqs [Inhabited V] (g : Fml τ V → Prop) :
    Option (Fml τ V) → Fml τ V → NF (extV τ V) V
  | _, rel _ _ => NF.empty
  | _, eq _ _ => NF.empty
  | c, neg φ => reqs g c φ
  | c, conj φ ψ => (reqs g c φ).app (reqs g c ψ)
  | c, ex ys (conj α ψ) => (own g c ys α ψ).app (reqs g (some α) ψ)
  | _, ex _ (rel _ _) => NF.empty
  | _, ex _ (eq _ _) => NF.empty
  | _, ex _ (neg _) => NF.empty
  | _, ex _ (ex _ _) => NF.empty

/-- Trivial requirements, so that `T`, `I`, `J` are non-empty. -/
def padT [Inhabited V] : TReq (extV τ V) V := ⟨default, eq default default⟩

def padI [Inhabited V] : ExReq (extV τ V) V :=
  ⟨{default}, ∅, eq default default, eq default default, eq default default⟩

def padJ [Inhabited V] : UnReq (extV τ V) V :=
  ⟨{default}, ∅, eq default default, eq default default, eq default default,
    eq default default⟩

/-- The normal-form data of the run `g`. -/
noncomputable def nfOf [Inhabited V] (g : Fml τ V → Prop) (φ : Fml τ V) : NF (extV τ V) V :=
  ⟨padT :: (reqs g none φ).T, padI :: (reqs g none φ).I, padJ :: (reqs g none φ).J⟩

/-! ### Semantics of normal-form data -/

/-- All requirements of `n` hold in `J`, at every assignment. -/
def NF.HoldsAll {σ : Vocab} {B : Type u} (J : σ.Interp B) (n : NF σ V) : Prop :=
  (∀ t ∈ n.T, ∀ s, Sat J t.toFml s) ∧ (∀ r ∈ n.I, ∀ s, Sat J r.toFml s) ∧
    (∀ r ∈ n.J, ∀ s, Sat J r.toFml s)

theorem NF.holdsAll_app {σ : Vocab} {B : Type u} {J : σ.Interp B} {a b : NF σ V} :
    (a.app b).HoldsAll J ↔ a.HoldsAll J ∧ b.HoldsAll J := by
  simp only [NF.HoldsAll, NF.app, List.mem_append]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun t ht => h1 t (Or.inl ht), fun r hr => h2 r (Or.inl hr),
      fun r hr => h3 r (Or.inl hr)⟩, ⟨fun t ht => h1 t (Or.inr ht),
      fun r hr => h2 r (Or.inr hr), fun r hr => h3 r (Or.inr hr)⟩⟩
  · rintro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩
    exact ⟨fun t ht => ht.elim (a1 t) (b1 t), fun r hr => hr.elim (a2 r) (b2 r),
      fun r hr => hr.elim (a3 r) (b3 r)⟩

theorem NF.holdsAll_empty {σ : Vocab} {B : Type u} (J : σ.Interp B) :
    (NF.empty : NF σ V).HoldsAll J := by
  simp [NF.HoldsAll, NF.empty]

theorem holdsAll_pads [Inhabited V] {B : Type u} (J : (extV τ V).Interp B) :
    (∀ s, Sat J (padT : TReq (extV τ V) V).toFml s) ∧
      (∀ s, Sat J (padI : ExReq (extV τ V) V).toFml s) ∧
      (∀ s, Sat J (padJ : UnReq (extV τ V) V).toFml s) := by
  refine ⟨fun s => ⟨s, by simp [padT]⟩, fun s => ?_, fun s => ?_⟩
  · simp only [ExReq.toFml, padI, sat_gall, sat_ex, sat_conj, sat_eq]
    exact fun t _ => ⟨t, trivial, trivial⟩
  · simp [UnReq.toFml, padJ, sat_gall, sat_imp]

theorem holdsAll_nfOf [Inhabited V] {B : Type u} {J : (extV τ V).Interp B}
    {g : Fml τ V → Prop} {φ : Fml τ V} :
    (nfOf g φ).HoldsAll J ↔ (reqs g none φ).HoldsAll J := by
  obtain ⟨p1, p2, p3⟩ := holdsAll_pads J
  simp only [NF.HoldsAll, nfOf, List.mem_cons, forall_eq_or_imp]
  exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩ => ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨p1, h1⟩, ⟨p2, h2⟩, ⟨p3, h3⟩⟩⟩

/-- On sentences, the flattening is the Boolean value of the guesses. -/
theorem sat_flat_of_sentence (hτ : ∀ R, 0 < τ.arity R) {B : Type u}
    (J : (extV τ V).Interp B) (g : Fml τ V → Prop) (u : V) :
    ∀ φ : Fml τ V, φ.IsSentence → ∀ s, (Sat J (flat g u φ) s ↔ bval g φ)
  | rel R xs, h, _ => by
    exfalso
    have : xs ⟨0, hτ R⟩ ∈ (rel R xs : Fml τ V).freeVars := by simp [freeVars]
    rw [show (rel R xs : Fml τ V).freeVars = ∅ from h] at this
    simp at this
  | eq x y, h, _ => by
    exfalso
    have : x ∈ (eq x y : Fml τ V).freeVars := by simp [freeVars]
    rw [show (eq x y : Fml τ V).freeVars = ∅ from h] at this
    simp at this
  | neg φ, h, s => by
    simp only [flat, sat_neg, bval]
    rw [sat_flat_of_sentence hτ J g u φ h s]
  | conj φ ψ, h, s => by
    have h' : φ.freeVars ∪ ψ.freeVars = ∅ := h
    rw [Finset.union_eq_empty] at h'
    simp only [flat, sat_conj, bval]
    rw [sat_flat_of_sentence hτ J g u φ h'.1 s, sat_flat_of_sentence hτ J g u ψ h'.2 s]
  | ex ys φ, h, s => by
    have h' : (ex ys φ).freeVars = ∅ := h
    simp only [flat, bval]
    rw [if_pos h']
    by_cases hg : g (ex ys φ)
    · simp [hg]
    · simp [hg]

theorem sat_kappa [Inhabited V] {B : Type u} {J : (extV τ V).Interp B}
    {c : Option (Fml τ V)} {X : Finset V} {s : V → B}
    (hc : ∀ α', c = some α' → Sat J α'.lift s) : Sat J (kappa c X) s := by
  cases c with
  | none => simp [kappa]
  | some α' =>
    simp only [kappa]
    split_ifs
    · exact hc α' rfl
    · simp

/-! ### Soundness -/

/-- **Soundness of the flattening.** If the requirements hold in `J` and the enclosing guard
holds at `s`, the flattened formula and the original formula agree at `s` (in the reduct). -/
theorem flat_sound [Inhabited V] (g : Fml τ V → Prop) {B : Type u}
    {J : (extV τ V).Interp B} :
    ∀ (c : Option (Fml τ V)) (φ : Fml τ V), φ.IsGF → (reqs g c φ).HoldsAll J →
      ∀ (u : V) (s : V → B), (∀ α', c = some α' → Sat J α'.lift s) →
        (Sat J (flat g u φ) s ↔ Sat (reduct J) φ s)
  | _, rel _ _, _, _, _, _, _ => Iff.rfl
  | _, eq _ _, _, _, _, _, _ => Iff.rfl
  | c, neg φ, hgf, h, u, s, hc => by
    have hgf' : φ.IsGF := by cases hgf; assumption
    simp only [flat, sat_neg]
    rw [flat_sound g c φ hgf' h u s hc]
  | c, conj φ ψ, hgf, h, u, s, hc => by
    have ⟨hg1, hg2⟩ : φ.IsGF ∧ ψ.IsGF := by cases hgf; constructor <;> assumption
    rw [reqs, NF.holdsAll_app] at h
    simp only [flat, sat_conj]
    rw [flat_sound g c φ hg1 h.1 u s hc, flat_sound g c ψ hg2 h.2 u s hc]
  | c, ex ys (conj α ψ), hgf, h, u, s, hc => by
    have hgψ : ψ.IsGF := by cases hgf; assumption
    rw [reqs, NF.holdsAll_app] at h
    obtain ⟨hown, hrec⟩ := h
    have IH : ∀ (u' : V) (s' : V → B), Sat J α.lift s' →
        (Sat J (flat g u' ψ) s' ↔ Sat (reduct J) ψ s') := fun u' s' hα =>
      flat_sound g (some α) ψ hgψ hrec u' s' (fun α' h' => by cases h'; exact hα)
    by_cases hθ : (ex ys (conj α ψ)).freeVars = ∅
    · have hsub : (conj α ψ).freeVars ⊆ ys := by
        intro v hv
        by_contra hvy
        have : v ∈ (ex ys (conj α ψ)).freeVars := by
          simp only [freeVars, Finset.mem_sdiff] at hv ⊢
          exact ⟨hv, hvy⟩
        rw [hθ] at this
        simp at this
      by_cases hg : g (ex ys (conj α ψ))
      · -- a sentence guessed true
        have hflat : flat g u (ex ys (conj α ψ)) = eq u u := by
          simp only [flat]
          rw [if_pos hθ, if_pos hg]
        rw [hflat, sat_eq]
        refine iff_of_true rfl ?_
        simp only [own, if_pos hθ, if_pos hg] at hown
        obtain ⟨hT, hI, -⟩ := hown
        have hT1 := hT _ (List.mem_singleton_self _) s
        simp only [TReq.toFml, ownT, sat_ex, sat_conj, and_self] at hT1
        obtain ⟨t, ht⟩ := hT1
        have hI1 := hI _ (List.mem_singleton_self _) (upd {pick ys} t s)
        simp only [ExReq.toFml, ownIs, sat_gall, sat_ex, sat_conj] at hI1
        obtain ⟨t2, ht2α, ht2ψ⟩ := hI1 (upd {pick ys} t s) (by rw [upd_self]; exact ht)
        rw [sat_lift] at ht2α
        have hψ := (IH _ _ ((sat_lift _ _).2 ht2α)).1 ht2ψ
        refine ⟨upd (ys \ {pick ys}) t2 (upd {pick ys} (upd {pick ys} t s) (upd {pick ys} t s)),
          ?_⟩
        refine (sat_congr (conj α ψ) fun v hv => ?_).2 ⟨ht2α, hψ⟩
        rw [upd_of_mem (hsub hv)]
      · -- a sentence guessed false
        have hflat : flat g u (ex ys (conj α ψ)) = neg (eq u u) := by
          simp only [flat]
          rw [if_pos hθ, if_neg hg]
        rw [hflat]
        simp only [sat_neg, sat_eq, not_true_eq_false, false_iff]
        rintro ⟨t, htα, htψ⟩
        simp only [own, if_pos hθ, if_neg hg] at hown
        obtain ⟨-, -, hJ⟩ := hown
        have hJ1 := hJ _ (List.mem_singleton_self _) s
        simp only [UnReq.toFml, ownJs, sat_gall, sat_imp, sat_eq, sat_neg] at hJ1
        have key := hJ1 (upd ys t s) trivial trivial (upd ys t s)
        have hagree : ∀ v ∈ ys, upd (ys \ {pick ys}) (upd ys t s)
            (upd {pick ys} (upd ys t s) s) v = upd ys t s v := by
          intro v hv
          by_cases h1 : v ∈ ys \ {pick ys}
          · rw [upd_of_mem h1]
          · have : v = pick ys := by
              simp only [Finset.mem_sdiff, Finset.mem_singleton, not_and, not_not] at h1
              exact h1 hv
            rw [upd_of_not_mem h1, upd_of_mem (by simp [this])]
        have hα' : Sat J α.lift (upd (ys \ {pick ys}) (upd ys t s)
            (upd {pick ys} (upd ys t s) s)) := by
          rw [sat_lift]
          refine (sat_congr α fun v hv => hagree v (hsub ?_)).2 htα
          simp [freeVars, hv]
        have hnψ := key hα'
        rw [IH _ _ hα'] at hnψ
        apply hnψ
        refine (sat_congr ψ fun v hv => hagree v (hsub ?_)).2 htψ
        simp [freeVars, hv]
    · -- a non-sentence
      have hne : (ex ys (conj α ψ)).freeVars.Nonempty := Finset.nonempty_iff_ne_empty.2 hθ
      have hname : ∀ d d' : V, (Sat J (name (ex ys (conj α ψ)) d) s ↔
          Sat J (name (ex ys (conj α ψ)) d') s) := fun d d' => by
        simp only [name, sat_rel, enumV_congr hne d d']
      have hflat : flat g u (ex ys (conj α ψ)) = name (ex ys (conj α ψ)) u := by
        simp only [flat]
        rw [if_neg hθ]
      rw [hflat]
      simp only [own, if_neg hθ] at hown
      obtain ⟨-, hI, hJ⟩ := hown
      constructor
      · intro hn
        have hI1 := hI _ (List.mem_singleton_self _) s
        simp only [ExReq.toFml, ownI, sat_gall, sat_ex, sat_conj] at hI1
        obtain ⟨t2, ht2α, ht2ψ⟩ := hI1 s (by rw [upd_self]; exact (hname u _).1 hn)
        rw [upd_self] at ht2α ht2ψ
        have hψ := (IH _ _ ht2α).1 ht2ψ
        rw [sat_lift] at ht2α
        exact ⟨t2, ht2α, hψ⟩
      · rintro ⟨t, htα, htψ⟩
        by_contra hn
        have hJ1 := hJ _ (List.mem_singleton_self _) s
        simp only [UnReq.toFml, ownJ, sat_gall, sat_imp, sat_neg] at hJ1
        have key := hJ1 s (by rw [upd_self]; exact sat_kappa hc)
          (by rw [upd_self]; exact fun h => hn ((hname _ u).1 h))
        rw [upd_self] at key
        have hα' : Sat J α.lift (upd ys t s) := (sat_lift _ _).2 htα
        exact key t hα' ((IH _ _ hα').2 htψ)
  | _, ex _ (rel _ _), hgf, _, _, _, _ => by cases hgf
  | _, ex _ (eq _ _), hgf, _, _, _, _ => by cases hgf
  | _, ex _ (neg _), hgf, _, _, _, _ => by cases hgf
  | _, ex _ (ex _ _), hgf, _, _, _, _ => by cases hgf

/-- **FoSSaCS Lemma 6, condition 2.** If a structure satisfies all requirements of an
admissible run, its reduct satisfies `φ`. -/
theorem soundness [Inhabited V] (hτ : ∀ R, 0 < τ.arity R) {φ : Fml τ V} (hgf : φ.IsGF)
    (hs : φ.IsSentence) {g : Fml τ V → Prop} (hg : bval g φ) {B : Type u}
    {J : (extV τ V).Interp B} (h : (nfOf g φ).HoldsAll J) (s : V → B) :
    Sat (reduct J) φ s := by
  rw [holdsAll_nfOf] at h
  have := flat_sound g none φ hgf h default s (fun _ h' => by cases h')
  rw [← this, sat_flat_of_sentence hτ J g default φ hs s]
  exact hg

/-! ### Completeness -/

section Completeness

variable [Inhabited V] {A : Type u} (I : τ.Interp A) (s0 : V → A)

/-- The intended interpretation of `λ_θ` for a sentence `θ = ∃ȳ χ`: the values of `y₁` in
witnesses. -/
def lamSet : Fml τ V → A → Prop
  | ex ys χ => fun b => ∃ t, Sat I χ (upd ys t s0) ∧ upd ys t s0 (pick ys) = b
  | _ => fun _ => False

/-- The intended expansion: `R_θ` is interpreted as `θ`, and `λ_θ` as `lamSet θ`. -/
noncomputable def intended : (extV τ V).Interp A :=
  expand I fun θ c =>
    if θ.freeVars = ∅ then lamSet I s0 θ (c ⟨0, lt_of_lt_of_le Nat.one_pos (le_max_left _ _)⟩)
    else Sat I θ (ofTuple θ.freeVars (s0 default) c)

/-- The guesses read off `A`. -/
def guessOf : Fml τ V → Prop := fun θ => Sat I θ s0

theorem reduct_intended : reduct (intended I s0) = I := rfl

theorem sat_flat_intended :
    ∀ (φ : Fml τ V) (u : V) (s : V → A),
      Sat (intended I s0) (flat (guessOf I s0) u φ) s ↔ Sat I φ s
  | rel _ _, _, _ => Iff.rfl
  | eq _ _, _, _ => Iff.rfl
  | neg φ, u, s => by simp only [flat, sat_neg, sat_flat_intended φ u s]
  | conj φ ψ, u, s => by
    simp only [flat, sat_conj, sat_flat_intended φ u s, sat_flat_intended ψ u s]
  | ex ys φ, u, s => by
    by_cases hθ : (ex ys φ).freeVars = ∅
    · simp only [flat]
      rw [if_pos hθ, sat_of_sentence hθ s s0]
      by_cases hg : guessOf I s0 (ex ys φ)
      · rw [if_pos hg]
        simp only [sat_eq, true_iff]
        exact hg
      · rw [if_neg hg]
        simp only [sat_neg, sat_eq, not_true_eq_false, false_iff]
        exact hg
    · simp only [flat]
      rw [if_neg hθ]
      show (if (ex ys φ).freeVars = ∅ then _ else
        Sat I (ex ys φ) (ofTuple (ex ys φ).freeVars (s0 default)
          (s ∘ enumV (ex ys φ).freeVars u))) ↔ _
      rw [if_neg hθ]
      exact sat_congr _ fun v hv => ofTuple_enumV _ _ _ hv

theorem sat_name_intended (θ : Fml τ V) (d : V) (s : V → A) :
    Sat (intended I s0) (name θ d) s ↔
      if θ.freeVars = ∅ then lamSet I s0 θ (s d) else Sat I θ s := by
  have e : Sat (intended I s0) (name θ d) s ↔
      if θ.freeVars = ∅ then
        lamSet I s0 θ ((s ∘ enumV θ.freeVars d) ⟨0, lt_of_lt_of_le Nat.one_pos (le_max_left _ _)⟩)
      else Sat I θ (ofTuple θ.freeVars (s0 default) (s ∘ enumV θ.freeVars d)) := Iff.rfl
  rw [e]
  by_cases hθ : θ.freeVars = ∅
  · rw [if_pos hθ, if_pos hθ, Function.comp_apply, enumV_of_empty hθ]
  · rw [if_neg hθ, if_neg hθ]
    exact sat_congr _ fun v hv => ofTuple_enumV _ _ _ hv

theorem sat_lift_intended (φ : Fml τ V) (s : V → A) :
    Sat (intended I s0) φ.lift s ↔ Sat I φ s := sat_lift φ s

/-- The requirements hold in the intended expansion. -/
theorem intended_holds :
    ∀ (c : Option (Fml τ V)) (φ : Fml τ V), (reqs (guessOf I s0) c φ).HoldsAll (intended I s0)
  | _, rel _ _ => NF.holdsAll_empty _
  | _, eq _ _ => NF.holdsAll_empty _
  | c, neg φ => intended_holds c φ
  | c, conj φ ψ => NF.holdsAll_app.2 ⟨intended_holds c φ, intended_holds c ψ⟩
  | c, ex ys (conj α ψ) => by
    refine NF.holdsAll_app.2 ⟨?_, intended_holds (some α) ψ⟩
    by_cases hθ : (ex ys (conj α ψ)).freeVars = ∅
    · have hsub : (conj α ψ).freeVars ⊆ ys := by
        intro v hv
        by_contra hvy
        have : v ∈ (ex ys (conj α ψ)).freeVars := by
          simp only [freeVars, Finset.mem_sdiff] at hv ⊢
          exact ⟨hv, hvy⟩
        rw [hθ] at this
        simp at this
      have hnm : ∀ (d : V) (s : V → A), Sat (intended I s0) (name (ex ys (conj α ψ)) d) s ↔
          lamSet I s0 (ex ys (conj α ψ)) (s d) := by
        intro d s
        rw [sat_name_intended, if_pos hθ]
      by_cases hg : guessOf I s0 (ex ys (conj α ψ))
      · simp only [own, if_pos hθ, if_pos hg]
        refine ⟨?_, ?_, by simp⟩
        · simp only [List.mem_singleton, forall_eq]
          intro s
          obtain ⟨t, ht⟩ := hg
          simp only [TReq.toFml, ownT, sat_ex, sat_conj, and_self]
          refine ⟨fun _ => upd ys t s0 (pick ys), ?_⟩
          rw [hnm]
          simp only [upd_of_mem (Finset.mem_singleton_self _)]
          exact ⟨t, ht, rfl⟩
        · simp only [List.mem_singleton, forall_eq]
          intro s
          simp only [ExReq.toFml, ownIs, sat_gall, sat_ex, sat_conj]
          intro t1 ht1
          rw [hnm] at ht1
          obtain ⟨t', ht'χ, ht'y⟩ := ht1
          refine ⟨upd ys t' s0, ?_⟩
          have hagree : ∀ v ∈ ys, upd (ys \ {pick ys}) (upd ys t' s0)
              (upd {pick ys} t1 s) v = upd ys t' s0 v := by
            intro v hv
            by_cases h1 : v ∈ ys \ {pick ys}
            · rw [upd_of_mem h1]
            · have : v = pick ys := by
                simp only [Finset.mem_sdiff, Finset.mem_singleton, not_and, not_not] at h1
                exact h1 hv
              rw [upd_of_not_mem h1, this, ht'y]
          rw [sat_conj] at ht'χ
          refine ⟨(sat_lift_intended I s0 _ _).2
            ((sat_congr α fun v hv => hagree v (hsub (by simp [freeVars, hv]))).2 ht'χ.1), ?_⟩
          rw [sat_flat_intended]
          exact (sat_congr ψ fun v hv => hagree v (hsub (by simp [freeVars, hv]))).2 ht'χ.2
      · simp only [own, if_pos hθ, if_neg hg]
        refine ⟨by simp, by simp, ?_⟩
        simp only [List.mem_singleton, forall_eq]
        intro s
        simp only [UnReq.toFml, ownJs, sat_gall, sat_imp, sat_eq, sat_neg]
        intro t1 _ _ t2 hα hψ
        rw [sat_lift_intended] at hα
        rw [sat_flat_intended] at hψ
        apply hg
        refine ⟨upd (ys \ {pick ys}) t2 (upd {pick ys} t1 s), ?_⟩
        refine (sat_congr (conj α ψ) fun v hv => ?_).2 ⟨hα, hψ⟩
        rw [upd_of_mem (hsub hv)]
    · have hnm : ∀ (d : V) (s : V → A), Sat (intended I s0) (name (ex ys (conj α ψ)) d) s ↔
          Sat I (ex ys (conj α ψ)) s := by
        intro d s
        rw [sat_name_intended, if_neg hθ]
      simp only [own, if_neg hθ]
      refine ⟨by simp, ?_, ?_⟩
      · simp only [List.mem_singleton, forall_eq]
        intro s
        simp only [ExReq.toFml, ownI, sat_gall, sat_ex, sat_conj]
        intro t1 ht1
        rw [hnm] at ht1
        obtain ⟨t2, ht2α, ht2ψ⟩ := ht1
        exact ⟨t2, (sat_lift_intended I s0 _ _).2 ht2α, (sat_flat_intended I s0 _ _ _).2 ht2ψ⟩
      · simp only [List.mem_singleton, forall_eq]
        intro s
        simp only [UnReq.toFml, ownJ, sat_gall, sat_imp, sat_neg]
        intro t1 _ hn t2 hα hψ
        rw [hnm] at hn
        rw [sat_lift_intended] at hα
        rw [sat_flat_intended] at hψ
        exact hn ⟨t2, hα, hψ⟩
  | _, ex _ (rel _ _) => NF.holdsAll_empty _
  | _, ex _ (eq _ _) => NF.holdsAll_empty _
  | _, ex _ (neg _) => NF.holdsAll_empty _
  | _, ex _ (ex _ _) => NF.holdsAll_empty _

/-- **FoSSaCS Lemma 6, condition 1.** If `A ⊨ φ`, the run read off `A` is admissible and an
expansion of `A` satisfies all its requirements. -/
theorem completeness (hτ : ∀ R, 0 < τ.arity R) {φ : Fml τ V} (hs : φ.IsSentence)
    (h : Sat I φ s0) :
    bval (guessOf I s0) φ ∧ (nfOf (guessOf I s0) φ).HoldsAll (intended I s0) ∧
      reduct (intended I s0) = I := by
  refine ⟨?_, holdsAll_nfOf.2 (intended_holds I s0 none φ), rfl⟩
  rw [← sat_flat_of_sentence hτ (intended I s0) (guessOf I s0) default φ hs s0,
    sat_flat_intended]
  exact h

end Completeness

end UGF

end Dissertation
