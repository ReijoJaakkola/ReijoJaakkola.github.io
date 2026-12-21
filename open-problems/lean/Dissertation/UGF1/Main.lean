import Dissertation.UGF1.Sep

/-!
# UGF₁ (manuscript 005): constructive Craig interpolation

**Theorem `int:thm:cip` of 005.** For UGF₁ sentences `φ` and `ψ`, the type elimination decides
whether `φ ⊨ ψ`. When the entailment holds, it constructs an interpolant in UGF₁ over the common
symbols.

* `setupOf φ ψ G G'` is the elimination for the normal form of the run `G` of `φ` (left side) and
  the run `G'` of `¬ψ` (right side). The common symbols are `S0 = sig φ ∩ sig ψ`. The variable
  pool has the size of the largest guard of an existential requirement on either side.
* `interpF φ ψ` is the interpolant of equation `int:eq:final`. `interp φ ψ` is `none` if some pair
  of runs passes the test of Lemma `int:lem:fixed`, and `some (interpF φ ψ)` otherwise.
* `entails_iff`: `φ ⊨ ψ` iff no pair of runs passes the test. This is a finite check: there are
  finitely many runs (`runs`, a `Finset`). The test quantifies over tables, which are finite sets
  of atoms on at most `w` positions (`Setup.Wit.card_le`), and over assignments into them. It
  never quantifies over models.
* `cip` is **Theorem `int:thm:cip`**.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace UGF

open Fml

open scoped Classical

variable {τ : Vocab}

/-- A witness table has at most as many positions as the guard of its requirement has variables.
So the search for compatible witnesses in `leftDef` ranges over tables on at most `w` positions. -/
theorem Setup.Wit.card_le {r : ExReq (extV τ ℕ) ℕ} {k : ℕ} {t : Tab (extV τ ℕ) (k + 1)}
    (h : Setup.Wit r t) : k + 1 ≤ r.β.freeVars.card := by
  obtain ⟨s, -, hon, -⟩ := h
  have hsub : (Finset.univ : Finset (Fin (k + 1))) ⊆ r.β.freeVars.image s := fun j _ => by
    obtain ⟨v, hv, rfl⟩ := hon j
    exact Finset.mem_image_of_mem s hv
  calc k + 1 = (Finset.univ : Finset (Fin (k + 1))).card := by simp
    _ ≤ (r.β.freeVars.image s).card := Finset.card_le_card hsub
    _ ≤ r.β.freeVars.card := Finset.card_image_le

/-- **The test is a finite check.** In `leftDef`, the search for a compatible witness may be
restricted to tables on at most `w` positions. -/
theorem Setup.leftDef_iff_bounded {S : Setup τ} (hS : S.OK) {Z : Finset (Pair τ)} {p : Pair τ} :
    S.leftDef Z p ↔ ∃ r ∈ S.nL.I, Setup.Active r p.1 ∧
      ¬ ∃ k < S.w, ∃ tL tR : Tab (extV τ ℕ) (k + 1), S.Compat Z tL tR ∧
        typ S.σL tL 0 = p.1 ∧ typ S.σR tR 0 = p.2 ∧ Setup.Wit r tL := by
  unfold Setup.leftDef
  constructor
  · rintro ⟨r, hr, ha, hn⟩
    exact ⟨r, hr, ha, fun ⟨k, _, tL, tR, h⟩ => hn ⟨k, tL, tR, h⟩⟩
  · rintro ⟨r, hr, ha, hn⟩
    refine ⟨r, hr, ha, fun ⟨k, tL, tR, h1, h2, h3, h4⟩ => hn ⟨k, ?_, tL, tR, h1, h2, h3, h4⟩⟩
    have e1 := Setup.Wit.card_le h4
    have e2 := hS.wL r hr
    omega

/-! ### The elimination for a pair of runs -/

/-- The largest guard of an existential requirement in a list, and at least `1`. -/
def wOfL : List (ExReq (extV τ ℕ) ℕ) → ℕ
  | [] => 1
  | r :: l => max r.β.freeVars.card (wOfL l)

theorem one_le_wOfL : ∀ l : List (ExReq (extV τ ℕ) ℕ), 1 ≤ wOfL l
  | [] => le_rfl
  | _ :: l => le_max_of_le_right (one_le_wOfL l)

theorem le_wOfL : ∀ l : List (ExReq (extV τ ℕ) ℕ), ∀ r ∈ l, r.β.freeVars.card ≤ wOfL l
  | [], r, h => absurd h (by simp)
  | r' :: l, r, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_max_of_le_right (le_wOfL l r h)

/-- The common symbols of `φ` and `ψ`. -/
noncomputable def commonS (φ ψ : Fml τ ℕ) : Finset τ.Sym := φ.symsF ∩ ψ.symsF

/-- The elimination for the run `G` of `φ` (left) and the run `G'` of `¬ψ` (right). -/
noncomputable def setupOf (φ ψ : Fml τ ℕ) (G G' : Finset (Fml τ ℕ)) : Setup τ where
  σL := (nfOf (gOf G) φ).symsF ∪ (commonS φ ψ).image Sum.inl
  σR := (nfOf (gOf G') (neg ψ)).symsF ∪ (commonS φ ψ).image Sum.inl
  S0 := commonS φ ψ
  nL := nfOf (gOf G) φ
  nR := nfOf (gOf G') (neg ψ)
  w := max (wOfL (nfOf (gOf G) φ).I) (wOfL (nfOf (gOf G') (neg ψ)).I)

section Main

variable {φ ψ : Fml τ ℕ}

theorem setupOf_ok (hτ : ∀ R, 0 < τ.arity R) (hφ : φ.IsUGF1) (hφs : φ.IsSentence)
    (hψ : ψ.IsUGF1) (hψs : ψ.IsSentence) (G G' : Finset (Fml τ ℕ)) :
    (setupOf φ ψ G G').OK where
  ar := hτ
  L := (nfOf_ok hτ (gOf G) hφ hφs).mono Finset.subset_union_left
  R := (nfOf_ok hτ (gOf G') (hψ.neg hψs) hψs).mono Finset.subset_union_left
  h0L := Finset.subset_union_right
  h0R := Finset.subset_union_right
  TL := List.cons_ne_nil _ _
  TR := List.cons_ne_nil _ _
  w1 := le_max_of_le_left (one_le_wOfL _)
  wL := fun r hr => (le_wOfL _ r hr).trans (le_max_left _ _)
  wR := fun r hr => (le_wOfL _ r hr).trans (le_max_right _ _)

theorem setupOf_nL (G G' : Finset (Fml τ ℕ)) : (setupOf φ ψ G G').nL = nfOf (gOf G) φ := rfl

theorem setupOf_nR (G G' : Finset (Fml τ ℕ)) : (setupOf φ ψ G G').nR = nfOf (gOf G') (neg ψ) :=
  rfl

theorem setupOf_S0 (G G' : Finset (Fml τ ℕ)) : (setupOf φ ψ G G').S0 = commonS φ ψ := rfl

theorem setupOf_σL (G G' : Finset (Fml τ ℕ)) :
    (setupOf φ ψ G G').σL = (nfOf (gOf G) φ).symsF ∪ (commonS φ ψ).image Sum.inl := rfl

theorem setupOf_σR (G G' : Finset (Fml τ ℕ)) :
    (setupOf φ ψ G G').σR = (nfOf (gOf G') (neg ψ)).symsF ∪ (commonS φ ψ).image Sum.inl := rfl

theorem setupOf_w (G G' : Finset (Fml τ ℕ)) :
    (setupOf φ ψ G G').w = max (wOfL (nfOf (gOf G) φ).I) (wOfL (nfOf (gOf G') (neg ψ)).I) := rfl

/- `setupOf` is sealed: otherwise `whnf` tries to evaluate the separators of a concrete setup,
which is hopeless. Its fields are reached through the lemmas above. -/
attribute [irreducible] setupOf

/-! ### The interpolant -/

/-- The interpolant of equation `int:eq:final`: a disjunction over the runs of `φ` of the
conjunction over the runs of `¬ψ` of the separators of Proposition `int:prop:separator`. -/
noncomputable def interpF (φ ψ : Fml τ ℕ) : Fml τ ℕ :=
  disjS 0 ((runs φ).toList.map fun G =>
    conjS 0 ((runs (neg ψ)).toList.map fun G' => (setupOf φ ψ G G').propSep))

/-- The procedure of Theorem `int:thm:cip`: `none` if some pair of runs passes the test, the
interpolant otherwise. -/
noncomputable def interp (φ ψ : Fml τ ℕ) : Option (Fml τ ℕ) :=
  if ∃ G ∈ runs φ, ∃ G' ∈ runs (neg ψ), (setupOf φ ψ G G').Passes then none
  else some (interpF φ ψ)

/-- No pair of runs passes the test. -/
def NoPass (φ ψ : Fml τ ℕ) : Prop :=
  ¬ ∃ G ∈ runs φ, ∃ G' ∈ runs (neg ψ), (setupOf φ ψ G G').Passes

variable (hτ : ∀ R, 0 < τ.arity R) (hφ : φ.IsUGF1) (hφs : φ.IsSentence) (hψ : ψ.IsUGF1)
  (hψs : ψ.IsSentence)

include hτ hφ hφs hψ hψs

/-- Proposition `int:prop:separator` for a pair of runs. -/
theorem propSep_runs (hno : NoPass φ ψ) {G G' : Finset (Fml τ ℕ)} (hG : G ∈ runs φ)
    (hG' : G' ∈ runs (neg ψ)) :
    (setupOf φ ψ G G').propSep.IsUGF1 ∧ (setupOf φ ψ G G').propSep.IsSentence ∧
    (setupOf φ ψ G G').propSep.syms ⊆ ↑(commonS φ ψ) ∧
    (∀ (A : Type u) (J : (extV τ ℕ).Interp A) (s : ℕ → A), (nfOf (gOf G) φ).HoldsAll J →
      Sat (reduct J) (setupOf φ ψ G G').propSep s) ∧
    (∀ (A : Type u) (J : (extV τ ℕ).Interp A) (s : ℕ → A),
      (nfOf (gOf G') (neg ψ)).HoldsAll J → ¬ Sat (reduct J) (setupOf φ ψ G G').propSep s) := by
  have h := Setup.propSep_ok.{u} (setupOf_ok hτ hφ hφs hψ hψs G G')
    fun hP => hno ⟨G, hG, G', hG', hP⟩
  unfold Setup.IsPropSep at h
  rw [setupOf_nL, setupOf_nR, setupOf_S0] at h
  exact h

theorem interpF_syntax (hno : NoPass φ ψ) :
    (interpF φ ψ).IsUGF1 ∧ (interpF φ ψ).IsSentence ∧ (interpF φ ψ).syms ⊆ ↑(commonS φ ψ) := by
  refine disjS_ok fun θ hθ => ?_
  obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hθ
  refine conjS_ok fun θ' hθ' => ?_
  obtain ⟨G', hG', rfl⟩ := List.mem_map.1 hθ'
  obtain ⟨h1, h2, h3, -, -⟩ := propSep_runs.{0} hτ hφ hφs hψ hψs hno
    (Finset.mem_toList.1 hG) (Finset.mem_toList.1 hG')
  exact ⟨h1, h2, h3⟩

/-- `φ ⊨ ϑ` (proof of Theorem `int:thm:cip`). -/
theorem interpF_left (hno : NoPass φ ψ) : Entails.{u} φ (interpF φ ψ) := by
  intro A I s h
  obtain ⟨G, hG, hH⟩ := exists_run hτ hφs I s h
  rw [interpF, sat_disjS]
  refine ⟨_, List.mem_map.2 ⟨G, Finset.mem_toList.2 hG, rfl⟩, (sat_conjS _).2 fun θ hθ => ?_⟩
  obtain ⟨G', hG', rfl⟩ := List.mem_map.1 hθ
  exact (propSep_runs.{u} hτ hφ hφs hψ hψs hno hG (Finset.mem_toList.1 hG')).2.2.2.1
    A (intended I s) s hH

/-- `ϑ ⊨ ψ` (proof of Theorem `int:thm:cip`). -/
theorem interpF_right (hno : NoPass φ ψ) : Entails.{u} (interpF φ ψ) ψ := by
  intro A I s h
  by_contra hψ'
  have hn : Sat I (neg ψ) s := hψ'
  obtain ⟨G', hG', hH⟩ := exists_run hτ (show (neg ψ).IsSentence from hψs) I s hn
  rw [interpF, sat_disjS] at h
  obtain ⟨θ, hθ, hsat⟩ := h
  obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hθ
  have := (sat_conjS _).1 hsat _ (List.mem_map.2 ⟨G', Finset.mem_toList.2 hG', rfl⟩)
  exact (propSep_runs.{u} hτ hφ hφs hψ hψs hno (Finset.mem_toList.1 hG) hG').2.2.2.2
    A (intended I s) s hH this

/-- A pair of runs passing the test gives a model of `φ ∧ ¬ψ` (proof of Theorem
`int:thm:cip`): the joint model of Lemma `int:lem:fixed`, restricted to the original symbols. -/
theorem not_entails_of_passes {G G' : Finset (Fml τ ℕ)} (hG : G ∈ runs φ)
    (hG' : G' ∈ runs (neg ψ)) (hP : (setupOf φ ψ G G').Passes) : ¬ Entails.{u} φ ψ := by
  obtain ⟨JL, JR, hJL, hJR, hag⟩ := Setup.joint_of_passes (setupOf_ok hτ hφ hφs hψ hψs G G') hP
  rw [setupOf_nL] at hJL
  rw [setupOf_nR] at hJR
  let I : τ.Interp (Node (Pair τ)) := fun R =>
    if R ∈ φ.symsF then JL (Sum.inl R) else JR (Sum.inl R)
  let s : ℕ → Node (Pair τ) := fun _ => .root (∅, ∅)
  have h1 : Sat I φ s := by
    refine (sat_congr_syms φ (fun R hR => ?_) s).2 (sound_of_run hτ hφ.1.1 hφs hG hJL s)
    show (if R ∈ φ.symsF then JL (Sum.inl R) else JR (Sum.inl R)) = reduct JL R
    rw [if_pos (mem_symsF.2 hR)]
    rfl
  have h2 : ¬ Sat I ψ s := by
    have hn := sound_of_run hτ (hψ.neg hψs).1.1 hψs hG' hJR s
    refine fun h => sat_neg.1 hn ((sat_congr_syms ψ (fun R hR => ?_) s).1 h)
    show (if R ∈ φ.symsF then JL (Sum.inl R) else JR (Sum.inl R)) = reduct JR R
    split_ifs with hR'
    · have hR0 : R ∈ (setupOf φ ψ G G').S0 := by
        rw [setupOf_S0]
        exact Finset.mem_inter.2 ⟨hR', mem_symsF.2 hR⟩
      exact hag (Sum.inl R) ((setupOf φ ψ G G').mem_σ0.2 ⟨R, hR0, rfl⟩)
    · rfl
  intro hE
  exact h2 ((sat_ulI.{0, u} I ψ s).1
    (hE (ULift.{u} (Node (Pair τ))) (ulI I) (ULift.up ∘ s) ((sat_ulI.{0, u} I φ s).2 h1)))

/-- **The test decides entailment** (Theorem `int:thm:cip`, first part): `φ ⊨ ψ` iff no pair of
runs of `φ` and `¬ψ` passes the test of Lemma `int:lem:fixed`. -/
theorem entails_iff :
    Entails.{u} φ ψ ↔ ∀ G ∈ runs φ, ∀ G' ∈ runs (neg ψ), ¬ (setupOf φ ψ G G').Passes := by
  constructor
  · intro hE G hG G' hG' hP
    exact not_entails_of_passes hτ hφ hφs hψ hψs hG hG' hP hE
  · intro h
    have hno : NoPass φ ψ := fun ⟨G, hG, G', hG', hP⟩ => h G hG G' hG' hP
    intro A I s hs
    exact interpF_right hτ hφ hφs hψ hψs hno A I s (interpF_left hτ hφ hφs hψ hψs hno A I s hs)

/-- **005, Theorem `int:thm:cip` (constructive Craig interpolation).** For UGF₁ sentences `φ` and
`ψ`, the procedure `interp` returns an interpolant exactly when `φ ⊨ ψ`. Every interpolant it
returns is a UGF₁ sentence over the common symbols of `φ` and `ψ`, entailed by `φ` and
entailing `ψ`. -/
theorem cip :
    ((interp φ ψ).isSome ↔ Entails.{u} φ ψ) ∧
    ∀ θ, interp φ ψ = some θ → θ.IsUGF1 ∧ θ.IsSentence ∧ θ.syms ⊆ φ.syms ∩ ψ.syms ∧
      Entails.{u} φ θ ∧ Entails.{u} θ ψ := by
  have key : ∀ θ, interp φ ψ = some θ → θ.IsUGF1 ∧ θ.IsSentence ∧ θ.syms ⊆ φ.syms ∩ ψ.syms ∧
      Entails.{u} φ θ ∧ Entails.{u} θ ψ := by
    intro θ h
    unfold interp at h
    split_ifs at h with hP
    cases h
    obtain ⟨h1, h2, h3⟩ := interpF_syntax hτ hφ hφs hψ hψs hP
    refine ⟨h1, h2, fun R hR => ?_, interpF_left hτ hφ hφs hψ hψs hP,
      interpF_right hτ hφ hφs hψ hψs hP⟩
    have := h3 hR
    rw [commonS, Finset.coe_inter] at this
    exact ⟨mem_symsF.1 this.1, mem_symsF.1 this.2⟩
  refine ⟨⟨fun h => ?_, fun hE => ?_⟩, key⟩
  · obtain ⟨θ, hθ⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨-, -, -, h1, h2⟩ := key θ hθ
    exact fun A I s hs => h2 A I s (h1 A I s hs)
  · have hno : NoPass φ ψ := fun ⟨G, hG, G', hG', hP⟩ =>
      (entails_iff hτ hφ hφs hψ hψs).1 hE G hG G' hG' hP
    unfold interp
    rw [if_neg hno]
    rfl

end Main

end UGF

end Dissertation
