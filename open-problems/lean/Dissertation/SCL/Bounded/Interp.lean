import Dissertation.PF.Tools
import Dissertation.SCL.Bounded.Defs

/-!
# Positive interpretations (manuscript 012, Lemma `ord:interpret`)

A `k`-dimensional interpretation of a structure `(B, <)` in a structure `𝔄` is given by
*templates*: positive formulas over the vocabulary of `𝔄` that define, at any list of argument
variables,
* the domain `D ⊆ Aᵏ` and its complement (`dP`, `dN`, `k` arguments),
* the interpreted equality and its complement (`eP`, `eN`, `2k` arguments),
* the interpreted order and its complement (`lP`, `lN`, `2k` arguments).

`Tmpl.interp T off ψ` translates a positive formula `ψ` over `{<}`: the variable `v` becomes the
block `off + k v, …, off + k v + k - 1`; atoms become templates at the blocks of their arguments;
`∃` is relativized by `dP`, `∀` by `dN`; a relation variable of arity `m` becomes one of arity
`m k`; the body of a fixed point is conjoined with `dP` at the blocks of the bound tuple.

`sat_interp`: if the templates are correct for a surjection `π : D → B` (`Valid`), then `ψ*`
holds in `𝔄` under an assignment whose blocks represent an assignment of `B` exactly when `ψ`
holds in `B` under it. The templates may have parameters: free variables below `off`, which the
translation never rebinds (`Good`). Relation variables are interpreted by pullbacks (`PB`). The
fixed-point case is two pre-fixed-point arguments: the manuscript's "transfinite induction
identifies the resulting fixed point with that on the quotient".

The manuscript's version translates SCL formulas into SCL formulas. Here formulas go through
positive formulas (Theorem 4.21) in both directions, and the interpreted relations need no
invariance hypothesis because `π` is a function: equal values of `π` are the interpreted equality.

**Not yet author-audited.**
-/

universe u v

namespace Dissertation

namespace Bounded

open PF PF.Fml

variable {τ : Vocab}

/-- The templates of a `k`-dimensional interpretation of `{<}`. -/
structure Tmpl (τ : Vocab) where
  k : ℕ
  dP : List ℕ → Fml τ
  dN : List ℕ → Fml τ
  eP : List ℕ → Fml τ
  eN : List ℕ → Fml τ
  lP : List ℕ → Fml τ
  lN : List ℕ → Fml τ

namespace Tmpl

variable (T : Tmpl τ) (off : ℕ)

/-- **The translation** of a positive formula over `{<}` along the templates. -/
def interp : Fml ordVocab → Fml τ
  | .lit pos _ ys => (if pos then T.lP else T.lN) (blk T.k off (ys 0) ++ blk T.k off (ys 1))
  | .eq pos x y => (if pos then T.eP else T.eN) (blk T.k off x ++ blk T.k off y)
  | .tt => .tt
  | .ff => .ff
  | .and φ ψ => .and (interp φ) (interp ψ)
  | .or φ ψ => .or (interp φ) (interp ψ)
  | .ex x φ => exs (blk T.k off x) (.and (T.dP (blk T.k off x)) (interp φ))
  | .all x φ => alls (blk T.k off x) (.or (T.dN (blk T.k off x)) (interp φ))
  | .rvar X ys => .rvar X (blks T.k off ys)
  | .lfp X xs φ us => .lfp X (blks T.k off xs)
      (.and (conjs (xs.map fun x => T.dP (blk T.k off x))) (interp φ)) (blks T.k off us)

/-- The templates are well formed at every argument list of the right length. -/
def WFT : Prop :=
  ∀ (as : List ℕ) (Γ : ℕ → Option ℕ),
    (as.length = T.k → (T.dP as).WF Γ ∧ (T.dN as).WF Γ) ∧
    (as.length = 2 * T.k → (T.eP as).WF Γ ∧ (T.eN as).WF Γ ∧ (T.lP as).WF Γ ∧ (T.lN as).WF Γ)

theorem wf_interp (hT : T.WFT) (hk : 0 < T.k) :
    ∀ (ψ : Fml ordVocab) (Γ : ℕ → Option ℕ), ψ.WF Γ →
      (T.interp off ψ).WF (fun X => (Γ X).map (T.k * ·)) := by
  intro ψ
  induction ψ with
  | lit pos R ys =>
    intro Γ _
    have h := (hT (blk T.k off (ys 0) ++ blk T.k off (ys 1)) (fun X => (Γ X).map (T.k * ·))).2
      (by simp; omega)
    cases pos
    · exact h.2.2.2
    · exact h.2.2.1
  | eq pos x y =>
    intro Γ _
    have h := (hT (blk T.k off x ++ blk T.k off y) (fun X => (Γ X).map (T.k * ·))).2
      (by simp; omega)
    cases pos
    · exact h.2.1
    · exact h.1
  | tt => intro _ _; trivial
  | ff => intro _ _; trivial
  | and φ ψ ih₁ ih₂ => intro Γ h; exact ⟨ih₁ Γ h.1, ih₂ Γ h.2⟩
  | or φ ψ ih₁ ih₂ => intro Γ h; exact ⟨ih₁ Γ h.1, ih₂ Γ h.2⟩
  | ex x φ ih =>
    intro Γ h
    exact (wf_exs _ _ _).2 ⟨((hT _ _).1 (length_blk _ _ _)).1, ih Γ h⟩
  | all x φ ih =>
    intro Γ h
    exact (wf_alls _ _ _).2 ⟨((hT _ _).1 (length_blk _ _ _)).2, ih Γ h⟩
  | rvar X ys =>
    intro Γ h
    show (Γ X).map (T.k * ·) = some (blks T.k off ys).length
    rw [show Γ X = some ys.length from h, length_blks]
    rfl
  | lfp X xs φ us ih =>
    intro Γ h
    obtain ⟨hnd, hl, hφ⟩ := h
    refine ⟨nodup_blks hk hnd, by rw [length_blks, length_blks, hl], ?_, ?_⟩
    · exact wf_conjs _ _ fun d hd => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hd
        exact ((hT _ _).1 (length_blk _ _ _)).1
    · have heq : Function.update (fun X => (Γ X).map (T.k * ·)) X (some (blks T.k off xs).length) =
          fun Y => ((Function.update Γ X (some xs.length)) Y).map (T.k * ·) := by
        funext Y
        by_cases hYX : Y = X
        · subst hYX
          simp [length_blks]
        · simp [Function.update_of_ne hYX]
      rw [heq]
      exact ih _ hφ

section Sem

variable {A : Type u} (I : τ.Interp A) {B : Type v} (rB : B → B → Prop)

/-- Assignments that keep the parameters (the variables below `off`) at their values in `s₀`. -/
def Good (off : ℕ) (s₀ s : ℕ → A) : Prop := ∀ p < off, s p = s₀ p

/-- The pullback of a relation on lists of `B`: lists of `A` cut into chunks of length `k` in `D`
whose images under `π` are in the relation. -/
def PB (D : List A → Prop) (π : List A → B) (k : ℕ) (P : List B → Prop) (l : List A) : Prop :=
  ∃ ts : List (List A), (∀ t ∈ ts, t.length = k ∧ D t) ∧ l = ts.flatten ∧ P (ts.map π)

/-- **Correct templates** for the surjection `π : D → B`, at assignments that keep the
parameters. -/
structure Valid (T : Tmpl τ) (off : ℕ) (s₀ : ℕ → A) (D : List A → Prop) (π : List A → B) :
    Prop where
  pos : 0 < T.k
  surj : ∀ b, ∃ t, t.length = T.k ∧ D t ∧ π t = b
  dP : ∀ (as : List ℕ) (ρ : ℕ → List A → Prop) (s : ℕ → A), as.length = T.k → Good off s₀ s →
    ((T.dP as).Sat I ρ s ↔ D (as.map s))
  dN : ∀ (as : List ℕ) (ρ : ℕ → List A → Prop) (s : ℕ → A), as.length = T.k → Good off s₀ s →
    ((T.dN as).Sat I ρ s ↔ ¬ D (as.map s))
  eP : ∀ (as bs : List ℕ) (ρ : ℕ → List A → Prop) (s : ℕ → A), as.length = T.k →
    bs.length = T.k → Good off s₀ s → D (as.map s) → D (bs.map s) →
    ((T.eP (as ++ bs)).Sat I ρ s ↔ π (as.map s) = π (bs.map s))
  eN : ∀ (as bs : List ℕ) (ρ : ℕ → List A → Prop) (s : ℕ → A), as.length = T.k →
    bs.length = T.k → Good off s₀ s → D (as.map s) → D (bs.map s) →
    ((T.eN (as ++ bs)).Sat I ρ s ↔ π (as.map s) ≠ π (bs.map s))
  lP : ∀ (as bs : List ℕ) (ρ : ℕ → List A → Prop) (s : ℕ → A), as.length = T.k →
    bs.length = T.k → Good off s₀ s → D (as.map s) → D (bs.map s) →
    ((T.lP (as ++ bs)).Sat I ρ s ↔ rB (π (as.map s)) (π (bs.map s)))
  lN : ∀ (as bs : List ℕ) (ρ : ℕ → List A → Prop) (s : ℕ → A), as.length = T.k →
    bs.length = T.k → Good off s₀ s → D (as.map s) → D (bs.map s) →
    ((T.lN (as ++ bs)).Sat I ρ s ↔ ¬ rB (π (as.map s)) (π (bs.map s)))

variable {I rB}

theorem Good.updL_blk {off : ℕ} {s₀ s : ℕ → A} (h : Good off s₀ s) (k x : ℕ) (t : List A) :
    Good off s₀ (updL s (blk k off x) t) := fun p hp => (updL_blk_lt s x t hp).trans (h p hp)

theorem Good.updL_blks {off : ℕ} {s₀ s : ℕ → A} (h : Good off s₀ s) (k : ℕ) (xs : List ℕ)
    (t : List A) : Good off s₀ (updL s (blks k off xs) t) :=
  fun p hp => (updL_blks_lt s xs t hp).trans (h p hp)

/-- The pullback at the blocks of a list of variables whose blocks represent `sB`. -/
theorem pb_blks {D : List A → Prop} {π : List A → B} {k off : ℕ} (hk : 0 < k)
    {P : List B → Prop} {ys : List ℕ} {sA : ℕ → A} {sB : ℕ → B}
    (h : ∀ v ∈ ys, D ((blk k off v).map sA) ∧ π ((blk k off v).map sA) = sB v) :
    PB D π k P ((blks k off ys).map sA) ↔ P (ys.map sB) := by
  have hts : ∀ t ∈ ys.map (fun v => (blk k off v).map sA), t.length = k ∧ D t := by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
    exact ⟨by simp, (h v hv).1⟩
  have hπ : (ys.map fun v => (blk k off v).map sA).map π = ys.map sB := by
    rw [List.map_map]
    exact List.map_congr_left fun v hv => (h v hv).2
  constructor
  · rintro ⟨ts, hts', heq, hP⟩
    rw [map_blks] at heq
    have := chunks_unique hk (fun t ht => (hts t ht).1) (fun t ht => (hts' t ht).1) heq
    rw [← this, hπ] at hP
    exact hP
  · intro hP
    exact ⟨_, hts, map_blks sA k off ys, by rw [hπ]; exact hP⟩

/-- **The interpretation lemma.** -/
theorem sat_interp {T : Tmpl τ} {off : ℕ} {s₀ : ℕ → A} {D : List A → Prop} {π : List A → B}
    (hv : Valid I rB T off s₀ D π) :
    ∀ (ψ : Fml ordVocab) (Γ : ℕ → Option ℕ), ψ.WF Γ →
    ∀ (ρB : ℕ → List B → Prop) (sB : ℕ → B) (ρA : ℕ → List A → Prop) (sA : ℕ → A),
      Good off s₀ sA →
      (∀ v ∈ ψ.fv, D ((blk T.k off v).map sA) ∧ π ((blk T.k off v).map sA) = sB v) →
      (∀ X ∈ ψ.frv, ρA X = PB D π T.k (ρB X)) →
      ((T.interp off ψ).Sat I ρA sA ↔ ψ.Sat (ordInterp rB) ρB sB) := by
  intro ψ
  induction ψ with
  | lit pos R ys =>
    intro Γ _ ρB sB ρA sA hg hfv _
    have h0 := hfv (ys 0) ⟨0, rfl⟩
    have h1 := hfv (ys 1) ⟨1, rfl⟩
    cases pos
    · show (T.lN _).Sat I ρA sA ↔ (ordInterp rB R (sB ∘ ys) ↔ false = true)
      rw [hv.lN _ _ ρA sA (length_blk _ _ _) (length_blk _ _ _) hg h0.1 h1.1, h0.2, h1.2]
      simp [ordInterp]
    · show (T.lP _).Sat I ρA sA ↔ (ordInterp rB R (sB ∘ ys) ↔ true = true)
      rw [hv.lP _ _ ρA sA (length_blk _ _ _) (length_blk _ _ _) hg h0.1 h1.1, h0.2, h1.2]
      simp [ordInterp]
  | eq pos x y =>
    intro Γ _ ρB sB ρA sA hg hfv _
    have h0 := hfv x (by simp [fv])
    have h1 := hfv y (by simp [fv])
    cases pos
    · show (T.eN _).Sat I ρA sA ↔ (sB x = sB y ↔ false = true)
      rw [hv.eN _ _ ρA sA (length_blk _ _ _) (length_blk _ _ _) hg h0.1 h1.1, h0.2, h1.2]
      simp
    · show (T.eP _).Sat I ρA sA ↔ (sB x = sB y ↔ true = true)
      rw [hv.eP _ _ ρA sA (length_blk _ _ _) (length_blk _ _ _) hg h0.1 h1.1, h0.2, h1.2]
      simp
  | tt => intro _ _ _ _ _ _ _ _ _; exact Iff.rfl
  | ff => intro _ _ _ _ _ _ _ _ _; exact Iff.rfl
  | and φ ψ ih₁ ih₂ =>
    intro Γ hwf ρB sB ρA sA hg hfv hfr
    exact and_congr
      (ih₁ Γ hwf.1 ρB sB ρA sA hg (fun v hv => hfv v (Or.inl hv)) fun X hX => hfr X (Or.inl hX))
      (ih₂ Γ hwf.2 ρB sB ρA sA hg (fun v hv => hfv v (Or.inr hv)) fun X hX => hfr X (Or.inr hX))
  | or φ ψ ih₁ ih₂ =>
    intro Γ hwf ρB sB ρA sA hg hfv hfr
    exact or_congr
      (ih₁ Γ hwf.1 ρB sB ρA sA hg (fun v hv => hfv v (Or.inl hv)) fun X hX => hfr X (Or.inl hX))
      (ih₂ Γ hwf.2 ρB sB ρA sA hg (fun v hv => hfv v (Or.inr hv)) fun X hX => hfr X (Or.inr hX))
  | ex x φ ih =>
    intro Γ hwf ρB sB ρA sA hg hfv hfr
    have key : ∀ t : List A, t.length = T.k → D t →
        ((T.interp off φ).Sat I ρA (updL sA (blk T.k off x) t) ↔
          φ.Sat (ordInterp rB) ρB (Function.update sB x (π t))) := by
      intro t ht hD
      refine ih Γ hwf ρB _ ρA _ (hg.updL_blk _ _ _) (fun w hw => ?_) hfr
      by_cases hwx : w = x
      · subst hwx
        rw [map_blk_updL_blk sA w ht]
        simp [hD]
      · rw [map_blk_updL_blk_of_ne hv.pos sA t hwx, Function.update_of_ne hwx]
        exact hfv w ⟨hw, hwx⟩
    show (exs (blk T.k off x) (.and (T.dP (blk T.k off x)) (T.interp off φ))).Sat I ρA sA ↔
      ∃ b, φ.Sat (ordInterp rB) ρB (Function.update sB x b)
    rw [sat_exs]
    constructor
    · rintro ⟨t, ht, hd, hφ⟩
      rw [length_blk] at ht
      have hD : D t := by
        have := (hv.dP _ ρA _ (length_blk _ _ _) (hg.updL_blk _ _ _)).1 hd
        rwa [map_blk_updL_blk sA x ht] at this
      exact ⟨π t, (key t ht hD).1 hφ⟩
    · rintro ⟨b, hb⟩
      obtain ⟨t, ht, hD, rfl⟩ := hv.surj b
      refine ⟨t, by rw [ht, length_blk], ?_, (key t ht hD).2 hb⟩
      rw [hv.dP _ ρA _ (length_blk _ _ _) (hg.updL_blk _ _ _), map_blk_updL_blk sA x ht]
      exact hD
  | all x φ ih =>
    intro Γ hwf ρB sB ρA sA hg hfv hfr
    have key : ∀ t : List A, t.length = T.k → D t →
        ((T.interp off φ).Sat I ρA (updL sA (blk T.k off x) t) ↔
          φ.Sat (ordInterp rB) ρB (Function.update sB x (π t))) := by
      intro t ht hD
      refine ih Γ hwf ρB _ ρA _ (hg.updL_blk _ _ _) (fun w hw => ?_) hfr
      by_cases hwx : w = x
      · subst hwx
        rw [map_blk_updL_blk sA w ht]
        simp [hD]
      · rw [map_blk_updL_blk_of_ne hv.pos sA t hwx, Function.update_of_ne hwx]
        exact hfv w ⟨hw, hwx⟩
    show (alls (blk T.k off x) (.or (T.dN (blk T.k off x)) (T.interp off φ))).Sat I ρA sA ↔
      ∀ b, φ.Sat (ordInterp rB) ρB (Function.update sB x b)
    rw [sat_alls]
    constructor
    · intro h b
      obtain ⟨t, ht, hD, rfl⟩ := hv.surj b
      rcases h t (by rw [ht, length_blk]) with hd | hφ
      · have := (hv.dN _ ρA _ (length_blk _ _ _) (hg.updL_blk _ _ _)).1 hd
        rw [map_blk_updL_blk sA x ht] at this
        exact absurd hD this
      · exact (key t ht hD).1 hφ
    · intro h t ht
      rw [length_blk] at ht
      by_cases hD : D t
      · exact Or.inr ((key t ht hD).2 (h (π t)))
      · left
        rw [hv.dN _ ρA _ (length_blk _ _ _) (hg.updL_blk _ _ _), map_blk_updL_blk sA x ht]
        exact hD
  | rvar X ys =>
    intro Γ _ ρB sB ρA sA _ hfv hfr
    show ρA X ((blks T.k off ys).map sA) ↔ ρB X (ys.map sB)
    rw [hfr X rfl]
    exact pb_blks hv.pos fun w hw => hfv w hw
  | lfp X xs φ us ih =>
    intro Γ hwf ρB sB ρA sA hg hfv hfr
    obtain ⟨hnd, hlen, hwf'⟩ := hwf
    have hk := hv.pos
    -- the induction hypothesis at a pullback valuation of `X`
    have hIH : ∀ (P : List B → Prop) (ts : List (List A)), ts.length = xs.length →
        (∀ t ∈ ts, t.length = T.k ∧ D t) →
        ((T.interp off φ).Sat I (Function.update ρA X (PB D π T.k P))
            (updL sA (blks T.k off xs) ts.flatten) ↔
          φ.Sat (ordInterp rB) (Function.update ρB X P) (updL sB xs (ts.map π))) := by
      intro P ts hl hts
      refine ih _ hwf' _ _ _ _ (hg.updL_blks _ _ _) (fun w hw => ?_) (fun Y hY => ?_)
      · by_cases hwx : w ∈ xs
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwx
          rw [map_blk_updL_blks hk sA hnd hl (fun t ht => (hts t ht).1) i hi,
            updL_getElem sB hnd (by simp [hl]) i hi]
          exact ⟨(hts _ (List.getElem_mem _)).2, by simp⟩
        · rw [map_blk_updL_blks_of_not_mem hk sA _ hwx, updL_of_not_mem _ _ _ hwx]
          exact hfv w (Or.inl ⟨hw, hwx⟩)
      · by_cases hYX : Y = X
        · subst hYX
          simp
        · rw [Function.update_of_ne hYX, Function.update_of_ne hYX]
          exact hfr Y ⟨hY, hYX⟩
    -- a tuple of the right length is the concatenation of the values of the blocks
    have hchunk : ∀ t : List A, t.length = (blks T.k off xs).length →
        t = (xs.map fun x => (blk T.k off x).map (updL sA (blks T.k off xs) t)).flatten := by
      intro t ht
      rw [← map_blks, updL_map _ _ _ (nodup_blks hk hnd) ht]
    -- the domain conditions of the body
    have hdom : ∀ (ρ : ℕ → List A → Prop) (t : List A),
        ((conjs (xs.map fun x => T.dP (blk T.k off x))).Sat I ρ (updL sA (blks T.k off xs) t) ↔
          ∀ x ∈ xs, D ((blk T.k off x).map (updL sA (blks T.k off xs) t))) := by
      intro ρ t
      rw [sat_conjs]
      constructor
      · intro h x hx
        exact (hv.dP _ ρ _ (length_blk _ _ _) (hg.updL_blks _ _ _)).1
          (h _ (List.mem_map.2 ⟨x, hx, rfl⟩))
      · intro h d hd
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
        exact (hv.dP _ ρ _ (length_blk _ _ _) (hg.updL_blks _ _ _)).2 (h x hx)
    let bodyA : Fml τ := .and (conjs (xs.map fun x => T.dP (blk T.k off x))) (T.interp off φ)
    -- `lfp_A ⊆` pullback of `lfp_B`
    have hsub1 : ∀ l, lfpF I X (blks T.k off xs) bodyA ρA sA l →
        PB D π T.k (lfpF (ordInterp rB) X xs φ ρB sB) l := by
      intro l hl
      refine lfpF_least (fun t ht => ?_) hl
      obtain ⟨htl, hdm, hφ⟩ := ht
      let ts := xs.map fun x => (blk T.k off x).map (updL sA (blks T.k off xs) t)
      have hts : ∀ t' ∈ ts, t'.length = T.k ∧ D t' := by
        intro t' ht'
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht'
        exact ⟨by simp, (hdom _ t).1 hdm x hx⟩
      have htf : t = ts.flatten := hchunk t htl
      refine ⟨ts, hts, htf, lfpF_pre ⟨by simp [ts], ?_⟩⟩
      rw [htf] at hφ
      exact (hIH _ ts (by simp [ts]) hts).1 hφ
    -- pullback of `lfp_B ⊆ lfp_A`
    have hsub2 : ∀ l, PB D π T.k (lfpF (ordInterp rB) X xs φ ρB sB) l →
        lfpF I X (blks T.k off xs) bodyA ρA sA l := by
      let Pb : List B → Prop := fun bs => ∀ ts : List (List A), (∀ t ∈ ts, t.length = T.k ∧ D t) →
        ts.map π = bs → lfpF I X (blks T.k off xs) bodyA ρA sA ts.flatten
      have hcl : ∀ bs, opF (ordInterp rB) X xs φ ρB sB Pb bs → Pb bs := by
        rintro bs ⟨hbl, hbφ⟩ ts hts hmap
        have htl : ts.length = xs.length := by rw [← hbl, ← hmap, List.length_map]
        have hflat : ts.flatten.length = (blks T.k off xs).length := by
          rw [length_blks, List.length_flatten, ← htl]
          have : ∀ l : List (List A), (∀ t ∈ l, t.length = T.k ∧ D t) →
              (l.map List.length).sum = T.k * l.length := by
            intro l hl'
            induction l with
            | nil => simp
            | cons a l ih' =>
              simp only [List.map_cons, List.sum_cons, List.length_cons,
                (hl' a (by simp)).1, ih' (fun t ht => hl' t (by simp [ht])), Nat.mul_succ]
              omega
          exact this ts hts
        apply lfpF_pre
        refine ⟨hflat, (hdom _ _).2 fun x hx => ?_, ?_⟩
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          rw [map_blk_updL_blks hk sA hnd htl (fun t ht => (hts t ht).1) i hi]
          exact (hts _ (List.getElem_mem _)).2
        · refine sat_mono I _ (ρ := Function.update ρA X (PB D π T.k Pb)) ?_ _
            ((hIH Pb ts htl hts).2 (by rw [hmap]; exact hbφ))
          intro Y t' hY
          by_cases hYX : Y = X
          · subst hYX
            simp only [Function.update_self] at hY ⊢
            obtain ⟨ts', hts', rfl, hP⟩ := hY
            exact hP ts' hts' rfl
          · rw [Function.update_of_ne hYX] at hY ⊢
            exact hY
      rintro l ⟨ts, hts, rfl, hQ⟩
      exact lfpF_least hcl hQ ts hts rfl
    show lfpF I X (blks T.k off xs) bodyA ρA sA ((blks T.k off us).map sA) ↔
      lfpF (ordInterp rB) X xs φ ρB sB (us.map sB)
    rw [← pb_blks hk (P := lfpF (ordInterp rB) X xs φ ρB sB) fun w hw => hfv w (Or.inr hw)]
    exact ⟨hsub1 _, hsub2 _⟩

/-- The interpretation lemma for a formula without free variables or free relation variables. -/
theorem sat_interp_closed {T : Tmpl τ} {off : ℕ} {s₀ : ℕ → A} {D : List A → Prop}
    {π : List A → B} (hv : Valid I rB T off s₀ D π) {ψ : Fml ordVocab}
    (hwf : ψ.WF (fun _ => none)) (hfv : ψ.fv = ∅) (ρB : ℕ → List B → Prop) (sB : ℕ → B)
    (ρA : ℕ → List A → Prop) {sA : ℕ → A} (hg : Good off s₀ sA) :
    (T.interp off ψ).Sat I ρA sA ↔ ψ.Sat (ordInterp rB) ρB sB :=
  sat_interp hv ψ _ hwf ρB sB ρA sA hg (fun v hv' => by rw [hfv] at hv'; exact hv'.elim)
    fun X hX => by simpa using hwf.frv_isSome X hX

end Sem

end Tmpl

end Bounded

end Dissertation
