import OpenProblems.UGF1.PL
import OpenProblems.UGF1.Width

/-!
# 005: tables as propositional valuations

**Theorem `int:thm:reduction` of 005, the propositional formulas.** Fix a setup of the type
elimination (§3), a number `k + 1 ≥ 2` of positions and a list `ty` of 1-types, one for each
position. The full-support atoms on the positions are read as propositional variables. The
diagonal atoms are given by the 1-types, and atoms that are neither diagonal nor full-support do
not occur in tables.

* `PV`: the propositional variables. A variable is an atom of the extended vocabulary, tagged
  `none` if its symbol is common and with its side otherwise (`atomVar`). So the left and the
  right formulas share only the variables of the common full-support atoms, even when the two
  normal forms use the same auxiliary symbol.
* `vTab`: the table given by a valuation and the 1-types; `vT`: the valuation given by a table.
  A table is recovered from its valuation and its 1-types (`vTab_vT`).
* `grd`: the grounding of a quantifier-free formula under an assignment into the positions. Its
  truth value is the truth value of the formula on the table `vTab` (`eval_grd`).
* `admP`, `witP`: admissibility (Definition `int:def:admissible`) and witnessing of a chase
  requirement as propositional formulas (`eval_admP`, `eval_witP`), formed by grounding the
  requirements under all assignments onto the positions (`asg`).
* `FP`: the formula `F_π̄` of 005: the left table with the 1-types `π̄` is admissible and
  witnesses the failed chase requirement. `GP`: the formula `G_{π̄,π'}`, the disjunction, over the
  lists `π̄'` of admissible right 1-types with `π'_1 = π'` and `(π_j, π'_j) ∈ Z` for all `j`, of
  right admissibility.
* `FP_entails`: **`F_π̄ ∧ G_{π̄,π'} ⊨ ⊥`** when the chase requirement has no compatible witness
  for the pair `(π, π')`: a satisfying valuation would define a compatible witness table.
* `size_FP_le`, `size_GP_le`: the sizes of the two formulas.
-/

universe u

namespace OpenProblems

open Dissertation UGF Fml Dissertation.UGF.Setup

open scoped Classical

namespace UGF1

variable {τ : Vocab}

/-- Atoms of the extended vocabulary on `k + 1` positions. -/
abbrev EAt (τ : Vocab) (k : ℕ) := Σ R : (extV τ ℕ).Sym, Fin ((extV τ ℕ).arity R) → Fin (k + 1)

/-- The propositional variables for tables on `k + 1` positions: an atom with a tag, `none` for a
common symbol and the side otherwise. -/
abbrev PV (τ : Vocab) (k : ℕ) := Option Bool × EAt τ k

theorem const_inj {a k : ℕ} (ha : 0 < a) {j j' : Fin k}
    (h : (fun _ : Fin a => j) = fun _ => j') : j = j' :=
  congrFun h ⟨0, ha⟩

/-! ### Grounding -/

section Ground

variable (σ0 : Finset (extV τ ℕ).Sym) (b : Bool) (σ : Finset (extV τ ℕ).Sym) {k : ℕ}
  (ty : Fin (k + 1) → Finset (extV τ ℕ).Sym)

/-- The variable of an atom on the side `b`. -/
noncomputable def atomVar (q : EAt τ k) : PV τ k := (if q.1 ∈ σ0 then none else some b, q)

/-- The grounding of an atom: diagonal atoms are given by the 1-types, full-support atoms are
variables, and the other atoms are false. -/
noncomputable def grdAt (q : EAt τ k) : PL (PV τ k) :=
  if q.1 ∈ σ then
    if h : ∃ j, q.2 = fun _ => j then (if q.1 ∈ ty h.choose then PL.top else PL.bot)
    else if Function.Surjective q.2 then PL.var (atomVar σ0 b q) else PL.bot
  else PL.bot

/-- The grounding of a quantifier-free formula under an assignment `s` into the positions. -/
noncomputable def grd (s : ℕ → Fin (k + 1)) : Fml (extV τ ℕ) ℕ → PL (PV τ k)
  | rel R xs => grdAt σ0 b σ ty ⟨R, s ∘ xs⟩
  | eq x y => if s x = s y then PL.top else PL.bot
  | neg χ => PL.neg (grd s χ)
  | conj χ ψ => PL.conj (grd s χ) (grd s ψ)
  | ex _ _ => PL.bot

/-- The table given by a valuation and the 1-types. -/
noncomputable def vTab (val : PV τ k → Prop) : Tab (extV τ ℕ) (k + 1) :=
  diagTab ty ∪ (atoms σ (k + 1)).filter fun q => Function.Surjective q.2 ∧ val (atomVar σ0 b q)

end Ground

/-- The valuation given by a table. -/
def vT {k : ℕ} (t : Tab (extV τ ℕ) (k + 1)) (a : PV τ k) : Prop := a.2 ∈ t

section GroundLemmas

variable {σ0 : Finset (extV τ ℕ).Sym} {b : Bool} {σ : Finset (extV τ ℕ).Sym} {k : ℕ}
  {ty : Fin (k + 1) → Finset (extV τ ℕ).Sym}

theorem mem_vTab {val : PV τ k → Prop} (hty : ∀ j, ty j ⊆ σ) {q : EAt τ k} :
    q ∈ vTab σ0 b σ ty val ↔ q.1 ∈ σ ∧
      ((∃ j, q.2 = (fun _ => j) ∧ q.1 ∈ ty j) ∨
        (Function.Surjective q.2 ∧ val (atomVar σ0 b q))) := by
  unfold vTab
  rw [Finset.mem_union, mem_diagTab, Finset.mem_filter, mem_atoms]
  constructor
  · rintro (⟨j, hj, hf⟩ | ⟨⟨h1, -⟩, h2⟩)
    · exact ⟨hty j hj, Or.inl ⟨j, hf, hj⟩⟩
    · exact ⟨h1, Or.inr h2⟩
  · rintro ⟨h1, ⟨j, hf, hj⟩ | h2⟩
    · exact Or.inl ⟨j, hj, hf⟩
    · exact Or.inr ⟨⟨h1, Or.inr h2.1⟩, h2⟩

theorem vTab_subset {val : PV τ k → Prop} (hty : ∀ j, ty j ⊆ σ) :
    vTab σ0 b σ ty val ⊆ atoms σ (k + 1) := by
  intro q hq
  rw [mem_vTab hty] at hq
  refine mem_atoms.2 ⟨hq.1, ?_⟩
  rcases hq.2 with ⟨j, hj, -⟩ | ⟨hs, -⟩
  · exact Or.inl ⟨j, hj⟩
  · exact Or.inr hs

theorem eval_grdAt {val : PV τ k → Prop} (hty : ∀ j, ty j ⊆ σ) (hk : 1 ≤ k)
    (har : ∀ R, 0 < (extV τ ℕ).arity R) (q : EAt τ k) :
    PL.eval val (grdAt σ0 b σ ty q) ↔ q ∈ vTab σ0 b σ ty val := by
  rw [mem_vTab hty]
  unfold grdAt
  by_cases h1 : q.1 ∈ σ
  · simp only [h1, ↓reduceIte, true_and]
    by_cases h2 : ∃ j, q.2 = fun _ => j
    · rw [dif_pos h2]
      have hns : ¬ Function.Surjective q.2 := fun hs => not_const_of_surj hk hs h2
      have e : (∃ j, q.2 = (fun _ => j) ∧ q.1 ∈ ty j) ↔ q.1 ∈ ty h2.choose := by
        constructor
        · rintro ⟨j, hj, hR⟩
          have : j = h2.choose := const_inj (har q.1) (hj.symm.trans h2.choose_spec)
          rw [← this]
          exact hR
        · intro h
          exact ⟨h2.choose, h2.choose_spec, h⟩
      by_cases h3 : q.1 ∈ ty h2.choose
      · simp only [h3, ↓reduceIte, PL.eval, true_iff]
        exact Or.inl (e.2 h3)
      · simp only [h3, ↓reduceIte, PL.eval, false_iff, not_or]
        exact ⟨fun h => h3 (e.1 h), fun h => hns h.1⟩
    · rw [dif_neg h2]
      have hnd : ¬ ∃ j, q.2 = (fun _ => j) ∧ q.1 ∈ ty j := fun ⟨j, hj, _⟩ => h2 ⟨j, hj⟩
      by_cases h4 : Function.Surjective q.2
      · simp only [h4, ↓reduceIte, PL.eval, true_and]
        exact ⟨Or.inr, fun h => h.resolve_left hnd⟩
      · simp only [h4, ↓reduceIte, PL.eval, false_and, or_false, false_iff]
        exact hnd
  · simp only [h1, ↓reduceIte, PL.eval, false_and]

/-- **Grounding**: the truth value of a grounded quantifier-free formula is its truth value on
the table of the valuation. -/
theorem eval_grd {val : PV τ k → Prop} (hty : ∀ j, ty j ⊆ σ) (hk : 1 ≤ k)
    (har : ∀ R, 0 < (extV τ ℕ).arity R) (s : ℕ → Fin (k + 1)) :
    ∀ χ : Fml (extV τ ℕ) ℕ, χ.IsQF →
      (PL.eval val (grd σ0 b σ ty s χ) ↔ Sat (tI (vTab σ0 b σ ty val)) χ s)
  | rel R xs, _ => by
    rw [grd, eval_grdAt hty hk har]
    exact Iff.rfl
  | eq x y, _ => by
    rw [grd, sat_eq]
    by_cases h : s x = s y
    · simp only [h, ↓reduceIte, PL.eval]
    · simp only [h, ↓reduceIte, PL.eval]
  | neg χ, hq => by
    rw [grd, sat_neg, ← eval_grd hty hk har s χ hq]
    rfl
  | conj χ ψ, hq => by
    rw [grd, sat_conj, ← eval_grd hty hk har s χ hq.1, ← eval_grd hty hk har s ψ hq.2]
    rfl
  | ex _ _, hq => absurd hq (by simp [IsQF])

/-- A table is recovered from its valuation and its 1-types. -/
theorem vTab_vT {t : Tab (extV τ ℕ) (k + 1)} (hsub : t ⊆ atoms σ (k + 1)) :
    vTab σ0 b σ (fun j => typ σ t j) (vT t) = t := by
  ext q
  rw [mem_vTab (fun j => typ_subset σ t j)]
  constructor
  · rintro ⟨-, ⟨j, hj, hR⟩ | ⟨-, hq⟩⟩
    · obtain ⟨R, f⟩ := q
      simp only at hj hR
      subst hj
      exact (mem_typ.1 hR).2
    · exact hq
  · intro hq
    obtain ⟨h1, h2⟩ := mem_atoms.1 (hsub hq)
    refine ⟨h1, ?_⟩
    rcases h2 with ⟨j, hj⟩ | hs
    · refine Or.inl ⟨j, hj, mem_typ.2 ⟨h1, ?_⟩⟩
      obtain ⟨R, f⟩ := q
      simp only at hj
      subst hj
      exact hq
    · exact Or.inr ⟨hs, hq⟩

theorem typ_vTab {val : PV τ k → Prop} (hty : ∀ j, ty j ⊆ σ) (hk : 1 ≤ k)
    (har : ∀ R, 0 < (extV τ ℕ).arity R) (j : Fin (k + 1)) :
    typ σ (vTab σ0 b σ ty val) j = ty j := by
  ext R
  rw [mem_typ, mem_vTab hty]
  constructor
  · rintro ⟨-, -, ⟨j', hj', hR⟩ | ⟨hs, -⟩⟩
    · rw [const_inj (har R) hj']
      exact hR
    · exact absurd ⟨j, rfl⟩ (not_const_of_surj hk hs)
  · intro hR
    exact ⟨hty j hR, hty j hR, Or.inl ⟨j, rfl, hR⟩⟩

end GroundLemmas

/-! ### Assignments onto the positions -/

/-- The assignments into `k + 1` positions that vanish outside `X`. -/
noncomputable def asg (X : Finset ℕ) (k : ℕ) : Finset (ℕ → Fin (k + 1)) :=
  (Finset.univ : Finset (X → Fin (k + 1))).image fun g x => if h : x ∈ X then g ⟨x, h⟩ else 0

theorem mem_asg {X : Finset ℕ} {k : ℕ} {s : ℕ → Fin (k + 1)} :
    s ∈ asg X k ↔ ∀ x, x ∉ X → s x = 0 := by
  unfold asg
  rw [Finset.mem_image]
  constructor
  · rintro ⟨g, -, rfl⟩ x hx
    simp [hx]
  · intro h
    refine ⟨fun x => s x, Finset.mem_univ _, funext fun x => ?_⟩
    by_cases hx : x ∈ X
    · simp [hx]
    · simp [hx, h x hx]

theorem card_asg_le (X : Finset ℕ) (k : ℕ) : (asg X k).card ≤ (k + 1) ^ X.card := by
  unfold asg
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

/-- `s`, set to `0` outside `X`. -/
noncomputable def nrm (X : Finset ℕ) {k : ℕ} (s : ℕ → Fin (k + 1)) : ℕ → Fin (k + 1) :=
  fun x => if x ∈ X then s x else 0

theorem nrm_mem_asg (X : Finset ℕ) {k : ℕ} (s : ℕ → Fin (k + 1)) : nrm X s ∈ asg X k :=
  mem_asg.2 fun x hx => by simp [nrm, hx]

theorem nrm_of_mem {X : Finset ℕ} {k : ℕ} {s : ℕ → Fin (k + 1)} {x : ℕ} (hx : x ∈ X) :
    nrm X s x = s x := by
  simp [nrm, hx]

theorem onto_nrm {X : Finset ℕ} {k : ℕ} {s : ℕ → Fin (k + 1)} (h : Onto s X) :
    Onto (nrm X s) X := fun j => by
  obtain ⟨x, hx, rfl⟩ := h j
  exact ⟨x, hx, nrm_of_mem hx⟩

/-! ### Admissibility and witnessing -/

section Props

variable (σ0 : Finset (extV τ ℕ).Sym) (b : Bool) (σ : Finset (extV τ ℕ).Sym) {k : ℕ}
  (ty : Fin (k + 1) → Finset (extV τ ℕ).Sym)

/-- **Admissibility as a propositional formula**: under no assignment onto the positions is the
matrix of a universal requirement of `n` true. -/
noncomputable def admP (n : NF (extV τ ℕ) ℕ) : PL (PV τ k) :=
  PL.conjL (n.J.map fun r => PL.conjL
    (((asg r.γ.freeVars k).filter fun s => Onto s r.γ.freeVars).toList.map fun s =>
      PL.neg (grd σ0 b σ ty s r.mat)))

/-- **Witnessing as a propositional formula**: under some assignment onto the positions mapping
the free variable to the first position, the matrix of the chase requirement is true. -/
noncomputable def witP (r : ExReq (extV τ ℕ) ℕ) : PL (PV τ k) :=
  PL.disjL (((asg r.β.freeVars k).filter fun s => (∀ x ∈ r.xs, s x = 0) ∧
    Onto s r.β.freeVars).toList.map fun s => grd σ0 b σ ty s (conj r.β r.ψ))

end Props

section PropLemmas

variable {σ0 : Finset (extV τ ℕ).Sym} {b : Bool} {σ : Finset (extV τ ℕ).Sym} {k : ℕ}
  {ty : Fin (k + 1) → Finset (extV τ ℕ).Sym}

theorem eval_admP {n : NF (extV τ ℕ) ℕ} {σs : Finset (extV τ ℕ).Sym} (hn : NFok n σs)
    {val : PV τ k → Prop} (hty : ∀ j, ty j ⊆ σ) (hk : 1 ≤ k)
    (har : ∀ R, 0 < (extV τ ℕ).arity R) :
    PL.eval val (admP σ0 b σ ty n) ↔ Adm n (vTab σ0 b σ ty val) := by
  rw [admP, PL.eval_conjL]
  constructor
  · intro h r hr s hs hm
    have hmat := UnReq.matOK (hn.good.2.2 r hr) (hn.J1 r hr)
    have h1 := h _ (List.mem_map.2 ⟨r, hr, rfl⟩)
    rw [PL.eval_conjL] at h1
    have h2 := h1 _ (List.mem_map.2 ⟨nrm r.γ.freeVars s, Finset.mem_toList.2
      (Finset.mem_filter.2 ⟨nrm_mem_asg _ s, onto_nrm hs⟩), rfl⟩)
    change ¬ PL.eval val (grd σ0 b σ ty (nrm r.γ.freeVars s) r.mat) at h2
    rw [eval_grd hty hk har _ r.mat hmat.qf] at h2
    exact h2 ((sat_congr r.mat fun x hx => (nrm_of_mem (hmat.fv hx)).symm).1 hm)
  · intro h F hF
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hF
    rw [PL.eval_conjL]
    intro G hG
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hG
    obtain ⟨-, hon⟩ := Finset.mem_filter.1 (Finset.mem_toList.1 hs)
    have hmat := UnReq.matOK (hn.good.2.2 r hr) (hn.J1 r hr)
    change ¬ PL.eval val (grd σ0 b σ ty s r.mat)
    rw [eval_grd hty hk har _ r.mat hmat.qf]
    exact h r hr s hon

theorem eval_witP {r : ExReq (extV τ ℕ) ℕ} (hr : r.Good) {val : PV τ k → Prop}
    (hty : ∀ j, ty j ⊆ σ) (hk : 1 ≤ k) (har : ∀ R, 0 < (extV τ ℕ).arity R) :
    PL.eval val (witP σ0 b σ ty r) ↔ Wit r (vTab σ0 b σ ty val) := by
  have hmat := ExReq.matOK hr
  rw [witP, PL.eval_disjL]
  constructor
  · rintro ⟨F, hF, hev⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hF
    obtain ⟨-, h0, hon⟩ := Finset.mem_filter.1 (Finset.mem_toList.1 hs)
    exact ⟨s, h0, hon, (eval_grd hty hk har s _ hmat.qf).1 hev⟩
  · rintro ⟨s, h0, hon, hsat⟩
    have hxs : r.xs ⊆ r.β.freeVars := by
      obtain ⟨-, -, -, -, -, hβf, -⟩ := hr
      rw [hβf]
      exact Finset.subset_union_left
    refine ⟨_, List.mem_map.2 ⟨nrm r.β.freeVars s, Finset.mem_toList.2 (Finset.mem_filter.2
      ⟨nrm_mem_asg _ s, fun x hx => by rw [nrm_of_mem (hxs hx)]; exact h0 x hx,
        onto_nrm hon⟩), rfl⟩, ?_⟩
    rw [eval_grd hty hk har _ _ hmat.qf]
    exact (sat_congr _ fun x hx => (nrm_of_mem (hmat.fv hx)).symm).1 hsat

end PropLemmas

/-! ### The formulas `F_π̄` and `G_{π̄,π'}` -/

section FG

variable (S : Setup τ)

/-- **`F_π̄`**: the left table with the 1-types `ty` is admissible and witnesses `r`. -/
noncomputable def FP (r : ExReq (extV τ ℕ) ℕ) {k : ℕ} (ty : Fin (k + 1) → Finset (extV τ ℕ).Sym) :
    PL (PV τ k) :=
  PL.conj (admP S.σ0 false S.σL ty S.nL) (witP S.σ0 false S.σL ty r)

/-- The lists of admissible right 1-types with first type `π'`, paired with `ty` in `Z`. -/
noncomputable def rtys (Z : Finset (Pair τ)) (π' : Finset (extV τ ℕ).Sym) {k : ℕ}
    (ty : Fin (k + 1) → Finset (extV τ ℕ).Sym) : Finset (Fin (k + 1) → Finset (extV τ ℕ).Sym) :=
  (Fintype.piFinset fun _ => S.piR).filter fun ty' => ty' 0 = π' ∧ ∀ j, (ty j, ty' j) ∈ Z

/-- **`G_{π̄,π'}`**: right admissibility, for some right list of 1-types. -/
noncomputable def GP (Z : Finset (Pair τ)) (π' : Finset (extV τ ℕ).Sym) {k : ℕ}
    (ty : Fin (k + 1) → Finset (extV τ ℕ).Sym) : PL (PV τ k) :=
  PL.disjL ((rtys S Z π' ty).toList.map fun ty' => admP S.σ0 true S.σR ty' S.nR)

variable {S}

theorem mem_rtys {Z : Finset (Pair τ)} {π' : Finset (extV τ ℕ).Sym} {k : ℕ}
    {ty ty' : Fin (k + 1) → Finset (extV τ ℕ).Sym} :
    ty' ∈ rtys S Z π' ty ↔ (∀ j, ty' j ∈ S.piR) ∧ ty' 0 = π' ∧ ∀ j, (ty j, ty' j) ∈ Z := by
  simp only [rtys, Finset.mem_filter, Fintype.mem_piFinset]

/-- **`F_π̄ ∧ G_{π̄,π'} ⊨ ⊥`** (proof of Theorem `int:thm:reduction`): if the chase requirement `r`
has no compatible witness for the pair `p`, a valuation satisfying both formulas would define a
compatible witness table. -/
theorem FP_entails (hS : S.OK) {Z : Finset (Pair τ)} (hZ : Z ⊆ S.Z0) {p : Pair τ}
    {r : ExReq (extV τ ℕ) ℕ} (hr : r ∈ S.nL.I)
    (hfail : ¬ ∃ (k : ℕ) (tL tR : Tab (extV τ ℕ) (k + 1)), S.Compat Z tL tR ∧
      typ S.σL tL 0 = p.1 ∧ typ S.σR tR 0 = p.2 ∧ Wit r tL)
    {k : ℕ} (hk : 1 ≤ k) {ty : Fin (k + 1) → Finset (extV τ ℕ).Sym} (hty : ∀ j, ty j ∈ S.piL)
    (h0 : ty 0 = p.1) : PL.Entails (FP S r ty) (PL.neg (GP S Z p.2 ty)) := by
  intro val hF hG
  have har := hS.arν
  have htyL : ∀ j, ty j ⊆ S.σL := fun j => (mem_piOf.1 (hty j)).1
  obtain ⟨hadm, hwit⟩ : PL.eval val (admP S.σ0 false S.σL ty S.nL) ∧
      PL.eval val (witP S.σ0 false S.σL ty r) := hF
  rw [eval_admP hS.L htyL hk har] at hadm
  rw [eval_witP (hS.L.good.2.1 r hr) htyL hk har] at hwit
  rw [GP, PL.eval_disjL] at hG
  obtain ⟨F, hFm, hev⟩ := hG
  obtain ⟨ty', hty', rfl⟩ := List.mem_map.1 hFm
  obtain ⟨hpi', h0', hZ'⟩ := mem_rtys.1 (Finset.mem_toList.1 hty')
  have htyR : ∀ j, ty' j ⊆ S.σR := fun j => (mem_piOf.1 (hpi' j)).1
  rw [eval_admP hS.R htyR hk har] at hev
  apply hfail
  refine ⟨k, vTab S.σ0 false S.σL ty val, vTab S.σ0 true S.σR ty' val,
    ⟨vTab_subset htyL, vTab_subset htyR, hadm, hev, ?_, ?_⟩, ?_, ?_, hwit⟩
  · intro q hq0
    rw [mem_vTab htyL, mem_vTab htyR]
    have hqL : q.1 ∈ S.σL := hS.h0L hq0
    have hqR : q.1 ∈ S.σR := hS.h0R hq0
    have hav : atomVar S.σ0 false q = atomVar S.σ0 true q := by
      simp only [atomVar, hq0, ↓reduceIte]
    rw [hav]
    have hag : ∀ j, q.1 ∈ ty j ↔ q.1 ∈ ty' j := fun j => S.Z0_agree (hZ (hZ' j)) hq0
    constructor
    · rintro ⟨-, ⟨j, hj, hR⟩ | h⟩
      · exact ⟨hqR, Or.inl ⟨j, hj, (hag j).1 hR⟩⟩
      · exact ⟨hqR, Or.inr h⟩
    · rintro ⟨-, ⟨j, hj, hR⟩ | h⟩
      · exact ⟨hqL, Or.inl ⟨j, hj, (hag j).2 hR⟩⟩
      · exact ⟨hqL, Or.inr h⟩
  · intro j
    rw [typ_vTab htyL hk har, typ_vTab htyR hk har]
    exact hZ' j
  · rw [typ_vTab htyL hk har]
    exact h0
  · rw [typ_vTab htyR hk har]
    exact h0'

end FG

/-! ### Sizes -/

section Sizes

variable {σ0 : Finset (extV τ ℕ).Sym} {b : Bool} {σ : Finset (extV τ ℕ).Sym} {k : ℕ}
  {ty : Fin (k + 1) → Finset (extV τ ℕ).Sym}

theorem size_grdAt_le (q : EAt τ k) : (grdAt σ0 b σ ty q).size ≤ 1 := by
  unfold grdAt
  split_ifs <;> simp [PL.size]

theorem size_grd_le (s : ℕ → Fin (k + 1)) :
    ∀ χ : Fml (extV τ ℕ) ℕ, (grd σ0 b σ ty s χ).size ≤ χ.size
  | rel R xs => (size_grdAt_le _).trans (by simp [size])
  | eq x y => by
    rw [grd]
    split_ifs <;> simp [PL.size, size]
  | neg χ => by
    have := size_grd_le s χ
    simp only [grd, PL.size, size]
    omega
  | conj χ ψ => by
    have := size_grd_le s χ
    have := size_grd_le s ψ
    simp only [grd, PL.size, size]
    omega
  | ex ys χ => by
    simp only [grd, PL.size, size]
    omega

theorem size_admP_le {n : NF (extV τ ℕ) ℕ} {B L : ℕ} (hB : n.SizeLe B) (hL : n.len ≤ L) :
    (admP σ0 b σ ty n).size ≤ L * ((k + 1) ^ B * (B + 2) + 2) + 1 := by
  rw [admP]
  have hJ : n.J.length ≤ L := by unfold NF.len at hL; omega
  refine (PL.size_conjL_le _ ((k + 1) ^ B * (B + 2) + 1) fun F hF => ?_).trans ?_
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hF
    have h1 := hB.2.2 r hr
    rw [size_unReq] at h1
    have hm : r.mat.size ≤ B := by
      have : r.mat.size = r.κ.size + r.θ.size + r.γ.size + r.χ.size + 4 := by
        simp only [UnReq.mat, size]
        omega
      omega
    have hγ : r.γ.freeVars.card ≤ B := (card_freeVars_le_size r.γ).trans (by omega)
    have hc : ((asg r.γ.freeVars k).filter fun s => Onto s r.γ.freeVars).card ≤ (k + 1) ^ B :=
      (Finset.card_filter_le _ _).trans ((card_asg_le _ _).trans
        (Nat.pow_le_pow_right (by omega) hγ))
    refine (PL.size_conjL_le _ (B + 1) fun G hG => ?_).trans ?_
    · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hG
      have := size_grd_le (σ0 := σ0) (b := b) (σ := σ) (ty := ty) s r.mat
      simp only [PL.size]
      omega
    · rw [List.length_map, Finset.length_toList]
      have := Nat.mul_le_mul_right (B + 1 + 1) hc
      nlinarith
  · rw [List.length_map]
    have h1 : n.J.length * ((k + 1) ^ B * (B + 2) + 1 + 1) ≤ L * ((k + 1) ^ B * (B + 2) + 2) :=
      (Nat.mul_le_mul_right _ hJ).trans (le_of_eq (by ring))
    omega

theorem size_witP_le {r : ExReq (extV τ ℕ) ℕ} {B : ℕ} (hB : r.toFml.size ≤ B) :
    (witP σ0 b σ ty r).size ≤ (k + 1) ^ B * (B + 1) + 1 := by
  rw [witP]
  rw [size_exReq] at hB
  have hβ : r.β.freeVars.card ≤ B := (card_freeVars_le_size r.β).trans (by omega)
  have hc : ((asg r.β.freeVars k).filter fun s => (∀ x ∈ r.xs, s x = 0) ∧
      Onto s r.β.freeVars).card ≤ (k + 1) ^ B :=
    (Finset.card_filter_le _ _).trans ((card_asg_le _ _).trans
      (Nat.pow_le_pow_right (by omega) hβ))
  refine (PL.size_disjL_le _ B fun G hG => ?_).trans ?_
  · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hG
    have := size_grd_le (σ0 := σ0) (b := b) (σ := σ) (ty := ty) s (conj r.β r.ψ)
    simp only [size] at this
    omega
  · rw [List.length_map, Finset.length_toList]
    have := Nat.mul_le_mul_right (B + 1) hc
    omega

end Sizes

section FGSizes

variable {S : Setup τ}

theorem size_FP_le {B L : ℕ} (hB : S.nL.SizeLe B) (hL : S.nL.len ≤ L) {r : ExReq (extV τ ℕ) ℕ}
    (hr : r ∈ S.nL.I) {k : ℕ} (ty : Fin (k + 1) → Finset (extV τ ℕ).Sym) :
    (FP S r ty).size ≤ (L + 1) * ((k + 1) ^ B * (B + 2) + 2) + 2 := by
  have h1 := size_admP_le (σ0 := S.σ0) (b := false) (σ := S.σL) (ty := ty) hB hL
  have h2 := size_witP_le (σ0 := S.σ0) (b := false) (σ := S.σL) (ty := ty) (hB.2.1 r hr)
  rw [FP, PL.size]
  have : (k + 1) ^ B * (B + 1) ≤ (k + 1) ^ B * (B + 2) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem size_GP_le {B L P : ℕ} (hB : S.nR.SizeLe B) (hL : S.nR.len ≤ L) (hP : S.piR.card ≤ P)
    {Z : Finset (Pair τ)} {π' : Finset (extV τ ℕ).Sym} {k : ℕ}
    (ty : Fin (k + 1) → Finset (extV τ ℕ).Sym) :
    (GP S Z π' ty).size ≤ P ^ (k + 1) * (L * ((k + 1) ^ B * (B + 2) + 2) + 2) + 1 := by
  rw [GP]
  have hc : (rtys S Z π' ty).card ≤ P ^ (k + 1) := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left hP _
  refine (PL.size_disjL_le _ (L * ((k + 1) ^ B * (B + 2) + 2) + 1) fun G hG => ?_).trans ?_
  · obtain ⟨ty', -, rfl⟩ := List.mem_map.1 hG
    exact size_admP_le hB hL
  · rw [List.length_map, Finset.length_toList]
    have h1 : (rtys S Z π' ty).card * (L * ((k + 1) ^ B * (B + 2) + 2) + 1 + 1) ≤
        P ^ (k + 1) * (L * ((k + 1) ^ B * (B + 2) + 2) + 2) :=
      (Nat.mul_le_mul_right _ hc).trans (le_of_eq (by ring))
    omega

end FGSizes

end UGF1

end OpenProblems
