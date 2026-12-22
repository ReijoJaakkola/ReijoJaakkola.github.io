import OpenProblems.UGF1.Ground

/-!
# 005: the reduction to propositional interpolation

**Theorem `int:thm:reduction` of 005, the construction and its correctness.** The elimination
procedure of §3 is kept. For a pair `(π, π')` deleted because a left chase requirement `r` active
at `π` has no compatible witness, the disjunction over left witness tables in equation
`int:eq:delta` is replaced, as in the proof of the theorem, by disjuncts indexed by a number
`k + 1 ≥ 2` of positions, a list `π̄` of admissible left 1-types with `π_1 = π`, and a common
full-support atom `γ` (the guard):

`∃ x_2 ⋯ x_{k+1} (γ ∧ I_{π̄,π'} ∧ ⋀_{j<l} x_j ≠ x_l ∧ ⋀_j D^i_{π_j}(x_j))`   (`int:eq:propsep`),

where `I_{π̄,π'}` is a propositional interpolant for `F_π̄ ⊨ ¬G_{π̄,π'}` (file `Ground`), read as a
Boolean combination of the common full-support atoms.

* `pItp c N`: the propositional interpolant used: one of DAG-size at most `c N` if there is one,
  otherwise any interpolant. Under `PL.InterpBound c` an interpolant exists for every valid
  implication (`pItp_isInterp`), and if the implication has size at most `N` the chosen one has
  DAG-size at most `c N` (`pItp_dag_le`). The parameter `N` is fixed by the size bound.
* `trP`: the translation of a propositional formula: a common full-support atom `R(f)` becomes the
  atom `R(x_{f(1)}, …)` on the variables of the positions, and every other variable becomes
  `v = v`. Only the common variables occur in an interpolant, so only they matter (`PL.eval_congr`).
* `trI`: the translated interpolant for the pair, the number of positions and the left 1-types; it
  does not depend on the guard `γ`, so it is shared by the disjuncts with different guards.
* `leftSepR c N`: the new separator, `H^i` disjoined with the formulas `int:eq:propsep`.
* `leftSepR_true`: a left witness with a 1-type without partner is handled by `H^i`; any other
  witness is uniformly `σ₀`-live (Lemma `int:lem:visibility`), its table satisfies `F_π̄` and hence
  the interpolant, and a positive common full-support atom serves as the guard.
* `leftSepR_false`: a right model satisfying a disjunct gives a right list `π̄'` with
  `(π_j, π'_j) ∈ Z` (Lemma `int:lem:round` (ii)); its actual table satisfies `G_{π̄,π'}`,
  contradicting the truth of the interpolant.
* `leftSepR_ok`: the new separators satisfy the contract of `Builder` (Lemma `int:lem:pairsep`);
  `reduction_interpolant`: `interpG (leftSepR c N) φ ψ` is a UGF₁ interpolant.
-/

universe u

namespace OpenProblems

open Dissertation UGF Fml Dissertation.UGF.Setup

open scoped Classical

namespace UGF1

variable {τ : Vocab}

/-! ### Propositional interpolants -/

/-- The propositional interpolant used for `F ⊨ G`: one of DAG-size at most `c N` if there is
one, otherwise any interpolant if there is one, otherwise `⊥`. -/
noncomputable def pItp (c : ℕ → ℕ) (N : ℕ) {β : Type} (F G : PL β) : PL β :=
  if h : ∃ I, PL.IsInterp F G I ∧ I.dag ≤ c N then h.choose
  else if h' : ∃ I, PL.IsInterp F G I then h'.choose else PL.bot

theorem pItp_isInterp {c : ℕ → ℕ} (hc : PL.InterpBound c) (N : ℕ) {β : Type} {F G : PL β}
    (h : PL.Entails F G) : PL.IsInterp F G (pItp c N F G) := by
  unfold pItp
  split_ifs with h1 h2
  · exact h1.choose_spec.1
  · exact h2.choose_spec
  · obtain ⟨I, hI, -⟩ := hc.transfer (N := F.size + G.size) F G le_rfl h
    exact absurd ⟨I, hI⟩ h2

theorem pItp_dag_le {c : ℕ → ℕ} (hc : PL.InterpBound c) {N : ℕ} {β : Type} {F G : PL β}
    (hN : F.size + G.size ≤ N) (h : PL.Entails F G) : (pItp c N F G).dag ≤ c N := by
  have hex := hc.transfer F G hN h
  unfold pItp
  rw [dif_pos hex]
  exact hex.choose_spec.2

/-! ### Translating propositional formulas -/

section Tr

variable (S0 : Finset τ.Sym) (w v : ℕ) {k : ℕ}

/-- The translation of a propositional variable: a common full-support atom becomes the atom on
the variables `xv w v j` of the positions; every other variable becomes `v = v`. -/
noncomputable def trA : PV τ k → Fml τ ℕ
  | (none, ⟨Sum.inl R₀, f⟩) =>
    if R₀ ∈ S0 ∧ Function.Surjective f then rel R₀ (xv w v ∘ f) else eq v v
  | _ => eq v v

/-- The translation of a propositional formula, with `⊤` read as `v = v`. -/
noncomputable def trP : PL (PV τ k) → Fml τ ℕ
  | .var a => trA S0 w v a
  | .top => eq v v
  | .bot => neg (eq v v)
  | .neg F => neg (trP F)
  | .conj F G => conj (trP F) (trP G)
  | .disj F G => disj (trP F) (trP G)

end Tr

section TrLemmas

variable {S0 : Finset τ.Sym} {w v : ℕ} {k : ℕ}

theorem sat_trP {A : Type u} {I : τ.Interp A} {g : ℕ → A} :
    ∀ F : PL (PV τ k), Sat I (trP S0 w v F) g ↔ PL.eval (fun a => Sat I (trA S0 w v a) g) F
  | .var _ => Iff.rfl
  | .top => by simp [trP, PL.eval]
  | .bot => by simp [trP, PL.eval]
  | .neg F => by
    rw [trP, sat_neg, sat_trP F]
    rfl
  | .conj F G => by
    rw [trP, sat_conj, sat_trP F, sat_trP G]
    rfl
  | .disj F G => by
    rw [trP, sat_disj, sat_trP F, sat_trP G]
    rfl

/-- The shape of the translation of a variable. -/
theorem trA_cases (a : PV τ k) :
    (∃ R₀ ∈ S0, ∃ f : Fin (τ.arity R₀) → Fin (k + 1), Function.Surjective f ∧
      trA S0 w v a = rel R₀ (xv w v ∘ f)) ∨ trA S0 w v a = eq v v := by
  obtain ⟨o, R, f⟩ := a
  cases o with
  | none =>
    cases R with
    | inl R₀ =>
      by_cases h : R₀ ∈ S0 ∧ Function.Surjective f
      · left
        refine ⟨R₀, h.1, f, h.2, ?_⟩
        show (if R₀ ∈ S0 ∧ Function.Surjective f then rel R₀ (xv w v ∘ f) else eq v v) = _
        rw [if_pos h]
      · right
        show (if R₀ ∈ S0 ∧ Function.Surjective f then rel R₀ (xv w v ∘ f) else eq v v) = _
        rw [if_neg h]
    | inr θ => exact Or.inr rfl
  | some b => exact Or.inr rfl

theorem syms_trP : ∀ F : PL (PV τ k), (trP S0 w v F).syms ⊆ ↑S0
  | .var a => by
    rcases trA_cases (S0 := S0) (w := w) (v := v) a with ⟨R₀, hR₀, f, -, h⟩ | h
    · show (trA S0 w v a).syms ⊆ ↑S0
      rw [h]
      exact Set.singleton_subset_iff.2 hR₀
    · show (trA S0 w v a).syms ⊆ ↑S0
      rw [h]
      simp [syms]
  | .top => by simp [trP, syms]
  | .bot => by simp [trP, syms]
  | .neg F => syms_trP F
  | .conj F G => Set.union_subset (syms_trP F) (syms_trP G)
  | .disj F G => Set.union_subset (syms_trP F) (syms_trP G)

/-- The translation is a Boolean combination of pieces over the variables of the positions. -/
theorem boolComb_trP (hv : v < w) :
    ∀ F : PL (PV τ k),
      BoolComb (Piece (Finset.univ.image (xv w v : Fin (k + 1) → ℕ))) (trP S0 w v F)
  | .var a => by
    have hvX : v ∈ Finset.univ.image (xv w v : Fin (k + 1) → ℕ) :=
      Finset.mem_image.2 ⟨0, Finset.mem_univ _, xv_zero hv⟩
    rcases trA_cases (S0 := S0) (w := w) (v := v) a with ⟨R₀, -, f, hf, h⟩ | h
    · show BoolComb _ (trA S0 w v a)
      rw [h]
      exact .base ⟨isUGF1_atom trivial, (image_comp_surj hf _).le,
        Or.inr (Or.inr ⟨R₀, _, rfl, image_comp_surj hf _⟩)⟩
    · show BoolComb _ (trA S0 w v a)
      rw [h]
      exact .base (piece_eq hvX hvX)
  | .top => .base (piece_eq (Finset.mem_image.2 ⟨0, Finset.mem_univ _, xv_zero hv⟩)
      (Finset.mem_image.2 ⟨0, Finset.mem_univ _, xv_zero hv⟩))
  | .bot => .neg (.base (piece_eq (Finset.mem_image.2 ⟨0, Finset.mem_univ _, xv_zero hv⟩)
      (Finset.mem_image.2 ⟨0, Finset.mem_univ _, xv_zero hv⟩)))
  | .neg F => .neg (boolComb_trP hv F)
  | .conj F G => .conj (boolComb_trP hv F) (boolComb_trP hv G)
  | .disj F G => boolComb_disj (boolComb_trP hv F) (boolComb_trP hv G)

/-- The translation of a common full-support atom. -/
theorem sat_trA_common {S : Setup τ} {v : ℕ} {q : EAt τ k} (hq : q.1 ∈ S.σ0)
    (hs : Function.Surjective q.2) {A : Type u} {J : (extV τ ℕ).Interp A} {g : ℕ → A} :
    Sat (reduct J) (trA S.S0 S.w v (none, q)) g ↔ J q.1 (g ∘ (xv S.w v ∘ q.2)) := by
  obtain ⟨R, f⟩ := q
  obtain ⟨R₀, hR₀, rfl⟩ := S.mem_σ0.1 hq
  show Sat (reduct J) (if R₀ ∈ S.S0 ∧ Function.Surjective f then rel R₀ (xv S.w v ∘ f)
    else eq v v) g ↔ _
  rw [if_pos ⟨hR₀, hs⟩]
  exact Iff.rfl

end TrLemmas

/-! ### The variables of the propositional formulas -/

section Vars

variable {σ0 : Finset (extV τ ℕ).Sym} {b : Bool} {σ : Finset (extV τ ℕ).Sym} {k : ℕ}
  {ty : Fin (k + 1) → Finset (extV τ ℕ).Sym}

theorem grdAt_cases (q : EAt τ k) :
    grdAt σ0 b σ ty q = PL.top ∨ grdAt σ0 b σ ty q = PL.bot ∨
      (Function.Surjective q.2 ∧ grdAt σ0 b σ ty q = PL.var (atomVar σ0 b q)) := by
  unfold grdAt
  split_ifs <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr ⟨by assumption, rfl⟩)

theorem vars_grdAt (q : EAt τ k) :
    ∀ a ∈ (grdAt σ0 b σ ty q).vars, a = atomVar σ0 b q ∧ Function.Surjective q.2 := by
  intro a ha
  rcases grdAt_cases (σ0 := σ0) (b := b) (σ := σ) (ty := ty) q with h | h | ⟨hs, h⟩ <;>
    rw [h] at ha
  · simp [PL.vars] at ha
  · simp [PL.vars] at ha
  · simp only [PL.vars, Finset.mem_singleton] at ha
    exact ⟨ha, hs⟩

theorem vars_grd (s : ℕ → Fin (k + 1)) :
    ∀ χ : Fml (extV τ ℕ) ℕ, ∀ a ∈ (grd σ0 b σ ty s χ).vars,
      ∃ q : EAt τ k, a = atomVar σ0 b q ∧ Function.Surjective q.2
  | rel R xs, a, ha => ⟨_, vars_grdAt _ a ha⟩
  | eq x y, a, ha => by
    rw [grd] at ha
    split_ifs at ha <;> simp [PL.vars] at ha
  | neg χ, a, ha => vars_grd s χ a ha
  | conj χ ψ, a, ha => by
    rw [grd] at ha
    rcases PL.mem_vars_conj.1 ha with h | h
    · exact vars_grd s χ a h
    · exact vars_grd s ψ a h
  | ex _ _, a, ha => by simp [grd, PL.vars] at ha

theorem vars_admP {n : NF (extV τ ℕ) ℕ} :
    ∀ a ∈ (admP σ0 b σ ty n).vars, ∃ q : EAt τ k, a = atomVar σ0 b q ∧ Function.Surjective q.2 := by
  intro a ha
  obtain ⟨F, hF, ha⟩ := PL.vars_conjL _ a ha
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hF
  obtain ⟨G, hG, ha⟩ := PL.vars_conjL _ a ha
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hG
  exact vars_grd s r.mat a ha

theorem vars_witP {r : ExReq (extV τ ℕ) ℕ} :
    ∀ a ∈ (witP σ0 b σ ty r).vars, ∃ q : EAt τ k, a = atomVar σ0 b q ∧ Function.Surjective q.2 := by
  intro a ha
  obtain ⟨F, hF, ha⟩ := PL.vars_disjL _ a ha
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hF
  exact vars_grd s _ a ha

/-- A variable of both a left and a right formula is a common full-support atom. -/
theorem common_of_vars {a : PV τ k}
    (h1 : ∃ q : EAt τ k, a = atomVar σ0 false q ∧ Function.Surjective q.2)
    (h2 : ∃ q : EAt τ k, a = atomVar σ0 true q ∧ Function.Surjective q.2) :
    ∃ q : EAt τ k, a = (none, q) ∧ q.1 ∈ σ0 ∧ Function.Surjective q.2 := by
  obtain ⟨q, rfl, hq⟩ := h1
  obtain ⟨q', he, -⟩ := h2
  unfold atomVar at he
  obtain ⟨he1, rfl⟩ := Prod.mk.inj he
  by_cases h : q.1 ∈ σ0
  · exact ⟨q, by simp [atomVar, h], h, hq⟩
  · simp [h] at he1

end Vars

section VarsFG

variable {S : Setup τ}

theorem vars_FP {r : ExReq (extV τ ℕ) ℕ} {k : ℕ} {ty : Fin (k + 1) → Finset (extV τ ℕ).Sym} :
    ∀ a ∈ (FP S r ty).vars, ∃ q : EAt τ k, a = atomVar S.σ0 false q ∧ Function.Surjective q.2 := by
  intro a ha
  rcases PL.mem_vars_conj.1 ha with h | h
  · exact vars_admP a h
  · exact vars_witP a h

theorem vars_GP {Z : Finset (Pair τ)} {π' : Finset (extV τ ℕ).Sym} {k : ℕ}
    {ty : Fin (k + 1) → Finset (extV τ ℕ).Sym} :
    ∀ a ∈ (GP S Z π' ty).vars, ∃ q : EAt τ k, a = atomVar S.σ0 true q ∧
      Function.Surjective q.2 := by
  intro a ha
  obtain ⟨F, hF, ha⟩ := PL.vars_disjL _ a ha
  obtain ⟨ty', -, rfl⟩ := List.mem_map.1 hF
  exact vars_admP a ha

end VarsFG

/-! ### The new separators -/

section Sep

variable (c : ℕ → ℕ) (N : ℕ) (S : Setup τ)

/-- The keys: a number `k + 1 ≥ 2` of positions, at most `w`, and a list of admissible left
1-types starting with `π`. -/
noncomputable def keysR (π : Finset (extV τ ℕ).Sym) :
    Finset (Σ k : ℕ, Fin (k + 1) → Finset (extV τ ℕ).Sym) :=
  ((Finset.range S.w).filter fun k => 1 ≤ k).sigma fun k =>
    (Fintype.piFinset fun _ : Fin (k + 1) => S.piL).filter fun ty => ty 0 = π

/-- The translated interpolant `I_{π̄,π'}` for the pair `p` and the key `κ`, on the variables of
the positions counted from `v` (`v = v` if the pair is not defective on the left). -/
noncomputable def trI (Z : Finset (Pair τ)) (p : Pair τ)
    (κ : Σ k : ℕ, Fin (k + 1) → Finset (extV τ ℕ).Sym) (v : ℕ) : Fml τ ℕ :=
  if h : S.leftDef Z p then
    trP S.S0 S.w v (pItp c N (FP S h.choose κ.2) (PL.neg (GP S Z p.2 κ.2)))
  else eq v v

/-- The distinctness conjuncts and the formulas `D^i_{π_j}(x_j)`. -/
noncomputable def bodyR (Z : Finset (Pair τ)) (sep : SepFam τ) {k : ℕ}
    (ty : Fin (k + 1) → Finset (extV τ ℕ).Sym) (v : ℕ) : Fml τ ℕ :=
  conjL v (Setup.dist S.w v k ++ (Finset.univ : Finset (Fin (k + 1))).toList.map
    fun j => S.Dsep Z sep (ty j) (xv S.w v j))

/-- **The formula `int:eq:propsep`** for the key `κ` and the guard `γ`. -/
noncomputable def psep (Z : Finset (Pair τ)) (sep : SepFam τ) (p : Pair τ)
    (κ : Σ k : ℕ, Fin (k + 1) → Finset (extV τ ℕ).Sym)
    (γ : Σ R : τ.Sym, Fin (τ.arity R) → Fin (κ.1 + 1)) (v : ℕ) : Fml τ ℕ :=
  ex (S.ysK κ.1 v) (conj (rel γ.1 (xv S.w v ∘ γ.2))
    (conj (trI c N S Z p κ v) (bodyR S Z sep κ.2 v)))

end Sep

/-- **The new separator** (proof of Theorem `int:thm:reduction`): `H^i` disjoined with the
formulas `int:eq:propsep` over the keys and the common full-support guards. -/
noncomputable def leftSepR (c : ℕ → ℕ) (N : ℕ) : Builder τ := fun S Z sep p v =>
  if S.leftDef Z p then
    disj (S.Hsep Z sep) (disjL v ((keysR S p.1).toList.map fun κ =>
      disjL v ((S.fsAtoms κ.1).toList.map fun γ => psep c N S Z sep p κ γ v)))
  else eq v v

section Proofs

variable {c : ℕ → ℕ} {N : ℕ} {S : Setup τ}

theorem mem_keysR {π : Finset (extV τ ℕ).Sym}
    {κ : Σ k : ℕ, Fin (k + 1) → Finset (extV τ ℕ).Sym} :
    κ ∈ keysR S π ↔ 1 ≤ κ.1 ∧ κ.1 < S.w ∧ (∀ j, κ.2 j ∈ S.piL) ∧ κ.2 0 = π := by
  simp only [keysR, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Fintype.mem_piFinset]
  tauto

theorem mem_fsAtoms {k : ℕ} {q : Σ R : τ.Sym, Fin (τ.arity R) → Fin (k + 1)} :
    q ∈ S.fsAtoms k ↔ q.1 ∈ S.S0 ∧ Function.Surjective q.2 := by
  simp only [fsAtoms, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Truth on the left** (proof of Theorem `int:thm:reduction`). -/
theorem leftSepR_true (hc : PL.InterpBound c) (hS : S.OK) {Z : Finset (Pair τ)}
    (hZ : Z ⊆ S.Z0) {sep : SepFam τ} (hsep : S.SepsOK.{u} Z sep) {p : Pair τ} (hp : p ∈ Z)
    (hd : S.leftDef Z p) {v : ℕ} (hv : v < S.w) {A : Type u} {J : (extV τ ℕ).Interp A}
    (hJ : S.nL.HoldsAll J) {s : ℕ → A} (hs : tp1 J S.σL (s v) = p.1) :
    Sat (reduct J) (leftSepR c N S Z sep p v) s := by
  show Sat (reduct J) (if S.leftDef Z p then
    disj (S.Hsep Z sep) (disjL v ((keysR S p.1).toList.map fun κ =>
      disjL v ((S.fsAtoms κ.1).toList.map fun γ => psep c N S Z sep p κ γ v))) else eq v v) s
  rw [if_pos hd, sat_disj]
  obtain ⟨hr, hact, hfail⟩ := hd.choose_spec
  have hact' : Active hd.choose (tp1 J S.σL (s v)) := by rw [hs]; exact hact
  obtain ⟨k, b, hb, hb0, hw, hk⟩ := exists_realized_witness hS hJ hr (s v) hact'
  have h0 : typ S.σL (realTable J S.σL b) 0 = p.1 := by rw [typ_realTable, hb0, hs]
  have hpi : ∀ j, typ S.σL (realTable J S.σL b) j ∈ S.piL := fun j => by
    rw [typ_realTable]
    exact tp_mem_piL hS hJ _
  rcases visibility hS hZ hp hfail (realTable_subset b) (adm_realTable hS.L hJ hb) h0 hw with
    ⟨j, hj⟩ | hlive
  · left
    exact round_iii_L hS hsep hJ (b j) (by rw [typ_realTable] at hj; exact hj) s
  · right
    obtain ⟨hk1, q, hqS, hqs, hqt⟩ := hlive
    have hkw : k + 1 ≤ S.w := hk.trans (hS.wL _ hr)
    have hκ : (⟨k, fun j => typ S.σL (realTable J S.σL b) j⟩ :
        Σ k : ℕ, Fin (k + 1) → Finset (extV τ ℕ).Sym) ∈ keysR S p.1 :=
      mem_keysR.2 ⟨hk1, show k < S.w by omega, hpi, h0⟩
    rw [sat_disjL]
    refine ⟨_, List.mem_map.2 ⟨_, Finset.mem_toList.2 hκ, rfl⟩, ?_⟩
    rw [sat_disjL]
    refine ⟨_, List.mem_map.2 ⟨q, Finset.mem_toList.2 (mem_fsAtoms.2 ⟨hqS, hqs⟩), rfl⟩, ?_⟩
    obtain ⟨t0, ht0⟩ := exists_upd_xv (T := ⟨k, realTable J S.σL b⟩) hv hkw (c := b) (s := s) hb0
    refine ⟨t0, ?_⟩
    show Sat (reduct J) (conj (rel q.1 (xv S.w v ∘ q.2))
      (conj (trI c N S Z p ⟨k, fun j => typ S.σL (realTable J S.σL b) j⟩ v)
        (bodyR S Z sep (fun j => typ S.σL (realTable J S.σL b) j) v)))
      (upd (S.ysT ⟨k, realTable J S.σL b⟩ v) t0 s)
    set g := upd (S.ysT ⟨k, realTable J S.σL b⟩ v) t0 s with hg
    have hgb : ∀ {m : ℕ} (f : Fin m → Fin (k + 1)), g ∘ (xv S.w v ∘ f) = b ∘ f := fun f =>
      funext fun i => ht0 (f i)
    refine sat_conj.2 ⟨?_, sat_conj.2 ⟨?_, ?_⟩⟩
    · show J (Sum.inl q.1) (g ∘ (xv S.w v ∘ q.2))
      rw [hgb]
      exact (mem_realTable.1 hqt).2
    · have hent := FP_entails hS hZ hr hfail hk1 hpi h0
      have hI := pItp_isInterp hc N hent
      show Sat (reduct J) (if h : S.leftDef Z p then
        trP S.S0 S.w v (pItp c N (FP S h.choose fun j => typ S.σL (realTable J S.σL b) j)
          (PL.neg (GP S Z p.2 fun j => typ S.σL (realTable J S.σL b) j))) else eq v v) g
      rw [dif_pos hd, sat_trP]
      have hF : PL.eval (vT (realTable J S.σL b))
          (FP S hd.choose fun j => typ S.σL (realTable J S.σL b) j) := by
        have htyL : ∀ j, typ S.σL (realTable J S.σL b) j ⊆ S.σL := fun j => typ_subset _ _ _
        show PL.eval _ (admP S.σ0 false S.σL _ S.nL) ∧ PL.eval _ (witP S.σ0 false S.σL _ _)
        rw [eval_admP hS.L htyL hk1 hS.arν, eval_witP (hS.L.good.2.1 _ hr) htyL hk1 hS.arν,
          vTab_vT (realTable_subset b)]
        exact ⟨adm_realTable hS.L hJ hb, hw⟩
      refine (PL.eval_congr _ fun a ha => ?_).1 (hI.2.1 _ hF)
      obtain ⟨hv1, hv2⟩ := hI.1 a ha
      obtain ⟨q', rfl, hq0, hq's⟩ := common_of_vars (vars_FP a hv1) (vars_GP a hv2)
      rw [sat_trA_common hq0 hq's, hgb]
      show q' ∈ realTable J S.σL b ↔ _
      rw [mem_realTable]
      exact ⟨fun h => h.2, fun h => ⟨⟨hS.h0L hq0, Or.inr hq's⟩, h⟩⟩
    · rw [bodyR, sat_conjL]
      intro φ hφ
      rcases List.mem_append.1 hφ with hφ | hφ
      · refine sat_dist.2 (fun j l hjl => ?_) φ hφ
        show g (xv S.w v j) ≠ g (xv S.w v l)
        rw [ht0, ht0]
        exact fun h => (ne_of_lt hjl) (hb h)
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
        refine round_i hsep (xv_lt hv hkw j) hJ (hpi j) ?_
        show tp1 J S.σL (g (xv S.w v j)) = typ S.σL (realTable J S.σL b) j
        rw [ht0, typ_realTable]

/-- **Falsity on the right** (proof of Theorem `int:thm:reduction`). -/
theorem leftSepR_false (hc : PL.InterpBound c) (hS : S.OK) {Z : Finset (Pair τ)}
    (hZ : Z ⊆ S.Z0) {sep : SepFam τ} (hsep : S.SepsOK.{u} Z sep) {p : Pair τ}
    (hd : S.leftDef Z p) {v : ℕ} (hv : v < S.w) {A : Type u} {J : (extV τ ℕ).Interp A}
    (hJ : S.nR.HoldsAll J) {s : ℕ → A} (hs : tp1 J S.σR (s v) = p.2) :
    ¬ Sat (reduct J) (leftSepR c N S Z sep p v) s := by
  show ¬ Sat (reduct J) (if S.leftDef Z p then
    disj (S.Hsep Z sep) (disjL v ((keysR S p.1).toList.map fun κ =>
      disjL v ((S.fsAtoms κ.1).toList.map fun γ => psep c N S Z sep p κ γ v))) else eq v v) s
  rw [if_pos hd, sat_disj]
  obtain ⟨hr, -, hfail⟩ := hd.choose_spec
  rintro (hH | hT)
  · exact round_iii_R hS hsep hJ s hH
  · rw [sat_disjL] at hT
    obtain ⟨φ, hφ, hsat⟩ := hT
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hφ
    rw [sat_disjL] at hsat
    obtain ⟨φ', hφ', hsat'⟩ := hsat
    obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hφ'
    obtain ⟨k, ty⟩ := κ
    obtain ⟨hk1, hkw, hpi, h0⟩ := mem_keysR.1 (Finset.mem_toList.1 hκ)
    have hk : k + 1 ≤ S.w := hkw
    obtain ⟨t0, ht0⟩ := sat_ex.1 hsat'
    change Sat (reduct J) (conj (rel γ.1 (xv S.w v ∘ γ.2))
      (conj (trI c N S Z p ⟨k, ty⟩ v) (bodyR S Z sep ty v))) (upd (S.ysK k v) t0 s) at ht0
    set g := upd (S.ysK k v) t0 s with hg
    rw [sat_conj, sat_conj] at ht0
    obtain ⟨-, hI, hbody⟩ := ht0
    rw [bodyR, sat_conjL] at hbody
    have hdist : ∀ j l : Fin (k + 1), j < l → g (xv S.w v j) ≠ g (xv S.w v l) :=
      sat_dist.1 fun φ hφ => hbody φ (List.mem_append_left _ hφ)
    have hD : ∀ j, Sat (reduct J) (S.Dsep Z sep (ty j) (xv S.w v j)) g := fun j =>
      hbody _ (List.mem_append_right _
        (List.mem_map.2 ⟨j, Finset.mem_toList.2 (Finset.mem_univ j), rfl⟩))
    let c' : Fin (k + 1) → A := fun j => g (xv S.w v j)
    have hc0 : c' 0 = s v := by
      show g (xv S.w v 0) = s v
      rw [xv_zero hv, hg]
      exact upd_ysT_v (T := ⟨k, ∅⟩) hv hk
    have hinj : Function.Injective c' := by
      intro j l h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hdist j l hlt h
      · exact hdist l j hlt h.symm
    have hZj : ∀ j, (ty j, tp1 J S.σR (c' j)) ∈ Z := fun j =>
      round_ii hS hsep (xv_lt hv hk j) hJ (hpi j) (hD j)
    have hG : PL.eval (vT (realTable J S.σR c')) (GP S Z p.2 ty) := by
      rw [GP, PL.eval_disjL]
      have hmem : (fun j => typ S.σR (realTable J S.σR c') j) ∈ rtys S Z p.2 ty := by
        refine mem_rtys.2 ⟨fun j => ?_, ?_, fun j => ?_⟩
        · rw [typ_realTable]
          exact tp_mem_piR hS hJ _
        · rw [typ_realTable, hc0, hs]
        · rw [typ_realTable]
          exact hZj j
      refine ⟨_, List.mem_map.2 ⟨_, Finset.mem_toList.2 hmem, rfl⟩, ?_⟩
      rw [eval_admP hS.R (fun j => typ_subset _ _ _) hk1 hS.arν, vTab_vT (realTable_subset c')]
      exact adm_realTable hS.R hJ hinj
    have hent := FP_entails hS hZ hr hfail hk1 hpi h0
    have hIi := pItp_isInterp hc N hent
    change Sat (reduct J) (if h : S.leftDef Z p then
      trP S.S0 S.w v (pItp c N (FP S h.choose ty) (PL.neg (GP S Z p.2 ty))) else eq v v) g at hI
    rw [dif_pos hd, sat_trP] at hI
    have hIt : PL.eval (vT (realTable J S.σR c'))
        (pItp c N (FP S hd.choose ty) (PL.neg (GP S Z p.2 ty))) := by
      refine (PL.eval_congr _ fun a ha => ?_).1 hI
      obtain ⟨hv1, hv2⟩ := hIi.1 a ha
      obtain ⟨q', rfl, hq0, hq's⟩ := common_of_vars (vars_FP a hv1) (vars_GP a hv2)
      rw [sat_trA_common hq0 hq's]
      show J q'.1 (g ∘ (xv S.w v ∘ q'.2)) ↔ q' ∈ realTable J S.σR c'
      rw [mem_realTable]
      exact ⟨fun h => ⟨⟨hS.h0R hq0, Or.inr hq's⟩, h⟩, fun h => h.2⟩
    exact hIi.2.2 _ hIt hG

/-- The syntax of the formulas `int:eq:propsep`: UGF₁ formulas over `S0` with at most the free
variable `v`. -/
theorem psep_unary {Z : Finset (Pair τ)} {sep : SepFam τ} (hsep : S.SepsOK.{u} Z sep)
    {p : Pair τ} {κ : Σ k : ℕ, Fin (k + 1) → Finset (extV τ ℕ).Sym} (hκ : κ ∈ keysR S p.1)
    {γ : Σ R : τ.Sym, Fin (τ.arity R) → Fin (κ.1 + 1)} (hγ : γ ∈ S.fsAtoms κ.1) {v : ℕ}
    (hv : v < S.w) : Unary S.S0 v (psep c N S Z sep p κ γ v) := by
  obtain ⟨k, ty⟩ := κ
  obtain ⟨-, hkw, hpi, -⟩ := mem_keysR.1 hκ
  have hk : k + 1 ≤ S.w := hkw
  obtain ⟨hγS, hγs⟩ := mem_fsAtoms.1 hγ
  set XV : Finset ℕ := Finset.univ.image (xv S.w v : Fin (k + 1) → ℕ) with hXV
  have hfvg : (rel γ.1 (xv S.w v ∘ γ.2) : Fml τ ℕ).freeVars = XV := image_comp_surj hγs _
  have hvX : v ∈ XV := Finset.mem_image.2 ⟨0, Finset.mem_univ _, xv_zero hv⟩
  have hxvX : ∀ j, xv S.w v j ∈ XV := fun j => Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
  have hI : BoolComb (Piece XV) (trI c N S Z p ⟨k, ty⟩ v) := by
    unfold trI
    split_ifs
    · exact boolComb_trP hv _
    · exact .base (piece_eq hvX hvX)
  have hB : BoolComb (Piece XV) (bodyR S Z sep ty v) := by
    refine boolComb_bigConj (.base (piece_eq hvX hvX)) _ fun φ hφ => ?_
    rcases List.mem_append.1 hφ with hφ | hφ
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hφ
      exact .neg (.base (piece_eq (hxvX _) (hxvX _)))
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
      have hu := Dsep_unary hsep (hpi j) (xv_lt hv hk j)
      exact .base (piece_of_card_le_one hu.1 (hu.2.1.trans (Finset.singleton_subset_iff.2
        (hxvX j))) ((Finset.card_le_card hu.2.1).trans (by simp)))
  have hb : BoolComb (Piece XV) (conj (trI c N S Z p ⟨k, ty⟩ v) (bodyR S Z sep ty v)) :=
    .conj hI hB
  have hfvb := hb.freeVars_subset
  have hys : S.ysK k v ⊆ XV := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact hxvX j
  have hfv : (psep c N S Z sep p ⟨k, ty⟩ γ v).freeVars ⊆ {v} := by
    intro y hy
    simp only [psep, freeVars, Finset.mem_sdiff, Finset.mem_union] at hy
    obtain ⟨hy1, hy2⟩ := hy
    have hyX : y ∈ XV := by
      rcases hy1 with h | h
      · exact hfvg ▸ h
      · exact hfvb (by simp only [freeVars, Finset.mem_union]; exact h)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hyX
    by_cases hj : j = 0
    · rw [hj, xv_zero hv]
      exact Finset.mem_singleton_self v
    · exact absurd (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩)
        hy2
  refine ⟨?_, hfv, ?_⟩
  · have hb' : BoolComb (Piece (rel γ.1 (xv S.w v ∘ γ.2) : Fml τ ℕ).freeVars)
        (conj (trI c N S Z p ⟨k, ty⟩ v) (bodyR S Z sep ty v)) := by
      rw [hfvg]
      exact hb
    have hys' : S.ysK k v ⊆ (rel γ.1 (xv S.w v ∘ γ.2) : Fml τ ℕ).freeVars := by
      rw [hfvg]
      exact hys
    exact isUGF1_block trivial hb' hys' ((Finset.card_le_card hfv).trans (by simp))
  · show (rel γ.1 (xv S.w v ∘ γ.2) : Fml τ ℕ).syms ∪
      ((trI c N S Z p ⟨k, ty⟩ v).syms ∪ (bodyR S Z sep ty v).syms) ⊆ ↑S.S0
    refine Set.union_subset (Set.singleton_subset_iff.2 hγS) (Set.union_subset ?_ ?_)
    · unfold trI
      split_ifs
      · exact syms_trP _
      · simp [syms]
    · refine syms_bigConj (by simp [syms]) _ fun φ hφ => ?_
      rcases List.mem_append.1 hφ with hφ | hφ
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hφ
        simp [syms]
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
        exact (Dsep_unary hsep (hpi j) (xv_lt hv hk j)).2.2

/-- **Lemma `int:lem:pairsep` for the new separators**: `leftSepR c N` satisfies the contract of
a builder, for every `c` with `PL.InterpBound c` and every `N`. -/
theorem leftSepR_ok (hc : PL.InterpBound c) (N : ℕ) :
    Builder.OK.{u} (leftSepR (τ := τ) c N) := by
  intro S hS Z hZ sep hsep p hp hd v hv
  refine ⟨?_, fun A J s hJ hs => leftSepR_true hc hS hZ hsep hp hd hv hJ hs,
    fun A J s hJ hs => leftSepR_false hc hS hZ hsep hd hv hJ hs⟩
  show Unary S.S0 v (if S.leftDef Z p then
    disj (S.Hsep Z sep) (disjL v ((keysR S p.1).toList.map fun κ =>
      disjL v ((S.fsAtoms κ.1).toList.map fun γ => psep c N S Z sep p κ γ v))) else eq v v)
  rw [if_pos hd]
  obtain ⟨h1, h2, h3⟩ := Hsep_ok hS hsep
  refine unary_disj (unary_of_sentence h1 h2 h3) (unary_disjL fun φ hφ => ?_)
  obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hφ
  refine unary_disjL fun φ' hφ' => ?_
  obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hφ'
  exact psep_unary hsep (Finset.mem_toList.1 hκ) (Finset.mem_toList.1 hγ) hv

end Proofs

/-- **Theorem `int:thm:reduction`, correctness of the construction.** For every `c` with
`PL.InterpBound c` and every `N`, `interpG (leftSepR c N) φ ψ` is a UGF₁ interpolant for a valid
implication `φ ⊨ ψ` between UGF₁ sentences. -/
theorem reduction_interpolant (hτ : ∀ R, 0 < τ.arity R) {φ ψ : Fml τ ℕ} (hφ : φ.IsUGF1)
    (hφs : φ.IsSentence) (hψ : ψ.IsUGF1) (hψs : ψ.IsSentence) {c : ℕ → ℕ}
    (hc : PL.InterpBound c) (N : ℕ) (h : Entails.{u} φ ψ) :
    (interpG (leftSepR c N) φ ψ).IsUGF1 ∧ (interpG (leftSepR c N) φ ψ).IsSentence ∧
      (interpG (leftSepR c N) φ ψ).syms ⊆ φ.syms ∩ ψ.syms ∧
      Entails.{u} φ (interpG (leftSepR c N) φ ψ) ∧ Entails.{u} (interpG (leftSepR c N) φ ψ) ψ :=
  interpG_ok hτ hφ hφs hψ hψs (leftSepR_ok hc N) h

end UGF1

end OpenProblems
