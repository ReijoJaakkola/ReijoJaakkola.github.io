import OpenProblems.UGF1.Generic

/-!
# 005: a bounded number of variables per guard

**Corollary `int:cor:width` of 005**: for a fixed bound `b` on the number of distinct variables of
every guard, interpolants of DAG-size `2^(n^O(1))` exist, whatever the arities; in the
two-variable case the interpolant is again a two-variable formula.

**The construction.** The elimination of §3 is kept unchanged: the rounds `Z_i` are computed
with full tables. Only the disjunction over left witness tables in equation `int:eq:delta` is
changed, following the proof of the corollary in 005:

* The *grounded* atoms of a normal form on `K` positions (`grdSet`) are the atoms `R(s ∘ x̄)` for
  the relational atoms `R(x̄)` of the matrices of its chase and universal requirements (guards
  included) and all assignments `s` into the positions. Admissibility and witnessing depend only
  on the grounded atoms (`adm_congr`, `wit_congr`).
* The *recorded* common atoms (`recAt`) are the full-support atoms over the common symbols
  grounded in the left normal form. In `Θ_T` only the recorded common literals are conjoined, and
  the guard is a positive recorded atom (`thetaW`). The disjuncts are indexed by their keys: the
  number of positions, the positive recorded atoms and the list of 1-types.
* Truth on the left (`leftSepW_true`): the visibility lemma (Lemma `int:lem:visibility`) is
  applied to the realized witness table with the unrecorded common full-support atoms removed. It
  still witnesses the failed requirement, so a failed witness either contains a 1-type without a
  partner or has a positive *recorded* common full-support atom.
* Falsity on the right (`leftSepW_false`): a right model satisfying a disjunct gives a right
  table; the left table of the disjunct, with its unrecorded common atoms replaced by those of the
  right table, still witnesses the requirement and is compatible with it.

005 restricts the tables themselves to the recorded atoms of both sides and sets unrecorded
atoms to false in the joint model construction. Here the full-table elimination of the existing
formalization is reused, and the restriction is applied only where it matters for the size:
in the formulas `Θ_T`. Only the atoms recorded from the left normal form are needed, so the
right side's atoms are not used. This proves the size bound of the corollary for the same
elimination procedure; the running time is not formalized.

* `leftSepW_ok`: the new separators satisfy the contract of `Builder` (Lemma `int:lem:pairsep`).
* `width_interpolant`: **Corollary `int:cor:width`**, the existence part: for UGF₁ sentences
  whose guards have at most `b` variables, `interpG leftSepW φ ψ` is an interpolant.
-/

universe u

namespace OpenProblems

open Dissertation UGF Fml Dissertation.UGF.Setup

open scoped Classical

namespace UGF1

/-! ### Grounded atoms -/

section Atoms

variable {σ : Vocab} {V : Type} [DecidableEq V]

/-- The relational atoms of a quantifier-free formula, as a symbol with its argument tuple.
Atoms under a quantifier are not collected; only quantifier-free formulas are used. -/
noncomputable def qfAtoms : Fml σ V → Finset (Σ R : σ.Sym, Fin (σ.arity R) → V)
  | rel R xs => {⟨R, xs⟩}
  | eq _ _ => ∅
  | neg φ => qfAtoms φ
  | conj φ ψ => qfAtoms φ ∪ qfAtoms ψ
  | ex _ _ => ∅

/-- Two tables that agree on the groundings under `s` of the atoms of a quantifier-free formula
give it the same truth value under `s`. -/
theorem sat_tab_congr {k : ℕ} {t t' : Tab σ k} {s : V → Fin k} :
    ∀ χ : Fml σ V, χ.IsQF →
      (∀ a ∈ qfAtoms χ, ((⟨a.1, s ∘ a.2⟩ : Σ R : σ.Sym, Fin (σ.arity R) → Fin k) ∈ t ↔
        (⟨a.1, s ∘ a.2⟩ : Σ R : σ.Sym, Fin (σ.arity R) → Fin k) ∈ t')) →
      (Sat (tI t) χ s ↔ Sat (tI t') χ s)
  | rel R xs, _, h => h ⟨R, xs⟩ (by simp [qfAtoms])
  | eq _ _, _, _ => Iff.rfl
  | neg χ, hq, h => by
    simp only [sat_neg]
    rw [sat_tab_congr χ hq h]
  | conj χ ψ, hq, h => by
    simp only [sat_conj]
    rw [sat_tab_congr χ hq.1 fun a ha => h a (by simp [qfAtoms, ha]),
      sat_tab_congr ψ hq.2 fun a ha => h a (by simp [qfAtoms, ha])]
  | ex _ _, hq, _ => absurd hq (by simp [IsQF])

theorem image_subset_freeVars :
    ∀ {χ : Fml σ V} {a : Σ R : σ.Sym, Fin (σ.arity R) → V}, a ∈ qfAtoms χ →
      Finset.univ.image a.2 ⊆ χ.freeVars
  | rel R xs, a, h => by
    simp only [qfAtoms, Finset.mem_singleton] at h
    subst h
    exact le_rfl
  | eq _ _, a, h => by simp [qfAtoms] at h
  | neg χ, a, h => image_subset_freeVars (χ := χ) h
  | conj χ ψ, a, h => by
    simp only [qfAtoms, Finset.mem_union] at h
    rcases h with h | h
    · exact (image_subset_freeVars h).trans Finset.subset_union_left
    · exact (image_subset_freeVars h).trans Finset.subset_union_right
  | ex _ _, a, h => by simp [qfAtoms] at h

theorem card_qfAtoms_le : ∀ χ : Fml σ V, (qfAtoms χ).card ≤ χ.size
  | rel R xs => by simp [qfAtoms, size]
  | eq _ _ => by simp [qfAtoms]
  | neg χ => by
    have := card_qfAtoms_le χ
    simp only [qfAtoms, size]
    omega
  | conj χ ψ => by
    have h1 := card_qfAtoms_le χ
    have h2 := card_qfAtoms_le ψ
    have h3 := Finset.card_union_le (qfAtoms χ) (qfAtoms ψ)
    simp only [qfAtoms, size]
    omega
  | ex _ _ => by simp [qfAtoms]

/-- The relational atoms of the matrices of the chase and universal requirements of `n`. -/
noncomputable def nAtoms (n : NF σ V) : Finset (Σ R : σ.Sym, Fin (σ.arity R) → V) :=
  (n.I.toFinset.biUnion fun r => qfAtoms (conj r.β r.ψ)) ∪
    (n.J.toFinset.biUnion fun r => qfAtoms r.mat)

/-- The groundings of an atom on `K` positions. -/
noncomputable def grounds (a : Σ R : σ.Sym, Fin (σ.arity R) → V) (K : ℕ) :
    Finset (Σ R : σ.Sym, Fin (σ.arity R) → Fin K) :=
  (Finset.univ.filter fun g : Fin (σ.arity a.1) → Fin K => ∃ s : V → Fin K, g = s ∘ a.2).image
    (Sigma.mk a.1)

/-- The atoms on `K` positions grounded in the matrices of `n`. -/
noncomputable def grdSet (n : NF σ V) (K : ℕ) : Finset (Σ R : σ.Sym, Fin (σ.arity R) → Fin K) :=
  (nAtoms n).biUnion fun a => grounds a K

theorem mem_grdSet {n : NF σ V} {K : ℕ} {q : Σ R : σ.Sym, Fin (σ.arity R) → Fin K} :
    q ∈ grdSet n K ↔ ∃ a ∈ nAtoms n, ∃ s : V → Fin K,
      (⟨a.1, s ∘ a.2⟩ : Σ R : σ.Sym, Fin (σ.arity R) → Fin K) = q := by
  simp only [grdSet, grounds, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, g, ⟨s, rfl⟩, rfl⟩
    exact ⟨a, ha, s, rfl⟩
  · rintro ⟨a, ha, s, rfl⟩
    exact ⟨a, ha, s ∘ a.2, ⟨s, rfl⟩, rfl⟩

theorem qf_mat {r : UnReq σ V} (hr : r.Good) : r.mat.IsQF := by
  obtain ⟨-, -, hκa, -, hθq, -, -, hγa, -, hχq, -, -⟩ := hr
  exact ⟨hκa.isQF, hθq, hγa.isQF, hχq⟩

theorem qf_exMat {r : ExReq σ V} (hr : r.Good) : (conj r.β r.ψ).IsQF := by
  obtain ⟨-, -, -, -, hβa, -, hψq, -, -⟩ := hr
  exact ⟨hβa.isQF, hψq⟩

theorem mem_nAtoms_I {n : NF σ V} {r : ExReq σ V} (hr : r ∈ n.I)
    {a : Σ R : σ.Sym, Fin (σ.arity R) → V} (ha : a ∈ qfAtoms (conj r.β r.ψ)) : a ∈ nAtoms n := by
  unfold nAtoms
  exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨r, List.mem_toFinset.2 hr, ha⟩)

theorem mem_nAtoms_J {n : NF σ V} {r : UnReq σ V} (hr : r ∈ n.J)
    {a : Σ R : σ.Sym, Fin (σ.arity R) → V} (ha : a ∈ qfAtoms r.mat) : a ∈ nAtoms n := by
  unfold nAtoms
  exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨r, List.mem_toFinset.2 hr, ha⟩)

theorem mem_nAtoms {n : NF σ V} {a : Σ R : σ.Sym, Fin (σ.arity R) → V} (ha : a ∈ nAtoms n) :
    (∃ r ∈ n.I, a ∈ qfAtoms (conj r.β r.ψ)) ∨ ∃ r ∈ n.J, a ∈ qfAtoms r.mat := by
  unfold nAtoms at ha
  rcases Finset.mem_union.1 ha with h | h
  · obtain ⟨r, hr, h⟩ := Finset.mem_biUnion.1 h
    exact Or.inl ⟨r, List.mem_toFinset.1 hr, h⟩
  · obtain ⟨r, hr, h⟩ := Finset.mem_biUnion.1 h
    exact Or.inr ⟨r, List.mem_toFinset.1 hr, h⟩

/-- **Admissibility depends only on the grounded atoms.** -/
theorem adm_congr {n : NF σ V} (hn : n.Good) {K : ℕ} {t t' : Tab σ K}
    (h : ∀ q ∈ grdSet n K, (q ∈ t ↔ q ∈ t')) (ha : Adm n t) : Adm n t' := by
  intro r hr s hs hm
  refine ha r hr s hs ((sat_tab_congr r.mat (qf_mat (hn.2.2 r hr)) fun a haa => h _ ?_).2 hm)
  exact mem_grdSet.2 ⟨a, mem_nAtoms_J hr haa, s, rfl⟩

end Atoms

variable {τ : Vocab}

/-- **Witnessing depends only on the grounded atoms.** -/
theorem wit_congr {n : NF (extV τ ℕ) ℕ} (hn : n.Good) {r : ExReq (extV τ ℕ) ℕ} (hr : r ∈ n.I)
    {k : ℕ} {t t' : Tab (extV τ ℕ) (k + 1)} (h : ∀ q ∈ grdSet n (k + 1), (q ∈ t ↔ q ∈ t'))
    (hw : Wit r t) : Wit r t' := by
  obtain ⟨s, hs0, hon, hsat⟩ := hw
  refine ⟨s, hs0, hon, (sat_tab_congr _ (qf_exMat (hn.2.1 r hr)) fun a haa => h _ ?_).1 hsat⟩
  exact mem_grdSet.2 ⟨a, mem_nAtoms_I hr haa, s, rfl⟩

theorem not_const_of_surj {a k : ℕ} (hk : 1 ≤ k) {f : Fin a → Fin (k + 1)}
    (hf : Function.Surjective f) : ¬ ∃ j, f = fun _ => j := by
  rintro ⟨j, rfl⟩
  obtain ⟨i, hi⟩ := hf (if j = 0 then ⟨1, by omega⟩ else 0)
  by_cases h0 : j = 0
  · subst h0
    rw [if_pos rfl] at hi
    exact absurd (congrArg Fin.val hi) (by simp)
  · rw [if_neg h0] at hi
    exact h0 hi

/-! ### The new disjuncts -/

section Theta

variable (S : Setup τ)

/-- The recorded common atoms on `k + 1` positions: the full-support atoms over the common symbols
that are grounded in the left normal form. -/
noncomputable def recAt (k : ℕ) : Finset (Σ R : τ.Sym, Fin (τ.arity R) → Fin (k + 1)) :=
  (S.fsAtoms k).filter fun q =>
    (⟨Sum.inl q.1, q.2⟩ : Σ R : (extV τ ℕ).Sym, Fin ((extV τ ℕ).arity R) → Fin (k + 1)) ∈
      grdSet S.nL (k + 1)

/-- The positive recorded common atoms of a table. -/
noncomputable def rcfs (T : LT τ) : Finset (Σ R : τ.Sym, Fin (τ.arity R) → Fin (T.1 + 1)) :=
  (recAt S T.1).filter fun q =>
    (⟨Sum.inl q.1, q.2⟩ : Σ R : (extV τ ℕ).Sym, Fin ((extV τ ℕ).arity R) → Fin (T.1 + 1)) ∈ T.2

/-- The matrix of the new `Θ` after the guard, for a key: the recorded common literals, the
distinctness conjuncts and the formulas `D`. -/
noncomputable def bodyW (Z : Finset (Pair τ)) (sep : SepFam τ) (k : ℕ)
    (c : Finset (Σ R : τ.Sym, Fin (τ.arity R) → Fin (k + 1)))
    (ty : Fin (k + 1) → Finset (extV τ ℕ).Sym) (v : ℕ) : Fml τ ℕ :=
  conjL v ((recAt S k).toList.map (S.litK k c v) ++ Setup.dist S.w v k ++
    (Finset.univ : Finset (Fin (k + 1))).toList.map fun j => S.Dsep Z sep (ty j) (xv S.w v j))

/-- The new `Θ` for a key `(k, c, π̄)`: guarded by a positive recorded atom of `c`. -/
noncomputable def thetaW (Z : Finset (Pair τ)) (sep : SepFam τ) (κ : Key τ) (v : ℕ) :
    Fml τ ℕ :=
  ex (S.ysK κ.1 v) (conj (S.gamK κ.1 κ.2.1 v) (bodyW S Z sep κ.1 κ.2.1 κ.2.2 v))

/-- The key of a table: its number of positions, its positive recorded common atoms, its list of
1-types. -/
noncomputable def keyW (T : LT τ) : Key τ := ⟨T.1, rcfs S T, fun j => typ S.σL T.2 j⟩

/-- The left witness tables used for a failed chase requirement `r` at `π`: admissible,
nonsingleton, with a positive recorded common atom, with admissible 1-types, and witnessing `r`
with first type `π`. -/
noncomputable def visW (r : ExReq (extV τ ℕ) ℕ) (π : Finset (extV τ ℕ).Sym) : Finset (LT τ) :=
  S.allT.filter fun T => Adm S.nL T.2 ∧ 1 ≤ T.1 ∧ (rcfs S T).Nonempty ∧
    typ S.σL T.2 0 = π ∧ Wit r T.2 ∧ ∀ j, typ S.σL T.2 j ∈ S.piL

end Theta

/-- **The new separator** for a pair defective because of a left chase requirement: `H^i`
disjoined with the new `Θ` for the keys of the tables of `visW`. -/
noncomputable def leftSepW : Builder τ := fun S Z sep p v =>
  if h : S.leftDef Z p then
    disj (S.Hsep Z sep) (disjL v (((visW S h.choose p.1).image (keyW S)).toList.map
      fun κ => thetaW S Z sep κ v))
  else eq v v

section Proofs

variable {S : Setup τ}

theorem mem_recAt {k : ℕ} {q : Σ R : τ.Sym, Fin (τ.arity R) → Fin (k + 1)} :
    q ∈ recAt S k ↔ (q.1 ∈ S.S0 ∧ Function.Surjective q.2) ∧
      (⟨Sum.inl q.1, q.2⟩ : Σ R : (extV τ ℕ).Sym, Fin ((extV τ ℕ).arity R) → Fin (k + 1)) ∈
        grdSet S.nL (k + 1) := by
  simp only [recAt, fsAtoms, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and]

theorem mem_rcfs {T : LT τ} {q : Σ R : τ.Sym, Fin (τ.arity R) → Fin (T.1 + 1)} :
    q ∈ rcfs S T ↔ q ∈ recAt S T.1 ∧
      (⟨Sum.inl q.1, q.2⟩ : Σ R : (extV τ ℕ).Sym, Fin ((extV τ ℕ).arity R) → Fin (T.1 + 1)) ∈
        T.2 := by
  simp only [rcfs, Finset.mem_filter]

theorem mem_visW {r : ExReq (extV τ ℕ) ℕ} {π : Finset (extV τ ℕ).Sym} {T : LT τ} :
    T ∈ visW S r π ↔ (T.1 < S.w ∧ T.2 ⊆ atoms S.σL (T.1 + 1)) ∧ Adm S.nL T.2 ∧ 1 ≤ T.1 ∧
      (rcfs S T).Nonempty ∧ typ S.σL T.2 0 = π ∧ Wit r T.2 ∧ ∀ j, typ S.σL T.2 j ∈ S.piL := by
  simp only [visW, allT, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_powerset]

theorem sat_litK {k : ℕ} {c : Finset (Σ R : τ.Sym, Fin (τ.arity R) → Fin (k + 1))} {v : ℕ}
    {q : Σ R : τ.Sym, Fin (τ.arity R) → Fin (k + 1)} {A : Type u} {J : (extV τ ℕ).Interp A}
    {g : ℕ → A} :
    Sat (reduct J) (S.litK k c v q) g ↔ (J (Sum.inl q.1) (g ∘ (xv S.w v ∘ q.2)) ↔ q ∈ c) := by
  unfold litK
  split_ifs with h
  · exact ⟨fun h1 => ⟨fun _ => h, fun _ => h1⟩, fun h1 => h1.2 h⟩
  · exact ⟨fun h1 => ⟨fun h2 => absurd h2 h1, fun h2 => absurd h2 h⟩, fun h1 h2 => h (h1.1 h2)⟩

/-- The conditions expressed by the matrix of the new `Θ` under an assignment `g`. -/
theorem sat_bodyW {Z : Finset (Pair τ)} {sep : SepFam τ} {k : ℕ}
    {c : Finset (Σ R : τ.Sym, Fin (τ.arity R) → Fin (k + 1))}
    {ty : Fin (k + 1) → Finset (extV τ ℕ).Sym} {v : ℕ} {A : Type u}
    {J : (extV τ ℕ).Interp A} {g : ℕ → A} :
    Sat (reduct J) (bodyW S Z sep k c ty v) g ↔
      (∀ q ∈ recAt S k, (J (Sum.inl q.1) (g ∘ (xv S.w v ∘ q.2)) ↔ q ∈ c)) ∧
      (∀ j l : Fin (k + 1), j < l → g (xv S.w v j) ≠ g (xv S.w v l)) ∧
      ∀ j, Sat (reduct J) (S.Dsep Z sep (ty j) (xv S.w v j)) g := by
  rw [bodyW, sat_conjL]
  simp only [List.mem_append]
  constructor
  · intro h
    refine ⟨fun q hq => sat_litK.1 (h _ (Or.inl (Or.inl (List.mem_map.2
      ⟨q, Finset.mem_toList.2 hq, rfl⟩)))), sat_dist.1 fun φ hφ => h φ (Or.inl (Or.inr hφ)),
      fun j => h _ (Or.inr (List.mem_map.2 ⟨j, Finset.mem_toList.2 (Finset.mem_univ j), rfl⟩))⟩
  · rintro ⟨h1, h2, h3⟩ φ ((hφ | hφ) | hφ)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hφ
      exact sat_litK.2 (h1 q (Finset.mem_toList.1 hq))
    · exact sat_dist.2 h2 φ hφ
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
      exact h3 j

/-- The syntax of the new `Θ`: a UGF₁ formula over `S0` with at most the free variable `v`. -/
theorem thetaW_unary {Z : Finset (Pair τ)} {sep : SepFam τ}
    (hsep : S.SepsOK.{u} Z sep) {κ : Key τ} (hk : κ.1 + 1 ≤ S.w) (hc : κ.2.1 ⊆ recAt S κ.1)
    (hne : κ.2.1.Nonempty) (hty : ∀ j, κ.2.2 j ∈ S.piL) {v : ℕ} (hv : v < S.w) :
    Unary S.S0 v (thetaW S Z sep κ v) := by
  obtain ⟨k, c, ty⟩ := κ
  simp only at hk hc hne hty
  set q0 := hne.choose with hq0
  obtain ⟨⟨hq0S, hq0s⟩, -⟩ := mem_recAt.1 (hc hne.choose_spec)
  set XV : Finset ℕ := Finset.univ.image (xv S.w v : Fin (k + 1) → ℕ) with hXV
  have hgam : S.gamK k c v = rel q0.1 (xv S.w v ∘ q0.2) := dif_pos hne
  have hfvg : (S.gamK k c v).freeVars = XV := by
    rw [hgam]
    exact image_comp_surj hq0s _
  have hvX : v ∈ XV := Finset.mem_image.2 ⟨0, Finset.mem_univ _, xv_zero hv⟩
  have hxvX : ∀ j, xv S.w v j ∈ XV := fun j => Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
  have hb : BoolComb (Piece XV) (bodyW S Z sep k c ty v) := by
    refine boolComb_bigConj (.base (piece_eq hvX hvX)) _ fun φ hφ => ?_
    simp only [List.mem_append] at hφ
    rcases hφ with (hφ | hφ) | hφ
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hφ
      have hsurj : Function.Surjective q.2 := (mem_recAt.1 (Finset.mem_toList.1 hq)).1.2
      have hp : Piece XV (rel q.1 (xv S.w v ∘ q.2) : Fml τ ℕ) :=
        ⟨isUGF1_atom trivial, (image_comp_surj hsurj _).le,
          Or.inr (Or.inr ⟨q.1, _, rfl, image_comp_surj hsurj _⟩)⟩
      unfold litK
      split_ifs
      · exact .base hp
      · exact .neg (.base hp)
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hφ
      exact .neg (.base (piece_eq (hxvX _) (hxvX _)))
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
      have hu := Dsep_unary hsep (hty j) (xv_lt hv hk j)
      exact .base (piece_of_card_le_one hu.1 (hu.2.1.trans (Finset.singleton_subset_iff.2
        (hxvX j))) ((Finset.card_le_card hu.2.1).trans (by simp)))
  have hfvb := hb.freeVars_subset
  have hys : S.ysK k v ⊆ XV := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact hxvX j
  have hfv : (thetaW S Z sep ⟨k, c, ty⟩ v).freeVars ⊆ {v} := by
    intro y hy
    simp only [thetaW, freeVars, Finset.mem_sdiff, Finset.mem_union] at hy
    obtain ⟨hy1, hy2⟩ := hy
    have hyX : y ∈ XV := hy1.elim (fun h => hfvg ▸ h) (fun h => hfvb h)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hyX
    by_cases hj : j = 0
    · rw [hj, xv_zero hv]
      exact Finset.mem_singleton_self v
    · exact absurd (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩)
        hy2
  refine ⟨?_, hfv, ?_⟩
  · show (ex (S.ysK k v) (conj (S.gamK k c v) (bodyW S Z sep k c ty v))).IsUGF1
    rw [hgam]
    have hb' : BoolComb (Piece (rel q0.1 (xv S.w v ∘ q0.2) : Fml τ ℕ).freeVars)
        (bodyW S Z sep k c ty v) := by
      rw [← hgam, hfvg]
      exact hb
    have hys' : S.ysK k v ⊆ (rel q0.1 (xv S.w v ∘ q0.2) : Fml τ ℕ).freeVars := by
      rw [← hgam, hfvg]
      exact hys
    have hfv' : (ex (S.ysK k v) (conj (rel q0.1 (xv S.w v ∘ q0.2))
        (bodyW S Z sep k c ty v))).freeVars ⊆ {v} := by
      rw [← hgam]
      exact hfv
    exact isUGF1_block trivial hb' hys' ((Finset.card_le_card hfv').trans (by simp))
  · show (S.gamK k c v).syms ∪ (bodyW S Z sep k c ty v).syms ⊆ ↑S.S0
    refine Set.union_subset ?_ ?_
    · rw [hgam]
      exact Set.singleton_subset_iff.2 hq0S
    · refine syms_bigConj (by simp [syms]) _ fun φ hφ => ?_
      simp only [List.mem_append] at hφ
      rcases hφ with (hφ | hφ) | hφ
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hφ
        have hq' := (mem_recAt.1 (Finset.mem_toList.1 hq)).1.1
        unfold litK
        split_ifs
        · exact Set.singleton_subset_iff.2 hq'
        · exact Set.singleton_subset_iff.2 hq'
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hφ
        simp [syms]
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
        exact (Dsep_unary hsep (hty j) (xv_lt hv hk j)).2.2

/-- The unrecorded common atoms of a table: non-constant atoms over the common symbols that are
not grounded in the left normal form. -/
def Unrec (S : Setup τ) {k : ℕ}
    (q : Σ R : (extV τ ℕ).Sym, Fin ((extV τ ℕ).arity R) → Fin (k + 1)) : Prop :=
  q.1 ∈ S.σ0 ∧ (¬ ∃ j, q.2 = fun _ => j) ∧ q ∉ grdSet S.nL (k + 1)

theorem typ_filter_unrec {k : ℕ} (t : Tab (extV τ ℕ) (k + 1)) (j : Fin (k + 1)) :
    typ S.σL (t.filter fun q => ¬ Unrec S q) j = typ S.σL t j := by
  ext R
  rw [mem_typ, mem_typ, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, fun h => h.2.1 ⟨j, rfl⟩⟩

/-- **Truth on the left** (proof of Corollary `int:cor:width`). -/
theorem leftSepW_true (hS : S.OK) {Z : Finset (Pair τ)} (hZ : Z ⊆ S.Z0) {sep : SepFam τ}
    (hsep : S.SepsOK.{u} Z sep) {p : Pair τ} (hp : p ∈ Z) (hd : S.leftDef Z p) {v : ℕ}
    (hv : v < S.w) {A : Type u} {J : (extV τ ℕ).Interp A} (hJ : S.nL.HoldsAll J) {s : ℕ → A}
    (hs : tp1 J S.σL (s v) = p.1) : Sat (reduct J) (leftSepW S Z sep p v) s := by
  show Sat (reduct J) (if h : S.leftDef Z p then
    disj (S.Hsep Z sep) (disjL v (((visW S h.choose p.1).image (keyW S)).toList.map
      fun κ => thetaW S Z sep κ v)) else eq v v) s
  rw [dif_pos hd, sat_disj]
  obtain ⟨hr, hact, hfail⟩ := hd.choose_spec
  have hact' : Active hd.choose (tp1 J S.σL (s v)) := by rw [hs]; exact hact
  obtain ⟨k, b, hb, hb0, hw, hk⟩ := exists_realized_witness hS hJ hr (s v) hact'
  set t := realTable J S.σL b with ht
  set t' := t.filter fun q => ¬ Unrec S q with ht'
  have hagree : ∀ q ∈ grdSet S.nL (k + 1), (q ∈ t ↔ q ∈ t') := by
    intro q hq
    rw [ht', Finset.mem_filter]
    exact ⟨fun h => ⟨h, fun hu => hu.2.2 hq⟩, fun h => h.1⟩
  have hsub' : t' ⊆ atoms S.σL (k + 1) := (Finset.filter_subset _ _).trans (realTable_subset b)
  have hadm' : Adm S.nL t' := adm_congr hS.L.good hagree (adm_realTable hS.L hJ hb)
  have hw' : Wit hd.choose t' := wit_congr hS.L.good hr hagree hw
  have htyp : ∀ j, typ S.σL t' j = tp1 J S.σL (b j) := fun j => by
    rw [ht', typ_filter_unrec, ht, typ_realTable]
  have h0' : typ S.σL t' 0 = p.1 := by rw [htyp, hb0, hs]
  have hpi : ∀ j, typ S.σL t j ∈ S.piL := fun j => by
    rw [ht, typ_realTable]
    exact tp_mem_piL hS hJ _
  rcases visibility hS hZ hp hfail hsub' hadm' h0' hw' with ⟨j, hj⟩ | hlive
  · left
    exact round_iii_L hS hsep hJ (b j) (by rw [← htyp]; exact hj) s
  · right
    obtain ⟨hk1, q, hqS, hqs, hqt'⟩ := hlive
    obtain ⟨hqt, hqu⟩ := Finset.mem_filter.1 hqt'
    have hnc := not_const_of_surj hk1 hqs
    have hqg : (⟨Sum.inl q.1, q.2⟩ : Σ R : (extV τ ℕ).Sym,
        Fin ((extV τ ℕ).arity R) → Fin (k + 1)) ∈ grdSet S.nL (k + 1) := by
      by_contra hng
      exact hqu ⟨S.mem_σ0.2 ⟨q.1, hqS, rfl⟩, hnc, hng⟩
    have hrec : q ∈ recAt S k := mem_recAt.2 ⟨⟨hqS, hqs⟩, hqg⟩
    have hne : (rcfs S ⟨k, t⟩).Nonempty := ⟨q, mem_rcfs.2 ⟨hrec, hqt⟩⟩
    have hkw : k + 1 ≤ S.w := hk.trans (hS.wL _ hr)
    have hT0 : typ S.σL t 0 = p.1 := by rw [ht, typ_realTable, hb0, hs]
    have hvis : (⟨k, t⟩ : LT τ) ∈ visW S hd.choose p.1 :=
      mem_visW.2 ⟨⟨show k < S.w by omega, realTable_subset b⟩, adm_realTable hS.L hJ hb, hk1,
        hne, hT0, hw, hpi⟩
    rw [sat_disjL]
    refine ⟨thetaW S Z sep (keyW S ⟨k, t⟩) v, List.mem_map.2 ⟨keyW S ⟨k, t⟩,
      Finset.mem_toList.2 (Finset.mem_image.2 ⟨⟨k, t⟩, hvis, rfl⟩), rfl⟩, ?_⟩
    obtain ⟨t0, ht0⟩ := exists_upd_xv (T := ⟨k, t⟩) hv hkw (c := b) (s := s) hb0
    refine ⟨t0, ?_⟩
    show Sat (reduct J) (conj (S.gamK k (rcfs S ⟨k, t⟩) v)
      (bodyW S Z sep k (rcfs S ⟨k, t⟩) (fun j => typ S.σL t j) v)) (upd (S.ysT ⟨k, t⟩ v) t0 s)
    set g := upd (S.ysT ⟨k, t⟩ v) t0 s with hg
    have hgb : ∀ {m : ℕ} (f : Fin m → Fin (k + 1)), g ∘ (xv S.w v ∘ f) = b ∘ f := fun f =>
      funext fun i => ht0 (f i)
    refine sat_conj.2 ⟨?_, sat_bodyW.2 ⟨fun q' hq' => ?_, fun j l hjl => ?_, fun j => ?_⟩⟩
    · show Sat (reduct J) (S.gamK k (rcfs S ⟨k, t⟩) v) g
      rw [show S.gamK k (rcfs S ⟨k, t⟩) v = rel hne.choose.1 (xv S.w v ∘ hne.choose.2) from
        dif_pos hne]
      show J (Sum.inl hne.choose.1) (g ∘ (xv S.w v ∘ hne.choose.2))
      rw [hgb]
      exact (mem_realTable.1 (mem_rcfs.1 hne.choose_spec).2).2
    · rw [hgb, mem_rcfs, mem_realTable]
      obtain ⟨⟨hq0, hsurj⟩, -⟩ := mem_recAt.1 hq'
      have hR : (Sum.inl q'.1 : (extV τ ℕ).Sym) ∈ S.σL :=
        hS.h0L (S.mem_σ0.2 ⟨q'.1, hq0, rfl⟩)
      exact ⟨fun h => ⟨hq', ⟨hR, Or.inr hsurj⟩, h⟩, fun h => h.2.2⟩
    · show g (xv S.w v j) ≠ g (xv S.w v l)
      rw [ht0, ht0]
      exact fun h => (ne_of_lt hjl) (hb h)
    · refine round_i hsep (xv_lt hv hkw j) hJ (hpi j) ?_
      show tp1 J S.σL (g (xv S.w v j)) = typ S.σL t j
      rw [ht0, ht, typ_realTable]

/-- **Falsity on the right** (proof of Corollary `int:cor:width`). -/
theorem leftSepW_false (hS : S.OK) {Z : Finset (Pair τ)} (hZ : Z ⊆ S.Z0) {sep : SepFam τ}
    (hsep : S.SepsOK.{u} Z sep) {p : Pair τ} (hd : S.leftDef Z p) {v : ℕ}
    (hv : v < S.w) {A : Type u} {J : (extV τ ℕ).Interp A} (hJ : S.nR.HoldsAll J) {s : ℕ → A}
    (hs : tp1 J S.σR (s v) = p.2) : ¬ Sat (reduct J) (leftSepW S Z sep p v) s := by
  show ¬ Sat (reduct J) (if h : S.leftDef Z p then
    disj (S.Hsep Z sep) (disjL v (((visW S h.choose p.1).image (keyW S)).toList.map
      fun κ => thetaW S Z sep κ v)) else eq v v) s
  rw [dif_pos hd, sat_disj]
  obtain ⟨hr, -, hfail⟩ := hd.choose_spec
  rintro (hH | hT)
  · exact round_iii_R hS hsep hJ s hH
  · rw [sat_disjL] at hT
    obtain ⟨φ, hφ, hsat⟩ := hT
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hφ
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hκ)
    obtain ⟨⟨hkw, hsub⟩, hadm, -, -, hT0, hw, hpi⟩ := mem_visW.1 hT
    have hk : T.1 + 1 ≤ S.w := hkw
    obtain ⟨t0, ht0⟩ := sat_ex.1 hsat
    change Sat (reduct J) (conj (S.gamK T.1 (rcfs S T) v)
      (bodyW S Z sep T.1 (rcfs S T) (fun j => typ S.σL T.2 j) v)) (upd (S.ysT T v) t0 s) at ht0
    set g := upd (S.ysT T v) t0 s with hg
    obtain ⟨-, hbody⟩ := sat_conj.1 ht0
    obtain ⟨hlits, hdist, hD⟩ := sat_bodyW.1 hbody
    let c : Fin (T.1 + 1) → A := fun j => g (xv S.w v j)
    have hc0 : c 0 = s v := by
      show g (xv S.w v 0) = s v
      rw [xv_zero hv, hg]
      exact upd_ysT_v (T := T) hv hk
    have hinj : Function.Injective c := by
      intro j l h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hdist j l hlt h
      · exact hdist l j hlt h.symm
    have hZj : ∀ j, (typ S.σL T.2 j, tp1 J S.σR (c j)) ∈ Z := fun j =>
      round_ii hS hsep (xv_lt hv hk j) hJ (hpi j) (hD j)
    set tR := realTable J S.σR c with htR
    set tL := T.2.filter (fun q => ¬ Unrec S q) ∪ tR.filter (fun q => Unrec S q) with htL
    have hagree : ∀ q ∈ grdSet S.nL (T.1 + 1), (q ∈ T.2 ↔ q ∈ tL) := by
      intro q hq
      have hu : ¬ Unrec S q := fun h => h.2.2 hq
      rw [htL, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      exact ⟨fun h => Or.inl ⟨h, hu⟩, fun h => h.elim (fun h => h.1) (fun h => absurd h.2 hu)⟩
    have hconst : ∀ q : Σ R : (extV τ ℕ).Sym, Fin ((extV τ ℕ).arity R) → Fin (T.1 + 1),
        (∃ j, q.2 = fun _ => j) → (q ∈ tL ↔ q ∈ T.2) := by
      intro q hq
      have hu : ¬ Unrec S q := fun h => h.2.1 hq
      rw [htL, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      exact ⟨fun h => h.elim (fun h => h.1) (fun h => absurd h.2 hu), fun h => Or.inl ⟨h, hu⟩⟩
    have htypL : ∀ j, typ S.σL tL j = typ S.σL T.2 j := fun j => by
      ext R
      rw [mem_typ, mem_typ, hconst _ ⟨j, rfl⟩]
    apply hfail
    refine ⟨T.1, tL, tR, ⟨?_, realTable_subset c, adm_congr hS.L.good hagree hadm,
      adm_realTable hS.R hJ hinj, fun q hq => ?_, fun j => ?_⟩, ?_, ?_,
      wit_congr hS.L.good hr hagree hw⟩
    · intro q hq
      rw [htL, Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hq
      rcases hq with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact hsub h1
      · exact mem_atoms.2 ⟨hS.h0L h2.1, (mem_atoms.1 (realTable_subset c h1)).2⟩
    · obtain ⟨R, f⟩ := q
      obtain ⟨R₀, hR₀, rfl⟩ := S.mem_σ0.1 hq
      by_cases hc : ∃ j, f = fun _ => j
      · obtain ⟨j, rfl⟩ := hc
        rw [hconst _ ⟨j, rfl⟩]
        have hag := S.Z0_agree (hZ (hZj j)) hq
        have e1 : (⟨Sum.inl R₀, fun _ => j⟩ : Σ R : (extV τ ℕ).Sym,
            Fin ((extV τ ℕ).arity R) → Fin (T.1 + 1)) ∈ T.2 ↔
            (Sum.inl R₀ : (extV τ ℕ).Sym) ∈ typ S.σL T.2 j := by
          rw [mem_typ]
          exact ⟨fun h => ⟨hS.h0L hq, h⟩, fun h => h.2⟩
        rw [e1, hag, mem_tp, htR, mem_realTable]
        exact ⟨fun h => ⟨⟨h.1, atomOK_const j⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      · by_cases hg' : (⟨Sum.inl R₀, f⟩ : Σ R : (extV τ ℕ).Sym,
            Fin ((extV τ ℕ).arity R) → Fin (T.1 + 1)) ∈ grdSet S.nL (T.1 + 1)
        · rw [← hagree _ hg']
          constructor
          · intro hmem
            have hsurj : Function.Surjective f := (mem_atoms.1 (hsub hmem)).2.resolve_left hc
            have hq0 : (⟨R₀, f⟩ : Σ R : τ.Sym, Fin (τ.arity R) → Fin (T.1 + 1)) ∈
                recAt S T.1 := mem_recAt.2 ⟨⟨hR₀, hsurj⟩, hg'⟩
            rw [htR, mem_realTable]
            exact ⟨⟨hS.h0R hq, Or.inr hsurj⟩, (hlits _ hq0).2 (mem_rcfs.2 ⟨hq0, hmem⟩)⟩
          · intro hmem
            rw [htR, mem_realTable] at hmem
            obtain ⟨⟨-, hok⟩, hJt⟩ := hmem
            have hsurj : Function.Surjective f := hok.resolve_left hc
            have hq0 : (⟨R₀, f⟩ : Σ R : τ.Sym, Fin (τ.arity R) → Fin (T.1 + 1)) ∈
                recAt S T.1 := mem_recAt.2 ⟨⟨hR₀, hsurj⟩, hg'⟩
            exact (mem_rcfs.1 ((hlits _ hq0).1 hJt)).2
        · have hu : Unrec S (⟨Sum.inl R₀, f⟩ : Σ R : (extV τ ℕ).Sym,
              Fin ((extV τ ℕ).arity R) → Fin (T.1 + 1)) := ⟨hq, hc, hg'⟩
          rw [htL, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          exact ⟨fun h => h.elim (fun h => absurd hu h.2) (fun h => h.1),
            fun h => Or.inr ⟨h, hu⟩⟩
    · rw [htypL, htR, typ_realTable]
      exact hZj j
    · rw [htypL]
      exact hT0
    · rw [htR, typ_realTable, hc0, hs]

/-- **Lemma `int:lem:pairsep` for the new separators**: `leftSepW` satisfies the contract of a
builder. -/
theorem leftSepW_ok : Builder.OK.{u} (leftSepW (τ := τ)) := by
  intro S hS Z hZ sep hsep p hp hd v hv
  refine ⟨?_, fun A J s hJ hs => leftSepW_true hS hZ hsep hp hd hv hJ hs,
    fun A J s hJ hs => leftSepW_false hS hZ hsep hd hv hJ hs⟩
  show Unary S.S0 v (if h : S.leftDef Z p then
    disj (S.Hsep Z sep) (disjL v (((visW S h.choose p.1).image (keyW S)).toList.map
      fun κ => thetaW S Z sep κ v)) else eq v v)
  rw [dif_pos hd]
  obtain ⟨h1, h2, h3⟩ := Hsep_ok hS hsep
  refine unary_disj (unary_of_sentence h1 h2 h3) (unary_disjL fun φ hφ => ?_)
  obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hφ
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hκ)
  obtain ⟨⟨hkw, -⟩, -, -, hne, -, -, hpi⟩ := mem_visW.1 hT
  exact thetaW_unary hsep (κ := keyW S T) hkw (Finset.filter_subset _ _) hne hpi hv

end Proofs

end UGF1

end OpenProblems
