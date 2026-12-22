import OpenProblems.UGF1.Width

/-!
# 005: the size bound for a bounded number of variables per guard

**Corollary `int:cor:width` of 005**, the size claim, for the construction of `Width.lean`
(`interpG leftSepW φ ψ`).

* `GuardWidth b φ`: every guard of `φ` has at most `b` distinct variables. The normal form keeps
  this bound (`nfOf_width`; the padding requirements have one variable), so the pool of variables
  has at most `max b 1` elements (`w_setupOf_le_width`): every witness table has at most `max b 1`
  positions.
* Every relational atom of a matrix of the normal form has at most `max b 1` distinct variables,
  since the matrices only use the variables of their guards. Hence on `k + 1 ≤ b + 1` positions
  there are at most `(number of matrix atoms) · (b + 1)^(b + 1)` grounded atoms (`card_grdSet_le`),
  a polynomial in the size of the input, whatever the arities. This bounds the number of recorded
  common atoms (`card_recAt_le_pow`) and hence the number of keys of the disjuncts `Θ`
  (`card_keysW_le`).
* `dag_interpW_le`: **Corollary `int:cor:width`**, the DAG-size bound: for UGF₁ sentences whose
  guards have at most `b` variables,
  `|interpG leftSepW φ ψ|_dag ≤ 2^(220 (b + 1)^(b + 1) (|φ| + |ψ| + 4)²)`.
* `width_interpolant`: the corollary for entailments: the construction gives a UGF₁ interpolant
  with this DAG-size bound. The test for `φ ⊨ ψ` is the one of Theorem `int:thm:cip`
  (`UGF.entails_iff`).

For fixed `b` the exponent is `O(n²)`, within the bound `2^(n^O(1))` of the corollary. The running
time is not formalized.
-/

universe u

namespace OpenProblems

open Dissertation UGF Fml Dissertation.UGF.Setup

open scoped Classical

namespace UGF1

/-! ### Guards with few variables -/

section Guards

variable {τ : Vocab} {V : Type} [DecidableEq V]

/-- Every guard of `φ` has at most `b` distinct variables. (In a guarded formula every quantifier
block has the form `∃ȳ(α ∧ ψ)`, with guard `α`.) -/
def GuardWidth (b : ℕ) (φ : Fml τ V) : Prop :=
  ∀ (ys : Finset V) (α ψ : Fml τ V), ex ys (conj α ψ) ∈ φ.sub → α.freeVars.card ≤ b

theorem GuardWidth.of_mem_sub {b : ℕ} {φ χ : Fml τ V} (h : GuardWidth b φ) (hχ : χ ∈ φ.sub) :
    GuardWidth b χ := fun ys α ψ h' => h ys α ψ (sub_trans hχ h')

theorem GuardWidth.neg {b : ℕ} {φ : Fml τ V} (h : GuardWidth b φ) : GuardWidth b (neg φ) := by
  intro ys α ψ hχ
  rcases hχ with h' | h'
  · cases h'
  · exact h ys α ψ h'

variable [Inhabited V]

theorem own_width (g : Fml τ V → Prop) (c : Option (Fml τ V)) {ys : Finset V} {α ψ : Fml τ V}
    {b : ℕ} (hα : α.freeVars.card ≤ b) :
    (∀ r ∈ (own g c ys α ψ).I, r.β.freeVars.card ≤ b) ∧
      (∀ r ∈ (own g c ys α ψ).J, r.γ.freeVars.card ≤ b) := by
  unfold own
  split_ifs <;> simp [ownIs, ownJs, ownI, ownJ, freeVars_lift, hα]

theorem reqs_width (g : Fml τ V → Prop) {b : ℕ} :
    ∀ (c : Option (Fml τ V)) (χ : Fml τ V), GuardWidth b χ →
      (∀ r ∈ (reqs g c χ).I, r.β.freeVars.card ≤ b) ∧
        (∀ r ∈ (reqs g c χ).J, r.γ.freeVars.card ≤ b)
  | _, rel _ _, _ => by simp [reqs, NF.empty]
  | _, eq _ _, _ => by simp [reqs, NF.empty]
  | c, neg χ, h => reqs_width g c χ (h.of_mem_sub (Set.mem_insert_of_mem _ (self_mem_sub χ)))
  | c, conj χ ψ, h => by
    obtain ⟨a1, a2⟩ := reqs_width g c χ
      (h.of_mem_sub (Set.mem_insert_of_mem _ (Or.inl (self_mem_sub χ))))
    obtain ⟨b1, b2⟩ := reqs_width g c ψ
      (h.of_mem_sub (Set.mem_insert_of_mem _ (Or.inr (self_mem_sub ψ))))
    simp only [reqs, NF.app, List.mem_append]
    exact ⟨fun r hr => hr.elim (a1 r) (b1 r), fun r hr => hr.elim (a2 r) (b2 r)⟩
  | c, ex ys (conj α ψ), h => by
    obtain ⟨a1, a2⟩ := own_width g c (ys := ys) (ψ := ψ) (h ys α ψ (self_mem_sub _))
    obtain ⟨b1, b2⟩ := reqs_width g (some α) ψ (h.of_mem_sub mem_sub_body.2)
    simp only [reqs, NF.app, List.mem_append]
    exact ⟨fun r hr => hr.elim (a1 r) (b1 r), fun r hr => hr.elim (a2 r) (b2 r)⟩
  | _, ex _ (rel _ _), _ => by simp [reqs, NF.empty]
  | _, ex _ (eq _ _), _ => by simp [reqs, NF.empty]
  | _, ex _ (neg _), _ => by simp [reqs, NF.empty]
  | _, ex _ (ex _ _), _ => by simp [reqs, NF.empty]

/-- **The normal form keeps the guard width** (proof of Corollary `int:cor:width`: the normal
form introduces only unary predicates). The padding requirements have one variable. -/
theorem nfOf_width (g : Fml τ V → Prop) {φ : Fml τ V} {b : ℕ} (h : GuardWidth b φ) :
    (∀ r ∈ (nfOf g φ).I, r.β.freeVars.card ≤ max b 1) ∧
      (∀ r ∈ (nfOf g φ).J, r.γ.freeVars.card ≤ max b 1) := by
  obtain ⟨a1, a2⟩ := reqs_width g none φ h
  have hpad : ((eq default default : Fml (extV τ V) V)).freeVars.card ≤ max b 1 := by
    show ({default, default} : Finset V).card ≤ max b 1
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton]
    exact le_max_right _ _
  simp only [nfOf, List.mem_cons, forall_eq_or_imp]
  exact ⟨⟨hpad, fun r hr => (a1 r hr).trans (le_max_left _ _)⟩,
    ⟨hpad, fun r hr => (a2 r hr).trans (le_max_left _ _)⟩⟩

end Guards

variable {τ : Vocab}

theorem wOfL_le_of {l : List (ExReq (extV τ ℕ) ℕ)} {B : ℕ} (hB : 1 ≤ B)
    (h : ∀ r ∈ l, r.β.freeVars.card ≤ B) : wOfL l ≤ B := by
  induction l with
  | nil => exact hB
  | cons r l ih =>
    exact max_le (h r (List.mem_cons_self ..)) (ih fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

/-- **At most `max b 1` positions.** -/
theorem w_setupOf_le_width {φ ψ : Fml τ ℕ} {b : ℕ} (hφ : GuardWidth b φ) (hψ : GuardWidth b ψ)
    (G G' : Finset (Fml τ ℕ)) : (setupOf φ ψ G G').w ≤ max b 1 := by
  rw [setupOf_w]
  exact max_le (wOfL_le_of (le_max_right _ _) (nfOf_width _ hφ).1)
    (wOfL_le_of (le_max_right _ _) (nfOf_width _ hψ.neg).1)

/-! ### Counting grounded atoms -/

section Count

variable {σ : Vocab} {V : Type} [DecidableEq V]

theorem card_nAtoms_le {n : NF σ V} {B : ℕ} (h : n.SizeLe B) : (nAtoms n).card ≤ n.len * B := by
  obtain ⟨-, hI, hJ⟩ := h
  have eI : (n.I.toFinset.biUnion fun r => qfAtoms (conj r.β r.ψ)).card ≤ n.I.length * B := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ B fun r hr => ?_).trans ?_
    · have h1 := hI r (List.mem_toFinset.1 hr)
      have h2 := card_qfAtoms_le (conj r.β r.ψ)
      rw [size_exReq] at h1
      simp only [size] at h2
      omega
    · rw [Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (List.toFinset_card_le _)
  have eJ : (n.J.toFinset.biUnion fun r => qfAtoms r.mat).card ≤ n.J.length * B := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ B fun r hr => ?_).trans ?_
    · have h1 := hJ r (List.mem_toFinset.1 hr)
      have h2 := card_qfAtoms_le r.mat
      have h3 : r.mat.size = r.κ.size + r.θ.size + r.γ.size + r.χ.size + 4 := by
        simp only [UnReq.mat, size]
        omega
      rw [size_unReq] at h1
      omega
    · rw [Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (List.toFinset_card_le _)
  unfold nAtoms NF.len
  refine (Finset.card_union_le _ _).trans ?_
  have e : (n.T.length + n.I.length + n.J.length) * B =
      n.T.length * B + n.I.length * B + n.J.length * B := by ring
  rw [e]
  omega

/-- The groundings of an atom with `d` distinct variables on `K` positions: at most `K ^ d`. -/
theorem card_grounds_le (a : Σ R : σ.Sym, Fin (σ.arity R) → V) (K : ℕ) :
    (grounds a K).card ≤ K ^ (Finset.univ.image a.2).card := by
  unfold grounds
  refine Finset.card_image_le.trans ?_
  let F : (↥(Finset.univ.image a.2) → Fin K) → (Fin (σ.arity a.1) → Fin K) :=
    fun h i => h ⟨a.2 i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  refine (Finset.card_le_card (t := Finset.univ.image F) ?_).trans
    (Finset.card_image_le.trans ?_)
  · intro g hg
    obtain ⟨s, rfl⟩ := (Finset.mem_filter.1 hg).2
    exact Finset.mem_image.2 ⟨fun x => s x.1, Finset.mem_univ _, rfl⟩
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

theorem card_grdSet_le (n : NF σ V) {K d : ℕ} (hK : 1 ≤ K)
    (hd : ∀ a ∈ nAtoms n, (Finset.univ.image a.2).card ≤ d) :
    (grdSet n K).card ≤ (nAtoms n).card * K ^ d := by
  unfold grdSet
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (K ^ d) fun a ha => ?_).trans (by rw [Nat.nsmul_eq_mul])
  exact (card_grounds_le a K).trans (Nat.pow_le_pow_right hK (hd a ha))

/-- The atoms of the matrices have their variables among those of their guards. -/
theorem nAtoms_width {n : NF σ V} {S' : Finset σ.Sym} (hn : NFok n S') {d : ℕ}
    (hI : ∀ r ∈ n.I, r.β.freeVars.card ≤ d) (hJ : ∀ r ∈ n.J, r.γ.freeVars.card ≤ d) :
    ∀ a ∈ nAtoms n, (Finset.univ.image a.2).card ≤ d := by
  intro a ha
  rcases mem_nAtoms ha with ⟨r, hr, har⟩ | ⟨r, hr, har⟩
  · exact (Finset.card_le_card ((image_subset_freeVars har).trans
      (ExReq.matOK (hn.good.2.1 r hr)).fv)).trans (hI r hr)
  · exact (Finset.card_le_card ((image_subset_freeVars har).trans
      (UnReq.matOK (hn.good.2.2 r hr) (hn.J1 r hr)).fv)).trans (hJ r hr)

end Count

section Keys

variable {S : Setup τ}

theorem card_recAt_le (S : Setup τ) (k : ℕ) :
    (recAt S k).card ≤ (grdSet S.nL (k + 1)).card := by
  refine Finset.card_le_card_of_injOn (fun q => (⟨Sum.inl q.1, q.2⟩ : Σ R : (extV τ ℕ).Sym,
    Fin ((extV τ ℕ).arity R) → Fin (k + 1))) (fun q hq => (mem_recAt.1 hq).2) ?_
  intro q₁ _ q₂ _ h
  obtain ⟨R, f⟩ := q₁
  obtain ⟨R', f'⟩ := q₂
  simp only [Sigma.mk.inj_iff, Sum.inl.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq] at h
  subst h
  rfl

/-- **Polynomially many recorded atoms**: with at most `M` matrix atoms, guards with at most `d`
variables and at most `d` positions, there are at most `M · d ^ d` recorded atoms. -/
theorem card_recAt_le_pow {σs : Finset (extV τ ℕ).Sym} (hn : NFok S.nL σs) {d M : ℕ}
    (hI : ∀ r ∈ S.nL.I, r.β.freeVars.card ≤ d) (hJ : ∀ r ∈ S.nL.J, r.γ.freeVars.card ≤ d)
    (hM : (nAtoms S.nL).card ≤ M) (hwd : S.w ≤ d) {k : ℕ} (hk : k < S.w) :
    (recAt S k).card ≤ M * d ^ d := by
  refine (card_recAt_le S k).trans ((card_grdSet_le S.nL (K := k + 1) (by omega)
    (nAtoms_width hn hI hJ)).trans ?_)
  exact Nat.mul_le_mul hM (Nat.pow_le_pow_left (by omega) d)

variable (S) in
/-- All keys `(k, c, π̄)` with `k < w`, `c` a set of recorded atoms and admissible 1-types. -/
noncomputable def keysW : Finset (Key τ) :=
  (Finset.range S.w).sigma fun k =>
    (recAt S k).powerset ×ˢ Fintype.piFinset fun _ : Fin (k + 1) => S.piL

theorem keyW_mem {r : ExReq (extV τ ℕ) ℕ} {π : Finset (extV τ ℕ).Sym} {T : LT τ}
    (hT : T ∈ visW S r π) : keyW S T ∈ keysW S := by
  obtain ⟨⟨hkw, -⟩, -, -, -, -, -, hpi⟩ := mem_visW.1 hT
  refine Finset.mem_sigma.2 ⟨Finset.mem_range.2 hkw, ?_⟩
  refine Finset.mem_product.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩
  exact Fintype.mem_piFinset.2 fun j => hpi j

theorem card_keysW_le {f : ℕ} (hf : ∀ k < S.w, (recAt S k).card ≤ f) :
    (keysW S).card ≤ S.w * (2 ^ f * (S.piL.card + 1) ^ S.w) := by
  unfold keysW
  rw [Finset.card_sigma]
  refine (Finset.sum_le_card_nsmul _ _ (2 ^ f * (S.piL.card + 1) ^ S.w) fun k hk => ?_).trans ?_
  · have hk' : k < S.w := Finset.mem_range.1 hk
    rw [Finset.card_product, Finset.card_powerset, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    refine Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (hf k hk')) ?_
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (by omega) hk')
  · rw [Nat.nsmul_eq_mul, Finset.card_range]

end Keys

/-! ### The cost of one round -/

section Cost

variable {S : Setup τ}

theorem cost_thetaW_le (A : Finset (Fml τ ℕ)) {Z : Finset (Pair τ)} {sep : SepFam τ} {B : ℕ}
    (hsep : ∀ π ∈ S.piL, ∀ π' ∈ S.piR, ∀ x < S.w, cost A (sep (π, π') x) ≤ B) {κ : Key τ}
    (hκ : κ ∈ keysW S) {v : ℕ} (hv : v < S.w) {a f : ℕ} (ha : S.aS ≤ a) (haw : S.w ≤ a)
    (hf : ∀ k < S.w, (recAt S k).card ≤ f) :
    cost A (thetaW S Z sep κ v) ≤
      2 * a + 8 + (f + a * a + a) * (a + 5 + (S.piR.card * (B + 1) + 3)) := by
  obtain ⟨k, c, ty⟩ := κ
  have hk : k < S.w := Finset.mem_range.1 (Finset.mem_sigma.1 hκ).1
  have hkw : k + 1 ≤ S.w := hk
  have hka : k + 1 ≤ a := by omega
  have hcty := Finset.mem_product.1 (Finset.mem_sigma.1 hκ).2
  have hc : c ⊆ recAt S k := Finset.mem_powerset.1 hcty.1
  have hty : ∀ j, ty j ∈ S.piL := fun j => Fintype.mem_piFinset.1 hcty.2 j
  set D := S.piR.card * (B + 1) + 3 with hD
  have hys : (S.ysK k v).card ≤ a := by
    unfold ysK
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hgam : cost A (S.gamK k c v) ≤ a + 3 := by
    refine (cost_le_size A _).trans ?_
    unfold gamK
    split_ifs with h
    · have := arity_le_aS (mem_recAt.1 (hc h.choose_spec)).1.1
      simp only [size]
      omega
    · simp [size]
  have hbody : cost A (bodyW S Z sep k c ty v) ≤ (f + a * a + a) * (a + 5 + D) + 3 := by
    unfold bodyW
    refine (cost_conjL_le A v _ (a + 4 + D) fun φ hφ => ?_).trans ?_
    · simp only [List.mem_append] at hφ
      rcases hφ with (hφ | hφ) | hφ
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hφ
        refine (cost_le_size A _).trans ?_
        have := arity_le_aS (mem_recAt.1 (Finset.mem_toList.1 hq)).1.1
        unfold litK
        split_ifs <;> simp only [size] <;> omega
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hφ
        refine (cost_le_size A _).trans ?_
        simp only [size]
        omega
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
        have := cost_Dsep_le A (Z := Z) (π := ty j) (x := xv S.w v j)
          (fun π' hπ' => hsep (ty j) (hty j) π' hπ' _ (xv_lt hv hkw j))
        omega
    · simp only [List.length_append, List.length_map, Finset.length_toList, Finset.card_univ,
        Fintype.card_fin]
      have h1 := hf k hk
      have h2 := card_dist_le (τ := τ) S.w v k
      have h3 : (k + 1) * (k + 1) ≤ a * a := Nat.mul_le_mul hka hka
      have h4 : (recAt S k).card + (dist S.w v k : List (Fml τ ℕ)).length + (k + 1) ≤
          f + a * a + a := by omega
      have := Nat.mul_le_mul_right (a + 4 + D + 1) h4
      nlinarith
  show cost A (ex (S.ysK k v) (conj (S.gamK k c v) (bodyW S Z sep k c ty v))) ≤ _
  have e1 := cost_ex_le A (S.ysK k v) (conj (S.gamK k c v) (bodyW S Z sep k c ty v))
  have e2 := cost_conj_le A (S.gamK k c v) (bodyW S Z sep k c ty v)
  omega

theorem cost_leftSepW_le (A : Finset (Fml τ ℕ)) (hw : 0 < S.w) {P K B a f : ℕ}
    (hP1 : S.piL.card ≤ P) (hP2 : S.piR.card ≤ P) (hK : (keysW S).card ≤ K)
    (ha : S.aS ≤ a) (haw : S.w ≤ a) (hf : ∀ k < S.w, (recAt S k).card ≤ f)
    {Z : Finset (Pair τ)} {sep : SepFam τ}
    (hsep : ∀ π ∈ S.piL, ∀ π' ∈ S.piR, ∀ x < S.w, cost A (sep (π, π') x) ≤ B)
    (p : Pair τ) {v : ℕ} (hv : v < S.w) :
    cost A (leftSepW S Z sep p v) ≤ LfB a f P K B := by
  show cost A (if h : S.leftDef Z p then
    disj (S.Hsep Z sep) (disjL v (((visW S h.choose p.1).image (keyW S)).toList.map
      fun κ => thetaW S Z sep κ v)) else eq v v) ≤ _
  unfold LfB
  split_ifs with hd
  · refine (cost_disj_le A _ _).trans ?_
    have hH := cost_Hsep_le A (Z := Z) (fun π hπ π' hπ' => hsep π hπ π' hπ' 0 hw)
    have hT : ∀ φ ∈ ((visW S hd.choose p.1).image (keyW S)).toList.map
        (fun κ => thetaW S Z sep κ v),
        cost A φ ≤ 2 * a + 8 + (f + a * a + a) * (a + 5 + (P * (B + 1) + 3)) := by
      intro φ hφ
      obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hφ
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hκ)
      refine (cost_thetaW_le A hsep (keyW_mem hT) hv ha haw hf).trans ?_
      gcongr
    have hL := cost_disjL_le A v _ _ hT
    rw [List.length_map, Finset.length_toList] at hL
    have hc : ((visW S hd.choose p.1).image (keyW S)).card ≤ (keysW S).card :=
      Finset.card_le_card fun κ hκ => by
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hκ
        exact keyW_mem hT
    have e1 : S.piL.card * (S.piR.card * (B + 1) + 3 + 13) + 10 ≤
        P * (P * (B + 1) + 3 + 13) + 10 := by gcongr
    have e2 := Nat.mul_le_mul_right (2 * a + 8 + (f + a * a + a) *
      (a + 5 + (P * (B + 1) + 3)) + 4) (hc.trans hK)
    omega
  · exact (cost_le_size A _).trans (by simp [size])

/-- **One round adds a singly exponential top part.** -/
theorem cost_sepAtW_succ_le (hw : 0 < S.w) (i : ℕ) {p : Pair τ} (hp : p ∈ S.pairs) {v : ℕ}
    (hv : v < S.w) {a f : ℕ} (ha : S.aS ≤ a) (haw : S.w ≤ a)
    (hf : ∀ k < S.w, (recAt S k).card ≤ f) (hf' : ∀ k < S.w, (recAt S.swap k).card ≤ f) :
    cost (nodesG leftSepW S i) (sepAtG leftSepW S (i + 1) p v) ≤
      LfB a f (S.piL.card + S.piR.card) ((keysW S).card + (keysW S.swap).card) 1 + 1 := by
  have hsep : ∀ π ∈ S.piL, ∀ π' ∈ S.piR, ∀ x < S.w,
      cost (nodesG leftSepW S i) (sepAtG leftSepW S i (π, π') x) ≤ 1 :=
    fun π hπ π' hπ' x hx => by
      rw [cost_eq_zero (sepAtG_mem_nodesG (mem_pairs hπ hπ') hx i)]
      omega
  by_cases h1 : p ∈ S.Zr i
  · by_cases h2 : S.leftDef (S.Zr i) p
    · rw [sepAtG_succ_of_left h1 h2]
      have := cost_leftSepW_le (nodesG leftSepW S i) hw (P := S.piL.card + S.piR.card)
        (K := (keysW S).card + (keysW S.swap).card) (by omega) (by omega) (by omega) ha haw hf
        (Z := S.Zr i) (sep := sepAtG leftSepW S i) hsep p hv
      omega
    · rw [sepAtG_succ_of_right h1 h2]
      have hsep' : ∀ π ∈ S.swap.piL, ∀ π' ∈ S.swap.piR, ∀ x < S.swap.w,
          cost (nodesG leftSepW S i)
            ((fun (q : Pair τ) (x : ℕ) => neg (sepAtG leftSepW S i q.swap x)) (π, π') x) ≤ 1 := by
        intro π hπ π' hπ' x hx
        show cost (nodesG leftSepW S i) (neg (sepAtG leftSepW S i (π', π) x)) ≤ 1
        refine (cost_neg_le _ _).trans ?_
        rw [cost_eq_zero (sepAtG_mem_nodesG (mem_pairs (S := S) hπ' hπ) hx i)]
      have := cost_leftSepW_le (S := S.swap) (nodesG leftSepW S i) hw
        (P := S.piL.card + S.piR.card) (K := (keysW S).card + (keysW S.swap).card)
        (show S.piR.card ≤ _ by omega) (show S.piL.card ≤ _ by omega)
        (show (keysW S.swap).card ≤ _ by omega) ha haw hf'
        (Z := swapZ (S.Zr i)) (sep := fun (q : Pair τ) (x : ℕ) => neg (sepAtG leftSepW S i q.swap x))
        hsep' p.swap hv
      exact (cost_neg_le _ _).trans (by omega)
  · rw [sepAtG_succ_of_not_mem h1, cost_eq_zero (sepAtG_mem_nodesG hp hv i)]
    omega

/-- **The DAG recurrence** for the new separators. -/
theorem dagS_nodesW_le (hw : 0 < S.w) {a f : ℕ} (ha : S.aS ≤ a) (haw : S.w ≤ a)
    (hf : ∀ k < S.w, (recAt S k).card ≤ f) (hf' : ∀ k < S.w, (recAt S.swap k).card ≤ f)
    (i : ℕ) :
    dagS (nodesG leftSepW S i) ≤ (i + 1) * (S.pairs.card * S.w *
      (LfB a f (S.piL.card + S.piR.card) ((keysW S).card + (keysW S.swap).card) 1 + a + 6)) := by
  refine dagS_nodesG_le ?_ (fun i => ?_) i
  · refine dagS_nodesG_zero_le.trans ?_
    exact Nat.mul_le_mul_left _ (by omega)
  · have h := dagS_nodesG_succ_le (L := leftSepW) (S := S) i subClosed_empty (Dx := 0)
      (by rw [dagS_empty])
      (C := LfB a f (S.piL.card + S.piR.card) ((keysW S).card + (keysW S.swap).card) 1 + 1)
      (fun p hp v hv => by
        rw [Finset.union_empty]
        exact cost_sepAtW_succ_le hw i hp hv ha haw hf hf')
    have := Nat.mul_le_mul_left (S.pairs.card * S.w)
      (show LfB a f (S.piL.card + S.piR.card) ((keysW S).card + (keysW S.swap).card) 1 + 1 ≤
        LfB a f (S.piL.card + S.piR.card) ((keysW S).card + (keysW S.swap).card) 1 + a + 6 by
        omega)
    omega

end Cost

/-! ### The arithmetic -/

/-- The bounds for one setup whose parameters are bounded in terms of `m` and `β`. -/
theorem dag_boundsW (S : Setup τ) {m β : ℕ} (hm : 4 ≤ m) (hβ : 1 ≤ β) (hw : 0 < S.w)
    (hwβ : S.w ≤ β) (ha : S.aS ≤ m) (hL : S.σL.card ≤ sigB m) (hR : S.σR.card ≤ sigB m)
    (hf : ∀ k < S.w, (recAt S k).card ≤ 16 * (β ^ β * m ^ 2))
    (hf' : ∀ k < S.w, (recAt S.swap k).card ≤ 16 * (β ^ β * m ^ 2)) :
    dagS (nodesG leftSepW S S.Z0.card) ≤ 2 ^ (210 * (β ^ β * m ^ 2)) ∧
      cost (nodesG leftSepW S S.Z0.card) (propSepG leftSepW S) ≤
        2 ^ (33 * (β ^ β * m ^ 2)) := by
  obtain ⟨X, hX⟩ : ∃ X, X = β ^ β * m ^ 2 := ⟨_, rfl⟩
  rw [← hX]
  rw [← hX] at hf hf'
  have hββ : 1 ≤ β ^ β := Nat.one_le_pow _ _ hβ
  have hβ1 : β ≤ β ^ β := by
    calc β = β ^ 1 := (pow_one β).symm
      _ ≤ β ^ β := Nat.pow_le_pow_right hβ hβ
  have hm2 : 16 ≤ m ^ 2 := by nlinarith
  have hmm : m ≤ m ^ 2 := by nlinarith
  have hX1 : m ^ 2 ≤ X := by rw [hX]; nlinarith
  have hX2 : β * m ^ 2 ≤ X := by rw [hX]; exact Nat.mul_le_mul_right _ hβ1
  have hXβ : β ≤ X := by nlinarith
  have hpL : S.piL.card ≤ 2 ^ (16 * m ^ 2) :=
    (card_piOf_le S.σL S.nL).trans (Nat.pow_le_pow_right (by omega) hL)
  have hpR : S.piR.card ≤ 2 ^ (16 * m ^ 2) :=
    (card_piOf_le S.σR S.nR).trans (Nat.pow_le_pow_right (by omega) hR)
  have hKb : ∀ {S' : Setup τ}, S'.w ≤ β → S'.piL.card ≤ 2 ^ (16 * m ^ 2) →
      (∀ k < S'.w, (recAt S' k).card ≤ 16 * X) → (keysW S').card ≤ 2 ^ (34 * X) := by
    intro S' hw' hp' hf''
    refine (card_keysW_le hf'').trans ?_
    have k1 : S'.w ≤ 2 ^ X := le_two_pow_of_le (by omega)
    have k3 : (S'.piL.card + 1) ^ S'.w ≤ 2 ^ (17 * X) := by
      have k4 : S'.piL.card + 1 ≤ 2 ^ (17 * m ^ 2) := by
        have : 2 ^ (16 * m ^ 2) + 1 ≤ 2 ^ (16 * m ^ 2 + 1) := by
          rw [pow_succ 2 (16 * m ^ 2)]
          have := @Nat.one_le_two_pow (16 * m ^ 2)
          omega
        exact (Nat.add_le_add_right hp' 1).trans (this.trans (two_pow_le_two_pow (by omega)))
      have k5 : m ^ 2 * S'.w ≤ m ^ 2 * β := Nat.mul_le_mul_left _ hw'
      calc (S'.piL.card + 1) ^ S'.w ≤ (2 ^ (17 * m ^ 2)) ^ S'.w := Nat.pow_le_pow_left k4 _
        _ = 2 ^ (17 * m ^ 2 * S'.w) := (pow_mul 2 _ _).symm
        _ ≤ 2 ^ (17 * X) := two_pow_le_two_pow (by nlinarith)
    exact two_pow_mul_two_pow_le k1 (two_pow_mul_two_pow_le (le_refl (2 ^ (16 * X))) k3 le_rfl)
      (by omega)
  have hkL : (keysW S).card ≤ 2 ^ (34 * X) := hKb hwβ hpL hf
  have hkR : (keysW S.swap).card ≤ 2 ^ (34 * X) := hKb (S' := S.swap) hwβ hpR hf'
  obtain ⟨a, ha'⟩ : ∃ a, a = m + β := ⟨_, rfl⟩
  have hQa : a ≤ 2 ^ (35 * X) :=
    le_two_pow_mono (le_two_pow_of_le (show a ≤ 2 * X by omega)) (by omega)
  have hQf : 16 * X ≤ 2 ^ (35 * X) :=
    le_two_pow_mono (le_two_pow_of_le (le_refl (16 * X))) (by omega)
  have hQP : S.piL.card + S.piR.card ≤ 2 ^ (35 * X) :=
    add_le_two_pow (le_two_pow_mono hpL (show 16 * m ^ 2 ≤ 34 * X by omega))
      (le_two_pow_mono hpR (show 16 * m ^ 2 ≤ 34 * X by omega)) (by omega)
  have hQK : (keysW S).card + (keysW S.swap).card ≤ 2 ^ (35 * X) :=
    add_le_two_pow hkL hkR (by omega)
  have hF := FB_le (B := 0) hQa hQf hQP hQK Nat.one_le_two_pow
  simp only [FB, Nat.zero_add, Nat.mul_one] at hF
  have hF' : LfB a (16 * X) (S.piL.card + S.piR.card) ((keysW S).card + (keysW S.swap).card) 1 +
      a + 6 ≤ 2 ^ (140 * X + 8) := by
    have e1 : (2 ^ (35 * X)) ^ 4 = 2 ^ (140 * X) := by
      rw [← pow_mul]
      congr 1
      ring
    have e2 : 2 ^ (140 * X + 8) = 2 ^ (140 * X) * 256 := by
      rw [pow_add]
      norm_num
    rw [e1] at hF
    have : a + 5 ≤ 2 ^ (140 * X) :=
      le_two_pow_mono (le_two_pow_of_le (show a + 5 ≤ 4 * X by omega)) (by omega)
    rw [e2]
    omega
  have hpairs : S.pairs.card ≤ 2 ^ (32 * X) := by
    show (S.piL ×ˢ S.piR).card ≤ _
    rw [Finset.card_product]
    exact two_pow_mul_two_pow_le hpL hpR (by omega)
  have hZ : S.Z0.card + 1 ≤ 2 ^ (32 * X + 1) := by
    have h1 := two_pow_mul_two_pow_le hpL hpR (show 16 * m ^ 2 + 16 * m ^ 2 ≤ 32 * X by omega)
    have h2 := card_Z0_le (S := S)
    have h3 : 2 ^ (32 * X + 1) = 2 ^ (32 * X) * 2 := pow_succ _ _
    have h4 : 1 ≤ 2 ^ (32 * X) := Nat.one_le_two_pow
    omega
  have hww : S.w ≤ 2 ^ X := le_two_pow_of_le (by omega)
  refine ⟨(dagS_nodesW_le hw (show S.aS ≤ a by omega) (show S.w ≤ a by omega) hf hf'
    S.Z0.card).trans ?_, ?_⟩
  · have t1 := two_pow_mul_two_pow_le hpairs hww le_rfl
    have t2 := two_pow_mul_two_pow_le t1 hF' le_rfl
    have t3 := two_pow_mul_two_pow_le hZ t2 le_rfl
    exact t3.trans (two_pow_le_two_pow (by omega))
  · refine (cost_propSepG_le hw (P := 2 ^ (16 * m ^ 2)) hpL hpR).trans ?_
    have u1 : 2 ^ (16 * m ^ 2) * 2 + 7 ≤ 2 ^ (16 * m ^ 2 + 2) := by
      have e : 2 ^ (16 * m ^ 2 + 2) = 2 ^ (16 * m ^ 2) * 4 := by
        rw [pow_add]
        norm_num
      have : 2 ^ 3 ≤ 2 ^ (16 * m ^ 2) := two_pow_le_two_pow (by omega)
      have h8 : (2 : ℕ) ^ 3 = 8 := by norm_num
      rw [e]
      omega
    have u2 := two_pow_mul_two_pow_le (le_refl (2 ^ (16 * m ^ 2))) u1 le_rfl
    have u3 : 11 ≤ 2 ^ (16 * m ^ 2 + (16 * m ^ 2 + 2)) :=
      le_two_pow_mono (show 11 ≤ 2 ^ 4 by norm_num) (by omega)
    exact (add_le_two_pow u2 u3 le_rfl).trans (two_pow_le_two_pow (by omega))

/-! ### Corollary `int:cor:width` -/

section Main

variable {φ ψ : Fml τ ℕ}

theorem card_nAtoms_setupOf_le (G G' : Finset (Fml τ ℕ)) :
    (nAtoms (setupOf φ ψ G G').nL).card ≤ sigB (φ.size + ψ.size + 4) ∧
      (nAtoms (setupOf φ ψ G G').nR).card ≤ sigB (φ.size + ψ.size + 4) := by
  rw [setupOf_nL, setupOf_nR]
  obtain ⟨h1, h2⟩ := nfOf_sizeLe (gOf G) (φ := φ) (M := φ.size + ψ.size + 1) (by omega)
  obtain ⟨h1', h2'⟩ := nfOf_sizeLe (gOf G') (φ := neg ψ) (M := φ.size + ψ.size + 1)
    (by simp only [size]; omega)
  have hs := sig_le (φ.size + ψ.size)
  have h6 : (nfOf (gOf G) φ).len * (8 * (φ.size + ψ.size + 1) + 24) ≤
      (2 * (φ.size + ψ.size) + 5) * (8 * (φ.size + ψ.size) + 32) := by
    have : (nfOf (gOf G) φ).len ≤ 2 * (φ.size + ψ.size) + 5 := by omega
    nlinarith
  have h6' : (nfOf (gOf G') (neg ψ)).len * (8 * (φ.size + ψ.size + 1) + 24) ≤
      (2 * (φ.size + ψ.size) + 5) * (8 * (φ.size + ψ.size) + 32) := by
    have : (nfOf (gOf G') (neg ψ)).len ≤ 2 * (φ.size + ψ.size) + 5 := by
      simp only [size] at h2'
      omega
    nlinarith
  exact ⟨((card_nAtoms_le h1).trans h6).trans (by omega),
    ((card_nAtoms_le h1').trans h6').trans (by omega)⟩

variable (hτ : ∀ R, 0 < τ.arity R) (hφ : φ.IsUGF1) (hφs : φ.IsSentence) (hψ : ψ.IsUGF1)
  (hψs : ψ.IsSentence)

include hτ hφ hφs hψ hψs

/-- The parameters of the setups for guards with at most `b` variables. -/
theorem recAt_setupOf_le {b : ℕ} (hbφ : GuardWidth b φ) (hbψ : GuardWidth b ψ)
    (G G' : Finset (Fml τ ℕ)) :
    (∀ k < (setupOf φ ψ G G').w, (recAt (setupOf φ ψ G G') k).card ≤
      16 * ((b + 1) ^ (b + 1) * (φ.size + ψ.size + 4) ^ 2)) ∧
    (∀ k < (setupOf φ ψ G G').w, (recAt (setupOf φ ψ G G').swap k).card ≤
      16 * ((b + 1) ^ (b + 1) * (φ.size + ψ.size + 4) ^ 2)) := by
  have hS := setupOf_ok hτ hφ hφs hψ hψs G G'
  have hwL := nfOf_width (gOf G) hbφ
  have hwR := nfOf_width (gOf G') hbψ.neg
  have hw := w_setupOf_le_width hbφ hbψ G G'
  have hmb : max b 1 ≤ b + 1 := max_le (by omega) (by omega)
  obtain ⟨hAL, hAR⟩ := card_nAtoms_setupOf_le (φ := φ) (ψ := ψ) G G'
  have e : sigB (φ.size + ψ.size + 4) * (b + 1) ^ (b + 1) =
      16 * ((b + 1) ^ (b + 1) * (φ.size + ψ.size + 4) ^ 2) := by
    unfold sigB
    ring
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · refine (card_recAt_le_pow hS.L (d := b + 1) (fun r hr => ?_) (fun r hr => ?_) hAL
      (hw.trans hmb) hk).trans (le_of_eq e)
    · rw [setupOf_nL] at hr
      exact (hwL.1 r hr).trans hmb
    · rw [setupOf_nL] at hr
      exact (hwL.2 r hr).trans hmb
  · refine (card_recAt_le_pow (S := (setupOf φ ψ G G').swap) hS.R (d := b + 1)
      (fun r hr => ?_) (fun r hr => ?_) hAR (hw.trans hmb) hk).trans (le_of_eq e)
    · change r ∈ (setupOf φ ψ G G').nR.I at hr
      rw [setupOf_nR] at hr
      exact (hwR.1 r hr).trans hmb
    · change r ∈ (setupOf φ ψ G G').nR.J at hr
      rw [setupOf_nR] at hr
      exact (hwR.2 r hr).trans hmb

/-- **Corollary `int:cor:width`, the DAG-size bound.** For UGF₁ sentences `φ, ψ` in which every
guard has at most `b` distinct variables, the DAG-size of `interpG leftSepW φ ψ` is at most
`2 ^ (220 (b + 1)^(b + 1) (|φ| + |ψ| + 4)²)`. No bound on the arities is assumed. -/
theorem dag_interpW_le {b : ℕ} (hbφ : GuardWidth b φ) (hbψ : GuardWidth b ψ) :
    (interpG leftSepW φ ψ).dag ≤
      2 ^ (220 * ((b + 1) ^ (b + 1) * (φ.size + ψ.size + 4) ^ 2)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = φ.size + ψ.size + 4 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (b + 1) ^ (b + 1) * m ^ 2 := ⟨_, rfl⟩
  rw [← hm, ← hX]
  have hb : ∀ G G', dagS (nodesG leftSepW (setupOf φ ψ G G') (setupOf φ ψ G G').Z0.card) ≤
      2 ^ (210 * X) ∧ cost (nodesG leftSepW (setupOf φ ψ G G') (setupOf φ ψ G G').Z0.card)
        (propSepG leftSepW (setupOf φ ψ G G')) ≤ 2 ^ (33 * X) := by
    intro G G'
    obtain ⟨hf, hf'⟩ := recAt_setupOf_le hτ hφ hφs hψ hψs hbφ hbψ G G'
    have hmb : max b 1 ≤ b + 1 := max_le (by omega) (by omega)
    rw [← hm] at hf hf'
    rw [hX]
    exact dag_boundsW _ (by omega) (by omega) (w_setupOf_pos G G')
      ((w_setupOf_le_width hbφ hbψ G G').trans hmb) ((aS_setupOf_le G G').trans (by omega))
      (by rw [hm]; exact card_σL_le G G') (by rw [hm]; exact card_σR_le G G') hf hf'
  have hd := dag_interpG_le (L := leftSepW) (φ := φ) (ψ := ψ) _ _ (fun G G' => (hb G G').1)
    (fun G G' => (hb G G').2)
  refine hd.trans ?_
  have hρρ : 1 ≤ (b + 1) ^ (b + 1) := Nat.one_le_pow _ _ (by omega)
  have hX1 : m ^ 2 ≤ X := by rw [hX]; nlinarith
  have hm2 : 16 ≤ m ^ 2 := by nlinarith
  have hmm : m ≤ m ^ 2 := by nlinarith
  have r1 : (runs φ).card ≤ 2 ^ X := (card_runs_le φ).trans (two_pow_le_two_pow (by omega))
  have r2 : (runs (neg ψ)).card ≤ 2 ^ X :=
    (card_runs_le (neg ψ)).trans (two_pow_le_two_pow (by simp only [size]; omega))
  have hC1 : 2 ^ (33 * X) + 1 ≤ 2 ^ (33 * X + 1) :=
    add_le_two_pow le_rfl Nat.one_le_two_pow le_rfl
  have b1 : (runs (neg ψ)).card * (2 ^ (33 * X) + 1) ≤ 2 ^ (34 * X + 1) :=
    two_pow_mul_two_pow_le r2 hC1 (by omega)
  have b2 : (runs (neg ψ)).card * (2 ^ (33 * X) + 1) + 9 + 4 ≤ 2 ^ (34 * X + 2) := by
    have h13 : 13 ≤ 2 ^ (34 * X + 1) := le_two_pow_mono (show 13 ≤ 2 ^ 4 by norm_num) (by omega)
    have e : 2 ^ (34 * X + 2) = 2 ^ (34 * X + 1) * 2 := pow_succ _ _
    omega
  have b3 : (runs φ).card * ((runs (neg ψ)).card * (2 ^ (33 * X) + 1) + 9 + 4) ≤
      2 ^ (35 * X + 2) := two_pow_mul_two_pow_le r1 b2 (by omega)
  have b4 : (runs φ).card * ((runs (neg ψ)).card * (2 ^ (33 * X) + 1) + 9 + 4) + 10 ≤
      2 ^ (212 * X) :=
    add_le_two_pow b3 (le_two_pow_mono (show 10 ≤ 2 ^ 4 by norm_num) (by omega)) (by omega)
  have a1 : (runs φ).card * (runs (neg ψ)).card * 2 ^ (210 * X) ≤ 2 ^ (212 * X) :=
    two_pow_mul_two_pow_le (two_pow_mul_two_pow_le r1 r2 le_rfl) le_rfl (by omega)
  have c1 := add_le_two_pow a1 b4 le_rfl
  calc _ ≤ 2 * 2 ^ (212 * X + 1) := Nat.mul_le_mul_left 2 c1
    _ = 2 ^ (212 * X + 2) := by rw [pow_succ 2 (212 * X + 1)]; ring
    _ ≤ 2 ^ (220 * X) := two_pow_le_two_pow (by omega)

/-- **005, Corollary `int:cor:width`.** Let `φ ⊨ ψ` be an entailment between UGF₁ sentences in
which every guard has at most `b` distinct variables. Then `interpG leftSepW φ ψ` is a UGF₁
interpolant (a sentence over the common symbols, entailed by `φ` and entailing `ψ`) of DAG-size
at most `2 ^ (220 (b + 1)^(b + 1) (|φ| + |ψ| + 4)²)`. The arities are not bounded. -/
theorem width_interpolant {b : ℕ} (hbφ : GuardWidth b φ) (hbψ : GuardWidth b ψ)
    (h : Entails.{u} φ ψ) :
    (interpG leftSepW φ ψ).IsUGF1 ∧ (interpG leftSepW φ ψ).IsSentence ∧
      (interpG leftSepW φ ψ).syms ⊆ φ.syms ∩ ψ.syms ∧
      Entails.{u} φ (interpG leftSepW φ ψ) ∧ Entails.{u} (interpG leftSepW φ ψ) ψ ∧
      (interpG leftSepW φ ψ).dag ≤
        2 ^ (220 * ((b + 1) ^ (b + 1) * (φ.size + ψ.size + 4) ^ 2)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := interpG_ok hτ hφ hφs hψ hψs leftSepW_ok.{u} h
  exact ⟨h1, h2, h3, h4, h5, dag_interpW_le hτ hφ hφs hψ hψs hbφ hbψ⟩

end Main

end UGF1

end OpenProblems
