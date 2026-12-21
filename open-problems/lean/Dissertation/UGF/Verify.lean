import Dissertation.UGF.SmallModel

/-!
# Verification of the normal form in the finite model (manuscript 004, §"Verification")

* `model_t`: the one-type requirements `∃z λ(z)` hold, because every realized type is the type
  of a block center.
* `model_ex`: the existential requirements hold. A true guard lifts exactly onto the support of a
  node `U`. The matching instance at `U` was processed in the template, and its child carries a
  witness. The witness is copied back along the same block.
* `model_un`: the universal requirements hold. The inner guard lifts onto a node `U`. The true
  outer guard (exact variables `x̄`) lies in the same block. All three premises therefore hold in
  `A` at the image assignment, the conclusion holds in `A`, and it transfers back.
* `exists_small_model_nf`: assembly, with the bound `|Dom| ≤ 2^{|S|} · M(2^{|S|} · w · w · K^w)`.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace UGF

open Fml

open scoped Classical

variable {τ : Vocab} {V : Type} [DecidableEq V] {A : Type u}

theorem upd_upd_self {B : Type u} {xs ys : Finset V} (f s : V → B) {v : V} (hv : v ∈ xs ∪ ys) :
    upd ys f (upd xs f s) v = f v := by
  by_cases hy : v ∈ ys
  · simp [hy]
  · have hx : v ∈ xs := (Finset.mem_union.1 hv).resolve_right hy
    simp [hy, hx]

theorem TReq.syms_toFml (t : TReq τ V) : t.toFml.syms = t.lam.syms ∪ t.lam.syms := rfl

theorem ExReq.syms_toFml (r : ExReq τ V) :
    r.toFml.syms = r.α.syms ∪ (r.β.syms ∪ r.ψ.syms) := rfl

theorem UnReq.syms_toFml (r : UnReq τ V) :
    r.toFml.syms = r.κ.syms ∪ (r.θ.syms ∪ (r.γ.syms ∪ r.χ.syms)) := rfl

/-- The symbols of a formula, as a finite set. -/
noncomputable def Fml.symset : Fml τ V → Finset τ.Sym
  | rel R _ => {R}
  | eq _ _ => ∅
  | neg φ => φ.symset
  | conj φ ψ => φ.symset ∪ ψ.symset
  | ex _ φ => φ.symset

theorem Fml.syms_eq_symset (φ : Fml τ V) : φ.syms = ↑φ.symset := by
  induction φ with
  | rel R xs => simp [syms, symset]
  | eq x y => simp [syms, symset]
  | neg φ ih => simpa [syms, symset] using ih
  | conj φ ψ ih₁ ih₂ => simp [syms, symset, ih₁, ih₂]
  | ex ys φ ih => simpa [syms, symset] using ih

theorem Fml.card_symset_le (φ : Fml τ V) : φ.symset.card ≤ φ.size := by
  induction φ with
  | rel R xs => simp [symset, size]
  | eq x y => simp [symset, size]
  | neg φ ih => simp only [symset, size]; omega
  | conj φ ψ ih₁ ih₂ =>
    simp only [symset, size]
    have := Finset.card_union_le φ.symset ψ.symset
    omega
  | ex ys φ ih => simp only [symset, size]; omega

variable {n : NF τ V} {I : τ.Interp A} {S : Finset τ.Sym}

/-- A witness exists in `A` for every instance whose guard holds. -/
theorem wit_exists {r : ExReq τ V} (hαx : r.α.freeVars = r.xs)
    (hfv : (conj r.β r.ψ).freeVars ⊆ r.xs ∪ r.ys) {s₀ : V → A} (hA : Sat I r.toFml s₀) {c : A}
    {U : List A} {g : {x // x ∈ r.xs} → {a // a ∈ U.toFinset}} (hg : Sat I r.α (extend c g)) :
    ∃ t : V → A, Sat I (conj r.β r.ψ) (upd r.ys t (extend c g)) := by
  rw [ExReq.toFml, sat_gall] at hA
  have h1 : Sat I r.α (upd r.xs (extend c g) s₀) :=
    (sat_congr _ fun v hv => by rw [hαx] at hv; exact upd_of_mem hv).2 hg
  obtain ⟨t', ht'⟩ := sat_ex.1 (hA _ h1)
  refine ⟨t', (sat_congr _ fun v hv => ?_).1 ht'⟩
  by_cases hy : v ∈ r.ys
  · simp [upd_of_mem hy]
  · have hx : v ∈ r.xs := (Finset.mem_union.1 (hfv hv)).resolve_right hy
    simp [upd_of_not_mem hy, upd_of_mem hx]

/-- The one-type requirements hold in the model. -/
theorem model_t (hτ : ∀ R, 0 < τ.arity R) (hs : n.Strong) (hm : NFMatrices n) {t : TReq τ V}
    (ht : t ∈ n.T) (hS : t.toFml.syms ⊆ ↑S) {s₀ : V → A} (hA : Sat I t.toFml s₀)
    (s : V → Dom n I S) : Sat (model n I S) t.toFml s := by
  obtain ⟨-, hz⟩ := hs.T t ht
  obtain ⟨hlq, hlu⟩ := hm.T t ht
  have hSl : t.lam.syms ⊆ ↑S := fun R hR => hS (by rw [TReq.syms_toFml]; exact Or.inl hR)
  rw [TReq.toFml, sat_ex] at hA
  obtain ⟨t', ht'⟩ := hA
  rw [sat_conj] at ht'
  have hlamA : Sat I t.lam (fun _ => upd {t.z} t' s₀ t.z) := by
    refine (sat_congr _ fun v hv => ?_).1 ht'.1
    rw [hz, Finset.mem_singleton] at hv
    rw [hv]
  have hc : tp I S (upd {t.z} t' s₀ t.z) =
      tp I S (center I S (rtp I S (upd {t.z} t' s₀ t.z))) :=
    (tp_center I S (rtp I S (upd {t.z} t' s₀ t.z))).symm
  have e1 := (sat_iff_of_similar (similar_tp hc {t.z}) hlq hlu hSl).1 hlamA
  have hsim := similar_lift (n := n) hτ (0 : ZMod (modulus (numL n I S)))
    (s' := fun _ => [center I S (rtp I S (upd {t.z} t' s₀ t.z))]) (X := {t.z})
    (fun _ _ => root_mem_verts _ _ _) (Or.inl fun _ _ _ _ => rfl)
  have e2 := (sat_iff_of_similar hsim hlq hlu hSl).1 e1
  rw [TReq.toFml, sat_ex]
  refine ⟨fun _ => (rtp I S (upd {t.z} t' s₀ t.z), 0), ?_⟩
  have e3 : Sat (model n I S) t.lam
      (upd {t.z} (fun _ => (rtp I S (upd {t.z} t' s₀ t.z), 0)) s) := by
    refine (sat_congr _ fun v hv => ?_).1 e2
    rw [hz, Finset.mem_singleton] at hv
    subst hv
    simp only [upd_of_mem (Finset.mem_singleton_self _)]
    exact blk_root _ 0
  exact ⟨e3, e3⟩

/-- The existential requirements hold in the model. -/
theorem model_ex (hτ : ∀ R, 0 < τ.arity R) (hs : n.Strong) (hm : NFMatrices n) {r : ExReq τ V}
    (hr : r ∈ n.I) (hS : r.toFml.syms ⊆ ↑S) {s₀ : V → A} (hA : Sat I r.toFml s₀)
    (s : V → Dom n I S) : Sat (model n I S) r.toFml s := by
  obtain ⟨hxne, hd, hα, hαx, -, hβx, -⟩ := hs.I r hr
  obtain ⟨hαq, hαu⟩ := hm.Iα r hr
  obtain ⟨hβψq, hβψu, hψfv⟩ := hm.Iβψ r hr
  have hSα : r.α.syms ⊆ ↑S := fun R hR => hS (by rw [ExReq.syms_toFml]; exact Or.inl hR)
  have hSβψ : (conj r.β r.ψ).syms ⊆ ↑S := fun R hR =>
    hS (by rw [ExReq.syms_toFml]; exact Or.inr hR)
  have hfv : (conj r.β r.ψ).freeVars ⊆ r.xs ∪ r.ys := by
    simp only [freeVars, hβx]
    exact Finset.union_subset le_rfl hψfv
  rw [ExReq.toFml, sat_gall]
  intro t ht
  obtain ⟨π, a, U, hU, sl, h1, h2, h3⟩ := lift_guard hα hαx hxne ht
  have hUnd : U.Nodup := (node_inv hU).1
  have hlast : ∀ x ∈ r.xs, last (center I S π) (sl x) ∈ U.toFinset := fun x hx =>
    List.mem_toFinset.2 (last_mem (h1 x hx))
  let g : {x // x ∈ r.xs} → {b // b ∈ U.toFinset} := fun x =>
    ⟨last (center I S π) (sl x.1), hlast x.1 x.2⟩
  have hgs : Function.Surjective g := by
    rintro ⟨b, hb⟩
    obtain ⟨x, hx, hxv⟩ := h2 (upto U b) (upto_mem_supp (List.mem_toFinset.1 hb))
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    show last (center I S π) (sl x) = b
    rw [hxv, last_upto _ (List.mem_toFinset.1 hb)]
  have hsim := similar_lift hτ a (fun x hx => supp_subset_verts hU (h1 x hx))
    (Or.inr ⟨U, hU, h1, h2⟩)
  -- the guard holds in `A` at the instance
  have hαA : Sat I r.α (extend (center I S π) g) := by
    have e1 : Sat (model n I S) r.α (fun z => blk n I S π a (sl z)) :=
      (sat_congr _ fun v hv => by rw [hαx] at hv; exact (h3 v hv).symm).1 ht
    have e2 := (sat_iff_of_similar hsim hαq hαu hSα).2 e1
    refine (sat_congr _ fun v hv => ?_).1 e2
    rw [hαx] at hv
    show last (center I S π) (sl v) = extend (center I S π) g v
    rw [extend_of_mem _ g hv]
  have hvalid : Valid I (center I S π) U r g := ⟨hgs, hαA⟩
  have hwit := wit_spec (wit_exists hαx hfv hA hαA)
  -- the child carrying the witness
  have hW := child_mem_nodes hU hr hvalid
  have hWnd := (node_inv hW).1
  have hmemW : ∀ z ∈ r.xs ∪ r.ys,
      wit I (center I S π) U r g z ∈ child I (center I S π) U r g := fun z hz =>
    (mem_child_iff hd hgs).2 ⟨z, hz, rfl⟩
  let sl' : V → List A := fun z =>
    upto (child I (center I S π) U r g) (wit I (center I S π) U r g z)
  have k1 : ∀ z ∈ r.xs ∪ r.ys, sl' z ∈ supp (child I (center I S π) U r g) := fun z hz =>
    upto_mem_supp (hmemW z hz)
  have k2 : ∀ v ∈ supp (child I (center I S π) U r g), ∃ z ∈ r.xs ∪ r.ys, sl' z = v := by
    intro v hv
    obtain ⟨z, hz, hzv⟩ := (mem_child_iff hd hgs).1 (last_mem (c := center I S π) hv)
    refine ⟨z, hz, ?_⟩
    show upto _ (wit I (center I S π) U r g z) = v
    rw [hzv]
    exact upto_last _ hWnd hv
  have k3 : ∀ z ∈ r.xs ∪ r.ys, last (center I S π) (sl' z) = wit I (center I S π) U r g z :=
    fun z hz => last_upto _ (hmemW z hz)
  have k4 : ∀ x ∈ r.xs, sl' x = sl x := by
    intro x hx
    show upto (U ++ newElems I (center I S π) U r g) (wit I (center I S π) U r g x) = sl x
    rw [wit_of_mem_xs hd hx]
    show upto (U ++ newElems I (center I S π) U r g) (last (center I S π) (sl x)) = sl x
    rw [upto_append (center I S π) hWnd (last_mem (h1 x hx)), upto_last _ hUnd (h1 x hx)]
  have hsim' := similar_lift hτ a (fun z hz => supp_subset_verts hW (k1 z hz))
    (Or.inr ⟨_, hW, k1, k2⟩)
  have e3 : Sat I (conj r.β r.ψ) (fun z => last (center I S π) (sl' z)) :=
    (sat_congr _ fun v hv => (k3 v (hfv hv)).symm).1 hwit
  have e4 := (sat_iff_of_similar hsim' hβψq hβψu hSβψ).1 e3
  refine ⟨fun z => blk n I S π a (sl' z), (sat_congr _ fun v hv => ?_).1 e4⟩
  by_cases hy : v ∈ r.ys
  · simp only [upd_of_mem hy]
  · have hx : v ∈ r.xs := (Finset.mem_union.1 (hfv hv)).resolve_right hy
    simp only [upd_of_not_mem hy]
    rw [k4 v hx, h3 v hx]

/-- The universal requirements hold in the model. -/
theorem model_un (hτ : ∀ R, 0 < τ.arity R) (hs : n.Strong) (hm : NFMatrices n) {r : UnReq τ V}
    (hr : r ∈ n.J) (hS : r.toFml.syms ⊆ ↑S) {s₀ : V → A} (hA : Sat I r.toFml s₀)
    (s : V → Dom n I S) : Sat (model n I S) r.toFml s := by
  obtain ⟨hxne, hd, hκ, hκx, -, hγ, hγx, -⟩ := hs.J r hr
  obtain ⟨hκq, hκu⟩ := hm.Jκ r hr
  obtain ⟨hθq, hθu, hθfv⟩ := hm.Jθ r hr
  obtain ⟨hγq, hγu, hχq, hχu, hχfv⟩ := hm.Jγχ r hr
  have hSκ : r.κ.syms ⊆ ↑S := fun R hR => hS (by rw [UnReq.syms_toFml]; exact Or.inl hR)
  have hSθ : r.θ.syms ⊆ ↑S := fun R hR =>
    hS (by rw [UnReq.syms_toFml]; exact Or.inr (Or.inl hR))
  have hSγ : r.γ.syms ⊆ ↑S := fun R hR =>
    hS (by rw [UnReq.syms_toFml]; exact Or.inr (Or.inr (Or.inl hR)))
  have hSχ : r.χ.syms ⊆ ↑S := fun R hR =>
    hS (by rw [UnReq.syms_toFml]; exact Or.inr (Or.inr (Or.inr hR)))
  rw [UnReq.toFml, sat_gall]
  intro t hκs
  rw [sat_imp]
  intro hθs
  rw [sat_gall]
  intro t' hγs
  have hXY : r.xs ⊆ r.xs ∪ r.ys := Finset.subset_union_left
  have hagree : ∀ v ∈ r.xs, upd r.ys t' (upd r.xs t s) v = upd r.xs t s v := fun v hv =>
    upd_of_not_mem (Finset.disjoint_left.1 hd hv)
  have hκs2 : Sat (model n I S) r.κ (upd r.ys t' (upd r.xs t s)) :=
    (sat_congr _ fun v hv => (hagree v (hκx ▸ hv)).symm).1 hκs
  have hθs2 : Sat (model n I S) r.θ (upd r.ys t' (upd r.xs t s)) :=
    (sat_congr _ fun v hv => (hagree v (hθfv hv)).symm).1 hθs
  -- lift the inner guard, then the outer guard into the same block
  obtain ⟨π, a, U, hU, sl, h1, h2, h3⟩ := lift_guard hγ hγx (hxne.mono hXY) hγs
  have hexX := lift_sub hU hXY h1 h3 hκ hκx hxne hκs2
  have hsimX := similar_lift hτ a (fun x hx => supp_subset_verts hU (h1 x (hXY hx))) hexX
  have hsimXY := similar_lift hτ a (fun x hx => supp_subset_verts hU (h1 x hx))
    (Or.inr ⟨U, hU, h1, h2⟩)
  have toBl : ∀ {φ : Fml τ V}, φ.freeVars ⊆ r.xs ∪ r.ys →
      (Sat (model n I S) φ (upd r.ys t' (upd r.xs t s)) ↔
        Sat (model n I S) φ (fun z => blk n I S π a (sl z))) := fun hφ =>
    sat_congr _ fun v hv => (h3 v (hφ hv)).symm
  have κA := (sat_iff_of_similar hsimX hκq hκu hSκ).2 ((toBl (hκx.le.trans hXY)).1 hκs2)
  have θA := (sat_iff_of_similar hsimX hθq hθu hSθ).2 ((toBl (hθfv.trans hXY)).1 hθs2)
  have γA := (sat_iff_of_similar hsimXY hγq hγu hSγ).2 ((toBl hγx.le).1 hγs)
  -- the requirement in `A`, at the image assignment
  rw [UnReq.toFml, sat_gall] at hA
  have hx1 : ∀ v ∈ r.xs, upd r.xs (fun z => last (center I S π) (sl z)) s₀ v =
      last (center I S π) (sl v) := fun v hv => upd_of_mem hv
  have hA1 := hA (fun z => last (center I S π) (sl z))
    ((sat_congr _ fun v hv => hx1 v (hκx ▸ hv)).2 κA)
  rw [sat_imp] at hA1
  have hA2 := hA1 ((sat_congr _ fun v hv => hx1 v (hθfv hv)).2 θA)
  rw [sat_gall] at hA2
  have hA3 := hA2 (fun z => last (center I S π) (sl z))
    ((sat_congr _ fun v hv => upd_upd_self _ _ (hγx ▸ hv)).2 γA)
  have χA : Sat I r.χ (fun z => last (center I S π) (sl z)) :=
    (sat_congr _ fun v hv => upd_upd_self _ _ (hχfv hv)).1 hA3
  exact (toBl hχfv).2 ((sat_iff_of_similar hsimXY hχq hχu hSχ).1 χA)

/-- **The model satisfies the normal form.** -/
theorem model_sat (hτ : ∀ R, 0 < τ.arity R) {φ : Fml τ V} (hφ : conjList n.conjuncts = some φ)
    (hu : φ.IsUGF) (hs : n.Strong) (hS : φ.syms ⊆ ↑S) {s₀ : V → A} (hA : Sat I φ s₀)
    (s : V → Dom n I S) : Sat (model n I S) φ s := by
  have hm := nfMatrices hτ hφ hu hs
  obtain ⟨hT, hI, hJ⟩ := (sat_nf hφ s₀).1 hA
  have hsub : ∀ ψ ∈ n.conjuncts, ψ.syms ⊆ ↑S := fun ψ hψ =>
    (syms_subset_of_mem_sub (sub_conjList hφ ψ hψ)).trans hS
  refine (sat_nf hφ s).2 ⟨fun t ht => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · exact model_t hτ hs hm ht (hsub _ (NF.mem_conjuncts_T ht)) (hT t ht) s
  · exact model_ex hτ hs hm hr (hsub _ (NF.mem_conjuncts_I hr)) (hI r hr) s
  · exact model_un hτ hs hm hr (hsub _ (NF.mem_conjuncts_J hr)) (hJ r hr) s

/-! ### Size -/

variable (I S) in
theorem card_rtp_le : Fintype.card (RTp I S) ≤ 2 ^ S.card := by
  refine (Fintype.card_subtype_le _).trans ?_
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

variable (n I S) in
theorem numL_le : numL n I S ≤ 2 ^ S.card * (n.width * (n.width * n.branch ^ n.width)) := by
  unfold numL
  rw [Fintype.card_sigma]
  calc ∑ π : RTp I S, Fintype.card {v // v ∈ (verts n I (center I S π)).erase [center I S π]}
      ≤ ∑ _π : RTp I S, n.width * (n.width * n.branch ^ n.width) :=
        Finset.sum_le_sum fun π _ => by
          rw [Fintype.card_coe]
          exact (Finset.card_erase_le).trans (card_verts_le n I _)
    _ = Fintype.card (RTp I S) * (n.width * (n.width * n.branch ^ n.width)) := by
        rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_rtp_le I S)

variable (n I S) in
theorem card_dom_le : Fintype.card (Dom n I S) ≤
    2 ^ S.card * modulus (2 ^ S.card * (n.width * (n.width * n.branch ^ n.width))) := by
  rw [Fintype.card_prod, ZMod.card]
  exact Nat.mul_le_mul (card_rtp_le I S) (modulus_mono (numL_le n I S))

/-- **Manuscript 004, the model construction.** A satisfiable strong normal form has a finite
model, with an explicit bound. -/
theorem exists_small_model_nf [Nonempty V] (hτ : ∀ R, 0 < τ.arity R) {n : NF τ V}
    {φ : Fml τ V} (hφ : conjList n.conjuncts = some φ) (hu : φ.IsUGF) (hs : n.Strong)
    {A : Type u} (I : τ.Interp A) {s₀ : V → A} (hA : Sat I φ s₀) :
    ∃ (B : Type) (_ : Fintype B),
      Fintype.card B ≤ 2 ^ φ.symset.card *
        modulus (2 ^ φ.symset.card * (n.width * (n.width * n.branch ^ n.width))) ∧
      ∃ J : τ.Interp B, Holds J φ := by
  refine ⟨Dom n I φ.symset, inferInstance, card_dom_le n I _, model n I φ.symset, ?_⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨fun _ => (rtp I _ (s₀ v), 0),
    model_sat hτ hφ hu hs (φ.syms_eq_symset ▸ le_rfl) hA _⟩

end UGF

end Dissertation
