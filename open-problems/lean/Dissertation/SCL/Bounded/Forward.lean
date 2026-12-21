import Dissertation.SCL.Bounded.Compare
import Dissertation.SCL.Bounded.Main

/-!
# `B_α` definable implies `αSCL ≤ SCL` (manuscript 012, Lemma `ord:cut`, first implication)

`cutForward` discharges `CutForward`. Let `θ` define `B_α` on non-empty well-orders, and let `φ`
be a formula over a finite vocabulary `τ`. `𝔄, s ⊨_α φ` iff the root `c₀ = ([], s, +)` of the
evaluation game is winning and its rank is `< α` (`Arena.mem_stage_iff_rk`). The manuscript
interprets the order `(rk c₀, <)` in the game, as the positions `S`-below `c₀` ordered by rank,
and evaluates `θ` there.

* `fwdT φ` are the templates of that interpretation, from the positive formulas of
  `SCL/Bounded/Compare.lean`. Positions are `nA φ`-tuples (`ToLFP1.enc`). The domain is the set
  of positions `S`-below `c₀`. Equality is `L ∧ L⁻¹`, the order `S`, and their complements are
  `S ∨ S⁻¹` and `L⁻¹`. `fwdValid`: they are correct for the map sending a position to its rank in
  `(rk c₀).ToType`. That every rank below `rk c₀` is realized (`Arena.exists_rk_eq`) makes the
  map onto.
* `coreF φ θ` is `W(c₀) ∧ (∀ā ¬D(ā) ∨ θ^*)`, under `z ↦ zv ≠ o ↦ ov`. The first disjunct covers
  `rk c₀ = 0`: then the interpreted order would be empty, and `θ` speaks only of non-empty
  orders.
* `mainF φ θ` is `∃z ∃o (z ≠ o ∧ coreF)`. Structures with one element are decided separately by
  the sentence `deltaLT α φ`, which lists the one-element structures (over the finite vocabulary)
  where `φ` holds with rank `< α`. The pattern is the same as for `delta` (manuscript 010).
* For `α = 0`, `⊥` serves.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

open SCL SCL.Formula PF PF.Fml Bounded

/-! ### One-element structures -/

namespace SCL

open Formula

variable {τ : Vocab}

theorem stage_map {A B : Type u} (e : A ≃ B) (I : τ.Interp A) (φ : Formula τ ℕ)
    (a : Ordinal.{u}) (c : Pos ℕ A) (h : c ∈ (arena I φ).stage .ver a) :
    c.map e ∈ (arena (transport e I) φ).stage .ver a := by
  refine Arena.stage_transfer (G := arena I φ) (H := arena (transport e I) φ)
    (Z := fun (c : Pos ℕ A) (d : Pos ℕ B) => d = c.map e) ?_ ?_ ?_ a c (c.map e) rfl h
  · rintro (c : Pos ℕ A) d rfl
    exact (owner_map e I φ c).symm
  · rintro (c : Pos ℕ A) d rfl (c' : Pos ℕ A) hmv
    exact ⟨c'.map e, move_map e hmv, rfl⟩
  · rintro (c : Pos ℕ A) d rfl (d' : Pos ℕ B) hmv
    refine ⟨d'.map e.symm, ?_, (Pos.map_map_symm e d').symm⟩
    have := move_map e.symm hmv
    rw [Pos.map_symm_map] at this
    exact this

/-- Bounded truth is invariant under transport along a bijection. -/
theorem holdsLT_transport_iff {A B : Type u} (α : Ordinal.{u}) (e : A ≃ B) (I : τ.Interp A)
    (φ : Formula τ ℕ) (s : ℕ → A) :
    HoldsLT α (transport e I) φ (e ∘ s) ↔ HoldsLT α I φ s := by
  unfold HoldsLT
  refine Arena.rankLT_iff_mem_stage.trans (Iff.trans ?_ Arena.rankLT_iff_mem_stage.symm)
  constructor
  · intro h
    have key := stage_map e.symm (transport e I) φ α _ h
    have h1 : transport e.symm (transport e I) = I := by
      funext R t
      simp [transport, Function.comp_def]
    have h2 : Pos.map e.symm (⟨[], e ∘ s, true⟩ : Pos ℕ B) = ⟨[], s, true⟩ := by
      apply Pos.ext <;> simp [Pos.map, Function.comp_def]
    rw [h1, h2] at key
    exact key
  · intro h
    exact stage_map e I φ α _ h

namespace Determined

open Classical

variable [Fintype τ.Sym]

/-- The sets of symbols whose one-element structure satisfies `φ` with rank `< α`. -/
noncomputable def goodListsLT (α : Ordinal.{0}) (φ : Formula τ ℕ) : List (List τ.Sym) :=
  (syms : List τ.Sym).sublists.filter fun L => decide (HoldsLT α (oneI L) φ (fun _ => ()))

/-- **The sentence for one-element structures**, bounded version. -/
noncomputable def deltaLT (α : Ordinal.{0}) (φ : Formula τ ℕ) : Formula τ ℕ :=
  conj (all 0 (all 1 (eq 0 1))) (ex 0 (disjList (neg (eq 0 0)) ((goodListsLT α φ).map diag)))

theorem deltaLT_claimFree (α : Ordinal.{0}) (φ : Formula τ ℕ) : (deltaLT α φ).ClaimFree := by
  refine ⟨trivial, claimFree_disjList (ff := neg (eq 0 0)) trivial _ fun d hd => ?_⟩
  obtain ⟨L, -, rfl⟩ := List.mem_map.1 hd
  refine claimFree_conjList (tt := eq 0 0) trivial _ fun d' hd' => ?_
  obtain ⟨R, -, rfl⟩ := List.mem_map.1 hd'
  split_ifs <;> trivial

theorem deltaLT_not_sat {A : Type u} (I : τ.Interp A) (α : Ordinal.{0}) (φ : Formula τ ℕ)
    {a b : A} (hab : a ≠ b) (S : ℕ → A) : ¬ (deltaLT α φ).Sat I S := by
  intro h
  have := h.1 a b
  simp only [Formula.Sat] at this
  rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self,
    Function.update_self] at this
  exact hab this

/-- `deltaLT` decides one-element structures. -/
theorem deltaLT_sat_iff {A : Type} [Nonempty A] (I : τ.Interp A) {α : Ordinal.{0}}
    {φ : Formula τ ℕ} (hsub : ∀ a b : A, a = b) (S s : ℕ → A) :
    (deltaLT α φ).Sat I S ↔ HoldsLT α I φ s := by
  have : Subsingleton A := ⟨hsub⟩
  have key : ∀ (a : A) (L : List τ.Sym), (∀ R, (I R (fun _ => a) ↔ R ∈ L)) →
      (HoldsLT α I φ s ↔ HoldsLT α (oneI L) φ (fun _ => ())) := by
    intro a L hL
    have he : transport (toUnit a) I = oneI L := by
      funext R t
      apply propext
      have ht : (toUnit a).symm ∘ t = fun _ => a := funext fun _ => Subsingleton.elim _ _
      simp only [transport, oneI, ht]
      exact hL R
    rw [← holdsLT_transport_iff α (toUnit a) I φ s, he]
  constructor
  · rintro ⟨-, a, h⟩
    rw [sat_disjList] at h
    rcases h with h | ⟨d, hd, h⟩
    · exact (h rfl).elim
    · obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hd
      rw [sat_diag] at h
      simp only [Function.update_self] at h
      simp only [goodListsLT, List.mem_filter, decide_eq_true_eq] at hL
      exact (key a L h).2 hL.2
  · intro h
    obtain ⟨a⟩ := ‹Nonempty A›
    refine ⟨fun x y => hsub _ _, a, ?_⟩
    rw [sat_disjList]
    right
    have hL : ∀ R, (I R (fun _ => a) ↔
        R ∈ (syms : List τ.Sym).filter fun R => decide (I R (fun _ => a))) := by
      intro R
      simp [mem_syms]
    refine ⟨diag ((syms : List τ.Sym).filter fun R => decide (I R (fun _ => a))),
      List.mem_map.2 ⟨_, ?_, rfl⟩, ?_⟩
    · simp only [goodListsLT, List.mem_filter, List.mem_sublists, decide_eq_true_eq]
      exact ⟨List.filter_sublist, (key a _ hL).1 h⟩
    · rw [sat_diag]
      simpa using hL

end Determined

end SCL

/-! ### The templates -/

namespace ToLFP1

variable {τ : Vocab} (φ : Formula τ ℕ)

/-- `ā b̄ ↦ b̄ ā`, for `|ā| = nA φ`. -/
def swapL (l : List ℕ) : List ℕ := l.drop (nA φ) ++ l.take (nA φ)

theorem swapL_append {as bs : List ℕ} (ha : as.length = nA φ) : swapL φ (as ++ bs) = bs ++ as := by
  rw [swapL, List.drop_left' ha, List.take_left' ha]

theorem length_swapL {l : List ℕ} (hl : l.length = 2 * nA φ) :
    (swapL φ l).length = nA φ + nA φ := by
  simp only [swapL, List.length_append, List.length_drop, List.length_take, hl]
  omega

theorem lt_top_of_mem_rootL {v : ℕ} (hv : v ∈ rootL φ) : v < top φ := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
  induction i using Fin.addCases with
  | left j =>
    simp only [us, Fin.append_left, tagF]
    split_ifs
    · exact oV_lt_top φ
    · exact zV_lt_top φ
  | right r =>
    simp only [us, Fin.append_right]
    exact (regsF_lt φ r).trans_le (base_le_top φ)

/-- **The templates** of the interpretation of `(rk c₀, <)`: the positions `S`-below the root
`c₀` (at `rootL φ`), with equality `L ∧ L⁻¹` and order `S`. -/
def fwdT : Tmpl τ where
  k := nA φ
  dP as := .and (vdP φ as) (sF φ (as ++ rootL φ))
  dN as := .or (vdN φ as) (lF φ (rootL φ ++ as))
  eP l := .and (lF φ l) (lF φ (swapL φ l))
  eN l := .or (sF φ l) (sF φ (swapL φ l))
  lP l := sF φ l
  lN l := lF φ (swapL φ l)

theorem fwdT_wf : (fwdT φ).WFT := by
  intro as Γ
  have hr := length_rootL φ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : as.length = nA φ := h
    exact ⟨⟨wf_vdP φ Γ as, wf_sF φ Γ (by simp [h1, hr])⟩,
      ⟨wf_vdN φ Γ as, wf_lF φ Γ (by simp [h1, hr])⟩⟩
  · have h2 : as.length = 2 * nA φ := h
    have h1 : as.length = nA φ + nA φ := by omega
    exact ⟨⟨wf_lF φ Γ h1, wf_lF φ Γ (length_swapL φ h2)⟩,
      ⟨wf_sF φ Γ h1, wf_sF φ Γ (length_swapL φ h2)⟩, wf_sF φ Γ h1,
      wf_lF φ Γ (length_swapL φ h2)⟩

section Fwd

variable {A : Type u} (I : τ.Interp A) (zv ov : A)

/-- The domain of the interpretation: the encodings of the positions `S`-below `c₀`. -/
def domF (c₀ : Pos ℕ A) (t : List A) : Prop :=
  ∃ c : Pos ℕ A, c.path ∈ φ.paths ∧ t = encL φ zv ov c ∧ (arena I φ).SLt c c₀

open Classical in
/-- The rank of the position at `t`, as an element of `(rk c₀).ToType`; `d₀` off the domain. -/
noncomputable def fwdπ (c₀ : Pos ℕ A) (d₀ : ((arena I φ).rk .ver c₀).ToType) (t : List A) :
    ((arena I φ).rk .ver c₀).ToType :=
  if h : ∃ c : Pos ℕ A, c.path ∈ φ.paths ∧ t = encL φ zv ov c ∧ c ∈ (arena I φ).attr .ver ∧
      (arena I φ).rk .ver c < (arena I φ).rk .ver c₀ then
    Ordinal.ToType.mk ⟨(arena I φ).rk .ver (Classical.choose h), (Classical.choose_spec h).2.2.2⟩
  else d₀

theorem fwdπ_spec {c₀ : Pos ℕ A} (d₀ : ((arena I φ).rk .ver c₀).ToType) {t : List A}
    (h : ∃ c : Pos ℕ A, c.path ∈ φ.paths ∧ t = encL φ zv ov c ∧ c ∈ (arena I φ).attr .ver ∧
      (arena I φ).rk .ver c < (arena I φ).rk .ver c₀) :
    ∃ c : Pos ℕ A, c.path ∈ φ.paths ∧ t = encL φ zv ov c ∧ c ∈ (arena I φ).attr .ver ∧
      ∃ hlt : (arena I φ).rk .ver c < (arena I φ).rk .ver c₀,
        fwdπ φ I zv ov c₀ d₀ t = Ordinal.ToType.mk ⟨(arena I φ).rk .ver c, hlt⟩ := by
  unfold fwdπ
  split
  · rename_i h'
    obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec h'
    exact ⟨Classical.choose h', h1, h2, h3, h4, rfl⟩
  · rename_i h'
    exact absurd h h'

theorem cond_of_domF {c₀ : Pos ℕ A} (hW : c₀ ∈ (arena I φ).attr .ver) {t : List A}
    (h : domF φ I zv ov c₀ t) :
    ∃ c : Pos ℕ A, c.path ∈ φ.paths ∧ t = encL φ zv ov c ∧ c ∈ (arena I φ).attr .ver ∧
      (arena I φ).rk .ver c < (arena I φ).rk .ver c₀ := by
  obtain ⟨c, hc, ht, hS⟩ := h
  refine ⟨c, hc, ht, hS.1, ?_⟩
  rcases hS.2 with h' | h'
  · exact absurd hW h'
  · exact h'

/-- An assignment with `z ↦ zv`, `o ↦ ov`. -/
def σzo : ℕ → A := Function.update (fun _ => zv) (oV φ) ov

theorem σzo_z : σzo φ zv ov (zV φ) = zv := by
  rw [σzo, Function.update_of_ne (zV_ne_oV φ)]

theorem σzo_o : σzo φ zv ov (oV φ) = ov := Function.update_self _ _ _

/-- `S` depends only on the encodings. -/
theorem slt_congr (hzo : zv ≠ ov) {c c' d d' : Pos ℕ A} (hc : c.path ∈ φ.paths)
    (hc' : c'.path ∈ φ.paths) (hd : d.path ∈ φ.paths) (hd' : d'.path ∈ φ.paths)
    (h1 : encL φ zv ov c = encL φ zv ov c') (h2 : encL φ zv ov d = encL φ zv ov d') :
    (arena I φ).SLt c d ↔ (arena I φ).SLt c' d' := by
  have e1 := lfpF_sF φ I zv ov hzo (fun _ _ => False) (σzo_z φ zv ov) (σzo_o φ zv ov) hc hd
  have e2 := lfpF_sF φ I zv ov hzo (fun _ _ => False) (σzo_z φ zv ov) (σzo_o φ zv ov) hc' hd'
  rw [h1, h2] at e1
  exact e1.symm.trans e2

/-- Winning positions with the same encoding have the same rank. -/
theorem rk_eq_of_encL (hzo : zv ≠ ov) {c d : Pos ℕ A} (hc : c.path ∈ φ.paths)
    (hd : d.path ∈ φ.paths) (hcW : c ∈ (arena I φ).attr .ver) (hdW : d ∈ (arena I φ).attr .ver)
    (h : encL φ zv ov c = encL φ zv ov d) : (arena I φ).rk .ver c = (arena I φ).rk .ver d := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : (arena I φ).SLt c d := ⟨hcW, Or.inr hlt⟩
    rw [slt_congr φ I zv ov hzo hc hd hd hd h rfl] at h1
    exact (arena I φ).slt_irrefl d h1
  · have h1 : (arena I φ).SLt d c := ⟨hdW, Or.inr hlt⟩
    rw [slt_congr φ I zv ov hzo hd hc hc hc h.symm rfl] at h1
    exact (arena I φ).slt_irrefl c h1

theorem good_facts {σ s : ℕ → A} (hg : Tmpl.Good (top φ) σ s) (hz : σ (zV φ) = zv)
    (ho : σ (oV φ) = ov) :
    s (zV φ) = zv ∧ s (oV φ) = ov ∧ (rootL φ).map s = (rootL φ).map σ :=
  ⟨(hg _ (zV_lt_top φ)).trans hz, (hg _ (oV_lt_top φ)).trans ho,
    List.map_congr_left fun v hv => hg v (lt_top_of_mem_rootL φ hv)⟩

theorem sat_fwd_dP (hzo : zv ≠ ov) (ρ : ℕ → List A → Prop) {s : ℕ → A} (hz : s (zV φ) = zv)
    (ho : s (oV φ) = ov) {c₀ : Pos ℕ A} (hc₀ : c₀.path ∈ φ.paths)
    (hroot : (rootL φ).map s = encL φ zv ov c₀) {as : List ℕ} (hl : as.length = nA φ) :
    ((fwdT φ).dP as).Sat I ρ s ↔ domF φ I zv ov c₀ (as.map s) := by
  show (vdP φ as).Sat I ρ s ∧ (sF φ (as ++ rootL φ)).Sat I ρ s ↔ _
  rw [sat_vdP_iff φ I zv ov ρ hz ho hl]
  constructor
  · rintro ⟨⟨c, hc, hca⟩, hS⟩
    refine ⟨c, hc, hca, ?_⟩
    rwa [sat_sF φ I zv ov hzo ρ hz ho (args := as ++ rootL φ)
      (by rw [List.map_append, hca, hroot]) hc hc₀] at hS
  · rintro ⟨c, hc, hca, hS⟩
    exact ⟨⟨c, hc, hca⟩, (sat_sF φ I zv ov hzo ρ hz ho (args := as ++ rootL φ)
      (by rw [List.map_append, hca, hroot]) hc hc₀).2 hS⟩

theorem sat_fwd_dN (hzo : zv ≠ ov) (ρ : ℕ → List A → Prop) {s : ℕ → A} (hz : s (zV φ) = zv)
    (ho : s (oV φ) = ov) {c₀ : Pos ℕ A} (hc₀ : c₀.path ∈ φ.paths)
    (hroot : (rootL φ).map s = encL φ zv ov c₀) (hW : c₀ ∈ (arena I φ).attr .ver)
    {as : List ℕ} (hl : as.length = nA φ) :
    ((fwdT φ).dN as).Sat I ρ s ↔ ¬ domF φ I zv ov c₀ (as.map s) := by
  show (vdN φ as).Sat I ρ s ∨ (lF φ (rootL φ ++ as)).Sat I ρ s ↔ _
  rw [sat_vdN_iff φ I zv ov ρ hz ho hl]
  constructor
  · rintro (h | h) ⟨c, hc, hca, hS⟩
    · exact h ⟨c, hc, hca⟩
    · rw [sat_lF φ I zv ov hzo ρ hz ho (args := rootL φ ++ as)
        (by rw [List.map_append, hca, hroot]) hc₀ hc] at h
      exact (arena I φ).not_sle_of_slt hS h
  · intro hD
    by_cases hv : ∃ c : Pos ℕ A, c.path ∈ φ.paths ∧ as.map s = encL φ zv ov c
    · obtain ⟨c, hc, hca⟩ := hv
      right
      rw [sat_lF φ I zv ov hzo ρ hz ho (args := rootL φ ++ as)
        (by rw [List.map_append, hca, hroot]) hc₀ hc]
      exact (arena I φ).sle_of_not_slt hW fun hS => hD ⟨c, hc, hca, hS⟩
    · exact Or.inl hv

/-- **The templates are correct** when the root is winning. -/
theorem fwdValid (hzo : zv ≠ ov) {σ : ℕ → A} (hz : σ (zV φ) = zv) (ho : σ (oV φ) = ov)
    {c₀ : Pos ℕ A} (hc₀ : c₀.path ∈ φ.paths) (hroot : (rootL φ).map σ = encL φ zv ov c₀)
    (hW : c₀ ∈ (arena I φ).attr .ver) (d₀ : ((arena I φ).rk .ver c₀).ToType) :
    Tmpl.Valid I (· < ·) (fwdT φ) (top φ) σ (domF φ I zv ov c₀) (fwdπ φ I zv ov c₀ d₀) where
  pos := nA_pos φ
  surj b := by
    obtain ⟨⟨γ, hγ⟩, rfl⟩ := Ordinal.ToType.mk.surjective b
    have hγ' : γ < (arena I φ).rk .ver c₀ := hγ
    obtain ⟨w, hw, hwW, hwγ⟩ := (arena I φ).exists_rk_eq {c : Pos ℕ A | c.path ∈ φ.paths}
      (fun v hv w hmv => move_valid φ hv hmv) c₀ hc₀ hW hγ'.le
    have hD : domF φ I zv ov c₀ (encL φ zv ov w) :=
      ⟨w, hw, rfl, hwW, Or.inr (by rw [hwγ]; exact hγ')⟩
    refine ⟨encL φ zv ov w, length_encL φ zv ov w, hD, ?_⟩
    obtain ⟨c, hc, hct, hcW, hlt, hπ⟩ := fwdπ_spec φ I zv ov d₀ (cond_of_domF φ I zv ov hW hD)
    rw [hπ]
    congr 1
    apply Subtype.ext
    show (arena I φ).rk .ver c = γ
    rw [← hwγ]
    exact rk_eq_of_encL φ I zv ov hzo hc hw hcW hwW hct.symm
  dP as ρ s hl hg := by
    obtain ⟨hz', ho', hr⟩ := good_facts φ zv ov hg hz ho
    exact sat_fwd_dP φ I zv ov hzo ρ hz' ho' hc₀ (hr.trans hroot) hl
  dN as ρ s hl hg := by
    obtain ⟨hz', ho', hr⟩ := good_facts φ zv ov hg hz ho
    exact sat_fwd_dN φ I zv ov hzo ρ hz' ho' hc₀ (hr.trans hroot) hW hl
  eP as bs ρ s ha hb hg hDa hDb := by
    obtain ⟨hz', ho', -⟩ := good_facts φ zv ov hg hz ho
    obtain ⟨c, hc, hca, hcW, hclt, hπc⟩ := fwdπ_spec φ I zv ov d₀ (cond_of_domF φ I zv ov hW hDa)
    obtain ⟨d, hd, hdb, hdW, hdlt, hπd⟩ := fwdπ_spec φ I zv ov d₀ (cond_of_domF φ I zv ov hW hDb)
    show (lF φ (as ++ bs)).Sat I ρ s ∧ (lF φ (swapL φ (as ++ bs))).Sat I ρ s ↔ _
    rw [swapL_append φ ha,
      sat_lF φ I zv ov hzo ρ hz' ho' (args := as ++ bs) (by rw [List.map_append, hca, hdb]) hc hd,
      sat_lF φ I zv ov hzo ρ hz' ho' (args := bs ++ as) (by rw [List.map_append, hca, hdb]) hd hc,
      hπc, hπd, (arena I φ).sle_iff_rk hcW hdW, (arena I φ).sle_iff_rk hdW hcW]
    simp only [EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
    exact le_antisymm_iff.symm
  eN as bs ρ s ha hb hg hDa hDb := by
    obtain ⟨hz', ho', -⟩ := good_facts φ zv ov hg hz ho
    obtain ⟨c, hc, hca, hcW, hclt, hπc⟩ := fwdπ_spec φ I zv ov d₀ (cond_of_domF φ I zv ov hW hDa)
    obtain ⟨d, hd, hdb, hdW, hdlt, hπd⟩ := fwdπ_spec φ I zv ov d₀ (cond_of_domF φ I zv ov hW hDb)
    show (sF φ (as ++ bs)).Sat I ρ s ∨ (sF φ (swapL φ (as ++ bs))).Sat I ρ s ↔ _
    rw [swapL_append φ ha,
      sat_sF φ I zv ov hzo ρ hz' ho' (args := as ++ bs) (by rw [List.map_append, hca, hdb]) hc hd,
      sat_sF φ I zv ov hzo ρ hz' ho' (args := bs ++ as) (by rw [List.map_append, hca, hdb]) hd hc,
      hπc, hπd, (arena I φ).slt_iff_rk hcW hdW, (arena I φ).slt_iff_rk hdW hcW]
    simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
    exact ⟨fun h => h.elim (fun h => h.ne) (fun h => h.ne'), fun h => lt_or_gt_of_ne h⟩
  lP as bs ρ s ha hb hg hDa hDb := by
    obtain ⟨hz', ho', -⟩ := good_facts φ zv ov hg hz ho
    obtain ⟨c, hc, hca, hcW, hclt, hπc⟩ := fwdπ_spec φ I zv ov d₀ (cond_of_domF φ I zv ov hW hDa)
    obtain ⟨d, hd, hdb, hdW, hdlt, hπd⟩ := fwdπ_spec φ I zv ov d₀ (cond_of_domF φ I zv ov hW hDb)
    show (sF φ (as ++ bs)).Sat I ρ s ↔ _
    rw [sat_sF φ I zv ov hzo ρ hz' ho' (args := as ++ bs) (by rw [List.map_append, hca, hdb]) hc hd,
      hπc, hπd, (arena I φ).slt_iff_rk hcW hdW]
    simp only [OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
  lN as bs ρ s ha hb hg hDa hDb := by
    obtain ⟨hz', ho', -⟩ := good_facts φ zv ov hg hz ho
    obtain ⟨c, hc, hca, hcW, hclt, hπc⟩ := fwdπ_spec φ I zv ov d₀ (cond_of_domF φ I zv ov hW hDa)
    obtain ⟨d, hd, hdb, hdW, hdlt, hπd⟩ := fwdπ_spec φ I zv ov d₀ (cond_of_domF φ I zv ov hW hDb)
    show (lF φ (swapL φ (as ++ bs))).Sat I ρ s ↔ _
    rw [swapL_append φ ha,
      sat_lF φ I zv ov hzo ρ hz' ho' (args := bs ++ as) (by rw [List.map_append, hca, hdb]) hd hc,
      hπc, hπd, (arena I φ).sle_iff_rk hdW hcW]
    simp only [OrderIso.lt_iff_lt, Subtype.mk_lt_mk, not_lt]

end Fwd

/-! ### The formula -/

/-- `W(c₀) ∧ (∀ā ¬D(ā) ∨ θ^*)`, to be read under `z ↦ zv ≠ o ↦ ov`. -/
noncomputable def coreF (θ : SCL.Formula ordVocab ℕ) : Fml τ :=
  .and (wF φ (rootL φ)) (.or (alls (blk (nA φ) (top φ) 0) ((fwdT φ).dN (blk (nA φ) (top φ) 0)))
    ((fwdT φ).interp (top φ) (closeAll (pfOf θ))))

/-- `∃z ∃o (z ≠ o ∧ coreF)`. -/
noncomputable def mainF (θ : SCL.Formula ordVocab ℕ) : Fml τ :=
  .ex (zV φ) (.ex (oV φ) (.and (.eq false (zV φ) (oV φ)) (coreF φ θ)))

theorem wf_mainF (θ : SCL.Formula ordVocab ℕ) : (mainF φ θ).WF (fun _ => none) :=
  ⟨trivial, wf_wF φ _ (length_rootL φ),
    (wf_alls _ _ _).2 ((fwdT_wf φ _ _).1 (by simp [fwdT])).2,
    (fwdT φ).wf_interp (top φ) (fwdT_wf φ) (nA_pos φ) _ _ ((wf_closeAll _ _).2 (wf_pfOf θ))⟩

section Main

variable {α : Ordinal.{0}} {θ : SCL.Formula ordVocab ℕ}

theorem sat_coreF_aux (hα : α ≠ 0)
    (hθ : ∀ (B : Type) [Nonempty B] (r : B → B → Prop) [IsWellOrder B r] (s : ℕ → B),
      Holds (ordInterp r) θ s ↔ Ordinal.type r < α)
    {A : Type} (I : τ.Interp A) {zv ov : A} (hzo : zv ≠ ov) (ρ : ℕ → List A → Prop)
    {σ : ℕ → A} (hz : σ (zV φ) = zv) (ho : σ (oV φ) = ov) {c₀ : Pos ℕ A}
    (hc₀ : c₀.path ∈ φ.paths) (hroot : (rootL φ).map σ = encL φ zv ov c₀) :
    (coreF φ θ).Sat I ρ σ ↔ c₀ ∈ (arena I φ).attr .ver ∧ (arena I φ).rk .ver c₀ < α := by
  show (wF φ (rootL φ)).Sat I ρ σ ∧ (_ ∨ _) ↔ _
  rw [sat_wF φ I zv ov hzo ρ hz ho hroot hc₀]
  by_cases hW : c₀ ∈ (arena I φ).attr .ver
  · simp only [hW, true_and]
    have hall : (alls (blk (nA φ) (top φ) 0) ((fwdT φ).dN (blk (nA φ) (top φ) 0))).Sat I ρ σ ↔
        ∀ t : List A, t.length = nA φ → ¬ domF φ I zv ov c₀ t := by
      rw [sat_alls, length_blk]
      refine forall_congr' fun t => forall_congr' fun ht => ?_
      have hg : Tmpl.Good (top φ) σ (updL σ (blk (nA φ) (top φ) 0) t) :=
        fun p hp => updL_blk_lt σ 0 t hp
      obtain ⟨hz', ho', hr⟩ := good_facts φ zv ov hg hz ho
      rw [sat_fwd_dN φ I zv ov hzo ρ hz' ho' hc₀ (hr.trans hroot) hW (length_blk _ _ _),
        updL_map _ _ _ (nodup_blk _ _ _) (by simp [ht])]
    by_cases h0 : (arena I φ).rk .ver c₀ = 0
    · rw [h0]
      have hnone : ∀ t : List A, t.length = nA φ → ¬ domF φ I zv ov c₀ t := by
        rintro t - ⟨c, -, -, hS⟩
        rcases hS.2 with h' | h'
        · exact h' hW
        · rw [h0] at h'
          exact not_lt.2 zero_le h'
      exact iff_of_true (Or.inl (hall.2 hnone)) (pos_iff_ne_zero.2 hα)
    · have hne : Nonempty ((arena I φ).rk .ver c₀).ToType := Ordinal.nonempty_toType_iff.2 h0
      have d₀ : ((arena I φ).rk .ver c₀).ToType := Classical.choice hne
      have hv := fwdValid φ I zv ov hzo hz ho hc₀ hroot hW d₀
      obtain ⟨w, hw, hwW, hw0⟩ := (arena I φ).exists_rk_eq {c : Pos ℕ A | c.path ∈ φ.paths}
        (fun v hv w hmv => move_valid φ hv hmv) (γ := 0) c₀ hc₀ hW zero_le
      have hD : domF φ I zv ov c₀ (encL φ zv ov w) :=
        ⟨w, hw, rfl, hwW, Or.inr (by rw [hw0]; exact pos_iff_ne_zero.2 h0)⟩
      have hnall : ¬ (alls (blk (nA φ) (top φ) 0)
          ((fwdT φ).dN (blk (nA φ) (top φ) 0))).Sat I ρ σ :=
        fun h => hall.1 h _ (length_encL φ zv ov w) hD
      rw [or_iff_right hnall]
      have h := Tmpl.sat_interp_closed hv ((wf_closeAll _ _).2 (wf_pfOf θ)) (fv_closeAll _)
        (fun _ _ => False) (fun _ => d₀) ρ (fun _ _ => rfl)
      rw [h, sat_closeAll]
      have hB : ∀ s' : ℕ → ((arena I φ).rk .ver c₀).ToType,
          (pfOf θ).Sat (ordInterp (· < ·)) (fun _ _ => False) s' ↔
            (arena I φ).rk .ver c₀ < α := by
        intro s'
        rw [sat_pfOf θ, hθ, Ordinal.type_toType]
      constructor
      · intro h'
        exact (hB _).1 (h' fun _ => d₀)
      · intro h' s'
        exact (hB s').2 h'
  · simp [hW]

theorem sat_coreF (hα : α ≠ 0)
    (hθ : ∀ (B : Type) [Nonempty B] (r : B → B → Prop) [IsWellOrder B r] (s : ℕ → B),
      Holds (ordInterp r) θ s ↔ Ordinal.type r < α)
    {A : Type} (I : τ.Interp A) {zv ov : A} (hzo : zv ≠ ov) (ρ : ℕ → List A → Prop)
    (s : ℕ → A) :
    (coreF φ θ).Sat I ρ (Function.update (Function.update s (zV φ) zv) (oV φ) ov) ↔
      HoldsLT α I φ s := by
  have hz := upd_zV φ s zv ov
  have ho := upd_oV φ s zv ov
  rw [sat_coreF_aux φ hα hθ I hzo ρ hz ho (nil_mem_paths φ)
    (map_rootL φ zv ov hz ho fun v hv => upd_reg φ s zv ov hv)]
  unfold HoldsLT
  exact ((arena I φ).mem_stage_iff_rk.symm.trans Arena.rankLT_iff_mem_stage.symm)

/-- **The main formula**: on structures with two distinct elements, `φ` holds with rank `< α`. -/
theorem sat_mainF (hα : α ≠ 0)
    (hθ : ∀ (B : Type) [Nonempty B] (r : B → B → Prop) [IsWellOrder B r] (s : ℕ → B),
      Holds (ordInterp r) θ s ↔ Ordinal.type r < α)
    {A : Type} (I : τ.Interp A) (ρ : ℕ → List A → Prop) (s : ℕ → A) :
    (mainF φ θ).Sat I ρ s ↔ ∃ zv ov : A, zv ≠ ov ∧ HoldsLT α I φ s := by
  show (∃ zv, ∃ ov, _ ∧ _) ↔ _
  refine exists_congr fun zv => exists_congr fun ov => ?_
  have hz := upd_zV φ s zv ov
  have ho := upd_oV φ s zv ov
  constructor
  · rintro ⟨hne, hcore⟩
    have hne' : (Function.update (Function.update s (zV φ) zv) (oV φ) ov (zV φ) =
        Function.update (Function.update s (zV φ) zv) (oV φ) ov (oV φ) ↔ false = true) := hne
    rw [hz, ho] at hne'
    have hzo : zv ≠ ov := fun h => Bool.false_ne_true (hne'.1 h)
    exact ⟨hzo, (sat_coreF φ hα hθ I hzo ρ s).1 hcore⟩
  · rintro ⟨hzo, h⟩
    refine ⟨?_, (sat_coreF φ hα hθ I hzo ρ s).2 h⟩
    show (_ = _ ↔ false = true)
    rw [hz, ho]
    exact ⟨fun h => absurd h hzo, fun h => absurd h Bool.false_ne_true⟩

end Main

end ToLFP1

namespace Bounded

/-- **Lemma `ord:cut`, first implication**: if `B_α` is SCL-definable, then `αSCL ≤ SCL`. -/
theorem cutForward : CutForward := by
  intro α ⟨θ, hθ⟩ τ _ φ
  by_cases hα : α = 0
  · subst hα
    refine ⟨(PF.Fml.ff : PF.Fml τ).toSCL, fun A I s => ?_⟩
    rw [PF.holds_toSCL I (φ := (PF.Fml.ff : PF.Fml τ)) trivial (fun _ _ => False) s]
    refine iff_of_false (fun h => ?_) id
    have h' := Arena.rankLT_iff_mem_stage.1 h
    rw [Arena.stage_zero] at h'
    exact Set.notMem_empty _ h'
  · refine ⟨sclOr (SCL.Determined.deltaLT α φ) (ToLFP1.mainF φ θ).toSCL, fun A I s => ?_⟩
    rw [holds_sclOr, holds_iff_sat I (SCL.Determined.deltaLT_claimFree α φ),
      PF.holds_toSCL I (ToLFP1.wf_mainF φ θ) (fun _ _ => False) s,
      ToLFP1.sat_mainF φ hα hθ I _ s]
    by_cases h2 : ∃ a b : A, a ≠ b
    · obtain ⟨a, b, hab⟩ := h2
      constructor
      · intro h
        exact Or.inr ⟨a, b, hab, h⟩
      · rintro (h | ⟨-, -, -, h⟩)
        · exact absurd h (SCL.Determined.deltaLT_not_sat I α φ hab s)
        · exact h
    · have hsub : ∀ a b : A, a = b := fun a b => by
        by_contra h
        exact h2 ⟨a, b, h⟩
      have : Nonempty A := ⟨s 0⟩
      constructor
      · intro h
        exact Or.inl ((SCL.Determined.deltaLT_sat_iff I hsub s s).2 h)
      · rintro (h | ⟨zv, ov, hzo, -⟩)
        · exact (SCL.Determined.deltaLT_sat_iff I hsub s s).1 h
        · exact absurd (hsub zv ov) hzo

end Bounded

end Dissertation
