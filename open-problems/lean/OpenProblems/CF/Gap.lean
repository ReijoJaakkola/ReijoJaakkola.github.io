import OpenProblems.CF.Lower
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# 013: the gap inequality of Proposition `exp:prop:dnf`

013 (`Counterfactual-Explanations-December-14-2026`), Section "Binary bounds with CNF outputs",
paragraphs "Subcube property" and "Converting the edge condition to a total Boolean function",
inequality (1), in an abstract form.

The data: a hypergraph on a finite vertex type `V` (edges `IsEdge`), a term `code u` of `r`
literals for each vertex `u` (the code of `u` in its block), and formulas `P` and `R` over the
symbols `0, …, d - 1` (the bits of `x`). The hypotheses (`GapHyp`) are the properties established
in the manuscript for the concrete construction:

* the codes imply `P`, and every point of `P` satisfies some code;
* `R ⊨ P`;
* the subcube property: a consistent term implying `P` contains some code;
* every edge has a representative: a point of `R` whose satisfied codes are vertices of the edge;
* every point of `R` satisfies the codes of all vertices of some edge.

By the subcube property, a term implying `P` covers representatives only of edges that contain
one fixed vertex (`GapHyp.term_cover`).

With `diag_t` testing equality of the two `t`-bit halves of `z` (symbols `d + k` and `d + t + k`),
`G = P ∧ (¬R ∨ diag_t)` and `L = 2ᵗ (r + 2t)`, the manuscript's inequality (1) reads

  `L τ ≤ dnf G ≤ L τ + d 2ᵈ`

(`gap_lower`, `gap_upper`), where `τ` is the minimum size of a vertex cover (`tau`). For
`t = d + 1` also `d 2ᵈ < L` (`gap_lt`). The proofs follow the manuscript: in every slice
`z = (w, w)` the terms covering edge representatives fix all of `z` and contain a code, and the
chosen vertices form a cover; the slices are disjoint.
-/

namespace OpenProblems

namespace CF

open Fml

/-! ### Equivalences and the diagonal test -/

/-- `f ↔ g`, written `(f ∧ g) ∨ (¬f ∧ ¬g)`. -/
def iffFml (f g : Fml) : Fml := or (and f g) (and (neg f) (neg g))

theorem eval_iffFml (f g : Fml) (a : ℕ → Bool) :
    (iffFml f g).eval a = true ↔ f.eval a = g.eval a := by
  simp only [iffFml, eval_or, eval_and, eval_neg, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true']
  generalize f.eval a = x; generalize g.eval a = y
  cases x <;> cases y <;> simp

theorem eval_conj_map {α : Type} (l : List α) (F : α → Fml) (a : ℕ → Bool) :
    (conj (l.map F)).eval a = true ↔ ∀ x ∈ l, (F x).eval a = true := by
  rw [eval_conj]; simp

/-- `diag_t`: the halves `z_k = d + k` and `z_{t+k} = d + t + k` (`k < t`) agree. -/
def diagFml (d t : ℕ) : Fml :=
  conj ((List.range t).map fun k => iffFml (var (d + k)) (var (d + t + k)))

theorem eval_diagFml (d t : ℕ) (a : ℕ → Bool) :
    (diagFml d t).eval a = true ↔ ∀ k < t, a (d + k) = a (d + t + k) := by
  rw [diagFml, eval_conj_map]; simp [eval_iffFml]

/-- `G = P ∧ (¬R ∨ diag_t)`. -/
def gFml (P R : Fml) (d t : ℕ) : Fml := and P (or (neg R) (diagFml d t))

theorem eval_gFml (P R : Fml) (d t : ℕ) (a : ℕ → Bool) :
    (gFml P R d t).eval a = true ↔
      P.eval a = true ∧ (R.eval a = false ∨ ∀ k < t, a (d + k) = a (d + t + k)) := by
  simp only [gFml, eval_and, eval_or, eval_neg, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', eval_diagFml]

/-- The literals fixing `z = (w, w)`. -/
def zterm (d t : ℕ) (w : ℕ → Bool) : List Lit :=
  (List.range t).map (fun k => (d + k, w k)) ++ (List.range t).map (fun k => (d + t + k, w k))

theorem tsat_zterm {d t : ℕ} {w a : ℕ → Bool} :
    TSat a (zterm d t w) ↔ ∀ k < t, a (d + k) = w k ∧ a (d + t + k) = w k := by
  simp only [TSat, zterm, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · intro h k hk
    exact ⟨h _ (Or.inl ⟨k, hk, rfl⟩), h _ (Or.inr ⟨k, hk, rfl⟩)⟩
  · rintro h l (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact (h k hk).1
    · exact (h k hk).2

theorem zterm_nodup (d t : ℕ) (w : ℕ → Bool) : (zterm d t w).Nodup := by
  rw [zterm, List.nodup_append]
  refine ⟨List.Nodup.map (fun k k' h => by simpa using congrArg Prod.fst h) List.nodup_range,
    List.Nodup.map (fun k k' h => by simpa using congrArg Prod.fst h) List.nodup_range, ?_⟩
  simp only [List.mem_map, List.mem_range]
  rintro _ ⟨k, hk, rfl⟩ _ ⟨k', -, rfl⟩ h
  have := congrArg Prod.fst h
  simp only at this
  omega

theorem zterm_length (d t : ℕ) (w : ℕ → Bool) : (zterm d t w).length = 2 * t := by
  simp [zterm]; omega

theorem mem_zterm_fst {d t : ℕ} {w : ℕ → Bool} {l : Lit} (h : l ∈ zterm d t w) : d ≤ l.1 := by
  simp only [zterm, List.mem_append, List.mem_map, List.mem_range] at h
  rcases h with ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩
  · exact Nat.le_add_right d k
  · show d ≤ d + t + k; omega

/-! ### Vertex covers -/

section Hypergraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `C` meets every edge. -/
def IsCover (IsEdge : Finset V → Prop) (C : Finset V) : Prop := ∀ e, IsEdge e → ∃ v ∈ e, v ∈ C

/-- `τ`: the minimum size of a vertex cover. -/
noncomputable def tau (IsEdge : Finset V → Prop) : ℕ :=
  sInf {k | ∃ C : Finset V, IsCover IsEdge C ∧ C.card = k}

omit [Fintype V] [DecidableEq V] in
theorem tau_le {IsEdge : Finset V → Prop} {C : Finset V} (hC : IsCover IsEdge C) :
    tau IsEdge ≤ C.card := by
  have hmem : C.card ∈ {k | ∃ C : Finset V, IsCover IsEdge C ∧ C.card = k} := ⟨C, hC, rfl⟩
  exact Nat.sInf_le hmem

omit [Fintype V] [DecidableEq V] in
theorem tau_spec {IsEdge : Finset V → Prop} (h : ∃ C : Finset V, IsCover IsEdge C) :
    ∃ C : Finset V, IsCover IsEdge C ∧ C.card = tau IsEdge := by
  obtain ⟨C, hC⟩ := h
  have hne : {k | ∃ C : Finset V, IsCover IsEdge C ∧ C.card = k}.Nonempty := ⟨_, C, hC, rfl⟩
  exact Nat.sInf_mem hne

/-! ### The hypotheses of the gap argument -/

/-- The properties of the codes and of `P` and `R` used for inequality (1). -/
structure GapHyp (IsEdge : Finset V → Prop) (code : V → List Lit) (P R : Fml) (d r : ℕ) :
    Prop where
  varsP : ∀ v ∈ P.vars, v < d
  varsR : ∀ v ∈ R.vars, v < d
  code_vars : ∀ u, ∀ l ∈ code u, l.1 < d
  code_len : ∀ u, (code u).length = r
  code_nodup : ∀ u, (code u).Nodup
  code_P : ∀ u a, TSat a (code u) → P.eval a = true
  P_code : ∀ a, P.eval a = true → ∃ u, TSat a (code u)
  R_P : ∀ a, R.eval a = true → P.eval a = true
  subcube : ∀ T : List Lit, Consistent T → (∀ a, TSat a T → P.eval a = true) →
    ∃ u, ∀ l ∈ code u, l ∈ T
  rep : ∀ e, IsEdge e → ∃ x, R.eval x = true ∧ ∀ u, TSat x (code u) → u ∈ e
  cover : ∀ x, R.eval x = true → ∃ e, IsEdge e ∧ ∀ u ∈ e, TSat x (code u)

variable {IsEdge : Finset V → Prop} {code : V → List Lit} {P R : Fml} {d r : ℕ}

omit [DecidableEq V] in
theorem GapHyp.exists_cover (h : GapHyp IsEdge code P R d r) :
    ∃ C : Finset V, IsCover IsEdge C := by
  refine ⟨Finset.univ, fun e he => ?_⟩
  obtain ⟨x, hR, hx⟩ := h.rep e he
  obtain ⟨u, hu⟩ := h.P_code x (h.R_P x hR)
  exact ⟨u, hx u hu, Finset.mem_univ u⟩

omit [Fintype V] [DecidableEq V] in
/-- A term implying `P` covers representatives only of edges that contain one fixed vertex. -/
theorem GapHyp.term_cover (h : GapHyp IsEdge code P R d r) {T : List Lit} (hT : Consistent T)
    (hTP : ∀ a, TSat a T → P.eval a = true) :
    ∃ u, ∀ (e : Finset V) (x : ℕ → Bool), (∀ v, TSat x (code v) → v ∈ e) → TSat x T → u ∈ e := by
  obtain ⟨u, hu⟩ := h.subcube T hT hTP
  exact ⟨u, fun e x hx hxT => hx u fun l hl => hxT l (hu l hl)⟩

/-! ### Counting lemmas -/

theorem sum_lits_filter_le {ι : Type} [Fintype ι] (p : ι → List Lit → Bool)
    (hp : ∀ T i j, p i T = true → p j T = true → i = j) :
    ∀ D : List (List Lit), ∑ i, lits (D.filter (p i)) ≤ lits D
  | [] => by simp
  | T :: D => by
      have ih := sum_lits_filter_le p hp D
      have hstep : ∀ i, lits ((T :: D).filter (p i)) =
          (if p i T = true then T.length else 0) + lits (D.filter (p i)) := by
        intro i; by_cases hi : p i T = true <;> simp [hi]
      simp only [hstep, Finset.sum_add_distrib]
      have hle : ∑ i, (if p i T = true then T.length else 0) ≤ T.length := by
        by_cases hex : ∃ i₀, p i₀ T = true
        · obtain ⟨i₀, hi₀⟩ := hex
          rw [Fintype.sum_eq_single i₀ (fun i hne => by
            have : p i T = false := by
              cases h : p i T
              · rfl
              · exact absurd (hp T i i₀ h hi₀) hne
            simp [this])]
          simp [hi₀]
        · simp only [not_exists] at hex
          simp [hex]
      simp only [lits_cons]; omega

theorem length_mul_le_lits {m : ℕ} :
    ∀ {L : List (List Lit)}, (∀ T ∈ L, m ≤ T.length) → L.length * m ≤ lits L
  | [], _ => by simp
  | T :: L, h => by
      have h1 := length_mul_le_lits (L := L) (fun T' hT' => h T' (List.mem_cons_of_mem _ hT'))
      have h2 := h T (List.mem_cons_self ..)
      simp only [List.length_cons, lits_cons, Nat.succ_mul]; omega

/-! ### The lower bound -/

/-- The assignment of `Fin t → Bool` as a function on `ℕ`. -/
def wOf {t : ℕ} (i : Fin t → Bool) : ℕ → Bool := fun k => if hk : k < t then i ⟨k, hk⟩ else false

/-- **Inequality (1), lower bound: `L τ ≤ dnf G`.** Every DNF equivalent to `G` has at least
`2ᵗ (r + 2t) τ` literal occurrences. -/
theorem gap_lower (h : GapHyp IsEdge code P R d r) (t : ℕ) {D : List (List Lit)}
    (hD : ∀ a, DSat a D ↔ (gFml P R d t).eval a = true) :
    2 ^ t * (r + 2 * t) * tau IsEdge ≤ lits D := by
  classical
  let inSl : (Fin t → Bool) → List Lit → Bool := fun i T =>
    decide (Consistent T ∧ ∀ l ∈ zterm d t (wOf i), l ∈ T)
  -- the slices are disjoint
  have hdisj : ∀ T i j, inSl i T = true → inSl j T = true → i = j := by
    intro T i j hi hj
    simp only [inSl, decide_eq_true_eq] at hi hj
    funext k
    have h1 := hi.2 (d + k.1, i k) (by
      simp only [zterm, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨k.1, k.2, by simp [wOf]⟩)
    have h2 := hj.2 (d + k.1, j k) (by
      simp only [zterm, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨k.1, k.2, by simp [wOf]⟩)
    exact hi.1 _ h1 _ h2 rfl
  have hsum := sum_lits_filter_le inSl hdisj D
  -- terms of `D` imply `G`, hence `P`
  have hTG : ∀ T ∈ D, ∀ a, TSat a T → (gFml P R d t).eval a = true :=
    fun T hT a ha => (hD a).1 ⟨T, hT, ha⟩
  have hTP : ∀ T ∈ D, ∀ a, TSat a T → P.eval a = true := fun T hT a ha =>
    ((eval_gFml P R d t a).1 (hTG T hT a ha)).1
  -- each slice
  have hslice : ∀ i, tau IsEdge * (r + 2 * t) ≤ lits (D.filter (inSl i)) := by
    intro i
    let Di := D.filter (inSl i)
    have hmemDi : ∀ T ∈ Di, T ∈ D ∧ Consistent T ∧ ∀ l ∈ zterm d t (wOf i), l ∈ T := by
      intro T hT
      rw [List.mem_filter] at hT
      simp only [inSl, decide_eq_true_eq] at hT
      exact ⟨hT.1, hT.2⟩
    -- every term of the slice contains a code and the `2t` literals of `z`
    have hlen : ∀ T ∈ Di, r + 2 * t ≤ T.length := by
      intro T hT
      obtain ⟨hTD, hcons, hz⟩ := hmemDi T hT
      obtain ⟨u, hu⟩ := h.subcube T hcons (hTP T hTD)
      have hnd : (code u ++ zterm d t (wOf i)).Nodup := by
        rw [List.nodup_append]
        refine ⟨h.code_nodup u, zterm_nodup d t _, fun l hl l' hl' he => ?_⟩
        have h1 := h.code_vars u l hl
        have h2 := mem_zterm_fst hl'
        rw [he] at h1; omega
      have hsub : (code u ++ zterm d t (wOf i)).toFinset ⊆ T.toFinset := by
        intro l hl
        rw [List.mem_toFinset, List.mem_append] at hl
        rw [List.mem_toFinset]
        rcases hl with hl | hl
        · exact hu l hl
        · exact hz l hl
      have := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd, List.length_append, h.code_len u,
        zterm_length] at this
      exact this.trans (List.toFinset_card_le T)
    -- the chosen vertices form a cover
    let pick : List Lit → Option V := fun T =>
      if hh : ∃ u, ∀ l ∈ code u, l ∈ T then some (Classical.choose hh) else none
    let C : Finset V := (Di.filterMap pick).toFinset
    have hC : IsCover IsEdge C := by
      intro e he
      obtain ⟨x, hR, hx⟩ := h.rep e he
      let a : ℕ → Bool := fun v =>
        if v < d then x v else if v < d + t then wOf i (v - d) else wOf i (v - d - t)
      have hax : ∀ v < d, a v = x v := fun v hv => by simp [a, hv]
      have hRa : R.eval a = true := by
        rw [eval_congr (fun v hv => hax v (h.varsR v hv))]; exact hR
      have hza : ∀ k < t, a (d + k) = wOf i k ∧ a (d + t + k) = wOf i k := fun k hk => by
        refine ⟨?_, ?_⟩
        · simp only [a, show ¬ d + k < d by omega, show d + k < d + t by omega, ↓reduceIte]
          congr 1; omega
        · simp only [a, show ¬ d + t + k < d by omega, show ¬ d + t + k < d + t by omega,
            ↓reduceIte]
          congr 1; omega
      have hGa : (gFml P R d t).eval a = true := by
        rw [eval_gFml]
        refine ⟨h.R_P a hRa, Or.inr fun k hk => ?_⟩
        rw [(hza k hk).1, (hza k hk).2]
      obtain ⟨T, hTD, hTa⟩ := (hD a).2 hGa
      have hcons : Consistent T := consistent_of_tsat hTa
      -- `T` fixes all of `z`
      have hz : ∀ l ∈ zterm d t (wOf i), l ∈ T := by
        rintro ⟨v, b⟩ hl
        have hlz : a v = b := (tsat_zterm.2 hza) _ hl
        by_cases hm : ∃ c, (v, c) ∈ T
        · obtain ⟨c, hc⟩ := hm
          have hac : a v = c := hTa _ hc
          rw [← hac, hlz] at hc
          exact hc
        · exfalso
          simp only [not_exists] at hm
          let a' := Function.update a v (!a v)
          have hTa' : TSat a' T := by
            intro l' hl'
            have hne : l'.1 ≠ v := fun he => hm l'.2 (by rw [← he]; exact hl')
            simp only [a', Function.update_of_ne hne]
            exact hTa l' hl'
          have hGa' := (eval_gFml P R d t a').1 (hTG T hTD a' hTa')
          have hd : d ≤ v := mem_zterm_fst hl
          have hRa' : R.eval a' = true := by
            rw [eval_congr (fun w hw => show a' w = a w from
              Function.update_of_ne (by have := h.varsR w hw; omega) _ _)]
            exact hRa
          rcases hGa'.2 with hR' | hdiag
          · rw [hRa'] at hR'; exact Bool.noConfusion hR'
          · simp only [zterm, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq] at hl
            rcases hl with ⟨k, hk, rfl, -⟩ | ⟨k, hk, rfl, -⟩
            · have := hdiag k hk
              simp only [a', Function.update_self,
                Function.update_of_ne (show d + t + k ≠ d + k by omega)] at this
              rw [(hza k hk).1, (hza k hk).2] at this
              cases hw : wOf i k <;> simp [hw] at this
            · have := hdiag k hk
              simp only [a', Function.update_self,
                Function.update_of_ne (show d + k ≠ d + t + k by omega)] at this
              rw [(hza k hk).1, (hza k hk).2] at this
              cases hw : wOf i k <;> simp [hw] at this
      have hTDi : T ∈ Di := List.mem_filter.2 ⟨hTD, by simp only [inSl, decide_eq_true_eq]; exact ⟨hcons, hz⟩⟩
      have hh : ∃ u, ∀ l ∈ code u, l ∈ T := h.subcube T hcons (hTP T hTD)
      refine ⟨Classical.choose hh, hx _ fun l hl => ?_, ?_⟩
      · have := hTa l (Classical.choose_spec hh l hl)
        rw [← hax l.1 (h.code_vars _ l hl)]; exact this
      · rw [List.mem_toFinset, List.mem_filterMap]
        exact ⟨T, hTDi, by simp only [pick, hh, ↓reduceDIte]⟩
    have hcard : tau IsEdge ≤ Di.length :=
      (tau_le hC).trans ((List.toFinset_card_le _).trans (List.length_filterMap_le _ _))
    have := length_mul_le_lits hlen
    calc tau IsEdge * (r + 2 * t) ≤ Di.length * (r + 2 * t) := Nat.mul_le_mul_right _ hcard
      _ ≤ lits Di := this
  calc 2 ^ t * (r + 2 * t) * tau IsEdge
      = ∑ _i : Fin t → Bool, tau IsEdge * (r + 2 * t) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi_const, Fintype.card_bool,
          smul_eq_mul]
        ring
    _ ≤ ∑ i, lits (D.filter (inSl i)) := Finset.sum_le_sum fun i _ => hslice i
    _ ≤ lits D := hsum

/-- **Inequality (1), lower bound, for `dnf`.** -/
theorem gap_lower_dnf (h : GapHyp IsEdge code P R d r) (t : ℕ) :
    2 ^ t * (r + 2 * t) * tau IsEdge ≤ dnf (gFml P R d t) := by
  obtain ⟨D, hD, he⟩ := dnf_spec (gFml P R d t)
  rw [← he]
  exact gap_lower h t hD.1

/-! ### The upper bound -/

omit [DecidableEq V] in
/-- **Inequality (1), upper bound: `dnf G ≤ L τ + d 2ᵈ`.** For each vertex of a minimum cover and
each `w`, the term fixing the vertex block and `z = (w, w)`; for each `x` with `P ∧ ¬R`, the term
fixing `x`. -/
theorem gap_upper (h : GapHyp IsEdge code P R d r) (t : ℕ) :
    dnf (gFml P R d t) ≤ 2 ^ t * (r + 2 * t) * tau IsEdge + d * 2 ^ d := by
  classical
  obtain ⟨C, hC, hcard⟩ := tau_spec h.exists_cover
  let W : List (ℕ → Bool) := assigns (List.range t)
  let D₁ : List (List Lit) := C.toList.flatMap fun u => W.map fun w => code u ++ zterm d t w
  let X : List (ℕ → Bool) := (assigns (List.range d)).filter fun x => P.eval x && !R.eval x
  let D₂ : List (List Lit) := X.map (fixTerm (List.range d))
  refine (dnf_le (D := D₁ ++ D₂) fun a => ?_).trans ?_
  · rw [eval_gFml]
    constructor
    · rintro ⟨T, hT, hTa⟩
      rw [List.mem_append] at hT
      rcases hT with hT | hT
      · simp only [D₁, List.mem_flatMap, List.mem_map] at hT
        obtain ⟨u, -, w, -, rfl⟩ := hT
        have h1 : TSat a (code u) := fun l hl => hTa l (List.mem_append_left _ hl)
        have h2 : TSat a (zterm d t w) := fun l hl => hTa l (List.mem_append_right _ hl)
        refine ⟨h.code_P u a h1, Or.inr fun k hk => ?_⟩
        rw [(tsat_zterm.1 h2 k hk).1, (tsat_zterm.1 h2 k hk).2]
      · simp only [D₂, X, List.mem_map, List.mem_filter, Bool.and_eq_true,
          Bool.not_eq_true'] at hT
        obtain ⟨x, ⟨-, hP, hR⟩, rfl⟩ := hT
        rw [tsat_fixTerm] at hTa
        have hag : ∀ v, v < d → a v = x v := fun v hv => hTa v (List.mem_range.2 hv)
        refine ⟨?_, Or.inl ?_⟩
        · rw [eval_congr (fun v hv => hag v (h.varsP v hv))]; exact hP
        · rw [eval_congr (fun v hv => hag v (h.varsR v hv))]; exact hR
    · rintro ⟨hP, hR | hdiag⟩
      · refine ⟨fixTerm (List.range d) (restr (List.range d) a), List.mem_append_right _ ?_, ?_⟩
        · have hrs : ∀ g : Fml, (∀ v ∈ g.vars, v < d) →
              g.eval (restr (List.range d) a) = g.eval a := fun g hg =>
            eval_congr (fun v hv => by simp [restr, hg v hv])
          simp only [D₂, X, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨_, ⟨restr_mem_assigns _ a, by rw [hrs P h.varsP]; exact hP,
            by rw [hrs R h.varsR]; exact hR⟩, rfl⟩
        · rw [tsat_fixTerm]
          intro v hv
          simp [restr, hv]
      · by_cases hRa : R.eval a = true
        · obtain ⟨e, he, hcode⟩ := h.cover a hRa
          obtain ⟨u, hue, huC⟩ := hC e he
          let w : ℕ → Bool := restr (List.range t) fun k => a (d + k)
          refine ⟨code u ++ zterm d t w, List.mem_append_left _ ?_, fun l hl => ?_⟩
          · simp only [D₁, List.mem_flatMap, List.mem_map]
            exact ⟨u, Finset.mem_toList.2 huC, w, restr_mem_assigns _ _, rfl⟩
          · rw [List.mem_append] at hl
            rcases hl with hl | hl
            · exact hcode u hue l hl
            · refine (tsat_zterm.2 fun k hk => ?_) l hl
              have hw : w k = a (d + k) := by simp [w, restr, hk]
              exact ⟨hw.symm, by rw [hw]; exact (hdiag k hk).symm⟩
        · refine ⟨fixTerm (List.range d) (restr (List.range d) a), List.mem_append_right _ ?_, ?_⟩
          · have hrs : ∀ g : Fml, (∀ v ∈ g.vars, v < d) →
                g.eval (restr (List.range d) a) = g.eval a := fun g hg =>
              eval_congr (fun v hv => by simp [restr, hg v hv])
            simp only [D₂, X, List.mem_map, List.mem_filter, Bool.and_eq_true,
              Bool.not_eq_true']
            refine ⟨_, ⟨restr_mem_assigns _ a, by rw [hrs P h.varsP]; exact hP,
              by rw [hrs R h.varsR]; simpa using hRa⟩, rfl⟩
          · rw [tsat_fixTerm]
            intro v hv
            simp [restr, hv]
  · -- the cost
    have h1 : lits D₁ = C.card * (2 ^ t * (r + 2 * t)) := by
      have hW : W.length = 2 ^ t := by simp [W, length_assigns]
      have hinner : ∀ u, lits (W.map fun w => code u ++ zterm d t w) = 2 ^ t * (r + 2 * t) := by
        intro u
        have : ∀ L : List (ℕ → Bool),
            lits (L.map fun w => code u ++ zterm d t w) = L.length * (r + 2 * t) := by
          intro L
          induction L with
          | nil => simp
          | cons w L ih =>
            simp only [List.map_cons, lits_cons, List.length_append, h.code_len u,
              zterm_length, ih, List.length_cons]
            ring
        rw [this, hW]
      have : ∀ L : List V, lits (L.flatMap fun u => W.map fun w => code u ++ zterm d t w) =
          L.length * (2 ^ t * (r + 2 * t)) := by
        intro L
        induction L with
        | nil => simp
        | cons u L ih =>
          simp only [List.flatMap_cons, lits_append, hinner u, ih, List.length_cons]
          ring
      simp only [D₁]
      rw [this, Finset.length_toList]
    have h2 : lits D₂ ≤ d * 2 ^ d := by
      have hX : X.length ≤ 2 ^ d := by
        have := List.length_filter_le (fun x => P.eval x && !R.eval x) (assigns (List.range d))
        rw [length_assigns, List.length_range] at this
        exact this
      have : ∀ L : List (ℕ → Bool), lits (L.map (fixTerm (List.range d))) = L.length * d := by
        intro L
        induction L with
        | nil => simp
        | cons x L ih =>
          simp only [List.map_cons, lits_cons, ih, List.length_cons, fixTerm, List.length_map,
            List.length_range]
          ring
      simp only [D₂]
      rw [this]
      calc X.length * d ≤ 2 ^ d * d := Nat.mul_le_mul_right _ hX
        _ = d * 2 ^ d := Nat.mul_comm _ _
    rw [lits_append, h1, hcard]
    have : tau IsEdge * (2 ^ t * (r + 2 * t)) = 2 ^ t * (r + 2 * t) * tau IsEdge := by ring
    omega

/-- For `t = d + 1`, `d 2ᵈ < L`, so inequality (1) separates `τ` from `τ + 1`. -/
theorem gap_lt (d r : ℕ) : d * 2 ^ d < 2 ^ (d + 1) * (r + 2 * (d + 1)) := by
  have h : d < 2 * (r + 2 * (d + 1)) := by omega
  calc d * 2 ^ d < 2 * (r + 2 * (d + 1)) * 2 ^ d :=
        Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos d)
    _ = 2 ^ (d + 1) * (r + 2 * (d + 1)) := by ring

end Hypergraph

end CF

end OpenProblems
