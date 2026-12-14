import CQC.Shape
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Section 9, part 1: fragments over one binary relation

Every atom `R(x₁, …, x_k)` is replaced by a fragment over a single binary relation `E` (named
`0`): a tuple vertex `z`, position vertices `p_j`, the edges `z p_j` and `p_j x_j` (each as
`E(u,v) ∧ E(v,u)`), and a fresh copy of a *tag* graph attached at `z`, at every `p_j` and at every
argument occurrence `x_j`. Only the argument vertices are shared between fragments.

* `count_subst`: for every bag database `G` over `E`, `#F_Q(G) = #Q(D_G)`, where `D_G` gives each
  tuple the number of homomorphisms of the fragment with its arguments fixed (`fragDB`).
* `bagContained_iff`: containment may equivalently quantify over all (not necessarily finite)
  databases on finite domains.
* `bin_pos`: hence `Q₁ ⊆ Q₂` implies `F_{Q₁} ⊆ F_{Q₂}` under bag semantics (the positive direction
  of Section 9; no property of the tags is needed beyond the absence of isolated vertices).

The tags are the explicit graphs of Lemma 6: `H_i = K_{i+2}` joined to the Mycielski graph
`J_{2(s-i-1)+2}` (`tagAdj`).
-/

open Finset

namespace CQC

/-! ### Finite databases suffice -/

theorem allSome_length {α : Type} : ∀ {l : List (Option α)} {t : List α}, allSome l = some t →
    t.length = l.length
  | [], t, h => by simp [allSome] at h; subst h; rfl
  | none :: _, _, h => by simp [allSome] at h
  | some a :: l, t, h => by
    simp only [allSome, Option.map_eq_some_iff] at h
    obtain ⟨t', h', rfl⟩ := h
    simp [allSome_length h']

/-- `#Q(D)` only depends on the multiplicities of tuples of the lengths of the atoms. -/
theorem count_congr {R V Dom : Type} [DecidableEq V] [Fintype Dom] (Q : CQ R V) (D D' : DB R Dom)
    (h : ∀ a ∈ Q, ∀ l : List Dom, l.length = a.2.length → D a.1 l = D' a.1 l) :
    Q.count D = Q.count D' := by
  unfold CQ.count
  apply Finset.sum_congr rfl
  intro f _
  congr 1
  apply List.map_congr_left
  intro a ha
  unfold CQ.dbAt
  split
  · next t ht =>
    have := allSome_length ht
    simp only [List.length_map] at this
    exact h a ha t this
  · rfl

/-- **Containment over finite databases is containment over all databases** (on finite
domains): a database can be restricted to the finitely many tuples the queries can read. -/
theorem bagContained_iff {R V₁ V₂ : Type} [DecidableEq R] [DecidableEq V₁] [DecidableEq V₂]
    {Q₁ : CQ R V₁} {Q₂ : CQ R V₂} :
    BagContained Q₁ Q₂ ↔
      ∀ (Dom : Type) [Fintype Dom] (D : DB R Dom), Q₁.count D ≤ Q₂.count D := by
  constructor
  · intro h Dom _ D
    classical
    let sig : Finset (R × ℕ) := ((Q₁.map fun a => (a.1, a.2.length)) ++
      (Q₂.map fun a => (a.1, a.2.length))).toFinset
    let D' : DB R Dom := fun r l => if (r, l.length) ∈ sig then D r l else 0
    have hfin : D'.Finite := by
      refine ⟨sig.biUnion fun p => (univ : Finset (Fin p.2 → Dom)).image
        fun d => (p.1, List.ofFn d), ?_⟩
      intro r l hl
      simp only [D'] at hl
      split_ifs at hl with hs
      · rw [mem_biUnion]
        refine ⟨_, hs, mem_image.mpr ⟨fun i => l.get (Fin.cast (by simp) i), mem_univ _, ?_⟩⟩
        simp only [Prod.mk.injEq, true_and]
        exact (List.ofFn_congr (by simp) l.get).symm.trans (List.ofFn_get l)
      · exact absurd rfl hl
    have e₁ : Q₁.count D' = Q₁.count D := by
      apply count_congr
      intro a ha l hl
      simp only [D', sig, List.mem_toFinset, List.mem_append, List.mem_map]
      rw [ite_eq_left (Or.inl ⟨a, ha, by rw [hl]⟩)]
    have e₂ : Q₂.count D' = Q₂.count D := by
      apply count_congr
      intro a ha l hl
      simp only [D', sig, List.mem_toFinset, List.mem_append, List.mem_map]
      rw [ite_eq_left (Or.inr ⟨a, ha, by rw [hl]⟩)]
    rw [← e₁, ← e₂]
    exact h Dom D' hfin
  · intro h Dom _ D _
    exact h Dom D

/-! ### Substituting fragments for atoms -/

section Subst

variable {W : Type} [Fintype W] [DecidableEq W]
variable {P : ℕ → ℕ → Type} [∀ r k, Fintype (P r k)] [∀ r k, DecidableEq (P r k)]
variable (Frag : (r k : ℕ) → CQ ℕ (Fin k ⊕ P r k))

/-- The private variables of the substituted query: those of the fragment of each atom. -/
abbrev SubV (P : ℕ → ℕ → Type) (Q : CQ ℕ W) : Type :=
  Σ i : Fin Q.length, P (Q.get i).1 (Q.get i).2.length

/-- The fragment of the atom number `i`, on the variables of `Q` and its own private variables. -/
def substAtom (Q : CQ ℕ W) (i : Fin Q.length) : CQ ℕ (W ⊕ SubV P Q) :=
  (Frag (Q.get i).1 (Q.get i).2.length).rename
    (Sum.elim (fun j => Sum.inl ((Q.get i).2.get j)) fun p => Sum.inr ⟨i, p⟩)

/-- **The query `F_Q`**: every atom replaced by its fragment. -/
def subst (Q : CQ ℕ W) : CQ ℕ (W ⊕ SubV P Q) := (List.finRange Q.length).flatMap (substAtom Frag Q)

/-- The fragment multiplicities `D_G`: the number of extensions of the fragment of `R` with its
arguments fixed. -/
def fragDB {Dom : Type} [Fintype Dom] (G : DB ℕ Dom) : DB ℕ Dom := fun r l =>
  ∑ g : P r l.length → Dom, (Frag r l.length).weight G (Sum.elim l.get g)

omit [Fintype W] [DecidableEq W] in
theorem fragDB_eq {Dom : Type} [Fintype Dom] (G : DB ℕ Dom) (r k : ℕ) (l : List Dom)
    (h : l.length = k) : fragDB Frag G r l =
      ∑ g : P r k → Dom, (Frag r k).weight G (Sum.elim (fun j => l.get (Fin.cast h.symm j)) g) := by
  subst h
  rfl

theorem weight_eq_prod {R V Dom : Type} [DecidableEq V] (Q : CQ R V) (D : DB R Dom) (F : V → Dom) :
    Q.weight D F = ∏ i : Fin Q.length, D (Q.get i).1 ((Q.get i).2.map F) := by
  unfold CQ.weight
  rw [Fin.prod_univ_def]
  have : ((List.finRange Q.length).map fun i => D (Q.get i).1 ((Q.get i).2.map F)) =
      ((List.finRange Q.length).map Q.get).map (fun a => D a.1 (a.2.map F)) := by
    rw [List.map_map]; rfl
  rw [this, ← List.ofFn_eq_map, List.ofFn_get]

/-- **`#F_Q(G) = #Q(D_G)`.** -/
theorem count_subst (Q : CQ ℕ W) (σ : W → W) (hσ : ∀ w, σ w ∈ Q.vars)
    (hσv : ∀ v ∈ Q.vars, σ v = v) (hF : ∀ a ∈ Q, ∀ v, v ∈ (Frag a.1 a.2.length).vars)
    {Dom : Type} [Fintype Dom] [DecidableEq Dom] (G : DB ℕ Dom) :
    (subst Frag Q).count G = Q.count (fragDB Frag G) := by
  let σ' : W ⊕ SubV P Q → W ⊕ SubV P Q := Sum.elim (fun w => Sum.inl (σ w)) Sum.inr
  have hmem : ∀ i (u : Fin (Q.get i).2.length ⊕ P (Q.get i).1 (Q.get i).2.length),
      (Sum.elim (fun j => (Sum.inl ((Q.get i).2.get j) : W ⊕ SubV P Q)) (fun p => Sum.inr ⟨i, p⟩)) u ∈
        (subst Frag Q).vars := by
    intro i u
    rw [CQ.mem_vars]
    obtain ⟨b, hb, hub⟩ := CQ.mem_vars.mp (hF _ (List.get_mem Q i) u)
    refine ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_map.mpr ⟨b, hb, rfl⟩⟩, List.mem_map.mpr ⟨u, hub, rfl⟩⟩
  have hσ' : ∀ v, σ' v ∈ (subst Frag Q).vars := by
    intro v
    rcases v with w | ⟨i, p⟩
    · obtain ⟨a, ha, hwa⟩ := CQ.mem_vars.mp (hσ w)
      obtain ⟨i, rfl⟩ := List.get_of_mem ha
      obtain ⟨j, hj⟩ := List.get_of_mem hwa
      have := hmem i (Sum.inl j)
      simp only [Sum.elim_inl] at this
      rw [hj] at this
      exact this
    · exact hmem i (Sum.inr p)
  have hσv' : ∀ v ∈ (subst Frag Q).vars, σ' v = v := by
    intro v hv
    obtain ⟨a, ha, hva⟩ := CQ.mem_vars.mp hv
    obtain ⟨i, -, hai⟩ := List.mem_flatMap.mp ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hai
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hva
    rcases u with j | p
    · simp only [Sum.elim_inl, σ']
      rw [hσv _ (CQ.mem_vars.mpr ⟨_, List.get_mem Q i, List.get_mem _ j⟩)]
    · rfl
  rw [CQ.count_eq_sigma (subst Frag Q) G σ' hσ' hσv', CQ.count_eq_sigma Q (fragDB Frag G) σ hσ hσv]
  rw [← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ Dom).symm _ _ (fun _ => rfl),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro F₀ _
  have hcons : ∀ g : SubV P Q → Dom,
      (∀ v, (Equiv.sumArrowEquivProdArrow _ _ Dom).symm (F₀, g) v =
        (Equiv.sumArrowEquivProdArrow _ _ Dom).symm (F₀, g) (σ' v)) ↔ ∀ w, F₀ w = F₀ (σ w) := by
    intro g
    constructor
    · intro h w; exact h (Sum.inl w)
    · intro h v
      rcases v with w | p
      · exact h w
      · rfl
  simp only [hcons]
  split_ifs with hc
  · -- the weight of `F_Q` factorizes over the atoms
    have hw : ∀ g : SubV P Q → Dom, (subst Frag Q).weight G
        ((Equiv.sumArrowEquivProdArrow _ _ Dom).symm (F₀, g)) =
        ∏ i : Fin Q.length, (Frag (Q.get i).1 (Q.get i).2.length).weight G
          (Sum.elim (fun j => F₀ ((Q.get i).2.get j)) (fun p => g ⟨i, p⟩)) := by
      intro g
      rw [subst, Prop5.weight_flatMap, Fin.prod_univ_def]
      congr 1
      apply List.map_congr_left
      intro i _
      rw [substAtom, Prop5.weight_rename]
      congr 1
      funext u
      rcases u with j | p <;> rfl
    simp only [hw]
    calc ∑ g : SubV P Q → Dom, ∏ i, (Frag (Q.get i).1 (Q.get i).2.length).weight G
          (Sum.elim (fun j => F₀ ((Q.get i).2.get j)) fun p => g ⟨i, p⟩)
        = ∑ x : (∀ i : Fin Q.length, P (Q.get i).1 (Q.get i).2.length → Dom),
            ∏ i, (Frag (Q.get i).1 (Q.get i).2.length).weight G
              (Sum.elim (fun j => F₀ ((Q.get i).2.get j)) (x i)) :=
          Fintype.sum_equiv (Equiv.piCurry fun (i : Fin Q.length) _ => Dom) _ _ (fun _ => rfl)
      _ = ∏ i, ∑ y : P (Q.get i).1 (Q.get i).2.length → Dom,
            (Frag (Q.get i).1 (Q.get i).2.length).weight G
              (Sum.elim (fun j => F₀ ((Q.get i).2.get j)) y) :=
          (Fintype.prod_sum (fun (i : Fin Q.length) (y : P (Q.get i).1 (Q.get i).2.length → Dom) =>
            (Frag (Q.get i).1 (Q.get i).2.length).weight G
              (Sum.elim (fun j => F₀ ((Q.get i).2.get j)) y))).symm
      _ = Q.weight (fragDB Frag G) F₀ := by
          rw [weight_eq_prod]
          apply Finset.prod_congr rfl
          intro i _
          rw [fragDB_eq Frag G _ (Q.get i).2.length _ (List.length_map _)]
          apply Finset.sum_congr rfl
          intro g _
          congr 1
          funext u
          rcases u with j | p
          · simp [List.get_eq_getElem]
          · rfl
  · simp

end Subst

/-! ### Tags (Lemma 6) -/

/-- Number of vertices of the Mycielski graph `J_{k+2}`. -/
def jSize : ℕ → ℕ
  | 0 => 2
  | k + 1 => 2 * jSize k + 1

/-- Adjacency of the Mycielski graphs: `J_2 = K_2`, and `J_{k+3}` is obtained from `J_{k+2}` by
adding a duplicate of every vertex (adjacent to the old neighbours of the original) and an apex
adjacent to all duplicates. -/
def jAdj : ℕ → ℕ → ℕ → Bool
  | 0, u, v => (u == 0 && v == 1) || (u == 1 && v == 0)
  | k + 1, u, v =>
    if u < jSize k && v < jSize k then jAdj k u v
    else if u < jSize k && jSize k ≤ v && v < 2 * jSize k then jAdj k u (v - jSize k)
    else if jSize k ≤ u && u < 2 * jSize k && v < jSize k then jAdj k (u - jSize k) v
    else if jSize k ≤ u && u < 2 * jSize k && v == 2 * jSize k then true
    else if u == 2 * jSize k && jSize k ≤ v && v < 2 * jSize k then true
    else false

/-- Number of vertices of the tag `H_i` among `s` tags: `K_{i+2}` joined to `J_{2(s-i-1)+2}`. -/
def tagSz (s i : ℕ) : ℕ := (i + 2) + jSize (2 * (s - (i + 1)))

/-- Adjacency of the tag `H_i` among `s` tags; the root is vertex `0` (a clique vertex). -/
def tagAdj (s i u v : ℕ) : Bool :=
  if u < i + 2 && v < i + 2 then u != v
  else if u < tagSz s i && v < tagSz s i then
    (if u < i + 2 || v < i + 2 then true else jAdj (2 * (s - (i + 1))) (u - (i + 2)) (v - (i + 2)))
  else false

theorem tagSz_pos (s i : ℕ) : 2 ≤ tagSz s i := by unfold tagSz; omega

/-- Tags have no isolated vertices. -/
theorem tagAdj_nonisolated (s i u : ℕ) (hu : u < tagSz s i) : ∃ v < tagSz s i, tagAdj s i u v = true := by
  by_cases hc : u < i + 2
  · refine ⟨if u = 0 then 1 else 0, ?_, ?_⟩
    · split_ifs <;> unfold tagSz <;> omega
    · unfold tagAdj
      split_ifs with h0 <;> simp_all
  · refine ⟨0, by unfold tagSz; omega, ?_⟩
    unfold tagAdj
    have : u < tagSz s i := hu
    simp [hc, this, (by unfold tagSz; omega : 0 < tagSz s i)]

/-! ### The fragments -/

/-- Type codes: values, tuples of the relation `r`, position `j` of the relation `r`. -/
def tyVal : ℕ := 0
/-- Type code of the tuples of `r`. -/
def tyTup (r : ℕ) : ℕ := 2 * r + 1
/-- Type code of the position `j` of `r`. -/
def tyPos (r j : ℕ) : ℕ := 2 * Nat.pair r j + 2

/-- The tag copies of a fragment of arity `k`: at `z`, at each `p_j`, at each argument `x_j`. -/
abbrev TagIdx (k : ℕ) : Type := Unit ⊕ Fin k ⊕ Fin k

/-- The type of a tag copy. -/
def TagIdx.ty (r : ℕ) {k : ℕ} : TagIdx k → ℕ
  | .inl _ => tyTup r
  | .inr (.inl j) => tyPos r j
  | .inr (.inr _) => tyVal

/-- The private variables of the fragment of `R` (arity `k`), with `s` tags: `z`, the `p_j`, and the
non-root vertices of the tag copies. -/
abbrev FPriv (s r k : ℕ) : Type := Unit ⊕ Fin k ⊕ (Σ τ : TagIdx k, Fin (tagSz s (τ.ty r) - 1))

instance (s r k : ℕ) : DecidableEq (FPriv s r k) :=
  inferInstanceAs (DecidableEq (Unit ⊕ Fin k ⊕ (Σ τ : TagIdx k, Fin (tagSz s (τ.ty r) - 1))))

instance (s r k : ℕ) : Fintype (FPriv s r k) :=
  inferInstanceAs (Fintype (Unit ⊕ Fin k ⊕ (Σ τ : TagIdx k, Fin (tagSz s (τ.ty r) - 1))))

instance (s r k : ℕ) : DecidableEq (Fin k ⊕ FPriv s r k) := inferInstance

variable (s : ℕ)

/-- The vertex attached to a tag copy (its root). -/
def att {r k : ℕ} : TagIdx k → Fin k ⊕ FPriv s r k
  | .inl _ => Sum.inr (Sum.inl ())
  | .inr (.inl j) => Sum.inr (Sum.inr (Sum.inl j))
  | .inr (.inr j) => Sum.inl j

/-- Vertex `u` of the tag copy `τ`, as a variable of the fragment. -/
def tv {r k : ℕ} (τ : TagIdx k) (u : Fin (tagSz s (τ.ty r))) : Fin k ⊕ FPriv s r k :=
  if h : u.1 = 0 then att s τ else Sum.inr (Sum.inr (Sum.inr ⟨τ, ⟨u.1 - 1, by omega⟩⟩))

/-- The edges of a tag copy (both orientations of every edge occur, since the tags are
symmetric). -/
def tagAtoms {r k : ℕ} (τ : TagIdx k) : CQ ℕ (Fin k ⊕ FPriv s r k) :=
  (List.finRange (tagSz s (τ.ty r))).flatMap fun (u : Fin (tagSz s (τ.ty r))) =>
    (List.finRange (tagSz s (τ.ty r))).filterMap fun (v : Fin (tagSz s (τ.ty r))) =>
      if tagAdj s (τ.ty r) u.1 v.1 then some (0, [tv s τ u, tv s τ v]) else none

/-- All tag copies of a fragment. -/
def allTags (k : ℕ) : List (TagIdx k) :=
  Sum.inl () :: ((List.finRange k).map fun j => Sum.inr (Sum.inl j)) ++
    (List.finRange k).map fun j => Sum.inr (Sum.inr j)

/-- The skeleton of a fragment: edges `z p_j` and `p_j x_j`, in both orientations. -/
def skelAtoms (r k : ℕ) : CQ ℕ (Fin k ⊕ FPriv s r k) :=
  (List.finRange k).flatMap fun j =>
    let z : Fin k ⊕ FPriv s r k := Sum.inr (Sum.inl ())
    let p : Fin k ⊕ FPriv s r k := Sum.inr (Sum.inr (Sum.inl j))
    let x : Fin k ⊕ FPriv s r k := Sum.inl j
    [(0, [z, p]), (0, [p, z]), (0, [p, x]), (0, [x, p])]

/-- **The fragment of an atom `R(x₁, …, x_k)`.** -/
def frag (r k : ℕ) : CQ ℕ (Fin k ⊕ FPriv s r k) :=
  skelAtoms s r k ++ (allTags k).flatMap (tagAtoms s)

theorem mem_tagAtoms_vars {r k : ℕ} (τ : TagIdx k) (u : Fin (tagSz s (τ.ty r))) :
    tv s τ u ∈ (frag s r k).vars := by
  obtain ⟨v, hv, hadj⟩ := tagAdj_nonisolated s (τ.ty r) u.1 u.2
  rw [CQ.mem_vars]
  refine ⟨(0, [tv s τ u, tv s τ ⟨v, hv⟩]), ?_, by simp⟩
  unfold frag
  rw [List.mem_append]
  right
  rw [List.mem_flatMap]
  refine ⟨τ, ?_, ?_⟩
  · rcases τ with ⟨⟩ | j | j <;> simp [allTags]
  · unfold tagAtoms
    rw [List.mem_flatMap]
    refine ⟨u, List.mem_finRange _, ?_⟩
    rw [List.mem_filterMap]
    exact ⟨⟨v, hv⟩, List.mem_finRange _, by simp [hadj]⟩

/-- **Every variable of a fragment occurs in it** (for arity `≥ 1`, or for the tag vertices). -/
theorem frag_vars (r k : ℕ) (v : Fin k ⊕ FPriv s r k) : v ∈ (frag s r k).vars := by
  rcases v with j | ⟨⟩ | j | ⟨τ, u⟩
  · rw [CQ.mem_vars]
    refine ⟨(0, [Sum.inr (Sum.inr (Sum.inl j)), Sum.inl j]), ?_, by simp⟩
    unfold frag skelAtoms
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.mem_nil_iff]
    exact Or.inl ⟨j, by simp⟩
  · have := mem_tagAtoms_vars s (r := r) (Sum.inl () : TagIdx k) ⟨0, by have := tagSz_pos s (tyTup r); simp [TagIdx.ty]; omega⟩
    simpa [tv, att] using this
  · rw [CQ.mem_vars]
    refine ⟨(0, [Sum.inr (Sum.inl ()), Sum.inr (Sum.inr (Sum.inl j))]), ?_, by simp⟩
    unfold frag skelAtoms
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.mem_nil_iff]
    exact Or.inl ⟨j, by simp⟩
  · have := mem_tagAtoms_vars s (r := r) τ ⟨u.1 + 1, by omega⟩
    simpa [tv] using this

end CQC

namespace CQC

/-! ### The positive direction for the queries of Proposition 5 -/

namespace Prop5

variable {n : ℕ} (S T : List (Finset (Fin n)))

theorem Q1_vars (w : Fin (T.length + 1) × Fin n) : w ∈ (Q1 S T).vars := by
  obtain ⟨c, k⟩ := w
  rw [CQ.mem_vars]
  refine ⟨(0, (List.finRange n).map fun k => (c, k)), ?_,
    List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩⟩
  exact List.mem_flatMap.mpr ⟨c, List.mem_finRange c, mem_block_R S _⟩

/-- The representative map of `Q₂`. -/
def σ2 : W2 S T → W2 S T
  | Sum.inl v => Sum.inl (pvar T v.1 v.2)
  | Sum.inr e => Sum.inr e

theorem mem_vars_Q2 (w : W2 S T) : w ∈ (Q2 S T).vars ↔
    (∃ v, w = Sum.inl v ∧ v ∈ (pathQ S T).vars) ∨ (∃ e, w = Sum.inr e) := by
  rw [CQ.mem_vars]
  simp only [Q2, CQ.rename, List.mem_append]
  constructor
  · rintro ⟨a, ha | ha, hw⟩
    · left
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      exact ⟨v, rfl, CQ.mem_vars.mpr ⟨a', ha', hv⟩⟩
    · right
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      exact ⟨v, rfl⟩
  · rintro (⟨v, rfl, hv⟩ | ⟨⟨ℓ, i⟩, rfl⟩)
    · obtain ⟨a', ha', hv'⟩ := CQ.mem_vars.mp hv
      exact ⟨_, Or.inl (List.mem_map.mpr ⟨a', ha', rfl⟩), List.mem_map.mpr ⟨v, hv', rfl⟩⟩
    · refine ⟨_, Or.inr (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨ℓ, List.mem_finRange ℓ, rfl⟩,
        rfl⟩), ?_⟩
      exact List.mem_map.mpr ⟨⟨ℓ, i⟩, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, rfl⟩

theorem σ2_mem (w : W2 S T) : σ2 S T w ∈ (Q2 S T).vars := by
  rw [mem_vars_Q2]
  rcases w with v | e
  · exact Or.inl ⟨_, rfl, pvar_mem S T v.1 v.2⟩
  · exact Or.inr ⟨e, rfl⟩

theorem σ2_fix (w : W2 S T) (hw : w ∈ (Q2 S T).vars) : σ2 S T w = w := by
  rcases (mem_vars_Q2 S T w).mp hw with ⟨v, rfl, hv⟩ | ⟨e, rfl⟩
  · obtain ⟨j, k, rfl⟩ := mem_vars_pathQ S T hv
    simp only [σ2]
    rw [pvar_pvar]
  · rfl

end Prop5

open Prop5

variable {n : ℕ} (s : ℕ) (S T : List (Finset (Fin n)))

/-- **`F_{Q₁}`**: the query `Q₁` over the single binary relation `E` (named `0`). -/
def binQ1 := subst (frag s) (Q1 S T)

/-- **`F_{Q₂}`**: the query `Q₂` over the single binary relation `E`. -/
def binQ2 := subst (frag s) (Q2 S T)

/-- **Section 9, positive direction**: `Q₁ ⊆ Q₂` implies `F_{Q₁} ⊆ F_{Q₂}` under bag semantics. -/
theorem bin_pos (h : BagContained (Q1 S T) (Q2 S T)) :
    BagContained (binQ1 s S T) (binQ2 s S T) := by
  rw [bagContained_iff] at h ⊢
  intro Dom _ G
  classical
  rw [binQ1, binQ2, count_subst (frag s) (Q1 S T) id (fun w => Q1_vars S T w) (fun _ _ => rfl)
      (fun a _ v => frag_vars s _ _ v),
    count_subst (frag s) (Q2 S T) (σ2 S T) (σ2_mem S T) (σ2_fix S T)
      (fun a _ v => frag_vars s _ _ v)]
  exact h Dom _

end CQC
