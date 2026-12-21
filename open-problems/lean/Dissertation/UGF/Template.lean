import Dissertation.UGF.Uniform
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite centered templates (manuscript 004, §"Finite centered templates")

Fix a structure `A` and normal-form data `n`. For a center `c : A`, the template is a finite set
of *nodes*. A node is a duplicate-free list of elements of `A` that starts with `c`. Its
*support* is its set of non-empty prefixes, and these prefixes are the template's *vertices*.
The manuscript's map `h_π` sends a vertex to its last element (`last`). It is one map on the
whole template, it is injective on each support, and a vertex's one-type is that of its image.
This is the "coherence" the manuscript relies on.

The root node is `[c]`. An *instance* at a node `U` is an existential requirement `r` together
with a map `g` from the outer variables of `r` onto the elements of `U`, such that the guard
`α_r` holds in `A` at `g`. The manuscript processes exactly these instances ("the outer tuple has
that exact support"). The instance yields the child `U ++ new`, where `new` lists the chosen
witness values that are not in `U`; repeated values give one new vertex. A child that adds no
element is `U` itself. Every node has length at most `width n`, so nodes stop appearing after
depth `width n`.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace UGF

open Fml

variable {τ : Vocab} {V : Type} [DecidableEq V] {A : Type u}

open scoped Classical

/-- The largest `|x̄| + |ȳ|` over the existential requirements, and at least `1`. -/
noncomputable def NF.width (n : NF τ V) : ℕ :=
  max 1 (n.I.toFinset.sup fun r => r.xs.card + r.ys.card)

theorem NF.one_le_width (n : NF τ V) : 1 ≤ n.width := le_max_left _ _

theorem NF.card_le_width {n : NF τ V} {r : ExReq τ V} (hr : r ∈ n.I) :
    r.xs.card + r.ys.card ≤ n.width :=
  le_max_of_le_right
    (Finset.le_sup (f := fun r : ExReq τ V => r.xs.card + r.ys.card) (List.mem_toFinset.2 hr))

/-! ### Supports and the map to `A` -/

/-- The last element of a vertex (the map `h_π`), with default `c`. -/
def last (c : A) (v : List A) : A := v.getLastD c

/-- The support of a node: its non-empty prefixes. -/
noncomputable def supp (U : List A) : Finset (List A) :=
  (Finset.range U.length).image fun k => U.take (k + 1)

theorem mem_supp {U v : List A} : v ∈ supp U ↔ ∃ k < U.length, U.take (k + 1) = v := by
  simp [supp]

theorem card_supp_le (U : List A) : (supp U).card ≤ U.length :=
  (Finset.card_image_le).trans (by simp)

theorem last_take (c : A) {U : List A} {k : ℕ} (hk : k < U.length) :
    last c (U.take (k + 1)) = U[k] := by
  simp [last, List.getLastD_eq_getLast?, List.getLast?_take, List.getElem?_eq_getElem hk]

theorem last_mem {c : A} {U v : List A} (hv : v ∈ supp U) : last c v ∈ U := by
  obtain ⟨k, hk, rfl⟩ := mem_supp.1 hv
  rw [last_take c hk]
  exact List.getElem_mem hk

theorem last_injOn {c : A} {U : List A} (hU : U.Nodup) {v w : List A} (hv : v ∈ supp U)
    (hw : w ∈ supp U) (h : last c v = last c w) : v = w := by
  obtain ⟨k, hk, rfl⟩ := mem_supp.1 hv
  obtain ⟨j, hj, rfl⟩ := mem_supp.1 hw
  rw [last_take c hk, last_take c hj] at h
  have := (hU.getElem_inj_iff).1 h
  subst this
  rfl

/-- The prefix of `U` ending at the first occurrence of `a`. -/
noncomputable def upto (U : List A) (a : A) : List A := U.take (U.idxOf a + 1)

theorem upto_mem_supp {U : List A} {a : A} (ha : a ∈ U) : upto U a ∈ supp U :=
  mem_supp.2 ⟨U.idxOf a, List.idxOf_lt_length_of_mem ha, rfl⟩

theorem last_upto (c : A) {U : List A} {a : A} (ha : a ∈ U) : last c (upto U a) = a := by
  rw [upto, last_take c (List.idxOf_lt_length_of_mem ha)]
  exact List.getElem_idxOf _

theorem upto_last (c : A) {U v : List A} (hU : U.Nodup) (hv : v ∈ supp U) :
    upto U (last c v) = v := by
  obtain ⟨k, hk, rfl⟩ := mem_supp.1 hv
  rw [last_take c hk, upto, hU.idxOf_getElem k hk]

theorem supp_subset_append (U W : List A) : supp U ⊆ supp (U ++ W) := by
  intro v hv
  obtain ⟨k, hk, rfl⟩ := mem_supp.1 hv
  refine mem_supp.2 ⟨k, by simp; omega, ?_⟩
  rw [List.take_append_of_le_length (by omega)]

theorem upto_append (c : A) {U W : List A} (hUW : (U ++ W).Nodup) {a : A} (ha : a ∈ U) :
    upto (U ++ W) a = upto U a := by
  have h1 : upto U a ∈ supp (U ++ W) := supp_subset_append U W (upto_mem_supp ha)
  have h2 := upto_last c hUW h1
  rwa [last_upto c ha] at h2

theorem supp_singleton (c : A) : supp [c] = {[c]} := by
  ext v
  simp [mem_supp, eq_comm]

/-! ### Instances and children -/

section Instances

variable (n : NF τ V) (I : τ.Interp A) (c : A)

/-- The assignment sending each outer variable `x` to `g x` and every other variable to `c`. -/
def extend {xs : Finset V} {F : Finset A} (g : {x // x ∈ xs} → {a // a ∈ F}) : V → A :=
  fun z => if hz : z ∈ xs then (g ⟨z, hz⟩).1 else c

theorem extend_of_mem {xs : Finset V} {F : Finset A} (g : {x // x ∈ xs} → {a // a ∈ F}) {x : V}
    (hx : x ∈ xs) : extend c g x = (g ⟨x, hx⟩).1 := dif_pos hx

/-- `g` is an instance of the requirement `r` at the node `U`: `g` is onto the elements of `U`,
and the guard of `r` holds in `A` at `g`. -/
def Valid (U : List A) (r : ExReq τ V) (g : {x // x ∈ r.xs} → {a // a ∈ U.toFinset}) : Prop :=
  Function.Surjective g ∧ Sat I r.α (extend c g)

/-- The witness assignment chosen in `A` for an instance. -/
noncomputable def wit (U : List A) (r : ExReq τ V)
    (g : {x // x ∈ r.xs} → {a // a ∈ U.toFinset}) : V → A :=
  if h : ∃ t : V → A, Sat I (conj r.β r.ψ) (upd r.ys t (extend c g)) then
    upd r.ys (Classical.choose h) (extend c g)
  else extend c g

/-- The witness values that are not already in the node. -/
noncomputable def newElems (U : List A) (r : ExReq τ V)
    (g : {x // x ∈ r.xs} → {a // a ∈ U.toFinset}) : List A :=
  (r.ys.image (wit I c U r g) \ U.toFinset).toList

/-- The child of a node for an instance. -/
noncomputable def child (U : List A) (r : ExReq τ V)
    (g : {x // x ∈ r.xs} → {a // a ∈ U.toFinset}) : List A :=
  U ++ newElems I c U r g

/-- The strictly longer children of a node. -/
noncomputable def children (U : List A) : Finset (List A) :=
  (n.I.toFinset.biUnion fun r =>
      ((Finset.univ : Finset ({x // x ∈ r.xs} → {a // a ∈ U.toFinset})).filter
          (Valid I c U r)).image (child I c U r)).filter
    fun W => U.length < W.length

/-- The nodes of depth `k`. -/
noncomputable def level : ℕ → Finset (List A)
  | 0 => {[c]}
  | k + 1 => (level k).biUnion (children n I c)

/-- The nodes of the template. -/
noncomputable def nodes : Finset (List A) := (Finset.range n.width).biUnion (level n I c)

/-- The vertices of the template. -/
noncomputable def verts : Finset (List A) := (nodes n I c).biUnion supp

variable {n I c}

theorem wit_spec {U : List A} {r : ExReq τ V} {g : {x // x ∈ r.xs} → {a // a ∈ U.toFinset}}
    (hex : ∃ t : V → A, Sat I (conj r.β r.ψ) (upd r.ys t (extend c g))) :
    Sat I (conj r.β r.ψ) (wit I c U r g) := by
  rw [wit, dif_pos hex]
  exact Classical.choose_spec hex

theorem wit_of_mem_xs {U : List A} {r : ExReq τ V}
    {g : {x // x ∈ r.xs} → {a // a ∈ U.toFinset}} (hd : Disjoint r.xs r.ys) {x : V}
    (hx : x ∈ r.xs) : wit I c U r g x = (g ⟨x, hx⟩).1 := by
  have hy : x ∉ r.ys := Finset.disjoint_left.1 hd hx
  unfold wit
  split <;> simp only [upd_of_not_mem hy, extend_of_mem c g hx]

theorem child_nodup {U : List A} (hU : U.Nodup) (r : ExReq τ V)
    (g : {x // x ∈ r.xs} → {a // a ∈ U.toFinset}) : (child I c U r g).Nodup := by
  refine List.nodup_append.2 ⟨hU, Finset.nodup_toList _, fun a ha b hb hab => ?_⟩
  subst hab
  simp only [newElems, Finset.mem_toList, Finset.mem_sdiff, List.mem_toFinset] at hb
  exact hb.2 ha

theorem child_take_one {U : List A} (hU1 : U.take 1 = [c]) (r : ExReq τ V)
    (g : {x // x ∈ r.xs} → {a // a ∈ U.toFinset}) : (child I c U r g).take 1 = [c] := by
  have hlen : 1 ≤ U.length := by
    rcases U with _ | ⟨a, U⟩
    · simp at hU1
    · simp
  rw [child, List.take_append_of_le_length hlen, hU1]

theorem length_le_child (U : List A) (r : ExReq τ V)
    (g : {x // x ∈ r.xs} → {a // a ∈ U.toFinset}) : U.length ≤ (child I c U r g).length := by
  simp [child]

theorem child_length_le {U : List A} (hU : U.Nodup) {r : ExReq τ V} (hr : r ∈ n.I)
    {g : {x // x ∈ r.xs} → {a // a ∈ U.toFinset}} (hg : Function.Surjective g) :
    (child I c U r g).length ≤ n.width := by
  have h1 : U.length ≤ r.xs.card := by
    rw [← List.toFinset_card_of_nodup hU]
    have := Fintype.card_le_of_surjective g hg
    simpa only [Fintype.card_coe] using this
  have h2 : (newElems I c U r g).length ≤ r.ys.card := by
    rw [newElems, Finset.length_toList]
    exact (Finset.card_le_card Finset.sdiff_subset).trans Finset.card_image_le
  have h3 := NF.card_le_width hr
  simp only [child, List.length_append]
  omega

theorem mem_child_iff {U : List A} {r : ExReq τ V} (hd : Disjoint r.xs r.ys)
    {g : {x // x ∈ r.xs} → {a // a ∈ U.toFinset}} (hg : Function.Surjective g) {a : A} :
    a ∈ child I c U r g ↔ ∃ z ∈ r.xs ∪ r.ys, wit I c U r g z = a := by
  constructor
  · intro ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨⟨x, hx⟩, hgx⟩ := hg ⟨a, List.mem_toFinset.2 ha⟩
      refine ⟨x, Finset.mem_union_left _ hx, ?_⟩
      rw [wit_of_mem_xs hd hx, hgx]
    · simp only [newElems, Finset.mem_toList, Finset.mem_sdiff, Finset.mem_image] at ha
      obtain ⟨⟨y, hy, rfl⟩, -⟩ := ha
      exact ⟨y, Finset.mem_union_right _ hy, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    rcases Finset.mem_union.1 hz with hx | hy
    · rw [wit_of_mem_xs hd hx]
      exact List.mem_append_left _ (List.mem_toFinset.1 (g ⟨z, hx⟩).2)
    · by_cases hU : wit I c U r g z ∈ U
      · exact List.mem_append_left _ hU
      · refine List.mem_append_right _ ?_
        simp only [newElems, Finset.mem_toList, Finset.mem_sdiff, Finset.mem_image,
          List.mem_toFinset]
        exact ⟨⟨z, hy, rfl⟩, hU⟩

/-! ### Nodes -/

variable (n I c) in
theorem level_inv : ∀ k, ∀ U ∈ level n I c k,
    U.Nodup ∧ U.take 1 = [c] ∧ k + 1 ≤ U.length ∧ U.length ≤ n.width
  | 0, U, hU => by
    simp only [level, Finset.mem_singleton] at hU
    subst hU
    exact ⟨List.nodup_singleton c, rfl, le_rfl, n.one_le_width⟩
  | k + 1, W, hW => by
    simp only [level, Finset.mem_biUnion] at hW
    obtain ⟨U, hU, hW⟩ := hW
    obtain ⟨h1, h2, h3, -⟩ := level_inv k U hU
    simp only [children, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
      List.mem_toFinset, Finset.mem_univ, true_and] at hW
    obtain ⟨⟨r, hr, g, hg, rfl⟩, hlen⟩ := hW
    exact ⟨child_nodup h1 r g, child_take_one h2 r g, by omega, child_length_le h1 hr hg.1⟩

theorem mem_nodes {U : List A} : U ∈ nodes n I c ↔ ∃ k < n.width, U ∈ level n I c k := by
  simp [nodes]

theorem node_inv {U : List A} (hU : U ∈ nodes n I c) :
    U.Nodup ∧ U.take 1 = [c] ∧ 1 ≤ U.length ∧ U.length ≤ n.width := by
  obtain ⟨k, -, hk⟩ := mem_nodes.1 hU
  obtain ⟨h1, h2, h3, h4⟩ := level_inv n I c k U hk
  exact ⟨h1, h2, by omega, h4⟩

variable (n I c) in
theorem root_mem_nodes : [c] ∈ nodes n I c :=
  mem_nodes.2 ⟨0, n.one_le_width, by simp [level]⟩

theorem child_mem_nodes {U : List A} (hU : U ∈ nodes n I c) {r : ExReq τ V} (hr : r ∈ n.I)
    {g : {x // x ∈ r.xs} → {a // a ∈ U.toFinset}} (hg : Valid I c U r g) :
    child I c U r g ∈ nodes n I c := by
  obtain ⟨k, hk, hUk⟩ := mem_nodes.1 hU
  by_cases hlt : U.length < (child I c U r g).length
  · have hmem : child I c U r g ∈ level n I c (k + 1) := by
      simp only [level, Finset.mem_biUnion]
      refine ⟨U, hUk, ?_⟩
      simp only [children, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
        List.mem_toFinset, Finset.mem_univ, true_and]
      exact ⟨⟨r, hr, g, hg, rfl⟩, hlt⟩
    obtain ⟨-, -, h3, h4⟩ := level_inv n I c (k + 1) _ hmem
    exact mem_nodes.2 ⟨k + 1, by omega, hmem⟩
  · have hnil : newElems I c U r g = [] := by
      have : (newElems I c U r g).length = 0 := by
        simp only [child, List.length_append] at hlt
        omega
      exact List.length_eq_zero_iff.1 this
    have : child I c U r g = U := by rw [child, hnil, List.append_nil]
    rw [this]
    exact hU

theorem root_mem_supp {U : List A} (hU : U ∈ nodes n I c) : [c] ∈ supp U := by
  obtain ⟨-, h2, h3, -⟩ := node_inv hU
  exact mem_supp.2 ⟨0, by omega, h2⟩

theorem mem_verts {v : List A} : v ∈ verts n I c ↔ ∃ U ∈ nodes n I c, v ∈ supp U := by
  simp [verts]

variable (n I c) in
theorem root_mem_verts : [c] ∈ verts n I c :=
  mem_verts.2 ⟨[c], root_mem_nodes n I c, by simp [supp_singleton]⟩

theorem supp_subset_verts {U : List A} (hU : U ∈ nodes n I c) : supp U ⊆ verts n I c :=
  fun _ hv => mem_verts.2 ⟨U, hU, hv⟩

/-! ### Size -/

variable (n I c) in
theorem card_children_le {U : List A} (hU : U.length ≤ n.width) :
    (children n I c U).card ≤ n.I.toFinset.card * n.width ^ n.width := by
  refine (Finset.card_filter_le _ _).trans ((Finset.card_biUnion_le).trans ?_)
  rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun r hr => ?_
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe]
  have hw := n.one_le_width
  have hx : r.xs.card ≤ n.width := by
    have := NF.card_le_width (List.mem_toFinset.1 hr)
    omega
  calc U.toFinset.card ^ r.xs.card ≤ n.width ^ r.xs.card :=
        Nat.pow_le_pow_left ((List.toFinset_card_le U).trans hU) _
    _ ≤ n.width ^ n.width := Nat.pow_le_pow_right hw hx

variable (n I c) in
theorem card_level_le :
    ∀ k, (level n I c k).card ≤ (n.I.toFinset.card * n.width ^ n.width) ^ k
  | 0 => by simp [level]
  | k + 1 => by
    rw [level, pow_succ]
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ U ∈ level n I c k, (children n I c U).card
        ≤ ∑ _U ∈ level n I c k, n.I.toFinset.card * n.width ^ n.width :=
          Finset.sum_le_sum fun U hU => card_children_le n I c (level_inv n I c k U hU).2.2.2
      _ = (level n I c k).card * (n.I.toFinset.card * n.width ^ n.width) := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (card_level_le k)

/-- The branching bound `K + 1` with `K = |I| · w^w`. -/
noncomputable def NF.branch (n : NF τ V) : ℕ := n.I.toFinset.card * n.width ^ n.width + 1

variable (n I c) in
theorem card_nodes_le : (nodes n I c).card ≤ n.width * n.branch ^ n.width := by
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ k ∈ Finset.range n.width, (level n I c k).card
      ≤ ∑ _k ∈ Finset.range n.width, n.branch ^ n.width := by
        refine Finset.sum_le_sum fun k hk => (card_level_le n I c k).trans ?_
        rw [Finset.mem_range] at hk
        calc (n.I.toFinset.card * n.width ^ n.width) ^ k ≤ n.branch ^ k :=
              Nat.pow_le_pow_left (Nat.le_succ _) _
          _ ≤ n.branch ^ n.width := Nat.pow_le_pow_right (Nat.succ_pos _) hk.le
    _ = n.width * n.branch ^ n.width := by rw [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]

variable (n I c) in
theorem card_verts_le : (verts n I c).card ≤ n.width * (n.width * n.branch ^ n.width) := by
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ U ∈ nodes n I c, (supp U).card ≤ ∑ _U ∈ nodes n I c, n.width :=
        Finset.sum_le_sum fun U hU => (card_supp_le U).trans (node_inv hU).2.2.2
    _ = (nodes n I c).card * n.width := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ (n.width * n.branch ^ n.width) * n.width := Nat.mul_le_mul_right _ (card_nodes_le n I c)
    _ = n.width * (n.width * n.branch ^ n.width) := Nat.mul_comm _ _

end Instances

end UGF

end Dissertation
