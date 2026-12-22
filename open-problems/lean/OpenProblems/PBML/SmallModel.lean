import OpenProblems.PBML.Syntax
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# An exponential model property (Theorem `mod:th:arity`, upper bound)

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`), Theorem `mod:th:arity`, states that
satisfiability of `PML(p, ¬, ∩)` with one accessibility relation of input arity is
`NExpTime`-complete, also after adding `s` and `I`; the upper bound is obtained there from the
standard translation into the uniform one-dimensional fragment with equality. Here the upper
bound is proved directly, as a witness bound, for the whole language `PML(I, p, s, ¬, ∩)` with
coordinate equality tests (`OpenProblems.PBML.Fml`), with any signature and unbounded arities:

* `small_model`: a formula `φ` is satisfiable iff it holds in a model with at most
  `smallBound |φ|` worlds, where
  `smallBound n = 2ⁿ n (1 + n²) + 3 ((2ⁿ n (1 + n²) + 1) · n · 2ⁿ n)`.

## The construction

Fix a model `M` of `φ`. The *type* of a world is the set of listed subformulas (`subs φ`) true
at it. A world is a *king* if its type has fewer than `|φ|` realizations; there are at most
`2^|φ| |φ|` kings. The *court* consists of the entries of chosen witness tuples of the kings.
The new domain `Dom` consists of the kings and the court (as themselves) and of *pawns*
`(ℓ, β, i, r, c)`: a layer `ℓ ∈ ℤ/3`, a block `β` (a court world or none), a subformula index `i`,
a representative `r` of a type with at least `|φ|` realizations, and a copy index `c < |φ|`.

Facts about a tuple depend only on the set of its entries. For every set `S` of worlds of the
new model a map `G S : Dom → W`, injective and type preserving on `S` whenever `|S| ≤ |φ|`, is
chosen, and a tuple `b` belongs to a relation iff `G (range b) ∘ b` belongs to it in `M`
(`newM`). Then every term is evaluated through `G` (`pullback`). The maps `G S` come from the
witness obligations:

* a king or court world `x` with a true diamond is witnessed by the image of its own witness
  tuple, whose entries outside the kings and the court become pawns of layer `0` in the block
  of `x`;
* a pawn of layer `ℓ` with representative `r` is witnessed by the image of the witness tuple
  of `r`, whose entries other than `r` and the kings become pawns of layer `ℓ + 1`.

The support of an obligation that contains a pawn determines the inverse map of the
obligation (`invmap_consistent`): pawns record their block, and layers rule out two pawn
obligations with the same support. Every other set receives an injective type preserving map
into `M`, which exists by Hall's theorem because every non-king type has at least `|φ|`
realizations (`exists_good`). The truth lemma (`truth`) follows by induction on subformulas.
-/

universe u

namespace OpenProblems

open Dissertation

namespace PBML

open PML (Sig Model swapLast)

namespace Small

variable {σ : Sig}

/-! ### Subformulas -/

/-- The subformulas of a formula, as a list. -/
def subs : Fml σ → List (Fml σ)
  | .prop P => [.prop P]
  | .neg φ => .neg φ :: subs φ
  | .conj φ ψ => .conj φ ψ :: (subs φ ++ subs ψ)
  | .dia T args => .dia T args :: (List.finRange _).flatMap fun j => subs (args j)

theorem self_mem_subs (φ : Fml σ) : φ ∈ subs φ := by
  cases φ <;> simp [subs]

theorem subs_trans (φ : Fml σ) : ∀ {ψ : Fml σ}, ψ ∈ subs φ → ∀ χ ∈ subs ψ, χ ∈ subs φ := by
  induction φ with
  | prop P =>
    intro ψ h χ hχ
    simp only [subs, List.mem_singleton] at h
    subst h
    exact hχ
  | neg φ ih =>
    intro ψ h χ hχ
    simp only [subs, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · simpa [subs] using hχ
    · exact Or.inr (ih h χ hχ)
  | conj φ ψ' ih1 ih2 =>
    intro ψ h χ hχ
    simp only [subs, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | h | h
    · simpa [subs] using hχ
    · exact Or.inr (Or.inl (ih1 h χ hχ))
    · exact Or.inr (Or.inr (ih2 h χ hχ))
  | dia T args ih =>
    intro ψ h χ hχ
    simp only [subs, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at h ⊢
    rcases h with rfl | ⟨j, h⟩
    · simpa [subs] using hχ
    · exact Or.inr ⟨j, ih j h χ hχ⟩

theorem mem_subs_neg {φ χ : Fml σ} (h : .neg χ ∈ subs φ) : χ ∈ subs φ :=
  subs_trans φ h χ (by simp [subs, self_mem_subs])

theorem mem_subs_conj_left {φ χ χ' : Fml σ} (h : .conj χ χ' ∈ subs φ) : χ ∈ subs φ :=
  subs_trans φ h χ (by simp [subs, self_mem_subs])

theorem mem_subs_conj_right {φ χ χ' : Fml σ} (h : .conj χ χ' ∈ subs φ) : χ' ∈ subs φ :=
  subs_trans φ h χ' (by simp [subs, self_mem_subs])

theorem mem_subs_arg {φ : Fml σ} {m : ℕ} {T : Term σ m} {args : Fin (m + 1) → Fml σ}
    (h : .dia T args ∈ subs φ) (j : Fin (m + 1)) : args j ∈ subs φ := by
  refine subs_trans φ h (args j) ?_
  simp only [subs, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and]
  exact Or.inr ⟨j, self_mem_subs _⟩

theorem length_subs_le (φ : Fml σ) : (subs φ).length ≤ φ.size := by
  induction φ with
  | prop P => simp [subs, Fml.size]
  | neg φ ih => simp only [subs, Fml.size, List.length_cons]; omega
  | conj φ ψ ih1 ih2 =>
    simp only [subs, Fml.size, List.length_cons, List.length_append]; omega
  | dia T args ih =>
    simp only [subs, Fml.size, List.length_cons, List.length_flatMap]
    have h1 : ((List.finRange _).map fun j => (subs (args j)).length).sum ≤
        ∑ j, (args j).size := by
      rw [← Fin.sum_univ_def]
      exact Finset.sum_le_sum fun j _ => ih j
    have := T.one_le_size
    omega

theorem size_le_of_mem (φ : Fml σ) : ∀ {ψ : Fml σ}, ψ ∈ subs φ → ψ.size ≤ φ.size := by
  induction φ with
  | prop P =>
    intro ψ h
    simp only [subs, List.mem_singleton] at h
    subst h
    exact le_rfl
  | neg φ ih =>
    intro ψ h
    simp only [subs, List.mem_cons] at h
    rcases h with rfl | h
    · exact le_rfl
    · have := ih h
      simp only [Fml.size]; omega
  | conj φ ψ' ih1 ih2 =>
    intro ψ h
    simp only [subs, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact le_rfl
    · have := ih1 h
      simp only [Fml.size]; omega
    · have := ih2 h
      simp only [Fml.size]; omega
  | dia T args ih =>
    intro ψ h
    simp only [subs, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at h
    rcases h with rfl | ⟨j, h⟩
    · exact le_rfl
    · exact (ih j h).trans (Fml.size_arg_lt T args j).le

/-! ### Witness tuples -/

/-- The arity of the term of a diamond (`1` for the other formulas). -/
def arOf : Fml σ → ℕ
  | @Fml.dia _ m _ _ => m + 2
  | _ => 1

theorem one_le_arOf (ψ : Fml σ) : 1 ≤ arOf ψ := by
  cases ψ <;> simp [arOf]

theorem arOf_le_size (ψ : Fml σ) : arOf ψ ≤ ψ.size := by
  cases ψ <;> simp only [arOf] <;>
    first
    | exact Fml.arity_le_size _ _
    | exact Fml.one_le_size _

variable {W : Type u}

open Classical in
/-- A witness tuple of a diamond true at `x`, continued by `x` beyond its arity (and the
constant tuple `x` otherwise). -/
noncomputable def witOf (M : Model σ W) (x : W) : Fml σ → ℕ → W
  | @Fml.dia _ m T args => fun k =>
    if h : ∃ b ∈ T.sem M, b 0 = x ∧ ∀ j, (args j).Sat M (b j.succ) then
      if hk : k < m + 2 then Classical.choose h ⟨k, hk⟩ else x
    else x
  | _ => fun _ => x

theorem witOf_zero (M : Model σ W) (x : W) (ψ : Fml σ) : witOf M x ψ 0 = x := by
  cases ψ with
  | dia T args =>
    simp only [witOf]
    split_ifs with h hk
    · have h0 : (⟨0, hk⟩ : Fin _) = 0 := by ext; simp
      rw [h0]
      exact (Classical.choose_spec h).2.1
    · rfl
    · rfl
  | prop P => rfl
  | neg φ => rfl
  | conj φ ψ => rfl

theorem witOf_spec (M : Model σ W) (x : W) {m : ℕ} (T : Term σ m) (args : Fin (m + 1) → Fml σ)
    (h : (Fml.dia T args).Sat M x) :
    (fun j : Fin (m + 2) => witOf M x (.dia T args) j) ∈ T.sem M ∧
      ∀ j : Fin (m + 1), (args j).Sat M (witOf M x (.dia T args) (j.succ : ℕ)) := by
  have h' : ∃ b ∈ T.sem M, b 0 = x ∧ ∀ j, (args j).Sat M (b j.succ) := h
  have key : (fun j : Fin (m + 2) => witOf M x (.dia T args) j) = Classical.choose h' := by
    funext j
    simp only [witOf]
    rw [dif_pos h', dif_pos j.isLt]
  have hs := Classical.choose_spec h'
  refine ⟨by rw [key]; exact hs.1, fun j => ?_⟩
  have := congrFun key j.succ
  rw [this]
  exact hs.2.2 j

/-! ### The construction -/

section Construction

open Classical

variable [Nonempty W] (M : Model σ W) (φ : Fml σ)

/-- The number of listed subformulas. -/
abbrev nL : ℕ := (subs φ).length

/-- The type of a world: the truth values of the listed subformulas. -/
def tp (x : W) : Fin (nL φ) → Prop := fun i => ((subs φ).get i).Sat M x

omit [Nonempty W] in
theorem sat_iff_of_tp {x y : W} (h : tp M φ x = tp M φ y) {ψ : Fml σ} (hψ : ψ ∈ subs φ) :
    ψ.Sat M x ↔ ψ.Sat M y := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hψ
  have := congrFun h i
  simp only [tp] at this
  rw [this]

/-- Kings: worlds whose type has fewer than `|φ|` realizations. -/
def kings : Set W := {x | {y | tp M φ y = tp M φ x}.encard < φ.size}

/-- A world of a given type, if there is one. -/
noncomputable def rpt (τ : Fin (nL φ) → Prop) : W := Classical.epsilon fun y => tp M φ y = τ

/-- The representative of the type of a world. -/
noncomputable def rp (x : W) : W := rpt M φ (tp M φ x)

theorem tp_rp (x : W) : tp M φ (rp M φ x) = tp M φ x :=
  Classical.epsilon_spec (p := fun y => tp M φ y = tp M φ x) ⟨x, rfl⟩

omit [Nonempty W] in
theorem kings_finite : (kings M φ).Finite := by
  have hsub : kings M φ ⊆ ⋃ τ : Fin (nL φ) → Prop,
      {y | tp M φ y = τ ∧ ∃ x ∈ kings M φ, tp M φ x = τ} := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨tp M φ x, rfl, x, hx, rfl⟩
  refine Set.Finite.subset (Set.finite_iUnion fun τ => ?_) hsub
  by_cases h : ∃ x ∈ kings M φ, tp M φ x = τ
  · obtain ⟨x, hx, rfl⟩ := h
    have hfin : {y | tp M φ y = tp M φ x}.Finite :=
      Set.encard_lt_top_iff.1 (lt_of_lt_of_le hx le_top)
    exact hfin.subset fun y hy => hy.1
  · refine Set.finite_empty.subset fun y hy => ?_
    exact absurd hy.2 h

/-- The kings, as a finite set. -/
noncomputable def Kf : Finset W := (kings_finite M φ).toFinset

omit [Nonempty W] in
theorem mem_Kf {x : W} : x ∈ Kf M φ ↔ x ∈ kings M φ := Set.Finite.mem_toFinset _

omit [Nonempty W] in
theorem card_Kf : (Kf M φ).card ≤ 2 ^ nL φ * φ.size := by
  rw [Finset.card_eq_sum_card_fiberwise (f := tp M φ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  calc _ ≤ ∑ _τ ∈ (Finset.univ : Finset (Fin (nL φ) → Prop)), φ.size := by
        refine Finset.sum_le_sum fun τ _ => ?_
        by_cases h : ∃ x ∈ Kf M φ, tp M φ x = τ
        · obtain ⟨x, hx, rfl⟩ := h
          have h1 : {y | tp M φ y = tp M φ x}.encard < φ.size := (mem_Kf M φ).1 hx
          have h2 : (((Kf M φ).filter fun y => tp M φ y = tp M φ x : Finset W) : Set W) ⊆
              {y | tp M φ y = tp M φ x} := by
            intro y hy
            exact (Finset.mem_filter.1 hy).2
          have h3 := lt_of_le_of_lt (Set.encard_le_encard h2) h1
          rw [Set.encard_coe_eq_coe_finsetCard] at h3
          exact_mod_cast h3.le
        · rw [Finset.filter_false_of_mem fun y hy h' => h ⟨y, hy, h'⟩]
          simp
    _ = 2 ^ nL φ * φ.size := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prop,
          Fintype.card_fin, smul_eq_mul]

/-- The kings together with their court: all entries of the chosen witness tuples of kings. -/
noncomputable def KCf : Finset W :=
  Kf M φ ∪ ((Kf M φ) ×ˢ (Finset.univ : Finset (Fin (nL φ) × Fin φ.size))).image
    fun t => witOf M t.1 ((subs φ).get t.2.1) t.2.2

omit [Nonempty W] in
theorem Kf_sub_KCf {y : W} (h : y ∈ Kf M φ) : y ∈ KCf M φ := Finset.mem_union_left _ h

omit [Nonempty W] in
theorem card_KCf : (KCf M φ).card ≤ (Kf M φ).card + (Kf M φ).card * (nL φ * φ.size) := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_product]

/-- Representatives of the types with at least `|φ|` realizations. -/
noncomputable def Rf : Finset W :=
  (Finset.univ.filter fun τ : Fin (nL φ) → Prop => ∃ x, x ∉ kings M φ ∧ tp M φ x = τ).image
    (rpt M φ)

theorem rp_mem_Rf {y : W} (hy : y ∉ kings M φ) : rp M φ y ∈ Rf M φ :=
  Finset.mem_image.2 ⟨tp M φ y, Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, rfl⟩, rfl⟩

theorem not_king_of_mem_Rf {r : W} (hr : r ∈ Rf M φ) : r ∉ kings M φ := by
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hr
  obtain ⟨x, hx, rfl⟩ := (Finset.mem_filter.1 hτ).2
  intro hk
  apply hx
  have e : tp M φ (rpt M φ (tp M φ x)) = tp M φ x := tp_rp M φ x
  have hk' : {y | tp M φ y = tp M φ (rpt M φ (tp M φ x))}.encard < φ.size := hk
  rw [e] at hk'
  exact hk'

theorem card_Rf : (Rf M φ).card ≤ 2 ^ nL φ := by
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prop, Fintype.card_fin]

/-- Pawns: a layer, a block, a subformula index, a representative and a copy index. -/
abbrev Pawn := Fin 3 × Option (KCf M φ) × Fin (nL φ) × (Rf M φ) × Fin φ.size

/-- The domain of the small model: kings and court, and pawns. -/
abbrev Dom := (KCf M φ) ⊕ Pawn M φ

theorem card_Dom : Fintype.card (Dom M φ) =
    (KCf M φ).card + 3 * (((KCf M φ).card + 1) * (nL φ * ((Rf M φ).card * φ.size))) := by
  simp [Dom, Pawn, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]

/-- The world of `M` that an element of the small model copies. -/
def rep : Dom M φ → W
  | .inl x => x.1
  | .inr q => q.2.2.2.1.1

/-- The first position of `y` in `c` below `n`, as a copy index. -/
noncomputable def fpos (c : ℕ → W) (n : ℕ) (y : W) : Fin φ.size :=
  if h : ∃ k, k < n ∧ c k = y then ⟨Nat.find h % φ.size, Nat.mod_lt _ (Fml.one_le_size φ)⟩
  else ⟨0, Fml.one_le_size φ⟩

/-- The witness tuple of the obligation `(u, i)`. -/
noncomputable def wc (u : Dom M φ) (i : Fin (nL φ)) : ℕ → W :=
  witOf M (rep M φ u) ((subs φ).get i)

/-- The arity of the obligation `(·, i)`. -/
def wn (i : Fin (nL φ)) : ℕ := arOf ((subs φ).get i)

theorem wn_le (i : Fin (nL φ)) : wn φ i ≤ φ.size :=
  (arOf_le_size _).trans (size_le_of_mem φ (List.get_mem _ _))

theorem one_le_wn (i : Fin (nL φ)) : 1 ≤ wn φ i := one_le_arOf _

theorem wc_zero (u : Dom M φ) (i : Fin (nL φ)) : wc M φ u i 0 = rep M φ u :=
  witOf_zero M _ _

/-- The embedding of the witness tuple of the obligation `(u, i)` into the small model. -/
noncomputable def hmap (u : Dom M φ) (i : Fin (nL φ)) (y : W) : Dom M φ :=
  match u with
  | .inl x =>
    if hy : y ∈ KCf M φ then .inl ⟨y, hy⟩
    else .inr (0, some x, i,
      ⟨rp M φ y, rp_mem_Rf M φ fun hk => hy (Kf_sub_KCf M φ ((mem_Kf M φ).2 hk))⟩,
      fpos φ (wc M φ u i) (wn φ i) y)
  | .inr q =>
    if y = q.2.2.2.1.1 then .inr q
    else if hy : y ∈ Kf M φ then .inl ⟨y, Kf_sub_KCf M φ hy⟩
    else .inr (q.1 + 1, none, i, ⟨rp M φ y, rp_mem_Rf M φ fun hk => hy ((mem_Kf M φ).2 hk)⟩,
      fpos φ (wc M φ u i) (wn φ i) y)

/-- The inverse of `hmap` on the support of the obligation `(u, i)`. -/
noncomputable def invmap (u : Dom M φ) (i : Fin (nL φ)) : Dom M φ → W
  | .inl z => z.1
  | .inr q => if Sum.inr q = u then rep M φ u else wc M φ u i q.2.2.2.2

/-- The support of the obligation `(u, i)`. -/
noncomputable def supp (u : Dom M φ) (i : Fin (nL φ)) : Set (Dom M φ) :=
  (fun k => hmap M φ u i (wc M φ u i k)) '' Set.Iio (wn φ i)

theorem hmap_inl_mem {x : KCf M φ} {i : Fin (nL φ)} {y : W} (hy : y ∈ KCf M φ) :
    hmap M φ (.inl x) i y = .inl ⟨y, hy⟩ := by
  simp [hmap, hy]

theorem hmap_inl_not_mem {x : KCf M φ} {i : Fin (nL φ)} {y : W} (hy : y ∉ KCf M φ) :
    hmap M φ (.inl x) i y = .inr (0, some x, i,
      ⟨rp M φ y, rp_mem_Rf M φ fun hk => hy (Kf_sub_KCf M φ ((mem_Kf M φ).2 hk))⟩,
      fpos φ (wc M φ (.inl x) i) (wn φ i) y) := by
  simp [hmap, hy]

theorem hmap_inr_self {q : Pawn M φ} {i : Fin (nL φ)} :
    hmap M φ (.inr q) i q.2.2.2.1.1 = .inr q := by
  simp [hmap]

theorem hmap_inr_king {q : Pawn M φ} {i : Fin (nL φ)} {y : W} (hy : y ≠ q.2.2.2.1.1)
    (hk : y ∈ Kf M φ) : hmap M φ (.inr q) i y = .inl ⟨y, Kf_sub_KCf M φ hk⟩ := by
  simp [hmap, hy, hk]

theorem hmap_inr_other {q : Pawn M φ} {i : Fin (nL φ)} {y : W} (hy : y ≠ q.2.2.2.1.1)
    (hk : y ∉ Kf M φ) : hmap M φ (.inr q) i y =
      .inr (q.1 + 1, none, i, ⟨rp M φ y, rp_mem_Rf M φ fun hk' => hk ((mem_Kf M φ).2 hk')⟩,
        fpos φ (wc M φ (.inr q) i) (wn φ i) y) := by
  simp [hmap, hy, hk]

theorem hmap_rep (u : Dom M φ) (i : Fin (nL φ)) : hmap M φ u i (rep M φ u) = u := by
  cases u with
  | inl x => rw [rep, hmap_inl_mem M φ x.2]
  | inr q => exact hmap_inr_self M φ

theorem tp_rep_hmap (u : Dom M φ) (i : Fin (nL φ)) (y : W) :
    tp M φ (rep M φ (hmap M φ u i y)) = tp M φ y := by
  cases u with
  | inl x =>
    by_cases hy : y ∈ KCf M φ
    · rw [hmap_inl_mem M φ hy]; rfl
    · rw [hmap_inl_not_mem M φ hy]; exact tp_rp M φ y
  | inr q =>
    by_cases hy : y = q.2.2.2.1.1
    · subst hy; rw [hmap_inr_self M φ]; rfl
    · by_cases hk : y ∈ Kf M φ
      · rw [hmap_inr_king M φ hy hk]; rfl
      · rw [hmap_inr_other M φ hy hk]; exact tp_rp M φ y

theorem layer_ne (ℓ : Fin 3) : ℓ + 1 ≠ ℓ := by revert ℓ; decide

theorem layer_ne2 (ℓ : Fin 3) : ℓ ≠ ℓ + 1 + 1 := by revert ℓ; decide

theorem wc_fpos (u : Dom M φ) (i : Fin (nL φ)) {y : W}
    (hy : ∃ k, k < wn φ i ∧ wc M φ u i k = y) :
    wc M φ u i (fpos φ (wc M φ u i) (wn φ i) y) = y := by
  have h1 := Nat.find_spec hy
  have h2 : Nat.find hy < φ.size := lt_of_lt_of_le h1.1 (wn_le φ i)
  simp only [fpos, dif_pos hy]
  rw [Nat.mod_eq_of_lt h2]
  exact h1.2

theorem invmap_hmap (u : Dom M φ) (i : Fin (nL φ)) {k : ℕ} (hk : k < wn φ i) :
    invmap M φ u i (hmap M φ u i (wc M φ u i k)) = wc M φ u i k := by
  cases u with
  | inl x =>
    by_cases hy : wc M φ (.inl x) i k ∈ KCf M φ
    · rw [hmap_inl_mem M φ hy]; rfl
    · rw [hmap_inl_not_mem M φ hy]
      simp only [invmap, reduceCtorEq, if_false]
      exact wc_fpos M φ _ i ⟨k, hk, rfl⟩
  | inr q =>
    by_cases hy : wc M φ (.inr q) i k = q.2.2.2.1.1
    · rw [hy, hmap_inr_self M φ]
      simp [invmap, rep]
    · by_cases hK : wc M φ (.inr q) i k ∈ Kf M φ
      · rw [hmap_inr_king M φ hy hK]; rfl
      · rw [hmap_inr_other M φ hy hK]
        have hne : (Sum.inr (q.1 + 1, none, i,
            (⟨rp M φ (wc M φ (.inr q) i k), rp_mem_Rf M φ fun hk' => hK ((mem_Kf M φ).2 hk')⟩ :
              Rf M φ), fpos φ (wc M φ (.inr q) i) (wn φ i) (wc M φ (.inr q) i k)) :
              Dom M φ) ≠ .inr q := by
          intro h
          have := congrArg (fun v : Dom M φ => match v with
            | .inr q' => q'.1
            | .inl _ => 0) h
          exact layer_ne q.1 this
        simp only [invmap, hne, if_false]
        exact wc_fpos M φ _ i ⟨k, hk, rfl⟩

theorem self_mem_supp (u : Dom M φ) (i : Fin (nL φ)) : u ∈ supp M φ u i :=
  ⟨0, one_le_wn φ i, by simp only; rw [wc_zero, hmap_rep]⟩

theorem supp_inl_pawn {x : KCf M φ} {i : Fin (nL φ)} {q : Pawn M φ}
    (hq : Sum.inr q ∈ supp M φ (.inl x) i) : q.1 = 0 ∧ q.2.1 = some x ∧ q.2.2.1 = i := by
  obtain ⟨k, -, hk⟩ := hq
  simp only at hk
  by_cases hy : wc M φ (.inl x) i k ∈ KCf M φ
  · rw [hmap_inl_mem M φ hy] at hk
    cases hk
  · rw [hmap_inl_not_mem M φ hy] at hk
    cases hk
    exact ⟨rfl, rfl, rfl⟩

theorem supp_inl_king {x : KCf M φ} (hx : x.1 ∈ kings M φ) {i : Fin (nL φ)} {v : Dom M φ}
    (hv : v ∈ supp M φ (.inl x) i) : ∃ z, v = .inl z := by
  obtain ⟨k, hk, rfl⟩ := hv
  have hmem : wc M φ (.inl x) i k ∈ KCf M φ := by
    apply Finset.mem_union_right
    refine Finset.mem_image.2
      ⟨(x.1, i, ⟨k, lt_of_lt_of_le hk (wn_le φ i)⟩), ?_, rfl⟩
    simp [Finset.mem_product, mem_Kf, hx]
  exact ⟨_, hmap_inl_mem M φ hmem⟩

theorem supp_inr_pawn {p : Pawn M φ} {i : Fin (nL φ)} {q : Pawn M φ}
    (hq : Sum.inr q ∈ supp M φ (.inr p) i) (hne : q ≠ p) :
    q.1 = p.1 + 1 ∧ q.2.1 = none ∧ q.2.2.1 = i := by
  obtain ⟨k, -, hk⟩ := hq
  simp only at hk
  by_cases hy : wc M φ (.inr p) i k = p.2.2.2.1.1
  · rw [hy, hmap_inr_self M φ] at hk
    cases hk
    exact absurd rfl hne
  · by_cases hK : wc M φ (.inr p) i k ∈ Kf M φ
    · rw [hmap_inr_king M φ hy hK] at hk
      cases hk
    · rw [hmap_inr_other M φ hy hK] at hk
      cases hk
      exact ⟨rfl, rfl, rfl⟩

theorem supp_inr_inl {p : Pawn M φ} {i : Fin (nL φ)} {z : KCf M φ}
    (hz : Sum.inl z ∈ supp M φ (.inr p) i) : z.1 ∈ kings M φ := by
  obtain ⟨k, -, hk⟩ := hz
  simp only at hk
  by_cases hy : wc M φ (.inr p) i k = p.2.2.2.1.1
  · rw [hy, hmap_inr_self M φ] at hk
    cases hk
  · by_cases hK : wc M φ (.inr p) i k ∈ Kf M φ
    · rw [hmap_inr_king M φ hy hK] at hk
      cases hk
      exact (mem_Kf M φ).1 hK
    · rw [hmap_inr_other M φ hy hK] at hk
      cases hk

/-- Two obligations with the same support containing a pawn have the same inverse map on it. -/
theorem invmap_consistent {u u' : Dom M φ} {i i' : Fin (nL φ)}
    (h : supp M φ u i = supp M φ u' i') (hp : ∃ q, Sum.inr q ∈ supp M φ u i) {v : Dom M φ}
    (hv : v ∈ supp M φ u i) : invmap M φ u i v = invmap M φ u' i' v := by
  obtain ⟨q, hq⟩ := hp
  cases u with
  | inl x =>
    cases u' with
    | inl x' =>
      obtain ⟨-, h1, h2⟩ := supp_inl_pawn M φ hq
      obtain ⟨-, h1', h2'⟩ := supp_inl_pawn M φ (show Sum.inr q ∈ supp M φ (.inl x') i' by
        rw [← h]; exact hq)
      rw [h1] at h1'
      cases h1'
      rw [h2] at h2'
      subst h2'
      rfl
    | inr p' =>
      exfalso
      have hxk : x.1 ∉ kings M φ := fun hx => by
        obtain ⟨z, hz⟩ := supp_inl_king M φ hx hq
        cases hz
      have hx : Sum.inl x ∈ supp M φ (.inr p') i' := by
        rw [← h]; exact self_mem_supp M φ _ i
      exact hxk (supp_inr_inl M φ hx)
  | inr p =>
    cases u' with
    | inl x' =>
      exfalso
      have hq' : Sum.inr q ∈ supp M φ (.inl x') i' := by rw [← h]; exact hq
      have hxk : x'.1 ∉ kings M φ := fun hx => by
        obtain ⟨z, hz⟩ := supp_inl_king M φ hx hq'
        cases hz
      have hx : Sum.inl x' ∈ supp M φ (.inr p) i := by
        rw [h]; exact self_mem_supp M φ _ i'
      exact hxk (supp_inr_inl M φ hx)
    | inr p' =>
      by_cases hpp : p = p'
      · subst hpp
        cases v with
        | inl z => rfl
        | inr r =>
          by_cases hr : r = p
          · subst hr
            simp [invmap]
          · have h1 := supp_inr_pawn M φ hv hr
            have h2 := supp_inr_pawn M φ (show Sum.inr r ∈ supp M φ (.inr p) i' by
              rw [← h]; exact hv) hr
            have : i = i' := h1.2.2.symm.trans h2.2.2
            subst this
            rfl
      · exfalso
        have h1 : Sum.inr p ∈ supp M φ (.inr p') i' := by
          rw [← h]; exact self_mem_supp M φ _ i
        have h2 : Sum.inr p' ∈ supp M φ (.inr p) i := by
          rw [h]; exact self_mem_supp M φ _ i'
        have e1 := (supp_inr_pawn M φ h1 hpp).1
        have e2 := (supp_inr_pawn M φ h2 (Ne.symm hpp)).1
        rw [e2] at e1
        exact layer_ne2 p.1 e1

/-! ### The maps `G S` -/

/-- An injective type preserving choice for the pawns of `S`, avoiding the kings and court
in `S`. -/
def Good (S : Set (Dom M φ)) (f : Pawn M φ → W) : Prop :=
  (∀ q, Sum.inr q ∈ S → tp M φ (f q) = tp M φ (rep M φ (.inr q)) ∧
      ∀ z : KCf M φ, Sum.inl z ∈ S → f q ≠ z.1) ∧
    ∀ q, Sum.inr q ∈ S → ∀ q', Sum.inr q' ∈ S → f q = f q' → q = q'

/-- The default map of a set. -/
noncomputable def dflt (S : Set (Dom M φ)) : Dom M φ → W
  | .inl z => z.1
  | .inr q => if h : ∃ f, Good M φ S f then Classical.choose h q else rep M φ (.inr q)

/-- The map through which the facts about tuples with entry set `S` are read off from `M`. -/
noncomputable def G (S : Set (Dom M φ)) : Dom M φ → W :=
  if h : ∃ o : Dom M φ × Fin (nL φ), supp M φ o.1 o.2 = S ∧ ∃ q, Sum.inr q ∈ S then
    invmap M φ (Classical.choose h).1 (Classical.choose h).2
  else dflt M φ S

theorem exists_good {S : Set (Dom M φ)} (hS : S.encard ≤ φ.size) : ∃ f, Good M φ S f := by
  let SL : Finset (KCf M φ) := Finset.univ.filter fun z => Sum.inl z ∈ S
  let SP : Finset (Pawn M φ) := Finset.univ.filter fun q => Sum.inr q ∈ S
  let Lw : Set W := Subtype.val '' (SL : Set (KCf M φ))
  have hcard : ((SP.card + SL.card : ℕ) : ℕ∞) ≤ φ.size := by
    have e : S.toFinset = SL.disjSum SP := by
      ext v
      cases v <;> simp [SL, SP]
    have h1 : S.encard = (S.toFinset.card : ℕ∞) := Set.encard_eq_coe_toFinset_card S
    rw [e, Finset.card_disjSum] at h1
    rw [Nat.add_comm]
    rw [← h1]
    exact hS
  have hLw : Lw.encard ≤ SL.card := by
    calc Lw.encard ≤ (SL : Set (KCf M φ)).encard := Set.encard_image_le _ _
      _ = SL.card := Set.encard_coe_eq_coe_finsetCard SL
  have havail : ∀ q ∈ SP, (SP.card : ℕ∞) ≤
      ({y | tp M φ y = tp M φ (rep M φ (.inr q))} \ Lw).encard := by
    intro q _
    have hr : rep M φ (.inr q) ∉ kings M φ := not_king_of_mem_Rf M φ q.2.2.2.1.2
    have h1 : (φ.size : ℕ∞) ≤ {y | tp M φ y = tp M φ (rep M φ (.inr q))}.encard := by
      by_contra hlt
      exact hr (not_le.1 hlt)
    have h2 := Set.encard_le_encard_sdiff_add_encard
      {y | tp M φ y = tp M φ (rep M φ (.inr q))} Lw
    have h3 : ((SP.card : ℕ∞) + SL.card) ≤
        ({y | tp M φ y = tp M φ (rep M φ (.inr q))} \ Lw).encard + SL.card := by
      have := (hcard.trans h1).trans (h2.trans (add_le_add le_rfl hLw))
      exact_mod_cast this
    exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).1 h3
  -- finite subsets of the available sets
  have hsets : ∀ q : SP, ∃ t : Finset W, t.card = SP.card ∧
      ∀ y ∈ t, tp M φ y = tp M φ (rep M φ (.inr q.1)) ∧ y ∉ Lw := by
    intro q
    obtain ⟨t, ht, hte⟩ := Set.exists_subset_encard_eq (havail q.1 q.2)
    have hfin : t.Finite := Set.finite_of_encard_eq_coe hte
    refine ⟨hfin.toFinset, ?_, fun y hy => ht ((Set.Finite.mem_toFinset _).1 hy)⟩
    have := hfin.encard_eq_coe_toFinset_card
    rw [hte] at this
    exact_mod_cast this.symm
  choose t ht using hsets
  have hall : ∀ s : Finset SP, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
    · simp
    · calc s.card ≤ Fintype.card SP := Finset.card_le_univ s
        _ = SP.card := Fintype.card_coe SP
        _ = (t q).card := (ht q).1.symm
        _ ≤ (s.biUnion t).card := Finset.card_le_card (Finset.subset_biUnion_of_mem t hq)
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hSP : ∀ q, Sum.inr q ∈ S → q ∈ SP := fun q hq => by simp [SP, hq]
  refine ⟨fun q => if h : Sum.inr q ∈ S then f ⟨q, hSP q h⟩ else rep M φ (.inr q), ?_, ?_⟩
  · intro q hq
    have hmem := (ht ⟨q, hSP q hq⟩).2 _ (hft ⟨q, hSP q hq⟩)
    refine ⟨by simp only [dif_pos hq]; exact hmem.1, fun z hz heq => hmem.2 ?_⟩
    simp only [dif_pos hq] at heq
    exact ⟨z, by simp [SL, hz], heq.symm⟩
  · intro q hq q' hq' heq
    simp only [dif_pos hq, dif_pos hq'] at heq
    have := hfinj heq
    exact congrArg Subtype.val this

theorem invmap_spec (u : Dom M φ) (i : Fin (nL φ)) :
    Set.InjOn (invmap M φ u i) (supp M φ u i) ∧
      ∀ v ∈ supp M φ u i, tp M φ (invmap M φ u i v) = tp M φ (rep M φ v) := by
  constructor
  · rintro _ ⟨k, hk, rfl⟩ _ ⟨k', hk', rfl⟩ heq
    simp only at heq ⊢
    rw [invmap_hmap M φ _ _ hk, invmap_hmap M φ _ _ hk'] at heq
    rw [heq]
  · rintro _ ⟨k, hk, rfl⟩
    simp only
    rw [invmap_hmap M φ _ _ hk, tp_rep_hmap]

theorem G_spec {S : Set (Dom M φ)} (hS : S.encard ≤ φ.size) :
    Set.InjOn (G M φ S) S ∧ ∀ v ∈ S, tp M φ (G M φ S v) = tp M φ (rep M φ v) := by
  by_cases hex : ∃ o : Dom M φ × Fin (nL φ), supp M φ o.1 o.2 = S ∧ ∃ q, Sum.inr q ∈ S
  · have hG : G M φ S = invmap M φ (Classical.choose hex).1 (Classical.choose hex).2 := by
      rw [G, dif_pos hex]
    have hc : supp M φ (Classical.choose hex).1 (Classical.choose hex).2 = S :=
      (Classical.choose_spec hex).1
    have key := invmap_spec M φ (Classical.choose hex).1 (Classical.choose hex).2
    rw [hc] at key
    rw [hG]
    exact key
  · have hG : G M φ S = dflt M φ S := by rw [G, dif_neg hex]
    rw [hG]
    obtain ⟨f, hf⟩ := exists_good M φ hS
    have hgood : ∃ f, Good M φ S f := ⟨f, hf⟩
    have hFg : Good M φ S (Classical.choose hgood) := Classical.choose_spec hgood
    have hd : ∀ q, dflt M φ S (.inr q) = Classical.choose hgood q := fun q => by
      simp only [dflt, dif_pos hgood]
    constructor
    · intro v hv v' hv' heq
      cases v with
      | inl z =>
        cases v' with
        | inl z' =>
          simp only [dflt] at heq
          rw [Subtype.ext heq]
        | inr q' =>
          rw [hd] at heq
          exact absurd heq.symm ((hFg.1 q' hv').2 z hv)
      | inr q =>
        cases v' with
        | inl z' =>
          rw [hd] at heq
          exact absurd heq ((hFg.1 q hv).2 z' hv')
        | inr q' =>
          rw [hd, hd] at heq
          rw [hFg.2 q hv q' hv' heq]
    · intro v hv
      cases v with
      | inl z => rfl
      | inr q => rw [hd]; exact (hFg.1 q hv).1

theorem G_supp (u : Dom M φ) (i : Fin (nL φ)) {v : Dom M φ} (hv : v ∈ supp M φ u i) :
    G M φ (supp M φ u i) v = invmap M φ u i v := by
  by_cases hp : ∃ q, Sum.inr q ∈ supp M φ u i
  · have hex : ∃ o : Dom M φ × Fin (nL φ), supp M φ o.1 o.2 = supp M φ u i ∧
        ∃ q, Sum.inr q ∈ supp M φ u i := ⟨(u, i), rfl, hp⟩
    rw [G, dif_pos hex]
    have hc := (Classical.choose_spec hex).1
    exact invmap_consistent M φ hc (by rw [hc]; exact hp) (by rw [hc]; exact hv)
  · have hex : ¬ ∃ o : Dom M φ × Fin (nL φ), supp M φ o.1 o.2 = supp M φ u i ∧
        ∃ q, Sum.inr q ∈ supp M φ u i := fun ⟨_, _, h'⟩ => hp h'
    rw [G, dif_neg hex]
    cases v with
    | inl z => rfl
    | inr q => exact absurd ⟨q, hv⟩ hp

/-! ### The small model -/

/-- The small model: a tuple belongs to a relation iff its image under `G` of its entry set
does. -/
noncomputable def newM : Model σ (Dom M φ) where
  rel R := {b | G M φ (Set.range b) ∘ b ∈ M.rel R}
  val P := {v | rep M φ v ∈ M.val P}

/-- Terms are evaluated through `G`. -/
theorem pullback : ∀ {m : ℕ} (T : Term σ m) (b : Fin (m + 2) → Dom M φ),
    Set.InjOn (G M φ (Set.range b)) (Set.range b) →
      (b ∈ T.sem (newM M φ) ↔ G M φ (Set.range b) ∘ b ∈ T.sem M) := by
  intro m T
  induction T with
  | atom R => intro b _; exact Iff.rfl
  | diag =>
    intro b hinj
    simp only [Term.sem, Set.mem_setOf_eq, Function.comp]
    exact ⟨fun h => by rw [h], fun h => hinj ⟨0, rfl⟩ ⟨1, rfl⟩ h⟩
  | eqc i j =>
    intro b hinj
    simp only [Term.sem, Set.mem_setOf_eq, Function.comp]
    exact ⟨fun h => by rw [h], fun h => hinj ⟨i, rfl⟩ ⟨j, rfl⟩ h⟩
  | p T ih =>
    intro b hinj
    have hr : Set.range (b ∘ finRotate _) = Set.range b :=
      (finRotate _).surjective.range_comp b
    have := ih (b ∘ finRotate _) (by rw [hr]; exact hinj)
    simp only [Term.sem, Set.mem_setOf_eq]
    rw [this, hr]
    rfl
  | s T ih =>
    intro b hinj
    have hr : Set.range (b ∘ swapLast _) = Set.range b :=
      (swapLast _).surjective.range_comp b
    have := ih (b ∘ swapLast _) (by rw [hr]; exact hinj)
    simp only [Term.sem, Set.mem_setOf_eq]
    rw [this, hr]
    rfl
  | neg T ih =>
    intro b hinj
    simp only [Term.sem, Set.mem_compl_iff]
    exact not_congr (ih b hinj)
  | inter T U ihT ihU =>
    intro b hinj
    simp only [Term.sem, Set.mem_inter_iff]
    exact and_congr (ihT b hinj) (ihU b hinj)

theorem encard_range_le {m : ℕ} (b : Fin (m + 2) → Dom M φ) {ψ : Fml σ}
    (hψ : ψ ∈ subs φ) (hm : m + 2 ≤ ψ.size) : (Set.range b).encard ≤ φ.size := by
  calc (Set.range b).encard ≤ (Set.univ : Set (Fin (m + 2))).encard := by
        rw [← Set.image_univ]; exact Set.encard_image_le _ _
    _ = ((m + 2 : ℕ) : ℕ∞) := by simp
    _ ≤ φ.size := by exact_mod_cast hm.trans (size_le_of_mem φ hψ)

/-- The truth lemma: every listed subformula holds at an element of the small model iff it
holds at the world it copies. -/
theorem truth : ∀ ψ : Fml σ, ψ ∈ subs φ →
    ∀ v : Dom M φ, ψ.Sat (newM M φ) v ↔ ψ.Sat M (rep M φ v) := by
  intro ψ
  induction ψ with
  | prop P => intro _ v; exact Iff.rfl
  | neg ψ ih => intro h v; exact not_congr (ih (mem_subs_neg h) v)
  | conj ψ χ ih1 ih2 =>
    intro h v
    exact and_congr (ih1 (mem_subs_conj_left h) v) (ih2 (mem_subs_conj_right h) v)
  | @dia m T args ih =>
    intro h v
    constructor
    · rintro ⟨b, hb, hb0, hargs⟩
      have hS := encard_range_le M φ b h (Fml.arity_le_size T args)
      obtain ⟨hinj, htp⟩ := G_spec M φ hS
      have hbM := (pullback M φ T b hinj).1 hb
      have hdia : (Fml.dia T args).Sat M (G M φ (Set.range b) v) := by
        refine ⟨_, hbM, by simp [Function.comp, hb0], fun j => ?_⟩
        have h1 := (ih j (mem_subs_arg h j) (b j.succ)).1 (hargs j)
        exact (sat_iff_of_tp M φ (htp _ ⟨j.succ, rfl⟩) (mem_subs_arg h j)).2 h1
      exact (sat_iff_of_tp M φ (htp v ⟨0, hb0⟩) h).1 hdia
    · intro hv
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 h
      have hwn : wn φ i = m + 2 := by
        show arOf ((subs φ).get i) = m + 2
        rw [hi]
        rfl
      have hwc : wc M φ v i = witOf M (rep M φ v) (Fml.dia T args) := by
        show witOf M (rep M φ v) ((subs φ).get i) = _
        rw [hi]
      let b : Fin (m + 2) → Dom M φ := fun j => hmap M φ v i (wc M φ v i j)
      have hrange : Set.range b = supp M φ v i := by
        ext w
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨j.val, by rw [hwn]; exact j.isLt, rfl⟩
        · rintro ⟨k, hk, rfl⟩
          rw [hwn] at hk
          exact ⟨⟨k, hk⟩, rfl⟩
      have hS := encard_range_le M φ b h (Fml.arity_le_size T args)
      obtain ⟨hinj, -⟩ := G_spec M φ hS
      have hGb : G M φ (Set.range b) ∘ b = fun j : Fin (m + 2) => wc M φ v i j := by
        funext j
        simp only [Function.comp]
        rw [hrange, G_supp M φ v i ⟨j.val, by rw [hwn]; exact j.isLt, rfl⟩,
          invmap_hmap M φ v i (by rw [hwn]; exact j.isLt)]
      obtain ⟨hT, hA⟩ := witOf_spec M (rep M φ v) T args hv
      refine ⟨b, (pullback M φ T b hinj).2 ?_, ?_, fun j => ?_⟩
      · rw [hGb, hwc]; exact hT
      · show hmap M φ v i (wc M φ v i ((0 : Fin (m + 2)) : ℕ)) = v
        rw [Fin.val_zero, wc_zero, hmap_rep]
      · have h1 : (args j).Sat M (wc M φ v i (j.succ : ℕ)) := by rw [hwc]; exact hA j
        refine (ih j (mem_subs_arg h j) (b j.succ)).2 ?_
        exact (sat_iff_of_tp M φ (tp_rep_hmap M φ v i _) (mem_subs_arg h j)).2 h1

end Construction

/-- The bound of the exponential model property. -/
def smallBound (n : ℕ) : ℕ :=
  2 ^ n * n * (1 + n * n) + 3 * ((2 ^ n * n * (1 + n * n) + 1) * (n * (2 ^ n * n)))

theorem card_Dom_le {W : Type u} [Nonempty W] (M : Model σ W) (φ : Fml σ) :
    Fintype.card (Dom M φ) ≤ smallBound φ.size := by
  have hL : nL φ ≤ φ.size := length_subs_le φ
  have h2 : 2 ^ nL φ ≤ 2 ^ φ.size := Nat.pow_le_pow_right (by norm_num) hL
  have hK : (Kf M φ).card ≤ 2 ^ φ.size * φ.size :=
    (card_Kf M φ).trans (Nat.mul_le_mul_right _ h2)
  have hKC : (KCf M φ).card ≤ 2 ^ φ.size * φ.size * (1 + φ.size * φ.size) := by
    calc (KCf M φ).card ≤ (Kf M φ).card * (1 + nL φ * φ.size) := by
          rw [Nat.mul_add, Nat.mul_one]; exact card_KCf M φ
      _ ≤ _ := Nat.mul_le_mul hK (Nat.add_le_add_left (Nat.mul_le_mul_right _ hL) 1)
  have hR : (Rf M φ).card ≤ 2 ^ φ.size := (card_Rf M φ).trans h2
  rw [card_Dom, smallBound]
  exact Nat.add_le_add hKC (Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.add_le_add_right hKC 1)
    (Nat.mul_le_mul hL (Nat.mul_le_mul_right _ hR))))

/-- **Theorem `mod:th:arity`, upper bound, as an exponential model property.** A formula of
`PML(I, p, s, ¬, ∩)` with coordinate equality tests, over any signature, is satisfiable iff it
holds in a model with at most `smallBound |φ|` worlds. -/
theorem small_model (φ : Fml σ) :
    Satisfiable.{u} φ ↔
      ∃ n ≤ smallBound φ.size, ∃ (M : Model σ (Fin n)) (w : Fin n), φ.Sat M w := by
  constructor
  · rintro ⟨W, hW, M, w, hw⟩
    have := hW
    have hL : 0 < nL φ := List.length_pos_of_mem (self_mem_subs φ)
    have hu : ∃ u : Dom M φ, tp M φ (rep M φ u) = tp M φ w := by
      by_cases hk : w ∈ kings M φ
      · exact ⟨.inl ⟨w, Kf_sub_KCf M φ ((mem_Kf M φ).2 hk)⟩, rfl⟩
      · exact ⟨.inr (0, none, ⟨0, hL⟩, ⟨rp M φ w, rp_mem_Rf M φ hk⟩,
          ⟨0, Fml.one_le_size φ⟩), tp_rp M φ w⟩
    obtain ⟨u, hu⟩ := hu
    have h1 := (truth M φ φ (self_mem_subs φ) u).2
      ((sat_iff_of_tp M φ hu (self_mem_subs φ)).2 hw)
    obtain ⟨M', w', h'⟩ := exists_fin_of_fintype (newM M φ) u h1
    exact ⟨_, card_Dom_le M φ, M', w', h'⟩
  · rintro ⟨n, -, M, w, hw⟩
    exact satisfiable_of_fin M w hw

end Small

end PBML

end OpenProblems
