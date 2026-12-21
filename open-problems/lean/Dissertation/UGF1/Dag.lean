import Dissertation.UGF1.Upper

/-!
# UGF₁ (manuscript 005): DAG-size

005 §2 measures a formula also by its **DAG-size**: the number of nodes of a DAG representing
its syntax tree plus the sizes of the node labels, where quantifier lists and argument lists
are charged their length. The smallest such DAG has one node per distinct subformula, so

  `Fml.dag θ = |subF θ| + Σ_{χ ∈ subF θ} label χ`,

where `label χ` is what the root of `χ` contributes to the ordinary size (`Fml.label`).

* `common`: **Theorem `int:thm:common`**: if every relation symbol occurring in both `φ` and
  `ψ` has arity at most `r`, the interpolant returned by `interp` has DAG-size at most
  `2 ^ (160 (r + 1)^(r + 1) (n + 4)²)`, where `n = |φ| + |ψ|`. For fixed `r` this is
  `2^(n^O(1))`.
* `bounded`: **Theorem `int:thm:bounded`**, the size claim: the same bound when every relation
  symbol of `φ` and `ψ` has arity at most `r`. (Its running time claim is not formalized.)

Accounting (`dagS_union_subF_le`): adding the subformulas of `θ` to a set `A` closed under
subformulas adds at most `cost A θ` to the total label size, where `cost A θ` is the size of
`θ` in which the members of `A` cost nothing. The separators of a round are added to the nodes
of the earlier rounds (`Setup.nodes`), and only their new top parts count
(`Setup.cost_sepAt_succ_le`). That part has singly exponential size when the common arity is
bounded, since `Setup.card_image_theta_le` counts the disjuncts `Θ_T` by their keys.

**Not yet author-audited.**
-/

namespace Dissertation

namespace UGF

universe u

open Fml

open scoped Classical

/-! ### DAG-size and relative cost -/

section General

variable {σ : Vocab} {V : Type}

namespace Fml

/-- The label of the root of `θ`: what it contributes to the ordinary size. An atom is
charged its argument list, a block its quantifier list. -/
def label : Fml σ V → ℕ
  | rel R _ => σ.arity R + 1
  | eq _ _ => 3
  | neg _ => 1
  | conj _ _ => 1
  | ex ys _ => ys.card + 1

/-- The total label size of a set of nodes. -/
noncomputable def dagS (F : Finset (Fml σ V)) : ℕ := ∑ χ ∈ F, χ.label

/-- **DAG-size** (005 §2): the nodes of the smallest DAG of `θ`, one per distinct subformula,
plus the sizes of their labels. -/
noncomputable def dag (θ : Fml σ V) : ℕ := θ.subF.card + dagS θ.subF

/-- The size of `θ` when the formulas of `A` cost nothing. -/
noncomputable def cost (A : Finset (Fml σ V)) : Fml σ V → ℕ
  | rel R xs => if rel R xs ∈ A then 0 else σ.arity R + 1
  | eq x y => if eq x y ∈ A then 0 else 3
  | neg φ => if neg φ ∈ A then 0 else cost A φ + 1
  | conj φ ψ => if conj φ ψ ∈ A then 0 else cost A φ + cost A ψ + 1
  | ex ys φ => if ex ys φ ∈ A then 0 else ys.card + cost A φ + 1

/-- Closed under subformulas. -/
def SubClosed (A : Finset (Fml σ V)) : Prop := ∀ χ ∈ A, χ.subF ⊆ A

end Fml

theorem self_mem_subF (θ : Fml σ V) : θ ∈ θ.subF := by
  cases θ <;> simp [subF]

theorem subF_subset_of_mem : ∀ {θ χ : Fml σ V}, χ ∈ θ.subF → χ.subF ⊆ θ.subF
  | rel R xs, χ, h => by
    simp only [subF, Finset.mem_singleton] at h
    subst h
    exact le_rfl
  | eq x y, χ, h => by
    simp only [subF, Finset.mem_singleton] at h
    subst h
    exact le_rfl
  | neg φ, χ, h => by
    simp only [subF, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact le_rfl
    · refine (subF_subset_of_mem h).trans ?_
      simp only [subF]
      exact Finset.subset_insert _ _
  | conj φ ψ, χ, h => by
    simp only [subF, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact le_rfl
    · refine (subF_subset_of_mem h).trans ?_
      simp only [subF]
      exact (Finset.subset_union_left).trans (Finset.subset_insert _ _)
    · refine (subF_subset_of_mem h).trans ?_
      simp only [subF]
      exact (Finset.subset_union_right).trans (Finset.subset_insert _ _)
  | ex ys φ, χ, h => by
    simp only [subF, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact le_rfl
    · refine (subF_subset_of_mem h).trans ?_
      simp only [subF]
      exact Finset.subset_insert _ _

theorem subClosed_subF (θ : Fml σ V) : SubClosed θ.subF := fun _ h => subF_subset_of_mem h

theorem Fml.SubClosed.union {A B : Finset (Fml σ V)} (hA : SubClosed A) (hB : SubClosed B) :
    SubClosed (A ∪ B) := by
  intro χ h
  rcases Finset.mem_union.1 h with h | h
  · exact (hA χ h).trans Finset.subset_union_left
  · exact (hB χ h).trans Finset.subset_union_right

theorem subClosed_empty : SubClosed (∅ : Finset (Fml σ V)) := fun _ h => by simp at h

theorem subClosed_biUnion {ι : Type} (s : Finset ι) {f : ι → Finset (Fml σ V)}
    (h : ∀ i ∈ s, SubClosed (f i)) : SubClosed (s.biUnion f) := by
  intro χ hχ
  obtain ⟨i, hi, hχ⟩ := Finset.mem_biUnion.1 hχ
  exact (h i hi χ hχ).trans (Finset.subset_biUnion_of_mem f hi)

theorem cost_eq_zero {A : Finset (Fml σ V)} {θ : Fml σ V} (h : θ ∈ A) : cost A θ = 0 := by
  cases θ <;> simp [cost, h]

theorem cost_neg_le (A : Finset (Fml σ V)) (φ : Fml σ V) : cost A (neg φ) ≤ cost A φ + 1 := by
  simp only [cost]
  split_ifs <;> omega

theorem cost_conj_le (A : Finset (Fml σ V)) (φ ψ : Fml σ V) :
    cost A (conj φ ψ) ≤ cost A φ + cost A ψ + 1 := by
  simp only [cost]
  split_ifs <;> omega

theorem cost_ex_le (A : Finset (Fml σ V)) (ys : Finset V) (φ : Fml σ V) :
    cost A (ex ys φ) ≤ ys.card + cost A φ + 1 := by
  simp only [cost]
  split_ifs <;> omega

theorem cost_le_size (A : Finset (Fml σ V)) : ∀ θ : Fml σ V, cost A θ ≤ θ.size
  | rel R xs => by
    simp only [cost, size]
    split_ifs <;> omega
  | eq x y => by
    simp only [cost, size]
    split_ifs <;> omega
  | neg φ => by
    have h1 := cost_le_size A φ
    have h2 := cost_neg_le A φ
    simp only [size]
    omega
  | conj φ ψ => by
    have h1 := cost_le_size A φ
    have h2 := cost_le_size A ψ
    have h3 := cost_conj_le A φ ψ
    simp only [size]
    omega
  | ex ys φ => by
    have h1 := cost_le_size A φ
    have h2 := cost_ex_le A ys φ
    simp only [size]
    omega

theorem cost_anti {A B : Finset (Fml σ V)} (hAB : A ⊆ B) : ∀ θ : Fml σ V, cost B θ ≤ cost A θ
  | rel R xs => by
    by_cases hB : rel R xs ∈ B
    · rw [cost_eq_zero hB]
      exact Nat.zero_le _
    · have hA : rel R xs ∉ A := fun h => hB (hAB h)
      simp only [cost, if_neg hA, if_neg hB]
      exact le_rfl
  | eq x y => by
    by_cases hB : eq x y ∈ B
    · rw [cost_eq_zero hB]
      exact Nat.zero_le _
    · have hA : eq x y ∉ A := fun h => hB (hAB h)
      simp only [cost, if_neg hA, if_neg hB]
      exact le_rfl
  | neg φ => by
    by_cases hB : neg φ ∈ B
    · rw [cost_eq_zero hB]
      exact Nat.zero_le _
    · have hA : neg φ ∉ A := fun h => hB (hAB h)
      have := cost_anti hAB φ
      simp only [cost, if_neg hA, if_neg hB]
      omega
  | conj φ ψ => by
    by_cases hB : conj φ ψ ∈ B
    · rw [cost_eq_zero hB]
      exact Nat.zero_le _
    · have hA : conj φ ψ ∉ A := fun h => hB (hAB h)
      have h1 := cost_anti hAB φ
      have h2 := cost_anti hAB ψ
      simp only [cost, if_neg hA, if_neg hB]
      omega
  | ex ys φ => by
    by_cases hB : ex ys φ ∈ B
    · rw [cost_eq_zero hB]
      exact Nat.zero_le _
    · have hA : ex ys φ ∉ A := fun h => hB (hAB h)
      have := cost_anti hAB φ
      simp only [cost, if_neg hA, if_neg hB]
      omega

theorem dagS_union_le (F G : Finset (Fml σ V)) : dagS (F ∪ G) ≤ dagS F + dagS G := by
  unfold dagS
  have := Finset.sum_union_inter (s₁ := F) (s₂ := G) (f := fun χ => χ.label)
  omega

theorem dagS_insert_le (x : Fml σ V) (F : Finset (Fml σ V)) :
    dagS (insert x F) ≤ x.label + dagS F := by
  rw [Finset.insert_eq]
  refine (dagS_union_le _ _).trans ?_
  simp [dagS]

theorem dagS_mono {F G : Finset (Fml σ V)} (h : F ⊆ G) : dagS F ≤ dagS G :=
  Finset.sum_le_sum_of_subset h

theorem dagS_empty : dagS (∅ : Finset (Fml σ V)) = 0 := by simp [dagS]

theorem one_le_label (θ : Fml σ V) : 1 ≤ θ.label := by
  cases θ <;> simp [label]

theorem card_le_dagS (F : Finset (Fml σ V)) : F.card ≤ dagS F := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun χ _ => one_le_label χ

theorem dag_le_two_dagS (θ : Fml σ V) : θ.dag ≤ 2 * dagS θ.subF := by
  have := card_le_dagS θ.subF
  unfold dag
  omega

theorem dagS_biUnion_le {ι : Type} (s : Finset ι) (f : ι → Finset (Fml σ V)) :
    dagS (s.biUnion f) ≤ ∑ i ∈ s, dagS (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [dagS]
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (dagS_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- **The accounting lemma.** Adding the nodes of `θ` to a set closed under subformulas
costs at most `cost A θ`. -/
theorem dagS_union_subF_le : ∀ (θ : Fml σ V) {A : Finset (Fml σ V)}, SubClosed A →
    dagS (A ∪ θ.subF) ≤ dagS A + cost A θ
  | rel R xs, A, hA => by
    by_cases h : rel R xs ∈ A
    · rw [Finset.union_eq_left.2 (hA _ h)]
      omega
    · have e : cost A (rel R xs) = (rel R xs).label := by simp [cost, h, label]
      have e2 : dagS (rel R xs).subF = (rel R xs).label := by simp [subF, dagS]
      have := dagS_union_le A (rel R xs).subF
      omega
  | eq x y, A, hA => by
    by_cases h : eq x y ∈ A
    · rw [Finset.union_eq_left.2 (hA _ h)]
      omega
    · have e : cost A (eq x y) = (eq x y : Fml σ V).label := by simp [cost, h, label]
      have e2 : dagS (eq x y : Fml σ V).subF = (eq x y : Fml σ V).label := by simp [subF, dagS]
      have := dagS_union_le A (eq x y : Fml σ V).subF
      omega
  | neg φ, A, hA => by
    by_cases h : neg φ ∈ A
    · rw [Finset.union_eq_left.2 (hA _ h)]
      omega
    · have e : cost A (neg φ) = cost A φ + 1 := by simp [cost, h]
      have e2 : A ∪ (neg φ).subF = insert (neg φ) (A ∪ φ.subF) := by
        ext χ
        simp only [subF, Finset.mem_union, Finset.mem_insert]
        tauto
      rw [e, e2]
      have h1 := dagS_union_subF_le φ hA
      have h2 := dagS_insert_le (neg φ) (A ∪ φ.subF)
      have h3 : (neg φ).label = 1 := rfl
      omega
  | conj φ ψ, A, hA => by
    by_cases h : conj φ ψ ∈ A
    · rw [Finset.union_eq_left.2 (hA _ h)]
      omega
    · have e : cost A (conj φ ψ) = cost A φ + cost A ψ + 1 := by simp [cost, h]
      have e2 : A ∪ (conj φ ψ).subF = insert (conj φ ψ) ((A ∪ φ.subF) ∪ ψ.subF) := by
        ext χ
        simp only [subF, Finset.mem_union, Finset.mem_insert]
        tauto
      rw [e, e2]
      have hA' : SubClosed (A ∪ φ.subF) := hA.union (subClosed_subF φ)
      have h1 := dagS_union_subF_le φ hA
      have h2 := dagS_union_subF_le ψ hA'
      have h3 := cost_anti (Finset.subset_union_left : A ⊆ A ∪ φ.subF) ψ
      have h4 := dagS_insert_le (conj φ ψ) ((A ∪ φ.subF) ∪ ψ.subF)
      have h5 : (conj φ ψ).label = 1 := rfl
      omega
  | ex ys φ, A, hA => by
    by_cases h : ex ys φ ∈ A
    · rw [Finset.union_eq_left.2 (hA _ h)]
      omega
    · have e : cost A (ex ys φ) = ys.card + cost A φ + 1 := by simp [cost, h]
      have e2 : A ∪ (ex ys φ).subF = insert (ex ys φ) (A ∪ φ.subF) := by
        ext χ
        simp only [subF, Finset.mem_union, Finset.mem_insert]
        tauto
      rw [e, e2]
      have h1 := dagS_union_subF_le φ hA
      have h2 := dagS_insert_le (ex ys φ) (A ∪ φ.subF)
      have h3 : (ex ys φ).label = ys.card + 1 := rfl
      omega

theorem dagS_union_biUnion_le {ι : Type} {A : Finset (Fml σ V)} (hA : SubClosed A)
    (s : Finset ι) (f : ι → Fml σ V) :
    dagS (A ∪ s.biUnion fun i => (f i).subF) ≤ dagS A + ∑ i ∈ s, cost A (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have e : A ∪ ((f i).subF ∪ s.biUnion fun i => (f i).subF) =
        (A ∪ s.biUnion fun i => (f i).subF) ∪ (f i).subF := by
      ext χ
      simp only [Finset.mem_union]
      tauto
    rw [e]
    have hA' : SubClosed (A ∪ s.biUnion fun i => (f i).subF) :=
      hA.union (subClosed_biUnion s fun j _ => subClosed_subF (f j))
    have h1 := dagS_union_subF_le (f i) hA'
    have h2 := cost_anti (Finset.subset_union_left : A ⊆ A ∪ s.biUnion fun i => (f i).subF) (f i)
    omega

/-! ### Costs of the derived connectives -/

theorem cost_disj_le (A : Finset (Fml σ V)) (φ ψ : Fml σ V) :
    cost A (disj φ ψ) ≤ cost A φ + cost A ψ + 4 := by
  unfold disj
  have h1 := cost_neg_le A (conj (neg φ) (neg ψ))
  have h2 := cost_conj_le A (neg φ) (neg ψ)
  have h3 := cost_neg_le A φ
  have h4 := cost_neg_le A ψ
  omega

theorem cost_exU_le (A : Finset (Fml σ V)) (x : V) (φ : Fml σ V) :
    cost A (exU x φ) ≤ cost A φ + 6 := by
  unfold exU
  have h1 := cost_ex_le A {x} (conj (eq x x) φ)
  have h2 := cost_conj_le A (eq x x) φ
  have h3 := cost_le_size A (eq x x : Fml σ V)
  rw [Finset.card_singleton] at h1
  simp only [size] at h3
  omega

theorem cost_bigConj_le (A : Finset (Fml σ V)) (e : Fml σ V) :
    ∀ (l : List (Fml σ V)) (B : ℕ), (∀ φ ∈ l, cost A φ ≤ B) →
      cost A (bigConj e l) ≤ l.length * (B + 1) + cost A e
  | [], B, _ => by simp [bigConj]
  | [φ], B, h => by
    have h1 := h φ (List.mem_singleton_self φ)
    simp only [bigConj, List.length_singleton]
    omega
  | φ :: ψ :: l, B, h => by
    have ih := cost_bigConj_le A e (ψ :: l) B fun χ hχ => h χ (List.mem_cons_of_mem _ hχ)
    have h1 := h φ (List.mem_cons_self ..)
    have h2 := cost_conj_le A φ (bigConj e (ψ :: l))
    simp only [bigConj, List.length_cons] at ih h2 ⊢
    nlinarith

theorem cost_bigDisj_le (A : Finset (Fml σ V)) (e : Fml σ V) :
    ∀ (l : List (Fml σ V)) (B : ℕ), (∀ φ ∈ l, cost A φ ≤ B) →
      cost A (bigDisj e l) ≤ l.length * (B + 4) + cost A e
  | [], B, _ => by simp [bigDisj]
  | [φ], B, h => by
    have h1 := h φ (List.mem_singleton_self φ)
    simp only [bigDisj, List.length_singleton]
    omega
  | φ :: ψ :: l, B, h => by
    have ih := cost_bigDisj_le A e (ψ :: l) B fun χ hχ => h χ (List.mem_cons_of_mem _ hχ)
    have h1 := h φ (List.mem_cons_self ..)
    have h2 := cost_disj_le A φ (bigDisj e (ψ :: l))
    simp only [bigDisj, List.length_cons] at ih h2 ⊢
    nlinarith

theorem cost_conjL_le (A : Finset (Fml σ V)) (x : V) (l : List (Fml σ V)) (B : ℕ)
    (h : ∀ φ ∈ l, cost A φ ≤ B) : cost A (conjL x l) ≤ l.length * (B + 1) + 3 := by
  have h1 := cost_bigConj_le A (eq x x) l B h
  have h2 := cost_le_size A (eq x x : Fml σ V)
  simp only [size] at h2
  unfold conjL
  omega

theorem cost_disjL_le (A : Finset (Fml σ V)) (x : V) (l : List (Fml σ V)) (B : ℕ)
    (h : ∀ φ ∈ l, cost A φ ≤ B) : cost A (disjL x l) ≤ l.length * (B + 4) + 4 := by
  have h1 := cost_bigDisj_le A (neg (eq x x)) l B h
  have h2 := cost_le_size A (neg (eq x x) : Fml σ V)
  simp only [size] at h2
  unfold disjL
  omega

theorem cost_conjS_le [DecidableEq V] (A : Finset (Fml σ V)) (x : V) (l : List (Fml σ V))
    (B : ℕ) (h : ∀ φ ∈ l, cost A φ ≤ B) : cost A (conjS x l) ≤ l.length * (B + 1) + 9 := by
  have h1 := cost_bigConj_le A (topS x) l B h
  have h2 := cost_le_size A (topS x : Fml σ V)
  rw [size_topS] at h2
  unfold conjS
  omega

theorem cost_disjS_le [DecidableEq V] (A : Finset (Fml σ V)) (x : V) (l : List (Fml σ V))
    (B : ℕ) (h : ∀ φ ∈ l, cost A φ ≤ B) : cost A (disjS x l) ≤ l.length * (B + 4) + 10 := by
  have h1 := cost_bigDisj_le A (botS x) l B h
  have h2 := cost_le_size A (botS x : Fml σ V)
  rw [size_botS] at h2
  unfold disjS
  omega

end General

/-! ### Arithmetic -/

section Arith2

theorem le_two_pow_of_le {x X : ℕ} (h : x ≤ X) : x ≤ 2 ^ X := h.trans (lt_two_pow' X).le

theorem le_two_pow_mono {a i k : ℕ} (ha : a ≤ 2 ^ i) (h : i ≤ k) : a ≤ 2 ^ k :=
  ha.trans (two_pow_le_two_pow h)

theorem two_pow_mul_two_pow_le {a b i j k : ℕ} (ha : a ≤ 2 ^ i) (hb : b ≤ 2 ^ j)
    (h : i + j ≤ k) : a * b ≤ 2 ^ k := by
  refine (Nat.mul_le_mul ha hb).trans ?_
  rw [← pow_add]
  exact two_pow_le_two_pow h

theorem add_le_two_pow {a b i k : ℕ} (ha : a ≤ 2 ^ i) (hb : b ≤ 2 ^ i) (h : i + 1 ≤ k) :
    a + b ≤ 2 ^ k := by
  have e : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ]; ring
  refine (Nat.add_le_add ha hb).trans ?_
  rw [e]
  exact two_pow_le_two_pow h

theorem keys_bound_mono2 {a s p r m P : ℕ} (ha : a ≤ r) (hs : s ≤ m) (hp : p ≤ P) (hr : 1 ≤ r) :
    a * (2 ^ (s * a ^ a) * (p + 1) ^ a) ≤ r * (2 ^ (m * r ^ r) * (P + 1) ^ r) := by
  have h1 : a ^ a ≤ r ^ r := (Nat.pow_le_pow_left ha a).trans (Nat.pow_le_pow_right hr ha)
  have h2 : s * a ^ a ≤ m * r ^ r := Nat.mul_le_mul hs h1
  have h3 : (p + 1) ^ a ≤ (P + 1) ^ r :=
    (Nat.pow_le_pow_left (by omega) a).trans (Nat.pow_le_pow_right (by omega) ha)
  exact Nat.mul_le_mul ha (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) h2) h3)

end Arith2

/-! ### The nodes of the separators -/

variable {τ : Vocab}

namespace Setup

variable {S : Setup τ}

theorem cost_Dsep_le (A : Finset (Fml τ ℕ)) {Z : Finset (Pair τ)} {sep : SepFam τ} {B : ℕ}
    {π : Finset (extV τ ℕ).Sym} {x : ℕ} (hsep : ∀ π' ∈ S.piR, cost A (sep (π, π') x) ≤ B) :
    cost A (S.Dsep Z sep π x) ≤ S.piR.card * (B + 1) + 3 := by
  unfold Dsep
  refine (cost_conjL_le A x _ B fun φ hφ => ?_).trans ?_
  · obtain ⟨π', hπ', rfl⟩ := List.mem_map.1 hφ
    exact hsep π' (Finset.mem_filter.1 (Finset.mem_toList.1 hπ')).1
  · rw [List.length_map, Finset.length_toList]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)) _

theorem cost_Hsep_le (A : Finset (Fml τ ℕ)) {Z : Finset (Pair τ)} {sep : SepFam τ} {B : ℕ}
    (hsep : ∀ π ∈ S.piL, ∀ π' ∈ S.piR, cost A (sep (π, π') 0) ≤ B) :
    cost A (S.Hsep Z sep) ≤ S.piL.card * ((S.piR.card * (B + 1) + 3) + 13) + 10 := by
  unfold Hsep
  refine (cost_disjS_le A 0 _ (S.piR.card * (B + 1) + 3 + 6) fun φ hφ => ?_).trans ?_
  · obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hφ
    have hπL := (Finset.mem_filter.1 (Finset.mem_toList.1 hπ)).1
    exact (cost_exU_le A 0 _).trans (Nat.add_le_add_right (cost_Dsep_le A (hsep π hπL)) 6)
  · rw [List.length_map, Finset.length_toList]
    have h1 := Nat.mul_le_mul_right (S.piR.card * (B + 1) + 3 + 6 + 4)
      (Finset.card_filter_le S.piL fun π => π ∉ dom Z)
    have h2 : S.piL.card * (S.piR.card * (B + 1) + 3 + 6 + 4) ≤
        S.piL.card * (S.piR.card * (B + 1) + 3 + 13) := Nat.mul_le_mul_left _ (by omega)
    omega

theorem cost_thetaK_le (A : Finset (Fml τ ℕ)) {Z : Finset (Pair τ)} {sep : SepFam τ} {B : ℕ}
    (hsep : ∀ π ∈ S.piL, ∀ π' ∈ S.piR, ∀ x < S.w, cost A (sep (π, π') x) ≤ B) {κ : Key τ}
    (hκ : κ ∈ S.keys) {v : ℕ} (hv : v < S.w) :
    cost A (S.thetaK Z sep κ v) ≤
      2 * S.aS + 8 + (S.S0.card * S.aS ^ S.aS + S.aS * S.aS + S.aS) *
        (S.aS + 5 + (S.piR.card * (B + 1) + 3)) := by
  obtain ⟨k, c, ty⟩ := κ
  have hk : k < min S.aS S.w := Finset.mem_range.1 (Finset.mem_sigma.1 hκ).1
  obtain ⟨hka', hkw'⟩ := lt_min_iff.1 hk
  have hka : k + 1 ≤ S.aS := hka'
  have hkw : k + 1 ≤ S.w := hkw'
  have hcty := Finset.mem_product.1 (Finset.mem_sigma.1 hκ).2
  have hc : c ⊆ S.fsAtoms k := Finset.mem_powerset.1 hcty.1
  have hty : ∀ j, ty j ∈ S.piL := fun j => Fintype.mem_piFinset.1 hcty.2 j
  set D := S.piR.card * (B + 1) + 3 with hD
  have hys : (S.ysK k v).card ≤ S.aS := by
    unfold ysK
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hgam : cost A (S.gamK k c v) ≤ S.aS + 3 := by
    refine (cost_le_size A _).trans ?_
    unfold gamK
    split_ifs with h
    · have := arity_le_aS (Finset.mem_sigma.1 (hc h.choose_spec)).1
      simp only [size]
      omega
    · simp [size]
  have hbody : cost A (S.bodyK Z sep k c ty v) ≤
      (S.S0.card * S.aS ^ S.aS + S.aS * S.aS + S.aS) * (S.aS + 5 + D) + 3 := by
    unfold bodyK
    refine (cost_conjL_le A v _ (S.aS + 4 + D) fun φ hφ => ?_).trans ?_
    · simp only [List.mem_append] at hφ
      rcases hφ with (hφ | hφ) | hφ
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hφ
        refine (cost_le_size A _).trans ?_
        have := arity_le_aS (Finset.mem_sigma.1 (Finset.mem_toList.1 hq)).1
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
      have h1 := (card_fsAtoms_le (S := S) k).trans
        (Nat.mul_le_mul_left S.S0.card (Nat.pow_le_pow_left hka S.aS))
      have h2 := card_dist_le (τ := τ) S.w v k
      have h3 : (k + 1) * (k + 1) ≤ S.aS * S.aS := Nat.mul_le_mul hka hka
      have h4 : (S.fsAtoms k).card + (dist S.w v k : List (Fml τ ℕ)).length + (k + 1) ≤
          S.S0.card * S.aS ^ S.aS + S.aS * S.aS + S.aS := by omega
      have := Nat.mul_le_mul_right (S.aS + 4 + D + 1) h4
      nlinarith
  show cost A (ex (S.ysK k v) (conj (S.gamK k c v) (S.bodyK Z sep k c ty v))) ≤ _
  have e1 := cost_ex_le A (S.ysK k v) (conj (S.gamK k c v) (S.bodyK Z sep k c ty v))
  have e2 := cost_conj_le A (S.gamK k c v) (S.bodyK Z sep k c ty v)
  omega

theorem cost_leftSep_le (A : Finset (Fml τ ℕ)) (hw : 0 < S.w) {P K B : ℕ}
    (hP1 : S.piL.card ≤ P) (hP2 : S.piR.card ≤ P) (hK : S.keys.card ≤ K) {Z : Finset (Pair τ)}
    {sep : SepFam τ} (hsep : ∀ π ∈ S.piL, ∀ π' ∈ S.piR, ∀ x < S.w, cost A (sep (π, π') x) ≤ B)
    (p : Pair τ) {v : ℕ} (hv : v < S.w) :
    cost A (S.leftSep Z sep p v) ≤ LfB S.aS (S.S0.card * S.aS ^ S.aS) P K B := by
  unfold leftSep LfB
  split_ifs with hd
  · refine (cost_disj_le A _ _).trans ?_
    have hH := cost_Hsep_le A (Z := Z) (fun π hπ π' hπ' => hsep π hπ π' hπ' 0 hw)
    have hT : ∀ φ ∈ ((S.vis hd.choose p.1).image fun T => S.theta Z sep T v).toList,
        cost A φ ≤ 2 * S.aS + 8 + (S.S0.card * S.aS ^ S.aS + S.aS * S.aS + S.aS) *
          (S.aS + 5 + (P * (B + 1) + 3)) := by
      intro φ hφ
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hφ)
      rw [S.theta_eq_thetaK]
      refine (cost_thetaK_le A hsep (vis_key_mem hT) hv).trans ?_
      gcongr
    have hL := cost_disjL_le A v _ _ hT
    rw [Finset.length_toList] at hL
    have hc := card_image_theta_le (S := S) Z sep hd.choose p.1 v
    have e1 : S.piL.card * (S.piR.card * (B + 1) + 3 + 13) + 10 ≤
        P * (P * (B + 1) + 3 + 13) + 10 := by gcongr
    have e2 := Nat.mul_le_mul_right (2 * S.aS + 8 + (S.S0.card * S.aS ^ S.aS + S.aS * S.aS +
      S.aS) * (S.aS + 5 + (P * (B + 1) + 3)) + 4) (hc.trans hK)
    omega
  · exact (cost_le_size A _).trans (by simp [size])

theorem cost_propSepL_le (A : Finset (Fml τ ℕ)) {P B : ℕ} (hP1 : S.piL.card ≤ P)
    (hP2 : S.piR.card ≤ P) {Z : Finset (Pair τ)} {sep : SepFam τ}
    (hsep : ∀ π ∈ S.piL, ∀ π' ∈ S.piR, cost A (sep (π, π') 0) ≤ B) (t : TReq (extV τ ℕ) ℕ) :
    cost A (S.propSepL Z sep t) ≤ P * (P * (B + 1) + 7) + 10 := by
  unfold propSepL
  refine (cost_exU_le A 0 _).trans ?_
  have h1 := cost_disjL_le A 0 ((S.piL.filter fun π => Sat (tI (oneT π)) t.lam fun _ => 0).toList.map
    fun π => S.Dsep Z sep π 0) (P * (B + 1) + 3) fun φ hφ => by
      obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hφ
      have hπL := (Finset.mem_filter.1 (Finset.mem_toList.1 hπ)).1
      refine (cost_Dsep_le A (hsep π hπL)).trans ?_
      gcongr
  rw [List.length_map, Finset.length_toList] at h1
  have h2 : (S.piL.filter fun π => Sat (tI (oneT π)) t.lam fun _ => 0).card *
      (P * (B + 1) + 3 + 4) ≤ P * (P * (B + 1) + 7) :=
    Nat.mul_le_mul ((Finset.card_filter_le _ _).trans hP1) (by omega)
  omega

variable (S) in
/-- The relevant pairs of 1-types. -/
noncomputable def pairs : Finset (Pair τ) := S.piL ×ˢ S.piR

variable (S) in
/-- The nodes of the separators of the rounds up to `i`, for the relevant pairs and every
variable of the pool. -/
noncomputable def nodes : ℕ → Finset (Fml τ ℕ)
  | 0 => (S.pairs ×ˢ Finset.range S.w).biUnion fun q => (S.sepAt 0 q.1 q.2).subF
  | i + 1 => nodes i ∪ (S.pairs ×ˢ Finset.range S.w).biUnion fun q => (S.sepAt (i + 1) q.1 q.2).subF

theorem nodes_zero :
    S.nodes 0 = (S.pairs ×ˢ Finset.range S.w).biUnion fun q => (S.sepAt 0 q.1 q.2).subF := rfl

theorem nodes_succ (i : ℕ) : S.nodes (i + 1) =
    S.nodes i ∪ (S.pairs ×ˢ Finset.range S.w).biUnion fun q => (S.sepAt (i + 1) q.1 q.2).subF :=
  rfl

theorem subClosed_nodes : ∀ i, SubClosed (S.nodes i)
  | 0 => by
    rw [nodes_zero]
    exact subClosed_biUnion _ fun q _ => subClosed_subF _
  | i + 1 => by
    rw [nodes_succ]
    exact (subClosed_nodes i).union (subClosed_biUnion _ fun q _ => subClosed_subF _)

theorem sepAt_mem_nodes {q : Pair τ} (hq : q ∈ S.pairs) {x : ℕ} (hx : x < S.w) :
    ∀ i, S.sepAt i q x ∈ S.nodes i
  | 0 => by
    rw [nodes_zero]
    exact Finset.mem_biUnion.2 ⟨(q, x), Finset.mem_product.2 ⟨hq, Finset.mem_range.2 hx⟩,
      self_mem_subF _⟩
  | i + 1 => by
    rw [nodes_succ]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(q, x),
      Finset.mem_product.2 ⟨hq, Finset.mem_range.2 hx⟩, self_mem_subF _⟩)

theorem mem_pairs {π π' : Finset (extV τ ℕ).Sym} (h : π ∈ S.piL) (h' : π' ∈ S.piR) :
    (π, π') ∈ S.pairs :=
  Finset.mem_product.2 ⟨h, h'⟩

/-- **One round adds a singly exponential top part.** -/
theorem cost_sepAt_succ_le (hw : 0 < S.w) (i : ℕ) {p : Pair τ} (hp : p ∈ S.pairs) {v : ℕ}
    (hv : v < S.w) :
    cost (S.nodes i) (S.sepAt (i + 1) p v) ≤
      LfB S.aS (S.S0.card * S.aS ^ S.aS) (S.piL.card + S.piR.card)
        (S.keys.card + S.swap.keys.card) 1 + 1 := by
  have hsep : ∀ π ∈ S.piL, ∀ π' ∈ S.piR, ∀ x < S.w,
      cost (S.nodes i) (S.sepAt i (π, π') x) ≤ 1 := fun π hπ π' hπ' x hx => by
    rw [cost_eq_zero (sepAt_mem_nodes (mem_pairs hπ hπ') hx i)]
    omega
  simp only [sepAt]
  split_ifs with h1 h2
  · have := cost_leftSep_le (S.nodes i) hw (P := S.piL.card + S.piR.card)
      (K := S.keys.card + S.swap.keys.card) (by omega) (by omega) (by omega) (Z := S.Zr i)
      (sep := S.sepAt i) hsep p hv
    omega
  · have hsep' : ∀ π ∈ S.swap.piL, ∀ π' ∈ S.swap.piR, ∀ x < S.swap.w,
        cost (S.nodes i) ((fun (q : Pair τ) (x : ℕ) => neg (S.sepAt i q.swap x)) (π, π') x) ≤ 1 := by
      intro π hπ π' hπ' x hx
      show cost (S.nodes i) (neg (S.sepAt i (π', π) x)) ≤ 1
      refine (cost_neg_le _ _).trans ?_
      rw [cost_eq_zero (sepAt_mem_nodes (mem_pairs (S := S) hπ' hπ) hx i)]
    have := cost_leftSep_le (S := S.swap) (S.nodes i) hw (P := S.piL.card + S.piR.card)
      (K := S.keys.card + S.swap.keys.card) (show S.piR.card ≤ _ by omega)
      (show S.piL.card ≤ _ by omega) (show S.swap.keys.card ≤ _ by omega)
      (Z := swapZ (S.Zr i)) (sep := fun (q : Pair τ) (x : ℕ) => neg (S.sepAt i q.swap x))
      hsep' p.swap hv
    refine (cost_neg_le _ _).trans ?_
    rw [swap_aS] at this
    have h' : S.swap.S0 = S.S0 := rfl
    rw [h'] at this
    omega
  · rw [cost_eq_zero (sepAt_mem_nodes hp hv i)]
    omega

/-- **The DAG recurrence**: the nodes of the first `i + 1` rounds have total label size at
most `i + 1` times the cost of one round. -/
theorem dagS_nodes_le (hw : 0 < S.w) : ∀ i, dagS (S.nodes i) ≤ (i + 1) * (S.pairs.card * S.w *
    (LfB S.aS (S.S0.card * S.aS ^ S.aS) (S.piL.card + S.piR.card)
      (S.keys.card + S.swap.keys.card) 1 + S.aS + 6))
  | 0 => by
    rw [nodes_zero]
    have h := dagS_union_biUnion_le (A := ∅) subClosed_empty (S.pairs ×ˢ Finset.range S.w)
      fun q => S.sepAt 0 q.1 q.2
    rw [Finset.empty_union, dagS_empty, zero_add] at h
    refine h.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (S.aS + 5) fun q _ => ?_).trans ?_
    · exact (cost_le_size _ _).trans (size_diagSep_le q.1 q.2)
    · rw [Nat.nsmul_eq_mul, Finset.card_product, Finset.card_range]
      have : S.aS + 5 ≤ LfB S.aS (S.S0.card * S.aS ^ S.aS) (S.piL.card + S.piR.card)
          (S.keys.card + S.swap.keys.card) 1 + S.aS + 6 := by omega
      have := Nat.mul_le_mul_left (S.pairs.card * S.w) this
      omega
  | i + 1 => by
    have ih := dagS_nodes_le hw i
    rw [nodes_succ]
    have h := dagS_union_biUnion_le (subClosed_nodes (S := S) i) (S.pairs ×ˢ Finset.range S.w)
      fun q => S.sepAt (i + 1) q.1 q.2
    refine h.trans ?_
    set Y := S.pairs.card * S.w * (LfB S.aS (S.S0.card * S.aS ^ S.aS)
      (S.piL.card + S.piR.card) (S.keys.card + S.swap.keys.card) 1 + S.aS + 6) with hY
    have h2 : ∑ q ∈ S.pairs ×ˢ Finset.range S.w, cost (S.nodes i) (S.sepAt (i + 1) q.1 q.2) ≤
        (S.pairs ×ˢ Finset.range S.w).card • (LfB S.aS (S.S0.card * S.aS ^ S.aS)
          (S.piL.card + S.piR.card) (S.keys.card + S.swap.keys.card) 1 + 1) :=
      Finset.sum_le_card_nsmul _ _ _ fun q hq => cost_sepAt_succ_le hw i
        (Finset.mem_product.1 hq).1 (Finset.mem_range.1 (Finset.mem_product.1 hq).2)
    rw [Nat.nsmul_eq_mul, Finset.card_product, Finset.card_range] at h2
    have h3 : S.pairs.card * S.w * (LfB S.aS (S.S0.card * S.aS ^ S.aS)
        (S.piL.card + S.piR.card) (S.keys.card + S.swap.keys.card) 1 + 1) ≤ Y :=
      Nat.mul_le_mul_left _ (by omega)
    have e : (i + 1 + 1) * Y = (i + 1) * Y + Y := by ring
    rw [e]
    omega

theorem cost_propSep_le (hw : 0 < S.w) {P : ℕ} (hP1 : S.piL.card ≤ P) (hP2 : S.piR.card ≤ P) :
    cost (S.nodes S.Z0.card) S.propSep ≤ P * (P * 2 + 7) + 11 := by
  have hsep : ∀ π ∈ S.piL, ∀ π' ∈ S.piR,
      cost (S.nodes S.Z0.card) (S.sepAt S.Z0.card (π, π') 0) ≤ 1 := fun π hπ π' hπ' => by
    rw [cost_eq_zero (sepAt_mem_nodes (mem_pairs hπ hπ') hw S.Z0.card)]
    omega
  unfold propSep
  split_ifs with h1 h2
  · have := cost_propSepL_le (S.nodes S.Z0.card) hP1 hP2 (Z := S.Zs) hsep h1.choose
    simp only [Nat.reduceAdd] at this
    omega
  · have hsep' : ∀ π ∈ S.swap.piL, ∀ π' ∈ S.swap.piR, cost (S.nodes S.Z0.card)
        ((fun (q : Pair τ) (x : ℕ) => neg (S.sepAt S.Z0.card q.swap x)) (π, π') 0) ≤ 1 := by
      intro π hπ π' hπ'
      show cost _ (neg (S.sepAt S.Z0.card (π', π) 0)) ≤ 1
      refine (cost_neg_le _ _).trans ?_
      rw [cost_eq_zero (sepAt_mem_nodes (mem_pairs (S := S) hπ' hπ) hw S.Z0.card)]
    have := cost_propSepL_le (S := S.swap) (S.nodes S.Z0.card) hP2 hP1 (Z := swapZ S.Zs)
      (sep := fun (q : Pair τ) (x : ℕ) => neg (S.sepAt S.Z0.card q.swap x)) hsep' h2.choose
    simp only [Nat.reduceAdd] at this
    refine (cost_neg_le _ _).trans ?_
    omega
  · exact (cost_le_size _ _).trans (by simp [size])

/-- The bounds for one setup whose parameters are bounded in terms of `m` and `ρ`. -/
theorem dag_bounds {m ρ : ℕ} (hm : 4 ≤ m) (hρ : 1 ≤ ρ) (hw : 0 < S.w) (hw' : S.w ≤ 8 * m)
    (ha : S.aS ≤ ρ) (h0 : S.S0.card ≤ m) (hL : S.σL.card ≤ sigB m) (hR : S.σR.card ≤ sigB m) :
    dagS (S.nodes S.Z0.card) ≤ 2 ^ (150 * (ρ ^ ρ * m ^ 2)) ∧
      cost (S.nodes S.Z0.card) S.propSep ≤ 2 ^ (33 * (ρ ^ ρ * m ^ 2)) := by
  obtain ⟨X, hX⟩ : ∃ X, X = ρ ^ ρ * m ^ 2 := ⟨_, rfl⟩
  rw [← hX]
  have hρρ : 1 ≤ ρ ^ ρ := Nat.one_le_pow _ _ hρ
  have hρ1 : ρ ≤ ρ ^ ρ := by
    calc ρ = ρ ^ 1 := (pow_one ρ).symm
      _ ≤ ρ ^ ρ := Nat.pow_le_pow_right hρ hρ
  have hm2 : 16 ≤ m ^ 2 := by nlinarith
  have hmm : m + 3 ≤ m ^ 2 := by nlinarith
  have hX1 : m ^ 2 ≤ X := by rw [hX]; nlinarith
  have hX2 : ρ * m ^ 2 ≤ X := by rw [hX]; nlinarith
  have hX3 : m * ρ ^ ρ ≤ X := by rw [hX]; nlinarith
  have hX5 : 16 * ρ ≤ X := by nlinarith
  -- the parameters
  have hpL : S.piL.card ≤ 2 ^ (16 * m ^ 2) :=
    (card_piOf_le S.σL S.nL).trans (Nat.pow_le_pow_right (by omega) hL)
  have hpR : S.piR.card ≤ 2 ^ (16 * m ^ 2) :=
    (card_piOf_le S.σR S.nR).trans (Nat.pow_le_pow_right (by omega) hR)
  have hkL : S.keys.card ≤ ρ * (2 ^ (m * ρ ^ ρ) * (2 ^ (16 * m ^ 2) + 1) ^ ρ) :=
    card_keys_le.trans (keys_bound_mono2 ha h0 hpL hρ)
  have hkR : S.swap.keys.card ≤ ρ * (2 ^ (m * ρ ^ ρ) * (2 ^ (16 * m ^ 2) + 1) ^ ρ) :=
    (card_keys_le (S := S.swap)).trans (keys_bound_mono2 ha h0 hpR hρ)
  have hKB : ρ * (2 ^ (m * ρ ^ ρ) * (2 ^ (16 * m ^ 2) + 1) ^ ρ) ≤ 2 ^ (20 * X) := by
    have k1 : ρ ≤ 2 ^ X := le_two_pow_of_le (by omega)
    have k2 : 2 ^ (m * ρ ^ ρ) ≤ 2 ^ X := two_pow_le_two_pow hX3
    have k3 : (2 ^ (16 * m ^ 2) + 1) ^ ρ ≤ 2 ^ (17 * X) := by
      have k4 : 2 ^ (16 * m ^ 2) + 1 ≤ 2 ^ (17 * m ^ 2) := by
        have : 2 ^ (16 * m ^ 2) + 1 ≤ 2 ^ (16 * m ^ 2 + 1) := by
          rw [pow_succ 2 (16 * m ^ 2)]
          have := @Nat.one_le_two_pow (16 * m ^ 2)
          omega
        exact this.trans (two_pow_le_two_pow (by omega))
      calc (2 ^ (16 * m ^ 2) + 1) ^ ρ ≤ (2 ^ (17 * m ^ 2)) ^ ρ := Nat.pow_le_pow_left k4 ρ
        _ = 2 ^ (17 * m ^ 2 * ρ) := (pow_mul 2 _ ρ).symm
        _ ≤ 2 ^ (17 * X) := two_pow_le_two_pow (by nlinarith)
    exact two_pow_mul_two_pow_le k1 (two_pow_mul_two_pow_le k2 k3 le_rfl) (by omega)
  have hQa : S.aS ≤ 2 ^ (21 * X) := le_two_pow_mono (le_two_pow_of_le (show S.aS ≤ X by omega))
    (by omega)
  have hQf : S.S0.card * S.aS ^ S.aS ≤ 2 ^ (21 * X) := by
    have : S.S0.card * S.aS ^ S.aS ≤ m * ρ ^ ρ :=
      Nat.mul_le_mul h0 ((Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right hρ ha))
    exact le_two_pow_mono (le_two_pow_of_le (this.trans hX3)) (by omega)
  have hQP : S.piL.card + S.piR.card ≤ 2 ^ (21 * X) :=
    add_le_two_pow (le_two_pow_mono hpL (show 16 * m ^ 2 ≤ 20 * X by omega))
      (le_two_pow_mono hpR (show 16 * m ^ 2 ≤ 20 * X by omega)) (by omega)
  have hQK : S.keys.card + S.swap.keys.card ≤ 2 ^ (21 * X) :=
    add_le_two_pow (hkL.trans hKB) (hkR.trans hKB) (by omega)
  have hF := FB_le (B := 0) hQa hQf hQP hQK Nat.one_le_two_pow
  simp only [FB, Nat.zero_add, Nat.mul_one] at hF
  have hF' : LfB S.aS (S.S0.card * S.aS ^ S.aS) (S.piL.card + S.piR.card)
      (S.keys.card + S.swap.keys.card) 1 + S.aS + 6 ≤ 2 ^ (84 * X + 8) := by
    have e1 : (2 ^ (21 * X)) ^ 4 = 2 ^ (84 * X) := by
      rw [← pow_mul]
      congr 1
      ring
    have e2 : 2 ^ (84 * X + 8) = 2 ^ (84 * X) * 256 := by
      rw [pow_add]
      norm_num
    rw [e1] at hF
    have : S.aS + 5 ≤ 2 ^ (84 * X) :=
      le_two_pow_mono (le_two_pow_of_le (show S.aS + 5 ≤ X by omega)) (by omega)
    rw [e2]
    omega
  have hpairs : S.pairs.card ≤ 2 ^ (32 * X) := by
    unfold pairs
    rw [Finset.card_product]
    exact two_pow_mul_two_pow_le hpL hpR (by omega)
  have hZ : S.Z0.card + 1 ≤ 2 ^ (32 * X + 1) := by
    have h1 := two_pow_mul_two_pow_le hpL hpR (show 16 * m ^ 2 + 16 * m ^ 2 ≤ 32 * X by omega)
    have h2 := card_Z0_le (S := S)
    have h3 : 2 ^ (32 * X + 1) = 2 ^ (32 * X) * 2 := pow_succ _ _
    have h4 : 1 ≤ 2 ^ (32 * X) := Nat.one_le_two_pow
    omega
  have hww : S.w ≤ 2 ^ (X + 3) := by
    have e : 2 ^ (m + 3) = 2 ^ m * 8 := by
      rw [pow_add]
      norm_num
    have h1 : 8 * m ≤ 2 ^ (m + 3) := by
      rw [e]
      have := (lt_two_pow' m).le
      omega
    exact hw'.trans (h1.trans (two_pow_le_two_pow (by omega)))
  refine ⟨(dagS_nodes_le hw S.Z0.card).trans ?_, ?_⟩
  · have t1 := two_pow_mul_two_pow_le hpairs hww le_rfl
    have t2 := two_pow_mul_two_pow_le t1 hF' le_rfl
    have t3 := two_pow_mul_two_pow_le hZ t2 le_rfl
    exact t3.trans (two_pow_le_two_pow (by omega))
  · refine (cost_propSep_le hw (P := 2 ^ (16 * m ^ 2)) hpL hpR).trans ?_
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

end Setup

/-! ### Theorems `int:thm:common` and `int:thm:bounded` -/

section Common

variable {φ ψ : Fml τ ℕ}

theorem aS_setupOf_le_r {r : ℕ} (hr : ∀ R ∈ φ.symsF ∩ ψ.symsF, τ.arity R ≤ r)
    (G G' : Finset (Fml τ ℕ)) : (setupOf φ ψ G G').aS ≤ r := by
  unfold Setup.aS
  rw [setupOf_S0]
  exact Finset.sup_le fun R hR => hr R hR

theorem w_setupOf_le (G G' : Finset (Fml τ ℕ)) :
    (setupOf φ ψ G G').w ≤ 8 * (φ.size + ψ.size + 4) := by
  rw [setupOf_w]
  obtain ⟨h1, -⟩ := nfOf_sizeLe (gOf G) (φ := φ) (M := φ.size + ψ.size + 1) (by omega)
  obtain ⟨h2, -⟩ := nfOf_sizeLe (gOf G') (φ := neg ψ) (M := φ.size + ψ.size + 1)
    (by simp only [size]; omega)
  have e1 := wOfL_le (by omega) h1.2.1
  have e2 := wOfL_le (by omega) h2.2.1
  exact max_le (e1.trans (by omega)) (e2.trans (by omega))

/-- The nodes of the separators of all pairs of runs. -/
noncomputable def allNodes (φ ψ : Fml τ ℕ) : Finset (Fml τ ℕ) :=
  (runs φ ×ˢ runs (neg ψ)).biUnion fun GG =>
    (setupOf φ ψ GG.1 GG.2).nodes (setupOf φ ψ GG.1 GG.2).Z0.card

theorem dag_interpF_le (D C : ℕ)
    (hD : ∀ G G', dagS ((setupOf φ ψ G G').nodes (setupOf φ ψ G G').Z0.card) ≤ D)
    (hC : ∀ G G', cost ((setupOf φ ψ G G').nodes (setupOf φ ψ G G').Z0.card)
      (setupOf φ ψ G G').propSep ≤ C) :
    (interpF φ ψ).dag ≤ 2 * ((runs φ).card * (runs (neg ψ)).card * D +
      ((runs φ).card * ((runs (neg ψ)).card * (C + 1) + 9 + 4) + 10)) := by
  have hW : SubClosed (allNodes φ ψ) :=
    subClosed_biUnion _ fun GG _ => Setup.subClosed_nodes _
  have h1 := dag_le_two_dagS (interpF φ ψ)
  have h2 : dagS (interpF φ ψ).subF ≤ dagS (allNodes φ ψ ∪ (interpF φ ψ).subF) :=
    dagS_mono Finset.subset_union_right
  have h3 := dagS_union_subF_le (interpF φ ψ) hW
  have h4 : dagS (allNodes φ ψ) ≤ (runs φ).card * (runs (neg ψ)).card * D := by
    refine (dagS_biUnion_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ D fun GG _ => hD GG.1 GG.2).trans ?_
    rw [Nat.nsmul_eq_mul, Finset.card_product]
  have h5 : cost (allNodes φ ψ) (interpF φ ψ) ≤
      (runs φ).card * ((runs (neg ψ)).card * (C + 1) + 9 + 4) + 10 := by
    unfold interpF
    refine (cost_disjS_le _ 0 _ ((runs (neg ψ)).card * (C + 1) + 9) fun χ hχ => ?_).trans ?_
    · obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hχ
      refine (cost_conjS_le _ 0 _ C fun χ hχ => ?_).trans ?_
      · obtain ⟨G', hG', rfl⟩ := List.mem_map.1 hχ
        have hsub : (setupOf φ ψ G G').nodes (setupOf φ ψ G G').Z0.card ⊆ allNodes φ ψ := by
          intro χ hχ
          unfold allNodes
          exact Finset.mem_biUnion.2 ⟨(G, G'), Finset.mem_product.2 ⟨Finset.mem_toList.1 hG,
            Finset.mem_toList.1 hG'⟩, hχ⟩
        exact (cost_anti hsub _).trans (hC G G')
      · rw [List.length_map, Finset.length_toList]
    · rw [List.length_map, Finset.length_toList]
  omega

/-- **005, Theorem `int:thm:common`**: if every relation symbol occurring in both `φ` and `ψ`
has arity at most `r`, the interpolant returned by `interp` has DAG-size at most
`2 ^ (160 (r + 1)^(r + 1) (|φ| + |ψ| + 4)²)`; no bound on the private arities is needed. -/
theorem common {r : ℕ} (hr : ∀ R ∈ φ.symsF ∩ ψ.symsF, τ.arity R ≤ r) {θ : Fml τ ℕ}
    (h : interp φ ψ = some θ) :
    θ.dag ≤ 2 ^ (160 * ((r + 1) ^ (r + 1) * (φ.size + ψ.size + 4) ^ 2)) := by
  rw [interp_eq_some h]
  obtain ⟨m, hm⟩ : ∃ m, m = φ.size + ψ.size + 4 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (r + 1) ^ (r + 1) * m ^ 2 := ⟨_, rfl⟩
  rw [← hm, ← hX]
  have hb : ∀ G G', dagS ((setupOf φ ψ G G').nodes (setupOf φ ψ G G').Z0.card) ≤
      2 ^ (150 * X) ∧ cost ((setupOf φ ψ G G').nodes (setupOf φ ψ G G').Z0.card)
        (setupOf φ ψ G G').propSep ≤ 2 ^ (33 * X) := by
    intro G G'
    rw [hX]
    exact Setup.dag_bounds (by omega) (by omega) (w_setupOf_pos G G')
      ((w_setupOf_le G G').trans (by omega)) ((aS_setupOf_le_r hr G G').trans (by omega))
      (by rw [setupOf_S0]; exact card_commonS_le.trans (by omega))
      (by rw [hm]; exact card_σL_le G G') (by rw [hm]; exact card_σR_le G G')
  have hd := dag_interpF_le (φ := φ) (ψ := ψ) _ _ (fun G G' => (hb G G').1)
    (fun G G' => (hb G G').2)
  refine hd.trans ?_
  have hρρ : 1 ≤ (r + 1) ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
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
      2 ^ (152 * X) :=
    add_le_two_pow b3 (le_two_pow_mono (show 10 ≤ 2 ^ 4 by norm_num) (by omega)) (by omega)
  have a1 : (runs φ).card * (runs (neg ψ)).card * 2 ^ (150 * X) ≤ 2 ^ (152 * X) :=
    two_pow_mul_two_pow_le (two_pow_mul_two_pow_le r1 r2 le_rfl) le_rfl (by omega)
  have c1 := add_le_two_pow a1 b4 le_rfl
  calc _ ≤ 2 * 2 ^ (152 * X + 1) := Nat.mul_le_mul_left 2 c1
    _ = 2 ^ (152 * X + 2) := by rw [pow_succ 2 (152 * X + 1)]; ring
    _ ≤ 2 ^ (160 * X) := two_pow_le_two_pow (by omega)

/-- **005, Theorem `int:thm:bounded`**, the size claim: if every relation symbol of `φ` and `ψ`
has arity at most `r`, the interpolant returned by `interp` has DAG-size at most
`2 ^ (160 (r + 1)^(r + 1) (|φ| + |ψ| + 4)²)`. -/
theorem bounded {r : ℕ} (hr : ∀ R ∈ φ.symsF ∪ ψ.symsF, τ.arity R ≤ r) {θ : Fml τ ℕ}
    (h : interp φ ψ = some θ) :
    θ.dag ≤ 2 ^ (160 * ((r + 1) ^ (r + 1) * (φ.size + ψ.size + 4) ^ 2)) :=
  common (fun R hR => hr R (Finset.mem_union_left _ (Finset.mem_inter.1 hR).1)) h

variable (hτ : ∀ R, 0 < τ.arity R) (hφ : φ.IsUGF1) (hφs : φ.IsSentence) (hψ : ψ.IsUGF1)
  (hψs : ψ.IsSentence)

include hτ hφ hφs hψ hψs

/-- **005, Theorem `int:thm:common`** together with Theorem `int:thm:cip`: if `φ ⊨ ψ` and every
common relation symbol has arity at most `r`, the procedure returns a UGF₁ interpolant of
DAG-size at most `2 ^ (160 (r + 1)^(r + 1) (|φ| + |ψ| + 4)²)`. -/
theorem common_interpolant {r : ℕ} (hr : ∀ R ∈ φ.symsF ∩ ψ.symsF, τ.arity R ≤ r)
    (h : Entails.{u} φ ψ) :
    ∃ θ, interp φ ψ = some θ ∧ θ.IsUGF1 ∧ θ.IsSentence ∧ θ.syms ⊆ φ.syms ∩ ψ.syms ∧
      Entails.{u} φ θ ∧ Entails.{u} θ ψ ∧
      θ.dag ≤ 2 ^ (160 * ((r + 1) ^ (r + 1) * (φ.size + ψ.size + 4) ^ 2)) := by
  obtain ⟨h1, h2⟩ := cip.{u} hτ hφ hφs hψ hψs
  obtain ⟨θ, hθ⟩ := Option.isSome_iff_exists.1 (h1.2 h)
  obtain ⟨a1, a2, a3, a4, a5⟩ := h2 θ hθ
  exact ⟨θ, hθ, a1, a2, a3, a4, a5, common hr hθ⟩

end Common

end UGF

end Dissertation
