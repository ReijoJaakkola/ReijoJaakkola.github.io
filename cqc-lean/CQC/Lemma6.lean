import CQC.Binary3

/-!
# Lemma 6, proved for the explicit tags

The tags `H_i = K_{i+2} + J_{2(s-i-1)+2}` (`tagAdj`, a complete join) satisfy Lemma 6:

* the Mycielski graphs `J_{k+2}` (`jAdj k`) are triangle-free (`jAdj_triFree`), `(k+2)`-colourable
  (`jCol`) and not `(k+1)`-colourable (`myc_lower`);
* `H_i` has no clique on `i + 5` vertices (`tag_clique_bound`) but one on `i + 4`, and every proper
  colouring of `H_i` uses at least `2s - i + 2` colours (`tag_lower`) while `tagCol` uses
  `2s - i + 2`; both are monotone under homomorphisms, so the tags are pairwise incomparable;
* every edge lies in a triangle and all triangles are linked to the triangle `(0, 1, i + 2)` through
  triangles sharing edges (`tri_hub`).
-/

open Finset

namespace CQC

theorem jSize_ge (k : ℕ) : 2 ≤ jSize k := by
  induction k with
  | zero => simp [jSize]
  | succ k ih => simp only [jSize]; omega

theorem jAdj_zero (u v : ℕ) : jAdj 0 u v = true ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  simp [jAdj]

theorem jAdj_succ (k u v : ℕ) : jAdj (k + 1) u v = true ↔
    (u < jSize k ∧ v < jSize k ∧ jAdj k u v = true) ∨
    (u < jSize k ∧ jSize k ≤ v ∧ v < 2 * jSize k ∧ jAdj k u (v - jSize k) = true) ∨
    (jSize k ≤ u ∧ u < 2 * jSize k ∧ v < jSize k ∧ jAdj k (u - jSize k) v = true) ∨
    (jSize k ≤ u ∧ u < 2 * jSize k ∧ v = 2 * jSize k) ∨
    (u = 2 * jSize k ∧ jSize k ≤ v ∧ v < 2 * jSize k) := by
  rw [jAdj]
  split_ifs with h1 h2 h3 h4 h5
  all_goals simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and, not_lt] at *
  all_goals
    constructor
    · intro h
      first
      | exact Or.inl ⟨by omega, by omega, h⟩
      | exact Or.inr (Or.inl ⟨by omega, by omega, by omega, h⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, h⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))
      | exact h.elim
    · rintro (⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;>
        first | trivial | omega

theorem jAdj_lt : ∀ {k u v : ℕ}, jAdj k u v = true → u < jSize k ∧ v < jSize k := by
  intro k
  induction k with
  | zero => intro u v h; rw [jAdj_zero] at h; simp only [jSize]; omega
  | succ k ih =>
    intro u v h
    rw [jAdj_succ] at h
    simp only [jSize]
    rcases h with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

theorem jAdj_symm_imp : ∀ {k u v : ℕ}, jAdj k u v = true → jAdj k v u = true := by
  intro k
  induction k with
  | zero => intro u v h; rw [jAdj_zero] at h ⊢; omega
  | succ k ih =>
    intro u v h
    rw [jAdj_succ] at h ⊢
    rcases h with ⟨h1, h2, h⟩ | ⟨h1, h2, h3, h⟩ | ⟨h1, h2, h3, h⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h1, ih h⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h3, h1, ih h⟩))
    · exact Or.inr (Or.inl ⟨h3, h1, h2, ih h⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, h1, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3, h1⟩)))

theorem jAdj_symm (k u v : ℕ) : jAdj k u v = jAdj k v u :=
  Bool.eq_iff_iff.mpr ⟨jAdj_symm_imp, jAdj_symm_imp⟩

theorem jAdj_irrefl : ∀ (k u : ℕ), jAdj k u u = false := by
  intro k
  induction k with
  | zero => intro u; rw [Bool.eq_false_iff]; intro h; rw [jAdj_zero] at h; omega
  | succ k ih =>
    intro u
    rw [Bool.eq_false_iff]
    intro h
    rw [jAdj_succ] at h
    rcases h with ⟨_, _, h⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
    · rw [ih] at h; exact absurd h (by simp)
    all_goals omega

theorem jAdj_01 : ∀ k, jAdj k 0 1 = true := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have := jSize_ge k
    exact (jAdj_succ k 0 1).mpr (Or.inl ⟨by omega, by omega, ih⟩)

/-- The Mycielski graphs are triangle-free. -/
theorem jAdj_triFree : ∀ (k a b c : ℕ), jAdj k a b = true → jAdj k b c = true →
    jAdj k a c = true → False := by
  intro k
  induction k with
  | zero => intro a b c h1 h2 h3; rw [jAdj_zero] at h1 h2 h3; omega
  | succ k ih =>
    intro a b c h1 h2 h3
    rw [jAdj_succ] at h1 h2 h3
    rcases h1 with ⟨_, _, h1⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    rcases h2 with ⟨_, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    rcases h3 with ⟨_, _, h3⟩ | ⟨_, _, _, h3⟩ | ⟨_, _, _, h3⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    first
    | omega
    | exact ih a b c h1 h2 h3
    | exact ih a b (c - jSize k) h1 h2 h3
    | exact ih (a - jSize k) b c h1 h2 h3
    | exact ih a (b - jSize k) c h1 h2 h3

/-- A proper `(k+2)`-colouring of `J_{k+2}`: duplicates copy their originals, the apex is new. -/
def jCol : ℕ → ℕ → ℕ
  | 0, u => if u = 0 then 0 else 1
  | k + 1, u =>
    if u < jSize k then jCol k u else if u < 2 * jSize k then jCol k (u - jSize k) else k + 2

theorem jCol_lt : ∀ k u, jCol k u < k + 2 := by
  intro k
  induction k with
  | zero => intro u; simp only [jCol]; split_ifs <;> omega
  | succ k ih =>
    intro u
    simp only [jCol]
    split_ifs
    · have := ih u; omega
    · have := ih (u - jSize k); omega
    · omega

theorem jCol_proper : ∀ {k u v : ℕ}, jAdj k u v = true → jCol k u ≠ jCol k v := by
  intro k
  induction k with
  | zero =>
    intro u v h
    rw [jAdj_zero] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [jCol]
  | succ k ih =>
    intro u v h
    rw [jAdj_succ] at h
    have l1 := jCol_lt k (u - jSize k)
    have l2 := jCol_lt k (v - jSize k)
    simp only [jCol]
    rcases h with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
      split_ifs <;> first | omega | exact ih h

theorem jAdj_old (k u v : ℕ) (hu : u < jSize k) (hv : v < jSize k) (h : jAdj k u v = true) :
    jAdj (k + 1) u v = true := (jAdj_succ k u v).mpr (Or.inl ⟨hu, hv, h⟩)

theorem jAdj_dup (k u v : ℕ) (hu : u < jSize k) (hv : v < jSize k) (h : jAdj k u v = true) :
    jAdj (k + 1) (u + jSize k) v = true :=
  (jAdj_succ k _ v).mpr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hv, by simpa using h⟩)))

theorem jAdj_apex (k u : ℕ) (hu : u < jSize k) : jAdj (k + 1) (u + jSize k) (2 * jSize k) = true :=
  (jAdj_succ k _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩))))

/-- **The chromatic number of `J_{k+2}` is at least `k + 2`**: a proper colouring with colours in
`P` has `k + 2 ≤ |P|` (Mycielski; recolour the apex colour class by the duplicates' colours). -/
theorem myc_lower : ∀ (k : ℕ) (c : ℕ → ℕ) (P : Finset ℕ), (∀ u < jSize k, c u ∈ P) →
    (∀ u v, jAdj k u v = true → c u ≠ c v) → k + 2 ≤ P.card := by
  intro k
  induction k with
  | zero =>
    intro c P hP hc
    have h01 : c 0 ≠ c 1 := hc 0 1 rfl
    have hsub : ({c 0, c 1} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hP 0 (by simp [jSize])
      · exact hP 1 (by simp [jSize])
    have := Finset.card_le_card hsub
    rw [Finset.card_pair h01] at this
    omega
  | succ k ih =>
    intro c P hP hc
    have hsz : jSize (k + 1) = 2 * jSize k + 1 := rfl
    have ha : c (2 * jSize k) ∈ P := hP _ (by omega)
    have h1 : ∀ u < jSize k, (fun u => if c u = c (2 * jSize k) then c (u + jSize k) else c u) u ∈
        P.erase (c (2 * jSize k)) := by
      intro u hu
      simp only
      split_ifs with h
      · exact Finset.mem_erase.mpr ⟨hc _ _ (jAdj_apex k u hu), hP _ (by omega)⟩
      · exact Finset.mem_erase.mpr ⟨h, hP _ (by omega)⟩
    have h2 : ∀ u v, jAdj k u v = true →
        (fun u => if c u = c (2 * jSize k) then c (u + jSize k) else c u) u ≠
          (fun u => if c u = c (2 * jSize k) then c (u + jSize k) else c u) v := by
      intro u v huv
      obtain ⟨hu, hv⟩ := jAdj_lt huv
      have e1 : c u ≠ c v := hc _ _ (jAdj_old k u v hu hv huv)
      have e2 : c (u + jSize k) ≠ c v := hc _ _ (jAdj_dup k u v hu hv huv)
      have e3 : c u ≠ c (v + jSize k) := by
        have := hc _ _ (jAdj_dup k v u hv hu (by rw [jAdj_symm]; exact huv))
        exact fun h => this h.symm
      simp only
      split_ifs with ha hb hb
      · exact absurd (ha.trans hb.symm) e1
      · exact e2
      · exact e3
      · exact e1
    have := ih _ _ h1 h2
    rw [Finset.card_erase_of_mem ha] at this
    omega

/-! ### The tags -/

theorem tagSz_ge (s i : ℕ) : i + 2 + 2 ≤ tagSz s i := by
  have := jSize_ge (2 * (s - (i + 1))); unfold tagSz; omega

theorem tagAdj_iff (s i u v : ℕ) : tagAdj s i u v = true ↔
    u < tagSz s i ∧ v < tagSz s i ∧ u ≠ v ∧
      (u < i + 2 ∨ v < i + 2 ∨ jAdj (2 * (s - (i + 1))) (u - (i + 2)) (v - (i + 2)) = true) := by
  have hsz := tagSz_ge s i
  rw [tagAdj]
  split_ifs with h1 h2 h3
  all_goals simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne,
    ne_eq, not_and, not_lt, not_or] at *
  · constructor
    · intro h; exact ⟨by omega, by omega, h, Or.inl h1.1⟩
    · rintro ⟨-, -, h, -⟩; exact h
  · constructor
    · intro _
      exact ⟨h2.1, h2.2, by omega, h3.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
    · intro _; trivial
  · constructor
    · intro h
      refine ⟨h2.1, h2.2, ?_, Or.inr (Or.inr h)⟩
      intro huv
      subst huv
      rw [jAdj_irrefl] at h
      exact absurd h (by simp)
    · rintro ⟨-, -, -, h | h | h⟩
      · omega
      · omega
      · exact h
  · constructor
    · intro h; exact h.elim
    · rintro ⟨h, h', -⟩; omega

/-- The clique vertices `w < i + 2` are adjacent to every other vertex. -/
theorem tagAdj_univ {s i w u : ℕ} (hw : w < i + 2) (hu : u < tagSz s i) (h : u ≠ w) :
    tagAdj s i w u = true ∧ tagAdj s i u w = true := by
  have hsz := tagSz_ge s i
  exact ⟨(tagAdj_iff s i w u).mpr ⟨by omega, hu, Ne.symm h, Or.inl hw⟩,
    (tagAdj_iff s i u w).mpr ⟨hu, by omega, h, Or.inr (Or.inl hw)⟩⟩

theorem tagAdj_symm (s i u v : ℕ) : tagAdj s i u v = tagAdj s i v u := by
  rw [Bool.eq_iff_iff, tagAdj_iff, tagAdj_iff, jAdj_symm]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h2, h1, Ne.symm h3, by tauto⟩

theorem tagAdj_irrefl (s i u : ℕ) : tagAdj s i u u = false := by
  rw [Bool.eq_false_iff]
  intro h
  exact ((tagAdj_iff s i u u).mp h).2.2.1 rfl

/-- Every edge of a tag lies in a triangle. -/
theorem tag_edge_tri {s i u v : ℕ} (h : tagAdj s i u v = true) : ∃ w, IsTri s i (u, v, w) := by
  obtain ⟨hu, hv, huv, -⟩ := (tagAdj_iff s i u v).mp h
  have hsz := tagSz_ge s i
  by_cases h0 : u ≠ 0 ∧ v ≠ 0
  · exact ⟨0, by
      unfold IsTri
      exact ⟨h, (tagAdj_univ (by omega) hv h0.2).2, (tagAdj_univ (by omega) hu h0.1).2⟩⟩
  · by_cases h1 : u ≠ 1 ∧ v ≠ 1
    · exact ⟨1, by
        unfold IsTri
        exact ⟨h, (tagAdj_univ (by omega) hv h1.2).2, (tagAdj_univ (by omega) hu h1.1).2⟩⟩
    · refine ⟨i + 2, ?_⟩
      unfold IsTri
      exact ⟨h, (tagAdj_univ (s := s) (i := i) (w := v) (u := i + 2) (by omega) (by omega)
        (by omega)).1, (tagAdj_univ (s := s) (i := i) (w := u) (u := i + 2) (by omega) (by omega)
        (by omega)).1⟩

theorem rtg_symm {α : Type} {R : α → α → Prop} (hR : ∀ x y, R x y → R y x) {x y : α}
    (h : Relation.ReflTransGen R x y) : Relation.ReflTransGen R y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hR _ _ hbc) ih

/-- Every triangle of a tag is linked to the triangle `(0, 1, i + 2)` through triangles sharing
edges. -/
theorem tri_hub {s i : ℕ} (T : ℕ × ℕ × ℕ) (hT : IsTri s i T) :
    Relation.ReflTransGen (fun T T' => IsTri s i T ∧ IsTri s i T' ∧ ShareEdge T T') T
      (0, 1, i + 2) := by
  obtain ⟨a, b, c⟩ := T
  have hsz := tagSz_ge s i
  have hT' := hT
  unfold IsTri at hT'
  obtain ⟨hab, hbc, hac⟩ := hT'
  obtain ⟨ha, hb, hab', -⟩ := (tagAdj_iff s i a b).mp hab
  obtain ⟨-, hc, hbc', -⟩ := (tagAdj_iff s i b c).mp hbc
  obtain ⟨-, -, hac', -⟩ := (tagAdj_iff s i a c).mp hac
  have tri01 : ∀ x, x < tagSz s i → x ≠ 0 → x ≠ 1 → IsTri s i (0, 1, x) := by
    intro x hx h0 h1
    unfold IsTri
    exact ⟨(tagAdj_univ (s := s) (i := i) (w := 0) (u := 1) (by omega) (by omega) (by omega)).1,
      (tagAdj_univ (w := 1) (by omega) hx h1).1, (tagAdj_univ (w := 0) (by omega) hx h0).1⟩
  have hub : ∀ x, x < tagSz s i → x ≠ 0 → x ≠ 1 →
      Relation.ReflTransGen (fun T T' => IsTri s i T ∧ IsTri s i T' ∧ ShareEdge T T') (0, 1, x)
        (0, 1, i + 2) := by
    intro x hx h0 h1
    refine Relation.ReflTransGen.single ⟨tri01 x hx h0 h1, tri01 _ (by omega) (by omega) (by omega),
      0, 1, by omega, ?_⟩
    simp [MemT]
  -- one step from `T` to a triangle sharing two of its vertices
  have step : ∀ (T' : ℕ × ℕ × ℕ) (p q : ℕ), IsTri s i T' → p ≠ q → MemT p (a, b, c) →
      MemT q (a, b, c) → MemT p T' → MemT q T' →
      (fun T T' => IsTri s i T ∧ IsTri s i T' ∧ ShareEdge T T') (a, b, c) T' :=
    fun T' p q h hpq h1 h2 h3 h4 => ⟨hT, h, p, q, hpq, h1, h2, h3, h4⟩
  by_cases h0 : a = 0 ∨ b = 0 ∨ c = 0
  · by_cases h1 : a = 1 ∨ b = 1 ∨ c = 1
    · exact Relation.ReflTransGen.single (step _ 0 1 (tri01 _ (by omega) (by omega) (by omega))
        (by omega) (by simp only [MemT]; omega) (by simp only [MemT]; omega) (by simp [MemT])
        (by simp [MemT]))
    · -- `p` is a vertex of `T` other than `0`
      have hp : ∃ p, MemT p (a, b, c) ∧ p ≠ 0 ∧ p ≠ 1 ∧ p < tagSz s i := by
        by_cases ha0 : a = 0
        · exact ⟨b, by simp [MemT], by omega, by omega, hb⟩
        · exact ⟨a, by simp [MemT], ha0, by omega, ha⟩
      obtain ⟨p, hpT, hp0, hp1, hpl⟩ := hp
      exact Relation.ReflTransGen.head (step (0, 1, p) 0 p (tri01 p hpl hp0 hp1) (Ne.symm hp0)
        (by simp only [MemT]; omega) hpT (by simp [MemT]) (by simp [MemT])) (hub p hpl hp0 hp1)
  · by_cases h1 : a = 1 ∨ b = 1 ∨ c = 1
    · have hp : ∃ p, MemT p (a, b, c) ∧ p ≠ 0 ∧ p ≠ 1 ∧ p < tagSz s i := by
        by_cases ha1 : a = 1
        · exact ⟨b, by simp [MemT], by omega, by omega, hb⟩
        · exact ⟨a, by simp [MemT], by omega, ha1, ha⟩
      obtain ⟨p, hpT, hp0, hp1, hpl⟩ := hp
      exact Relation.ReflTransGen.head (step (0, 1, p) 1 p (tri01 p hpl hp0 hp1) (Ne.symm hp1)
        (by simp only [MemT]; omega) hpT (by simp [MemT]) (by simp [MemT])) (hub p hpl hp0 hp1)
    · -- replace `a` by `0`, then `c` by `1`
      have t1 : IsTri s i (0, b, c) := by
        unfold IsTri
        exact ⟨(tagAdj_univ (w := 0) (by omega) hb (by omega)).1, hbc,
          (tagAdj_univ (w := 0) (by omega) hc (by omega)).1⟩
      have s2 : (fun T T' => IsTri s i T ∧ IsTri s i T' ∧ ShareEdge T T') (0, b, c) (0, 1, b) :=
        ⟨t1, tri01 b hb (by omega) (by omega), 0, b, by omega, by simp [MemT], by simp [MemT],
          by simp [MemT], by simp [MemT]⟩
      exact Relation.ReflTransGen.head (step (0, b, c) b c t1 hbc' (by simp [MemT])
        (by simp [MemT]) (by simp [MemT]) (by simp [MemT]))
        (Relation.ReflTransGen.head s2 (hub b hb (by omega) (by omega)))

/-- Any two triangles of a tag are linked through triangles sharing edges. -/
theorem tri_connected {s i : ℕ} {T T' : ℕ × ℕ × ℕ} (hT : IsTri s i T) (hT' : IsTri s i T') :
    Relation.ReflTransGen (fun T T' => IsTri s i T ∧ IsTri s i T' ∧ ShareEdge T T') T T' := by
  refine (tri_hub T hT).trans (rtg_symm ?_ (tri_hub T' hT'))
  rintro X Y ⟨hX, hY, p, q, hpq, h1, h2, h3, h4⟩
  exact ⟨hY, hX, p, q, hpq, h3, h4, h1, h2⟩

/-! ### Incomparability -/

/-- A proper colouring of `H_j` with `2s - j + 2` colours. -/
def tagCol (s j u : ℕ) : ℕ := if u < j + 2 then u else j + 2 + jCol (2 * (s - (j + 1))) (u - (j + 2))

theorem tagCol_lt (s j u : ℕ) : tagCol s j u < j + 2 + (2 * (s - (j + 1)) + 2) := by
  unfold tagCol
  split_ifs
  · omega
  · have := jCol_lt (2 * (s - (j + 1))) (u - (j + 2)); omega

theorem tagCol_proper {s j u v : ℕ} (h : tagAdj s j u v = true) : tagCol s j u ≠ tagCol s j v := by
  obtain ⟨-, -, huv, hor⟩ := (tagAdj_iff s j u v).mp h
  have l1 := jCol_lt (2 * (s - (j + 1))) (u - (j + 2))
  have l2 := jCol_lt (2 * (s - (j + 1))) (v - (j + 2))
  unfold tagCol
  split_ifs with h1 h2 h2
  · exact huv
  · omega
  · omega
  · rcases hor with h' | h' | h'
    · omega
    · omega
    · have := jCol_proper h'; omega

/-- **The chromatic number of `H_i` is at least `2s - i + 2`.** -/
theorem tag_lower {s i : ℕ} (c : ℕ → ℕ) (P : Finset ℕ) (hP : ∀ u < tagSz s i, c u ∈ P)
    (hc : ∀ u v, tagAdj s i u v = true → c u ≠ c v) :
    i + 2 + (2 * (s - (i + 1)) + 2) ≤ P.card := by
  classical
  have hsz : tagSz s i = i + 2 + jSize (2 * (s - (i + 1))) := rfl
  have hKc : ((Finset.range (i + 2)).image c).card = i + 2 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro u hu v hv huv
    by_contra hne
    simp only [Finset.coe_range, Set.mem_Iio] at hu hv
    exact hc u v (tagAdj_univ (w := u) hu (by omega) (Ne.symm hne)).1 huv
  have hsub : (Finset.range (i + 2)).image c ⊆ P := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    exact hP u (by simp only [Finset.mem_range] at hu; omega)
  have hJ : 2 * (s - (i + 1)) + 2 ≤ (P \ (Finset.range (i + 2)).image c).card := by
    apply myc_lower (2 * (s - (i + 1))) (fun u => c (u + (i + 2)))
    · intro u hu
      refine Finset.mem_sdiff.mpr ⟨hP _ (by omega), ?_⟩
      intro hx
      obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_range] at hw
      exact hc w (u + (i + 2)) (tagAdj_univ hw (by omega) (by omega)).1 hwe
    · intro u v huv
      apply hc
      obtain ⟨hu, hv⟩ := jAdj_lt huv
      refine (tagAdj_iff s i _ _).mpr ⟨by omega, by omega, ?_, Or.inr (Or.inr (by simpa using huv))⟩
      intro h
      have : u = v := by omega
      subst this
      rw [jAdj_irrefl] at huv
      exact absurd huv (by simp)
  rw [Finset.card_sdiff_of_subset hsub, hKc] at hJ
  have := Finset.card_le_card hsub
  omega

/-- A colouring argument: no homomorphism `H_i → H_j` for `i < j`. -/
theorem no_hom_col {s i j : ℕ} (hij : i < j) (hjs : j < s) (e : ℕ → ℕ)
    (he : ∀ u v, tagAdj s i u v = true → tagAdj s j (e u) (e v) = true) : False := by
  have := tag_lower (s := s) (i := i) (fun u => tagCol s j (e u))
    (Finset.range (j + 2 + (2 * (s - (j + 1)) + 2)))
    (fun u _ => Finset.mem_range.mpr (tagCol_lt s j (e u)))
    (fun u v huv => tagCol_proper (he u v huv))
  rw [Finset.card_range] at this
  omega

/-- **The clique number of `H_j` is at most `j + 4`.** -/
theorem tag_clique_bound {s j : ℕ} (Q : Finset ℕ)
    (hQ : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → tagAdj s j x y = true) : Q.card ≤ j + 4 := by
  classical
  have h1 : (Q.filter (· < j + 2)).card ≤ j + 2 := by
    calc _ ≤ (Finset.range (j + 2)).card :=
          Finset.card_le_card (fun x hx => by
            simp only [Finset.mem_filter] at hx
            exact Finset.mem_range.mpr hx.2)
      _ = j + 2 := Finset.card_range _
  have h2 : (Q.filter (fun x => ¬ x < j + 2)).card ≤ 2 := by
    by_contra hlt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (not_le.mp hlt)
    simp only [Finset.mem_filter] at ha hb hc
    have adj : ∀ x y, x ∈ Q → y ∈ Q → ¬ x < j + 2 → ¬ y < j + 2 → x ≠ y →
        jAdj (2 * (s - (j + 1))) (x - (j + 2)) (y - (j + 2)) = true := by
      intro x y hx hy hx' hy' hxy
      obtain ⟨-, -, -, h⟩ := (tagAdj_iff s j x y).mp (hQ x hx y hy hxy)
      rcases h with h | h | h
      · omega
      · omega
      · exact h
    exact jAdj_triFree _ _ _ _ (adj a b ha.1 hb.1 ha.2 hb.2 hab) (adj b c hb.1 hc.1 hb.2 hc.2 hbc)
      (adj a c ha.1 hc.1 ha.2 hc.2 hac)
  have := Finset.card_filter_add_card_filter_not (s := Q) (fun x => x < j + 2)
  omega

/-- A clique argument: no homomorphism `H_i → H_j` for `j < i`. -/
theorem no_hom_clique {s i j : ℕ} (hji : j < i) (e : ℕ → ℕ)
    (he : ∀ u v, tagAdj s i u v = true → tagAdj s j (e u) (e v) = true) : False := by
  classical
  have hsz := tagSz_ge s i
  have hC : ∀ u ∈ Finset.range (i + 4), ∀ v ∈ Finset.range (i + 4), u ≠ v →
      tagAdj s i u v = true := by
    intro u hu v hv huv
    simp only [Finset.mem_range] at hu hv
    refine (tagAdj_iff s i u v).mpr ⟨by omega, by omega, huv, ?_⟩
    by_cases h : u < i + 2
    · exact Or.inl h
    · by_cases h' : v < i + 2
      · exact Or.inr (Or.inl h')
      · right; right
        have : (u - (i + 2) = 0 ∧ v - (i + 2) = 1) ∨ (u - (i + 2) = 1 ∧ v - (i + 2) = 0) := by
          omega
        rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact jAdj_01 _
        · rw [h1, h2, jAdj_symm]; exact jAdj_01 _
  have hinj : Set.InjOn e ↑(Finset.range (i + 4)) := by
    intro u hu v hv heq
    by_contra hne
    have := he u v (hC u hu v hv hne)
    rw [heq, tagAdj_irrefl] at this
    exact absurd this (by simp)
  have hcard := Finset.card_image_of_injOn hinj
  rw [Finset.card_range] at hcard
  have hb := tag_clique_bound (s := s) (j := j) ((Finset.range (i + 4)).image e) (by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact he u v (hC u hu v hv (fun h => hxy (h ▸ rfl))))
  omega

/-- **Lemma 6** holds for the explicit tags. -/
theorem lemma6 (s : ℕ) : Lemma6 s := by
  refine ⟨fun i _ u v => tagAdj_symm s i u v, fun i _ u => tagAdj_irrefl s i u,
    fun i _ u v h => tag_edge_tri h, fun i _ T T' hT hT' => tri_connected hT hT', ?_⟩
  intro i _ j hj hij e he
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact no_hom_col h hj e he
  · exact no_hom_clique h e he

end CQC
