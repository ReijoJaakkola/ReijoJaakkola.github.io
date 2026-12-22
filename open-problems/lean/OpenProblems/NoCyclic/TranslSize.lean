import OpenProblems.NoCyclic.Translate

/-!
# 002: the size of the translation

002 (`GRA-Without-Cyclic-Permutation`), Section "The upper bound", final paragraph: the translation
`transl d` of the chain definitions is a term of the ordered algebra `G(s, I, ¬, C, ∩, ∃)` whose
size is polynomial in the number `N` of chains, their maximal length `L` and a bound `M` on the
arities of the intermediate relations.

* `uses_transl`: the translation uses only the operators of the ordered algebra (`Ord.ordOps`;
  the conjunction with a nullary relation, which the manuscript writes with `C`, is the test
  operator).
* `maxAr_transl_le`: its subterms have arity at most `M + 2`.
* `size_transl_le`: it has at most `610 * (N + L + M + 2) ^ 4` nodes.
-/

namespace OpenProblems

open Dissertation GRA

namespace NoCyclic

open Term

variable {τ : Vocab}

/-! ### Terms of the ordered algebra with atoms of bounded arity -/

/-- `OrdLe K T`: `T` uses only the operators of the ordered algebra, and its atoms have arity at
most `K`. -/
def OrdLe {σ : Vocab} (K : ℕ) : Term σ → Prop
  | atom R => σ.arity R ≤ K
  | diag => False
  | swap T => OrdLe K T
  | eq _ => False
  | subst T => OrdLe K T
  | neg T => OrdLe K T
  | join _ _ => False
  | proj T => OrdLe K T
  | cyl T U => OrdLe K T ∧ OrdLe K U
  | inter S T => OrdLe K S ∧ OrdLe K T
  | test T P => OrdLe K T ∧ OrdLe K P

section OrdLe

variable {σ : Vocab} {K : ℕ}

theorem OrdLe.uses {T : Term σ} (h : OrdLe K T) : T.Uses Ord.ordOps := by
  induction T with
  | atom R => trivial
  | diag => exact (h : False).elim
  | swap T ih => exact ⟨by simp [Ord.ordOps], ih h⟩
  | eq T _ => exact (h : False).elim
  | subst T ih => exact ⟨by simp [Ord.ordOps], ih h⟩
  | neg T ih => exact ⟨by simp [Ord.ordOps], ih h⟩
  | join S T _ _ => exact (h : False).elim
  | proj T ih => exact ⟨by simp [Ord.ordOps], ih h⟩
  | cyl T U ihT ihU =>
    simp only [OrdLe] at h
    exact ⟨by simp [Ord.ordOps], ihT h.1, ihU h.2⟩
  | inter S T ihS ihT =>
    simp only [OrdLe] at h
    exact ⟨by simp [Ord.ordOps], ihS h.1, ihT h.2⟩
  | test T P ihT ihP =>
    simp only [OrdLe] at h
    exact ⟨by simp [Ord.ordOps], ihT h.1, ihP h.2⟩

theorem OrdLe.subterms {T : Term σ} (h : OrdLe K T) : ∀ ψ ∈ Ord.subterms T, ψ.arity ≤ K := by
  induction T with
  | atom R =>
    intro ψ hψ
    simp only [Ord.subterms, List.mem_singleton] at hψ
    subst hψ
    exact h
  | diag => exact (h : False).elim
  | swap T ih =>
    have hT := ih h
    intro ψ hψ
    simp only [Ord.subterms, List.mem_cons] at hψ
    rcases hψ with rfl | hψ
    · exact hT T (Ord.mem_subterms_self T)
    · exact hT ψ hψ
  | eq T _ => exact (h : False).elim
  | subst T ih =>
    have hT := ih h
    intro ψ hψ
    simp only [Ord.subterms, List.mem_cons] at hψ
    rcases hψ with rfl | hψ
    · have := hT T (Ord.mem_subterms_self T)
      show (if 2 ≤ T.arity then T.arity - 1 else T.arity) ≤ K
      split_ifs <;> omega
    · exact hT ψ hψ
  | neg T ih =>
    have hT := ih h
    intro ψ hψ
    simp only [Ord.subterms, List.mem_cons] at hψ
    rcases hψ with rfl | hψ
    · exact hT T (Ord.mem_subterms_self T)
    · exact hT ψ hψ
  | join S T _ _ => exact (h : False).elim
  | proj T ih =>
    have hT := ih h
    intro ψ hψ
    simp only [Ord.subterms, List.mem_cons] at hψ
    rcases hψ with rfl | hψ
    · have := hT T (Ord.mem_subterms_self T)
      show T.arity - 1 ≤ K
      omega
    · exact hT ψ hψ
  | cyl T U ihT ihU =>
    simp only [OrdLe] at h
    have hT := ihT h.1
    have hU := ihU h.2
    intro ψ hψ
    simp only [Ord.subterms, List.mem_cons, List.mem_append] at hψ
    rcases hψ with rfl | hψ | hψ
    · have h1 := hT T (Ord.mem_subterms_self T)
      have h2 := hU U (Ord.mem_subterms_self U)
      show (if 1 ≤ T.arity ∧ U.arity = 1 then T.arity
        else if T.arity = 1 ∧ 1 ≤ U.arity then U.arity else 0) ≤ K
      split_ifs <;> omega
    · exact hT ψ hψ
    · exact hU ψ hψ
  | inter S T ihS ihT =>
    simp only [OrdLe] at h
    have hS := ihS h.1
    have hT := ihT h.2
    intro ψ hψ
    simp only [Ord.subterms, List.mem_cons, List.mem_append] at hψ
    rcases hψ with rfl | hψ | hψ
    · have h1 := hS S (Ord.mem_subterms_self S)
      show (if S.arity = T.arity then S.arity else 0) ≤ K
      split_ifs <;> omega
    · exact hS ψ hψ
    · exact hT ψ hψ
  | test T P ihT ihP =>
    simp only [OrdLe] at h
    have hT := ihT h.1
    have hP := ihP h.2
    intro ψ hψ
    simp only [Ord.subterms, List.mem_cons, List.mem_append] at hψ
    rcases hψ with rfl | hψ | hψ
    · exact hT T (Ord.mem_subterms_self T)
    · exact hT ψ hψ
    · exact hP ψ hψ

theorem OrdLe.maxAr_le {T : Term σ} (h : OrdLe K T) : Ord.maxAr T ≤ K := by
  rw [Ord.maxAr, foldr_max_le_iff]
  intro x hx
  obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hx
  exact h.subterms ψ hψ

theorem ordLe_union {T P : Term σ} (hT : OrdLe K T) (hP : OrdLe K P) :
    OrdLe K (Alg.union T P) := ⟨hT, hP⟩

theorem ordLe_allN {T : Term σ} (h : OrdLe K T) (n : ℕ) : OrdLe K (Alg.allN n T) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Alg.allN, Function.iterate_succ_apply']
    exact ih

theorem ordLe_eqn {T S : Term σ} (hT : OrdLe K T) (hS : OrdLe K S) : OrdLe K (Alg.eqn T S) :=
  ordLe_allN (T := Alg.union (inter T S) (inter (neg T) (neg S))) ⟨⟨hT, hS⟩, ⟨hT, hS⟩⟩ _

theorem ordLe_iffT {X Y : Term σ} (hX : OrdLe K X) (hY : OrdLe K Y) : OrdLe K (iffT X Y) :=
  ⟨⟨hX, hY⟩, ⟨hX, hY⟩⟩

theorem ordLe_plIn {H Hp : Term σ} (hH : OrdLe K H) (hHp : OrdLe K Hp) : OrdLe K (plIn H Hp) :=
  ⟨⟨hH, hHp⟩, ⟨hH, hHp⟩⟩

end OrdLe

/-! ### Sizes of the building blocks -/

section Sizes

variable {σ : Vocab}

theorem sum_map_le_mul {α : Type} (l : List α) (f : α → ℕ) (B : ℕ) (h : ∀ x ∈ l, f x ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    rw [Nat.succ_mul]
    omega

theorem size_union (T P : Term σ) : (Alg.union T P).size = T.size + P.size + 4 := by
  simp only [Alg.union, Term.size]
  omega

theorem size_all (T : Term σ) : (all T).size = T.size + 3 := by
  simp only [all, Term.size]

theorem size_allN (T : Term σ) (n : ℕ) : (Alg.allN n T).size = T.size + 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Alg.allN, Function.iterate_succ_apply', size_all]
    rw [Alg.allN] at ih
    rw [ih]
    ring

theorem size_iffT (X Y : Term σ) : (iffT X Y).size = 2 * X.size + 2 * Y.size + 8 := by
  simp only [iffT, size_union, Term.size]
  omega

theorem size_eqn (T S : Term σ) :
    (Alg.eqn T S).size = 2 * T.size + 2 * S.size + 8 + 3 * T.arity := by
  rw [Alg.eqn, size_allN]
  simp only [size_union, Term.size]
  omega

theorem size_plIn (H Hp : Term σ) : (plIn H Hp).size = 2 * H.size + 2 * Hp.size + 17 := by
  simp only [plIn, size_union, size_all, Term.size]
  omega

end Sizes

section Translation

variable (d : List (Chain τ)) (q : ℕ)

theorem size_topT (r : ℕ) : (topT r : XT τ).size = 7 := by
  simp only [topT, Alg.top, size_union, Term.size]

theorem size_lastT (r : ℕ) (U : XT τ) : (lastT r U).size = U.size + 8 := by
  simp only [lastT, Term.size, size_topT]
  omega

theorem size_penT (r : ℕ) (U : XT τ) : (penT r U).size = U.size + 9 := by
  simp only [penT, Term.size, size_lastT]

theorem size_agreeT (r : ℕ) (U : XT τ) : (agreeT r U).size = 4 * U.size + 42 := by
  simp only [agreeT, size_iffT, size_penT, size_lastT]
  omega

theorem size_bigAnd (r : ℕ) (ts : List (XT τ)) :
    (bigAnd r ts).size = 7 + (ts.map (fun t => t.size + 1)).sum := by
  induction ts with
  | nil => simp [bigAnd, size_topT]
  | cons t ts ih =>
    simp only [bigAnd, List.foldr_cons, Term.size, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    omega

theorem size_bigAnd_le {r B : ℕ} {ts : List (XT τ)} (h : ∀ t ∈ ts, t.size ≤ B) :
    (bigAnd r ts).size ≤ 7 + ts.length * (B + 1) := by
  rw [size_bigAnd]
  have := sum_map_le_mul ts (fun t => t.size + 1) (B + 1) (fun t ht => by
    have := h t ht
    omega)
  omega

theorem size_nmT (i j : ℕ) : (nmT d i j).size = 1 := rfl

theorem size_outT (u : ℕ) : (outT d u).size = 1 := rfl

theorem size_plT (i j : ℕ) : (plT d i j).size = 1 := rfl

theorem size_labT (c : ℕ) : (labT c : XT τ).size = 1 := rfl

theorem length_unames : (unames d).length ≤ d.length := by
  simp only [unames]
  exact (List.length_filter_le _ _).trans (by simp)

theorem size_tyT_le (r : ℕ) : (tyT d r).size ≤ 7 + 47 * d.length := by
  have h := size_bigAnd_le (r := r) (B := 46)
    (ts := (unames d).map (fun u => agreeT r (outT d u))) (by
      intro t ht
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
      rw [size_agreeT, size_outT])
  rw [List.length_map] at h
  have := length_unames d
  unfold tyT
  omega

theorem size_colT (r : ℕ) : (colT q r : XT τ).size ≤ 7 + 47 * q := by
  have h := size_bigAnd_le (r := r) (B := 46)
    (ts := (List.range q).map (fun c => agreeT r (labT c : XT τ))) (by
      intro t ht
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
      rw [size_agreeT, size_labT])
  rw [List.length_map, List.length_range] at h
  unfold colT
  omega

theorem size_simT_le (r : ℕ) : (simT d q r).size ≤ 15 + 47 * d.length + 47 * q := by
  have h1 := size_tyT_le d r
  have h2 := size_colT (τ := τ) q r
  simp only [simT, Term.size]
  omega

theorem size_fullT_le : (fullT d q).size ≤ 7 + q * (11 + 47 * d.length) := by
  have h := size_bigAnd_le (r := 1) (B := 10 + 47 * d.length)
    (ts := (List.range q).map (fun c => proj (cyl (tyT d 2) (labT c)))) (by
      intro t ht
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
      have := size_tyT_le d 2
      simp only [Term.size, size_labT]
      omega)
  rw [List.length_map, List.length_range] at h
  unfold fullT
  have e : q * (10 + 47 * d.length + 1) = q * (11 + 47 * d.length) := by ring
  omega

theorem length_pairsBelow : (pairsBelow q).length ≤ q * q := by
  simp only [pairsBelow, List.length_flatMap, List.length_map, List.length_range]
  have := sum_map_le_mul (List.range q) (fun c => c) q (fun c hc => by
    rw [List.mem_range] at hc
    omega)
  rw [List.length_range] at this
  simpa using this

theorem size_partT_le : (partT q : XT τ).size ≤ 19 + 3 * q + 9 * (q * q) := by
  have h1 := size_bigAnd_le (r := 1) (B := 2) (ts := (negLabs q : List (XT τ))) (by
    intro t ht
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    rfl)
  have h2 := size_bigAnd_le (r := 1) (B := 8) (ts := (pairLabs q : List (XT τ))) (by
    intro t ht
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    rw [size_union]
    rfl)
  have h3 := length_pairsBelow q
  simp only [negLabs, pairLabs, List.length_map, List.length_range] at h1 h2
  simp only [partT, size_all, partIn, Term.size]
  have h4 : (pairsBelow q).length * (8 + 1) ≤ 9 * (q * q) := by omega
  simp only [negLabs, pairLabs] at h1 h2 ⊢
  omega

theorem size_startT_le (st : Start τ) :
    (startT d q st).size ≤ 15 + 47 * d.length + 47 * q := by
  cases st with
  | sym R => simp only [startT, Term.size]; omega
  | diag => exact size_simT_le d q 2
  | empty k => simp only [startT, Alg.bot, Term.size]; omega
  | full k => rw [startT, size_topT]; omega

theorem size_stepT_le (i j : ℕ) (st : Step) : (stepT d i j st).size ≤ 11 := by
  cases st with
  | s => simp [stepT, Term.size, size_nmT]
  | I => simp [stepT, Term.size, size_nmT]
  | neg => simp [stepT, Term.size, size_nmT]
  | ex => simp [stepT, Term.size, size_nmT]
  | conj P => simp [stepT, Term.size, size_nmT, size_outT]
  | ap U₀ U₁ => simp [stepT, size_union, Term.size, size_plT, size_outT]

theorem size_witT_le (i j : ℕ) :
    (witT d q i j).size ≤
      3 * arr d i j + 55 + 47 * d.length + 58 * q + 47 * (q * d.length) := by
  have h1 := size_simT_le d q (arr d i j + 1)
  have h2 := size_fullT_le d q
  have e : q * (11 + 47 * d.length) = 11 * q + 47 * (q * d.length) := by ring
  simp only [witT, size_allN, witIn, size_union, witGuard, size_iffT, size_penT, size_plT,
    Term.size]
  omega

/-! ### Arities of the atoms -/

theorem arr_le {M : ℕ} (hM : ∀ c ∈ d, ∀ j, c.arAt j ≤ M) (i j : ℕ) : arr d i j ≤ M := by
  by_cases hi : i < d.length
  · rw [arr, ch_eq d hi]
    exact hM _ (List.getElem_mem hi) j
  · have : ch d i = default := List.getD_eq_default _ _ (by omega)
    rw [arr, this]
    simp [Chain.arAt, runAr, default, Start.ar]

variable {d} {M : ℕ} (hM : ∀ i j, arr d i j ≤ M)
include hM

theorem ordLe_nmT (i j : ℕ) : OrdLe (M + 2) (nmT d i j) := by
  show arr d i j ≤ M + 2
  have := hM i j
  omega

theorem ordLe_outT (u : ℕ) : OrdLe (M + 2) (outT d u) := ordLe_nmT hM u (len d u)

theorem ordLe_plT (i j : ℕ) : OrdLe (M + 2) (plT d i j) := by
  show arr d i j + 1 ≤ M + 2
  have := hM i j
  omega

omit hM in
theorem ordLe_labT (c : ℕ) : OrdLe (M + 2) (labT c : XT τ) := by
  show 1 ≤ M + 2
  omega

omit hM in
theorem ordLe_topT {r : ℕ} (hr : r ≤ M + 2) : OrdLe (M + 2) (topT r : XT τ) :=
  ordLe_union (σ := xvoc τ) (T := atom (XSym.top r)) (P := neg (atom (XSym.top r))) hr hr

omit hM in
theorem ordLe_bigAnd {r : ℕ} (hr : r ≤ M + 2) {ts : List (XT τ)}
    (h : ∀ t ∈ ts, OrdLe (M + 2) t) : OrdLe (M + 2) (bigAnd r ts) := by
  induction ts with
  | nil => exact ordLe_topT hr
  | cons t ts ih =>
    exact ⟨h t (by simp), ih (fun t' ht' => h t' (by simp [ht']))⟩

omit hM in
theorem ordLe_agreeT {r : ℕ} (hr : r ≤ M + 2) {U : XT τ} (hU : OrdLe (M + 2) U) :
    OrdLe (M + 2) (agreeT r U) :=
  ordLe_iffT (X := penT r U) (Y := lastT r U) ⟨ordLe_topT hr, hU⟩ ⟨ordLe_topT hr, hU⟩

theorem ordLe_tyT {r : ℕ} (hr : r ≤ M + 2) : OrdLe (M + 2) (tyT d r) := by
  apply ordLe_bigAnd hr
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  exact ordLe_agreeT hr (ordLe_outT hM u)

omit hM in
theorem ordLe_colT {r : ℕ} (hr : r ≤ M + 2) : OrdLe (M + 2) (colT q r : XT τ) := by
  apply ordLe_bigAnd hr
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  exact ordLe_agreeT hr (ordLe_labT u)

theorem ordLe_simT {r : ℕ} (hr : r ≤ M + 2) : OrdLe (M + 2) (simT d q r) :=
  ⟨ordLe_tyT hM hr, ordLe_colT q hr⟩

theorem ordLe_fullT : OrdLe (M + 2) (fullT d q) := by
  apply ordLe_bigAnd (by omega)
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  exact ⟨ordLe_tyT hM (by omega), ordLe_labT u⟩

omit hM in
theorem ordLe_partT : OrdLe (M + 2) (partT q : XT τ) := by
  refine ⟨ordLe_bigAnd (by omega) ?_, ordLe_bigAnd (by omega) ?_⟩
  · intro t ht
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    exact ordLe_labT u
  · intro t ht
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    exact ordLe_union (σ := xvoc τ) (ordLe_labT u.1) (ordLe_labT u.2)

theorem ordLe_startT (i : ℕ) : OrdLe (M + 2) (startT d q (ch d i).start) := by
  have h0 := hM i 0
  rw [arr_zero] at h0
  cases h : (ch d i).start with
  | sym R =>
    rw [h] at h0
    show τ.arity R ≤ M + 2
    simp only [Start.ar] at h0
    omega
  | diag => exact ordLe_simT q hM (by omega)
  | empty k =>
    rw [h] at h0
    simp only [Start.ar] at h0
    show k ≤ M + 2 ∧ k ≤ M + 2
    omega
  | full k =>
    rw [h] at h0
    simp only [Start.ar] at h0
    exact ordLe_topT (by omega)

theorem ordLe_stepT (i j : ℕ) (st : Step) : OrdLe (M + 2) (stepT d i j st) := by
  cases st with
  | s => exact ordLe_nmT hM i j
  | I => exact ordLe_nmT hM i j
  | neg => exact ordLe_nmT hM i j
  | ex => exact ordLe_nmT hM i j
  | conj P => exact ⟨ordLe_nmT hM i j, ordLe_outT hM P⟩
  | ap U₀ U₁ =>
    exact ordLe_union (σ := xvoc τ) ⟨ordLe_plT hM i j, ordLe_outT hM U₁⟩
      ⟨ordLe_plT hM i j, ordLe_outT hM U₀⟩

theorem ordLe_plAx (i j : ℕ) : OrdLe (M + 2) (plAx d i j) :=
  ordLe_allN (ordLe_plIn (ordLe_nmT hM i j) (ordLe_plT hM i j)) _

theorem ordLe_witT (i j : ℕ) : OrdLe (M + 2) (witT d q i j) := by
  have h := hM i j
  apply ordLe_allN
  refine ordLe_union (σ := xvoc τ) ?_ (ordLe_iffT (ordLe_plT hM i j) (ordLe_plT hM i j))
  exact ⟨ordLe_simT q hM (by omega), ⟨ordLe_topT (by omega), ordLe_fullT q hM⟩⟩

end Translation

/-! ### The conjuncts -/

theorem conjs_forall (d : List (Chain τ)) (P : XT τ → Prop) (h1 : P (partT (qOf d)))
    (h2 : P (outT d (d.length - 1)))
    (h3 : ∀ i < d.length, P (Alg.eqn (nmT d i 0) (startT d (qOf d) (ch d i).start)))
    (h4 : ∀ i < d.length, ∀ j < len d i,
      P (Alg.eqn (nmT d i (j + 1)) (stepT d i j (stp d i j))))
    (h5 : ∀ i < d.length, ∀ j < len d i, P (plAx d i j))
    (h6 : ∀ i < d.length, ∀ j < len d i, P (witT d (qOf d) i j)) :
    ∀ t ∈ conjs d, P t := by
  intro t ht
  simp only [conjs, List.mem_cons, List.mem_flatMap, List.mem_range] at ht
  rcases ht with rfl | rfl | ⟨i, hi, ht⟩
  · exact h1
  · exact h2
  · simp only [chainT, List.mem_cons, List.mem_flatMap, List.mem_range] at ht
    rcases ht with rfl | ⟨j, hj, ht⟩
    · exact h3 i hi
    · simp only [stepAx, List.mem_cons] at ht
      rcases ht with rfl | rfl | ht
      · exact h4 i hi j hj
      · exact h5 i hi j hj
      · split_ifs at ht
        · simp only [List.mem_singleton] at ht
          subst ht
          exact h6 i hi j hj
        · simp at ht

theorem len_le_maxLen (d : List (Chain τ)) {i : ℕ} (hi : i < d.length) : len d i ≤ maxLen d := by
  rw [len, ch_eq d hi, maxLen]
  exact Ord.le_foldr_max (List.mem_map.mpr ⟨d[i], List.getElem_mem hi, rfl⟩)

theorem length_conjs_le (d : List (Chain τ)) :
    (conjs d).length ≤ 2 + d.length * (1 + 3 * maxLen d) := by
  have hc : ∀ i ∈ List.range d.length, (chainT d (qOf d) i).length ≤ 1 + 3 * maxLen d := by
    intro i hi
    rw [List.mem_range] at hi
    simp only [chainT, List.length_cons, List.length_flatMap]
    have hlen := len_le_maxLen d hi
    have := sum_map_le_mul (List.range (len d i)) (fun j => (stepAx d (qOf d) i j).length) 3
      (by
        intro j _
        simp only [stepAx, List.length_cons]
        split_ifs <;> simp)
    rw [List.length_range] at this
    omega
  have := sum_map_le_mul (List.range d.length) (fun i => (chainT d (qOf d) i).length)
    (1 + 3 * maxLen d) hc
  rw [List.length_range] at this
  simp only [conjs, List.length_cons, List.length_flatMap]
  omega

theorem arith_conj {N q M Y : ℕ} (hY : Y = N + q + M + 1) :
    3 * M + 55 + 47 * N + 58 * q + 47 * (q * N) ≤ 200 * (Y * Y) ∧
      19 + 3 * q + 9 * (q * q) ≤ 200 * (Y * Y) ∧
      2 * 1 + 2 * (15 + 47 * N + 47 * q) + 8 + 3 * M ≤ 200 * (Y * Y) ∧
      2 * 1 + 2 * 11 + 8 + 3 * M ≤ 200 * (Y * Y) ∧ 3 * M + 21 ≤ 200 * (Y * Y) := by
  subst hY
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem size_conj_le (d : List (Chain τ)) {M : ℕ} (hM : ∀ i j, arr d i j ≤ M) :
    ∀ t ∈ conjs d, t.size ≤
      200 * ((d.length + qOf d + M + 1) * (d.length + qOf d + M + 1)) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := arith_conj (N := d.length) (q := qOf d) (M := M) rfl
  apply conjs_forall d
  · exact (size_partT_le (τ := τ) (qOf d)).trans a2
  · rw [size_outT]
    nlinarith
  · intro i _
    rw [size_eqn, size_nmT, arity_nmT]
    have := size_startT_le d (qOf d) (ch d i).start
    have := hM i 0
    omega
  · intro i _ j _
    rw [size_eqn, size_nmT, arity_nmT]
    have := size_stepT_le d i j (stp d i j)
    have := hM i (j + 1)
    omega
  · intro i _ j _
    rw [plAx, size_allN, size_plIn, size_nmT, size_plT]
    have := hM i j
    omega
  · intro i _ j _
    have := size_witT_le d (qOf d) i j
    have := hM i j
    omega

/-! ### The translation -/

/-- The translation uses only the operators of the ordered algebra `G(s, I, ¬, C, ∩, ∃)`, and its
subterms have arity at most `M + 2`. -/
theorem ordLe_transl (d : List (Chain τ)) {M : ℕ} (hM : ∀ c ∈ d, ∀ j, c.arAt j ≤ M) :
    OrdLe (M + 2) (transl d) := by
  have hM' := arr_le d hM
  apply ordLe_bigAnd (by omega)
  apply conjs_forall d
  · exact ordLe_partT (qOf d)
  · exact ordLe_outT hM' _
  · intro i _
    exact ordLe_eqn (ordLe_nmT hM' i 0) (ordLe_startT (qOf d) hM' i)
  · intro i _ j _
    exact ordLe_eqn (ordLe_nmT hM' i (j + 1)) (ordLe_stepT hM' i j _)
  · intro i _ j _
    exact ordLe_plAx hM' i j
  · intro i _ j _
    exact ordLe_witT (qOf d) hM' i j

/-- **Lemma `rot:lem:eq`: the translation is a term of the ordered algebra**
`G(s, I, ¬, C, ∩, ∃)`. -/
theorem uses_transl (d : List (Chain τ)) {M : ℕ} (hM : ∀ c ∈ d, ∀ j, c.arAt j ≤ M) :
    (transl d).Uses Ord.ordOps :=
  (ordLe_transl d hM).uses

/-- The subterms of the translation have arity at most `M + 2`, for chains whose intermediate
relations have arity at most `M`. -/
theorem maxAr_transl_le (d : List (Chain τ)) {M : ℕ} (hM : ∀ c ∈ d, ∀ j, c.arAt j ≤ M) :
    Ord.maxAr (transl d) ≤ M + 2 :=
  (ordLe_transl d hM).maxAr_le

/-- **The size of the translation**: at most `610 * (N + L + M + 2) ^ 4` nodes, for `N` chains of
length at most `L` whose intermediate relations have arity at most `M`. -/
theorem size_transl_le (d : List (Chain τ)) {M : ℕ} (hM : ∀ c ∈ d, ∀ j, c.arAt j ≤ M) :
    (transl d).size ≤ 610 * (d.length + maxLen d + M + 2) ^ 4 := by
  have hM' := arr_le d hM
  have h1 := size_bigAnd_le (r := 0) (size_conj_le d hM')
  have h2 := length_conjs_le d
  have hY : d.length + qOf d + M + 1 = d.length + maxLen d + M + 2 := by
    simp only [qOf]
    omega
  rw [hY] at h1
  rw [transl]
  set Y := d.length + maxLen d + M + 2 with hYdef
  have hY2 : 2 ≤ Y := by omega
  have hC : (conjs d).length ≤ 3 * (Y * Y) := by
    have hN : d.length ≤ Y := by omega
    have hL : maxLen d ≤ Y := by omega
    have : d.length * (1 + 3 * maxLen d) ≤ Y * (1 + 3 * Y) := by
      apply Nat.mul_le_mul hN
      omega
    nlinarith
  have h3 : (conjs d).length * (200 * (Y * Y) + 1) ≤ 3 * (Y * Y) * (200 * (Y * Y) + 1) :=
    Nat.mul_le_mul_right _ hC
  have hZ : 4 ≤ Y * Y := by nlinarith
  have h4 : 7 + 3 * (Y * Y) * (200 * (Y * Y) + 1) ≤ 610 * Y ^ 4 := by
    have e : Y ^ 4 = (Y * Y) * (Y * Y) := by ring
    rw [e]
    generalize Y * Y = Z at hZ ⊢
    nlinarith
  omega

end NoCyclic

end OpenProblems
