import OpenProblems.AlgUpper.Compress

/-!
# 001, upper bound: correctness of the normal system

Section "Normalization and sections" of problem 001: naming every subterm occurrence, the right-lift
chains that eliminate `C`, and the existential closure. For a term `T` of the fragment,

* `normSys_wf`: the normal system is well formed;
* `sat_of_normSys`: a model of the normal system (on a non-empty domain) gives a model of `T`;
* `normSys_of_sat`: a model of `T` expands to a model of the normal system on the same domain;
* `nar_le`, `preds_lt`: the arities are at most `maxAr T + 2` and the symbols are below
  `T.size + T.size * bw T + T.arity`.
-/

noncomputable section

open Classical

namespace OpenProblems

namespace AlgUpper

open Dissertation GRA GRA.Term

variable {τ : Vocab}

/-! ## Occurrences -/

/-- `ψ` occurs at position `i` of the preorder list `L` of subterm occurrences: the subterm list of
`ψ` is a prefix of `L.drop i`. -/
def At (L : List (Term τ)) (i : ℕ) (ψ : Term τ) : Prop := ∃ t, Ord.subterms ψ ++ t = L.drop i

theorem at_root (T : Term τ) : At (Ord.subterms T) 0 T := ⟨[], by simp⟩

theorem subterms_head (ψ : Term τ) : ∃ t, Ord.subterms ψ = ψ :: t := by
  cases ψ <;> exact ⟨_, rfl⟩

theorem size_pos (ψ : Term τ) : 0 < ψ.size := by cases ψ <;> simp [Term.size]

theorem At.get {L : List (Term τ)} {i : ℕ} {ψ : Term τ} (h : At L i ψ) : L[i]? = some ψ := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨t', ht'⟩ := subterms_head ψ
  have : (L.drop i)[0]? = some ψ := by rw [← ht, ht']; rfl
  rwa [List.getElem?_drop, Nat.add_zero] at this

theorem At.lt {L : List (Term τ)} {i : ℕ} {ψ : Term τ} (h : At L i ψ) :
    i + ψ.size ≤ L.length := by
  obtain ⟨t, ht⟩ := h
  have := congrArg List.length ht
  simp only [List.length_append, Ord.length_subterms, List.length_drop] at this
  have := size_pos ψ
  omega

theorem At.unary {L : List (Term τ)} {i : ℕ} {φ ψ : Term τ} (h : At L i φ)
    (hφ : Ord.subterms φ = φ :: Ord.subterms ψ) : At L (i + 1) ψ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  rw [← List.drop_drop, ← ht, hφ]
  rfl

theorem At.binary {L : List (Term τ)} {i : ℕ} {φ S U : Term τ} (h : At L i φ)
    (hφ : Ord.subterms φ = φ :: (Ord.subterms S ++ Ord.subterms U)) :
    At L (i + 1) S ∧ At L (i + 1 + S.size) U := by
  obtain ⟨t, ht⟩ := h
  refine ⟨⟨Ord.subterms U ++ t, ?_⟩, ⟨t, ?_⟩⟩
  · rw [← List.drop_drop, ← ht, hφ]
    simp
  · have e : L.drop (i + 1 + S.size) = (L.drop i).drop (S.size + 1) := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [e, ← ht, hφ, show (φ :: (Ord.subterms S ++ Ord.subterms U)) ++ t =
      φ :: (Ord.subterms S ++ (Ord.subterms U ++ t)) by simp, List.drop_succ_cons,
      List.drop_left' (Ord.length_subterms S)]

theorem lt_of_get {L : List (Term τ)} {i : ℕ} {ψ : Term τ} (h : L[i]? = some ψ) : i < L.length := by
  by_contra h'
  rw [List.getElem?_eq_none (by omega)] at h
  simp at h

theorem mem_of_get {L : List (Term τ)} {i : ℕ} {ψ : Term τ} (h : L[i]? = some ψ) : ψ ∈ L :=
  List.mem_of_getElem? h

/-! ## Arities of the normal system -/

section Arities

variable (T : Term τ)

theorem nar_of_get {i : ℕ} {ψ : Term τ} (h : (Ord.subterms T)[i]? = some ψ) :
    nar T i = ψ.arity := by
  have hlt := lt_of_get h
  rw [Ord.length_subterms] at hlt
  unfold nar
  rw [if_pos hlt, h]
  rfl

theorem nar_of_at {i : ℕ} {ψ : Term τ} (h : At (Ord.subterms T) i ψ) : nar T i = ψ.arity :=
  nar_of_get T h.get

theorem blk_add_sub (i r : ℕ) : blk T.size (bw T) i + r - T.size = r + i * bw T := by
  unfold blk
  omega

theorem blk_lt {i r : ℕ} (hi : i < T.size) (hr : r < bw T) :
    blk T.size (bw T) i + r < T.size + T.size * bw T := by
  unfold blk
  have : i * bw T + r < T.size * bw T := by
    calc i * bw T + r < i * bw T + bw T := by omega
      _ = (i + 1) * bw T := by ring
      _ ≤ T.size * bw T := Nat.mul_le_mul_right _ (by omega)
  omega

theorem bw_pos : 0 < bw T := by unfold bw; omega

theorem blk_mod {i r : ℕ} (hr : r < bw T) :
    (blk T.size (bw T) i + r - T.size) % bw T = r := by
  rw [blk_add_sub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem blk_div {i r : ℕ} (hr : r < bw T) :
    (blk T.size (bw T) i + r - T.size) / bw T = i := by
  rw [blk_add_sub, Nat.add_mul_div_right _ _ (bw_pos T), Nat.div_eq_of_lt hr, Nat.zero_add]

theorem nar_blk {i r : ℕ} (hi : i < T.size) (hr : r < bw T) :
    nar T (blk T.size (bw T) i + r) = blkAr r := by
  have h1 := blk_lt T hi hr
  unfold nar
  rw [if_neg (by unfold blk; omega), if_pos h1, blk_mod T hr]

theorem nar_cl {j : ℕ} (hj : j ≤ T.arity) : nar T (cl T j) = j := by
  unfold cl
  split_ifs with h
  · rw [nar_of_at T (at_root T), h]
  · unfold nar
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    omega

theorem le_foldr_max' {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact (ih h').trans (le_max_right _ _)

theorem foldr_max_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem arity_le_maxAr_of_get {i : ℕ} {ψ : Term τ} (h : (Ord.subterms T)[i]? = some ψ) :
    ψ.arity ≤ Ord.maxAr T :=
  Ord.arity_le_maxAr (mem_of_get h)

/-- All arities of the normal system are at most `maxAr T + 2`. -/
theorem nar_le (x : ℕ) : nar T x ≤ Ord.maxAr T + 2 := by
  have hT := Ord.arity_le_maxAr (Ord.mem_subterms_self T)
  unfold nar
  split_ifs with h1 h2 h3
  · rcases h : (Ord.subterms T)[x]? with _ | ψ
    · simp
    · simp only [Option.map_some, Option.getD_some]
      have := arity_le_maxAr_of_get T h
      omega
  · have hm : (x - T.size) % bw T < bw T := Nat.mod_lt _ (bw_pos T)
    unfold blkAr bw at *
    split_ifs <;> omega
  · omega
  · omega

end Arities

/-! ## The lift chains -/

section Chain

theorem Lp_eq (b j : ℕ) : Lp b (j + 1) = b + 4 * j := by simp [Lp]

theorem Ng_eq (b j : ℕ) : Ng b (j + 1) = b + (4 * j + 1) := by simp [Ng]; omega

theorem Ex_eq (b j : ℕ) : Ex b (j + 1) = b + (4 * j + 2) := by simp [Ex]; omega

theorem Lc_one (v b : ℕ) : Lc v b 1 = v := by simp [Lc]

theorem Lc_add_two (v b j : ℕ) : Lc v b (j + 2) = b + (4 * j + 3) := by
  simp only [Lc]
  rw [if_neg (by omega)]
  omega

theorem blkAr_Lp (j : ℕ) : blkAr (4 * j) = j + 2 := by unfold blkAr; split_ifs <;> omega

theorem blkAr_Ng (j : ℕ) : blkAr (4 * j + 1) = j + 2 := by unfold blkAr; split_ifs <;> omega

theorem blkAr_Ex (j : ℕ) : blkAr (4 * j + 2) = j + 1 := by unfold blkAr; split_ifs <;> omega

theorem blkAr_Lc (j : ℕ) : blkAr (4 * j + 3) = j + 2 := by unfold blkAr; split_ifs <;> omega

theorem mem_liftEqs {v b k j : ℕ} (hj : j + 1 < k) {e : Eqn}
    (he : e = .proj (Lc v b (j + 1)) (Lp b (j + 1)) ∨ e = .neg (Ng b (j + 1)) (Lp b (j + 1)) ∨
      e = .proj (Ex b (j + 1)) (Ng b (j + 1)) ∨ e = .neg (Lc v b (j + 1)) (Ex b (j + 1)) ∨
      e = .swap (Lc v b (j + 2)) (Lp b (j + 1))) : e ∈ liftEqs v b k := by
  unfold liftEqs
  refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩
  rcases he with rfl | rfl | rfl | rfl | rfl <;> simp

theorem mem_liftEqs_iff {v b k : ℕ} {e : Eqn} : e ∈ liftEqs v b k ↔ ∃ j, j + 1 < k ∧
    (e = .proj (Lc v b (j + 1)) (Lp b (j + 1)) ∨ e = .neg (Ng b (j + 1)) (Lp b (j + 1)) ∨
      e = .proj (Ex b (j + 1)) (Ng b (j + 1)) ∨ e = .neg (Lc v b (j + 1)) (Ex b (j + 1)) ∨
      e = .swap (Lc v b (j + 2)) (Lp b (j + 1))) := by
  constructor
  · intro he
    unfold liftEqs at he
    obtain ⟨j, hj, he⟩ := List.mem_flatMap.mp he
    rw [List.mem_range] at hj
    refine ⟨j, by omega, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    exact he
  · rintro ⟨j, hj, he⟩
    exact mem_liftEqs hj he

variable {A : Type*}

/-- The lift chain from its equations: `U_j(l̄) ↔ U(last l̄)`. -/
theorem chain_sound {ar : ℕ → ℕ} {M : ℕ → List A → Prop} {v b k : ℕ}
    (hv : ar v = 1) (har : ∀ r, r < 4 * (k - 1) → ar (b + r) = blkAr r)
    (h : ∀ e ∈ liftEqs v b k, e.Holds ar M) :
    ∀ j, j + 1 ≤ k → ∀ l : List A, l.length = j + 1 →
      (M (Lc v b (j + 1)) l ↔ ∃ a, l.getLast? = some a ∧ M v [a]) := by
  intro j
  induction j with
  | zero =>
    intro _ l hl
    rw [Lc_one]
    match l, hl with
    | [x], _ => simp
  | succ j ih =>
    intro hj l hl
    have arLc : ar (Lc v b (j + 1)) = j + 1 := by
      rcases j with _ | j
      · rw [Lc_one, hv]
      · rw [Lc_add_two, har _ (by omega), blkAr_Lc]
    have arNg : ar (Ng b (j + 1)) = j + 2 := by
      rw [Ng_eq, har _ (by omega), blkAr_Ng]
    have arEx : ar (Ex b (j + 1)) = j + 1 := by
      rw [Ex_eq, har _ (by omega), blkAr_Ex]
    have arLc2 : ar (Lc v b (j + 2)) = j + 2 := by
      rw [Lc_add_two, har _ (by omega), blkAr_Lc]
    have E1 := h _ (mem_liftEqs (v := v) (b := b) (k := k) (j := j) (by omega) (Or.inl rfl))
    have E2 := h _ (mem_liftEqs (v := v) (b := b) (k := k) (j := j) (by omega)
      (Or.inr (Or.inl rfl)))
    have E3 := h _ (mem_liftEqs (v := v) (b := b) (k := k) (j := j) (by omega)
      (Or.inr (Or.inr (Or.inl rfl))))
    have E4 := h _ (mem_liftEqs (v := v) (b := b) (k := k) (j := j) (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    have E5 := h _ (mem_liftEqs (v := v) (b := b) (k := k) (j := j) (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    simp only [Eqn.Holds] at E1 E2 E3 E4 E5
    -- `U_j⁺(m ++ [x]) ↔ U_j(m)`
    have key : ∀ m : List A, m.length = j + 1 → ∀ x,
        (M (Lp b (j + 1)) (m ++ [x]) ↔ M (Lc v b (j + 1)) m) := by
      intro m hm x
      constructor
      · intro hx
        exact (E1 m (by rw [arLc]; exact hm)).mpr ⟨x, hx⟩
      · intro hc
        have h4 := (E4 m (by rw [arLc]; exact hm)).mp hc
        rw [E3 m (by rw [arEx]; exact hm)] at h4
        by_contra hx
        exact h4 ⟨x, (E2 (m ++ [x]) (by rw [arNg]; simp [hm])).mpr hx⟩
    have hl2 : 2 ≤ l.length := by omega
    obtain ⟨m, a, c, rfl⟩ := exists_append_pair hl2
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    show M (Lc v b (j + 2)) (m ++ [a, c]) ↔ _
    rw [E5 m a c (by rw [arLc2]; omega)]
    rw [show m ++ [c, a] = (m ++ [c]) ++ [a] by simp, key _ (by simp; omega),
      ih (by omega) _ (by simp; omega)]
    simp

/-- The relations of the lift chain at offset `r` of a block, for the unary relation `U`. -/
def chainM (U : A → Prop) (r : ℕ) (l : List A) : Prop :=
  if r % 4 = 0 then l.length = r / 4 + 2 ∧ ∃ a, l.dropLast.getLast? = some a ∧ U a
  else if r % 4 = 1 then l.length = r / 4 + 2 ∧ ¬ ∃ a, l.dropLast.getLast? = some a ∧ U a
  else if r % 4 = 2 then l.length = r / 4 + 1 ∧ ¬ ∃ a, l.getLast? = some a ∧ U a
  else l.length = r / 4 + 2 ∧ ∃ a, l.getLast? = some a ∧ U a

theorem chainM_Lp (U : A → Prop) (j : ℕ) (l : List A) : chainM U (4 * j) l ↔
    l.length = j + 2 ∧ ∃ a, l.dropLast.getLast? = some a ∧ U a := by
  unfold chainM
  rw [if_pos (by omega), show 4 * j / 4 = j by omega]

theorem chainM_Ng (U : A → Prop) (j : ℕ) (l : List A) : chainM U (4 * j + 1) l ↔
    l.length = j + 2 ∧ ¬ ∃ a, l.dropLast.getLast? = some a ∧ U a := by
  unfold chainM
  rw [if_neg (by omega), if_pos (by omega), show (4 * j + 1) / 4 = j by omega]

theorem chainM_Ex (U : A → Prop) (j : ℕ) (l : List A) : chainM U (4 * j + 2) l ↔
    l.length = j + 1 ∧ ¬ ∃ a, l.getLast? = some a ∧ U a := by
  unfold chainM
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show (4 * j + 2) / 4 = j by omega]

theorem chainM_Lc (U : A → Prop) (j : ℕ) (l : List A) : chainM U (4 * j + 3) l ↔
    l.length = j + 2 ∧ ∃ a, l.getLast? = some a ∧ U a := by
  unfold chainM
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show (4 * j + 3) / 4 = j by omega]

/-- The lift chain interpreted by `chainM` satisfies its equations. -/
theorem chain_complete [Nonempty A] {ar : ℕ → ℕ} {M : ℕ → List A → Prop} {v b k : ℕ}
    (U : A → Prop) (hv : ∀ l, M v l ↔ l.length = 1 ∧ ∃ a, l.getLast? = some a ∧ U a)
    (hb : ∀ r, r < 4 * (k - 1) → M (b + r) = chainM U r)
    (har : ∀ r, r < 4 * (k - 1) → ar (b + r) = blkAr r) (hav : ar v = 1) :
    (∀ j, j + 1 ≤ k → ∀ l, M (Lc v b (j + 1)) l ↔
      l.length = j + 1 ∧ ∃ a, l.getLast? = some a ∧ U a) ∧
    ∀ e ∈ liftEqs v b k, e.Holds ar M := by
  have hLc : ∀ j, j + 1 ≤ k → ∀ l, M (Lc v b (j + 1)) l ↔
      l.length = j + 1 ∧ ∃ a, l.getLast? = some a ∧ U a := by
    intro j hj l
    rcases j with _ | j
    · rw [Lc_one, hv]
    · rw [Lc_add_two, hb _ (by omega), chainM_Lc]
  have arLc : ∀ j, j + 1 ≤ k → ar (Lc v b (j + 1)) = j + 1 := by
    intro j hj
    rcases j with _ | j
    · rw [Lc_one, hav]
    · rw [Lc_add_two, har _ (by omega), blkAr_Lc]
  refine ⟨hLc, ?_⟩
  intro e he
  obtain ⟨j, hj, he⟩ := mem_liftEqs_iff.mp he
  have hLp : ∀ l, M (Lp b (j + 1)) l ↔
      l.length = j + 2 ∧ ∃ a, l.dropLast.getLast? = some a ∧ U a := by
    intro l
    rw [Lp_eq, hb _ (by omega), chainM_Lp]
  have hNg : ∀ l, M (Ng b (j + 1)) l ↔
      l.length = j + 2 ∧ ¬ ∃ a, l.dropLast.getLast? = some a ∧ U a := by
    intro l
    rw [Ng_eq, hb _ (by omega), chainM_Ng]
  have hEx : ∀ l, M (Ex b (j + 1)) l ↔
      l.length = j + 1 ∧ ¬ ∃ a, l.getLast? = some a ∧ U a := by
    intro l
    rw [Ex_eq, hb _ (by omega), chainM_Ex]
  have hLc2 := hLc (j + 1) (by omega)
  have arNg : ar (Ng b (j + 1)) = j + 2 := by rw [Ng_eq, har _ (by omega), blkAr_Ng]
  have arEx : ar (Ex b (j + 1)) = j + 1 := by rw [Ex_eq, har _ (by omega), blkAr_Ex]
  have arLc2 := arLc (j + 1) (by omega)
  obtain ⟨a0⟩ := ‹Nonempty A›
  rcases he with rfl | rfl | rfl | rfl | rfl
  · intro l hl
    rw [arLc j (by omega)] at hl
    rw [hLc j (by omega)]
    simp only [hLp, List.dropLast_concat, List.length_append, List.length_singleton]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨a0, by omega, h⟩
    · rintro ⟨x, -, h⟩
      exact ⟨hl, h⟩
  · intro l hl
    rw [arNg] at hl
    rw [hNg, hLp]
    simp [hl]
  · intro l hl
    rw [arEx] at hl
    rw [hEx]
    simp only [hNg, List.dropLast_concat, List.length_append, List.length_singleton]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨a0, by omega, h⟩
    · rintro ⟨x, -, h⟩
      exact ⟨hl, h⟩
  · intro l hl
    rw [arLc j (by omega)] at hl
    rw [hLc j (by omega), hEx]
    simp [hl]
  · intro l x y hl
    show M (Lc v b (j + 1 + 1)) (l ++ [x, y]) ↔ M (Lp b (j + 1)) (l ++ [y, x])
    rw [hLc2, hLp]
    have e1 : l ++ [x, y] = (l ++ [x]) ++ [y] := by simp
    have e2 : (l ++ [y, x]).dropLast = l ++ [y] := by
      rw [show l ++ [y, x] = (l ++ [y]) ++ [x] by simp, List.dropLast_concat]
    rw [e1, e2, List.getLast?_concat, List.getLast?_concat]
    simp

end Chain

/-! ## Occurrences of atoms -/

theorem bind_atomSym {o : Option (Term τ)} {R : τ.Sym} :
    o.bind atomSym = some R ↔ o = some (atom R) := by
  rcases o with _ | φ
  · simp
  · cases φ <;> simp [atomSym]

theorem mem_atomEqs {T : Term τ} {e : Eqn} (he : e ∈ atomEqs T) :
    ∃ i j R, e = Eqn.copy i j ∧ i < j ∧ (Ord.subterms T)[i]? = some (atom R) ∧
      (Ord.subterms T)[j]? = some (atom R) := by
  unfold atomEqs at he
  obtain ⟨i, -, he⟩ := List.mem_flatMap.mp he
  obtain ⟨j, -, he⟩ := List.mem_filterMap.mp he
  split_ifs at he with h
  · obtain ⟨hij, hs, heq⟩ := h
    obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨i, j, R, (Option.some.inj he).symm, hij, bind_atomSym.mp hR,
      bind_atomSym.mp (heq.symm.trans hR)⟩

theorem copy_mem_atomEqs {T : Term τ} {i j : ℕ} {R : τ.Sym} (hij : i < j)
    (hi : (Ord.subterms T)[i]? = some (atom R)) (hj : (Ord.subterms T)[j]? = some (atom R)) :
    Eqn.copy i j ∈ atomEqs T := by
  have hjn := lt_of_get hj
  rw [Ord.length_subterms] at hjn
  unfold atomEqs
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega),
    List.mem_filterMap.mpr ⟨j, List.mem_range.mpr hjn, ?_⟩⟩
  rw [if_pos ⟨hij, by rw [hi]; rfl, by rw [hi, hj]⟩]

theorem lt_size_of_at {T ψ : Term τ} {i : ℕ} (h : At (Ord.subterms T) i ψ) :
    i + ψ.size ≤ T.size := by
  have := h.lt
  rwa [Ord.length_subterms] at this

/-! ## A model of the term gives a model of the normal system -/

section Complete

variable {A : Type} (T : Term τ) (I : τ.Interp A)

/-- The unary relation of the lift chain in the block of an occurrence. -/
def blkU (o : Option (Term τ)) : A → Prop :=
  match o with
  | some (cyl S U) => if 1 ≤ S.arity ∧ U.arity = 1 then fun a => Holds I U [a]
      else fun a => Holds I S [a]
  | _ => fun _ => False

/-- The expansion of a structure to the symbols of the normal system: occurrences denote their
subterms, block symbols the relations of the lift chains, closure symbols the projections of the
term. -/
def occM (x : ℕ) (l : List A) : Prop :=
  if x < T.size then ∃ ψ, (Ord.subterms T)[x]? = some ψ ∧ Holds I ψ l
  else if x < T.size + T.size * bw T then
    chainM (blkU I (Ord.subterms T)[(x - T.size) / bw T]?) ((x - T.size) % bw T) l
  else if x < T.size + T.size * bw T + T.arity then ∃ m, Holds I T (l ++ m)
  else False

theorem occM_of_get {i : ℕ} {ψ : Term τ} (h : (Ord.subterms T)[i]? = some ψ) :
    occM T I i = Holds I ψ := by
  have hlt := lt_of_get h
  rw [Ord.length_subterms] at hlt
  funext l
  unfold occM
  rw [if_pos hlt]
  apply propext
  constructor
  · rintro ⟨φ, hφ, hl⟩
    rw [h, Option.some.injEq] at hφ
    rw [hφ]
    exact hl
  · intro hl
    exact ⟨ψ, h, hl⟩

theorem occM_blk {i r : ℕ} (hi : i < T.size) (hr : r < bw T) :
    occM T I (blk T.size (bw T) i + r) = chainM (blkU I (Ord.subterms T)[i]?) r := by
  funext l
  unfold occM
  rw [if_neg (by unfold blk; omega), if_pos (blk_lt T hi hr), blk_div T hr, blk_mod T hr]

theorem occM_cl {j : ℕ} (hj : j ≤ T.arity) {l : List A} (hl : l.length = j) :
    occM T I (cl T j) l ↔ ∃ m, Holds I T (l ++ m) := by
  unfold cl
  split_ifs with h
  · rw [occM_of_get T I (at_root T).get]
    constructor
    · intro h'
      exact ⟨[], by simpa using h'⟩
    · rintro ⟨m, hm⟩
      have := holds_length T hm
      simp only [List.length_append] at this
      have : m = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      simpa using hm
  · unfold occM
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem holds_unary_iff {ψ : Term τ} (h1 : ψ.arity = 1) (l : List A) :
    Holds I ψ l ↔ l.length = 1 ∧ ∃ a, l.getLast? = some a ∧ Holds I ψ [a] := by
  constructor
  · intro h
    have hl := holds_length ψ h
    rw [h1] at hl
    match l, hl with
    | [x], _ => exact ⟨rfl, x, rfl, h⟩
  · rintro ⟨hl, a, ha, h⟩
    match l, hl with
    | [x], _ =>
      simp only [List.getLast?_singleton, Option.some.injEq] at ha
      rw [ha]
      exact h

theorem gen_complete [Nonempty A] : ∀ ψ : Term τ, ∀ i, At (Ord.subterms T) i ψ →
    ψ.Uses Alg.algOps →
    (∀ e ∈ (gen T.size (bw T) ψ i).1, e.Holds (nar T) (occM T I)) ∧
    (∀ pb ∈ (gen T.size (bw T) ψ i).2, (occM T I pb.1 [] ↔ pb.2 = true)) := by
  intro ψ
  induction ψ with
  | atom R => intro i _ _; simp [gen]
  | diag => intro i _ hU; simp [Term.Uses, Alg.algOps] at hU
  | swap ψ ih =>
    intro i hat hU
    have hat' := hat.unary rfl
    obtain ⟨ih1, ih2⟩ := ih (i + 1) hat' hU.2
    simp only [gen, List.forall_mem_cons]
    refine ⟨⟨?_, ih1⟩, ih2⟩
    split_ifs with h2
    · intro l a b _
      rw [occM_of_get T I hat.get, occM_of_get T I hat'.get, holds_swap_iff, if_pos h2]
      simp
    · intro l _
      rw [occM_of_get T I hat.get, occM_of_get T I hat'.get, holds_swap_iff, if_neg h2]
  | eq ψ ih =>
    intro i hat hU
    have hat' := hat.unary rfl
    obtain ⟨ih1, ih2⟩ := ih (i + 1) hat' hU.2
    simp only [gen, List.forall_mem_cons]
    refine ⟨⟨?_, ih1⟩, ih2⟩
    split_ifs with h2
    · intro l a b _
      rw [occM_of_get T I hat.get, occM_of_get T I hat'.get, holds_eq_iff, sw_append_pair]
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨h, ((List.cons.inj (List.append_cancel_left (h' h2).2)).1).symm⟩
      · rintro ⟨h, rfl⟩
        exact ⟨h, fun _ => ⟨by simp, rfl⟩⟩
    · intro l _
      rw [occM_of_get T I hat.get, occM_of_get T I hat'.get, holds_eq_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h' h2⟩⟩
  | subst ψ ih => intro i _ hU; simp [Term.Uses, Alg.algOps] at hU
  | neg ψ ih =>
    intro i hat hU
    have hat' := hat.unary rfl
    obtain ⟨ih1, ih2⟩ := ih (i + 1) hat' hU.2
    simp only [gen, List.forall_mem_cons]
    refine ⟨⟨?_, ih1⟩, ih2⟩
    intro l hl
    rw [occM_of_get T I hat.get, occM_of_get T I hat'.get]
    rw [nar_of_at T hat] at hl
    exact ⟨fun h => h.2, fun h => ⟨hl, h⟩⟩
  | join S U ihS ihU => intro i _ hU; simp [Term.Uses, Alg.algOps] at hU
  | proj ψ ih =>
    intro i hat hU
    have hat' := hat.unary rfl
    obtain ⟨ih1, ih2⟩ := ih (i + 1) hat' hU.2
    simp only [gen, List.forall_mem_cons]
    refine ⟨⟨?_, ih1⟩, ih2⟩
    split_ifs with h1
    · intro l _
      rw [occM_of_get T I hat.get, occM_of_get T I hat'.get, holds_proj_iff, if_pos h1]
    · intro l _
      rw [occM_of_get T I hat.get, occM_of_get T I hat'.get, holds_proj_iff, if_neg h1]
  | cyl S U ihS ihU =>
    intro i hat hU
    obtain ⟨hatS, hatU⟩ := hat.binary rfl
    obtain ⟨ihS1, ihS2⟩ := ihS (i + 1) hatS hU.2.1
    obtain ⟨ihU1, ihU2⟩ := ihU (i + 1 + S.size) hatU hU.2.2
    have hi : i < T.size := by
      have := lt_size_of_at hat
      have := size_pos (cyl S U)
      omega
    have hS := arity_le_maxAr_of_get T hatS.get
    have hU' := arity_le_maxAr_of_get T hatU.get
    have hblk : ∀ r, r < 4 * Ord.maxAr T → r < bw T := by
      intro r hr
      unfold bw
      omega
    have har : ∀ k, k ≤ Ord.maxAr T → ∀ r, r < 4 * (k - 1) →
        nar T (blk T.size (bw T) i + r) = blkAr r :=
      fun k hk r hr => nar_blk T hi (hblk r (by omega))
    simp only [gen]
    split_ifs with c1 c2
    · have hv : ∀ l, occM T I (i + 1 + S.size) l ↔
          l.length = 1 ∧ ∃ a, l.getLast? = some a ∧ Holds I U [a] := by
        intro l
        rw [occM_of_get T I hatU.get]
        exact holds_unary_iff I c1.2 l
      have hb : ∀ r, r < 4 * (S.arity - 1) →
          occM T I (blk T.size (bw T) i + r) = chainM (fun a => Holds I U [a]) r := by
        intro r hr
        rw [occM_blk T I hi (hblk r (by omega)), hat.get]
        simp only [blkU, if_pos c1]
      have hav : nar T (i + 1 + S.size) = 1 := by rw [nar_of_at T hatU, c1.2]
      obtain ⟨hc1, hc2⟩ := chain_complete _ hv hb (har S.arity hS) hav
      simp only [List.forall_mem_cons, List.forall_mem_append]
      refine ⟨⟨?_, ⟨hc2, ihS1⟩, ihU1⟩, ihS2, ihU2⟩
      intro l hl
      rw [nar_of_at T hat] at hl
      have hLc := hc1 (S.arity - 1) (by omega)
      rw [Nat.sub_add_cancel c1.1] at hLc
      have hcyl : (cyl S U).arity = S.arity := by
        simp only [Term.arity]
        rw [if_pos c1]
      rw [hcyl] at hl
      rw [occM_of_get T I hat.get, occM_of_get T I hatS.get, hLc, holds_cyl_iff, if_pos c1]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, hl, h2⟩
      · rintro ⟨h1, -, h2⟩
        exact ⟨h1, h2⟩
    · have hv : ∀ l, occM T I (i + 1) l ↔
          l.length = 1 ∧ ∃ a, l.getLast? = some a ∧ Holds I S [a] := by
        intro l
        rw [occM_of_get T I hatS.get]
        exact holds_unary_iff I c2.1 l
      have hb : ∀ r, r < 4 * (U.arity - 1) →
          occM T I (blk T.size (bw T) i + r) = chainM (fun a => Holds I S [a]) r := by
        intro r hr
        rw [occM_blk T I hi (hblk r (by omega)), hat.get]
        simp only [blkU, if_neg c1]
      have hav : nar T (i + 1) = 1 := by rw [nar_of_at T hatS, c2.1]
      obtain ⟨hc1, hc2⟩ := chain_complete _ hv hb (har U.arity hU') hav
      simp only [List.forall_mem_cons, List.forall_mem_append]
      refine ⟨⟨?_, ⟨hc2, ihS1⟩, ihU1⟩, ihS2, ihU2⟩
      intro l hl
      rw [nar_of_at T hat] at hl
      have hLc := hc1 (U.arity - 1) (by omega)
      rw [Nat.sub_add_cancel c2.2] at hLc
      have hcyl : (cyl S U).arity = U.arity := by
        simp only [Term.arity]
        rw [if_neg c1, if_pos c2]
      rw [hcyl] at hl
      rw [occM_of_get T I hat.get, occM_of_get T I hatU.get, hLc, holds_cyl_iff, if_neg c1,
        if_pos c2]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, hl, h2⟩
      · rintro ⟨h1, -, h2⟩
        exact ⟨h1, h2⟩
    · simp only [List.forall_mem_cons, List.forall_mem_append]
      refine ⟨⟨ihS1, ihU1⟩, ?_, ihS2, ihU2⟩
      rw [occM_of_get T I hat.get, holds_cyl_iff, if_neg c1, if_neg c2]
      simp
  | inter S U ihS ihU =>
    intro i hat hU
    obtain ⟨hatS, hatU⟩ := hat.binary rfl
    obtain ⟨ihS1, ihS2⟩ := ihS (i + 1) hatS hU.2.1
    obtain ⟨ihU1, ihU2⟩ := ihU (i + 1 + S.size) hatU hU.2.2
    simp only [gen]
    split_ifs with c
    · simp only [List.forall_mem_cons, List.forall_mem_append]
      refine ⟨⟨?_, ihS1, ihU1⟩, ihS2, ihU2⟩
      intro l _
      rw [occM_of_get T I hat.get, occM_of_get T I hatS.get, occM_of_get T I hatU.get]
      exact ⟨fun h => h.2, fun h => ⟨c, h⟩⟩
    · simp only [List.forall_mem_cons, List.forall_mem_append]
      refine ⟨⟨ihS1, ihU1⟩, ?_, ihS2, ihU2⟩
      rw [occM_of_get T I hat.get]
      simp only [Bool.false_eq_true, iff_false]
      exact fun h => c h.1
  | test S U ihS ihU => intro i _ hU; simp [Term.Uses, Alg.algOps] at hU

/-- **A model of the term expands to a model of its normal system** (on the same domain). -/
theorem normSys_of_model [Nonempty A] (hT : T.Uses Alg.algOps) {l0 : List A}
    (h0 : Holds I T l0) : (normSys T).Holds (occM T I) := by
  obtain ⟨g1, g2⟩ := gen_complete T I T 0 (at_root T) hT
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [normSys, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with (he | he) | ⟨j, hj, rfl⟩
    · exact g1 e he
    · obtain ⟨i, j, R, rfl, -, hi, hj⟩ := mem_atomEqs he
      intro l _
      show occM T I i l ↔ occM T I j l
      rw [occM_of_get T I hi, occM_of_get T I hj]
    · intro l hl
      have hl' : l.length = j := by rw [hl]; exact nar_cl T (by omega)
      show occM T I (cl T j) l ↔ ∃ a, occM T I (cl T (j + 1)) (l ++ [a])
      rw [occM_cl T I (by omega) hl']
      constructor
      · rintro ⟨m, hm⟩
        have := holds_length T hm
        simp only [List.length_append] at this
        rcases m with _ | ⟨a, m⟩
        · simp only [List.length_nil] at this
          omega
        · exact ⟨a, (occM_cl T I (by omega) (by simp [hl'])).mpr ⟨m, by simpa using hm⟩⟩
      · rintro ⟨a, ha⟩
        obtain ⟨m, hm⟩ := (occM_cl T I (by omega) (by simp [hl'])).mp ha
        exact ⟨a :: m, by simpa using hm⟩
  · intro pb hpb
    simp only [normSys, List.mem_cons] at hpb
    rcases hpb with rfl | hpb
    · show occM T I (cl T 0) [] ↔ true = true
      rw [occM_cl T I (Nat.zero_le _) rfl]
      simp only [iff_true]
      exact ⟨l0, h0⟩
    · exact g2 pb hpb

end Complete

/-! ## A model of the normal system gives a model of the term -/

section Sound

variable {A : Type} (T : Term τ) (M : ℕ → List A → Prop)

/-- The structure read off a model of the normal system: an atom holds when all its occurrences
hold. -/
def atI : τ.Interp A := fun R f => ∀ j, (Ord.subterms T)[j]? = some (atom R) → M j (List.ofFn f)

theorem gen_sound (hatom : ∀ e ∈ atomEqs T, e.Holds (nar T) M) :
    ∀ ψ : Term τ, ∀ i, At (Ord.subterms T) i ψ → ψ.Uses Alg.algOps →
      (∀ e ∈ (gen T.size (bw T) ψ i).1, e.Holds (nar T) M) →
      (∀ pb ∈ (gen T.size (bw T) ψ i).2, (M pb.1 [] ↔ pb.2 = true)) →
      ∀ l, Holds (atI T M) ψ l ↔ (l.length = ψ.arity ∧ M i l) := by
  intro ψ
  induction ψ with
  | atom R =>
    intro i hat _ _ _ l
    have hi := hat.get
    have hari : nar T i = τ.arity R := nar_of_get T hi
    constructor
    · rintro ⟨hl, hI⟩
      refine ⟨hl, ?_⟩
      have := hI i hi
      rwa [ofFn_get_cast hl] at this
    · rintro ⟨hl, hM⟩
      refine ⟨hl, fun j hj => ?_⟩
      rw [ofFn_get_cast (show l.length = τ.arity R from hl)]
      rcases lt_trichotomy i j with h | rfl | h
      · exact ((hatom _ (copy_mem_atomEqs h hi hj)) l (by rw [hari]; exact hl)).mp hM
      · exact hM
      · have harj : nar T j = τ.arity R := nar_of_get T hj
        exact ((hatom _ (copy_mem_atomEqs h hj hi)) l (by rw [harj]; exact hl)).mpr hM
  | diag => intro i _ hU; simp [Term.Uses, Alg.algOps] at hU
  | swap ψ ih =>
    intro i hat hU hE hN l
    have hat' := hat.unary rfl
    simp only [gen, List.forall_mem_cons] at hE hN
    have ih' := ih (i + 1) hat' hU.2 hE.2 hN
    have hari : nar T i = ψ.arity := nar_of_at (ψ := swap ψ) T hat
    show _ ↔ l.length = ψ.arity ∧ M i l
    rw [holds_swap_iff]
    have e0 := hE.1
    split_ifs at e0 ⊢ with h2
    · constructor
      · rintro ⟨hl, h⟩
        obtain ⟨m, a, b, rfl⟩ := exists_append_pair hl
        rw [sw_append_pair, ih'] at h
        refine ⟨by simpa using h.1, (e0 m a b (by rw [hari]; simpa using h.1)).mpr h.2⟩
      · rintro ⟨hl, h⟩
        have hl2 : 2 ≤ l.length := by rw [hl]; exact h2
        obtain ⟨m, a, b, rfl⟩ := exists_append_pair hl2
        refine ⟨hl2, ?_⟩
        rw [sw_append_pair, ih']
        exact ⟨by simpa using hl, (e0 m a b (by rw [hari]; simpa using hl)).mp h⟩
    · rw [ih']
      constructor
      · rintro ⟨hl, h⟩
        exact ⟨hl, (e0 l (by rw [hari]; exact hl)).mpr h⟩
      · rintro ⟨hl, h⟩
        exact ⟨hl, (e0 l (by rw [hari]; exact hl)).mp h⟩
  | eq ψ ih =>
    intro i hat hU hE hN l
    have hat' := hat.unary rfl
    simp only [gen, List.forall_mem_cons] at hE hN
    have ih' := ih (i + 1) hat' hU.2 hE.2 hN
    have hari : nar T i = ψ.arity := nar_of_at (ψ := eq ψ) T hat
    show _ ↔ l.length = ψ.arity ∧ M i l
    rw [holds_eq_iff, ih']
    have e0 := hE.1
    split_ifs at e0 with h2
    · constructor
      · rintro ⟨⟨hl, h⟩, h'⟩
        obtain ⟨hl2, hsw⟩ := h' h2
        obtain ⟨m, a, b, rfl⟩ := exists_append_pair hl2
        rw [sw_append_pair] at hsw
        have hab : a = b := ((List.cons.inj (List.append_cancel_left hsw)).1).symm
        exact ⟨hl, (e0 m a b (by rw [hari]; simpa using hl)).mpr ⟨h, hab⟩⟩
      · rintro ⟨hl, h⟩
        have hl2 : 2 ≤ l.length := by rw [hl]; exact h2
        obtain ⟨m, a, b, rfl⟩ := exists_append_pair hl2
        obtain ⟨h', hab⟩ := (e0 m a b (by rw [hari]; simpa using hl)).mp h
        subst hab
        exact ⟨⟨hl, h'⟩, fun _ => ⟨hl2, by simp⟩⟩
    · constructor
      · rintro ⟨⟨hl, h⟩, -⟩
        exact ⟨hl, (e0 l (by rw [hari]; exact hl)).mpr h⟩
      · rintro ⟨hl, h⟩
        exact ⟨⟨hl, (e0 l (by rw [hari]; exact hl)).mp h⟩, fun h' => absurd h' h2⟩
  | subst ψ ih => intro i _ hU; simp [Term.Uses, Alg.algOps] at hU
  | neg ψ ih =>
    intro i hat hU hE hN l
    have hat' := hat.unary rfl
    simp only [gen, List.forall_mem_cons] at hE hN
    have ih' := ih (i + 1) hat' hU.2 hE.2 hN
    have hari : nar T i = ψ.arity := nar_of_at (ψ := neg ψ) T hat
    have e0 := hE.1
    show (l.length = ψ.arity ∧ ¬ Holds (atI T M) ψ l) ↔ l.length = ψ.arity ∧ M i l
    rw [ih']
    constructor
    · rintro ⟨hl, h⟩
      exact ⟨hl, (e0 l (by rw [hari]; exact hl)).mpr (fun h' => h ⟨hl, h'⟩)⟩
    · rintro ⟨hl, h⟩
      exact ⟨hl, fun h' => (e0 l (by rw [hari]; exact hl)).mp h h'.2⟩
  | join S U ihS ihU => intro i _ hU; simp [Term.Uses, Alg.algOps] at hU
  | proj ψ ih =>
    intro i hat hU hE hN l
    have hat' := hat.unary rfl
    simp only [gen, List.forall_mem_cons] at hE hN
    have ih' := ih (i + 1) hat' hU.2 hE.2 hN
    have hari : nar T i = ψ.arity - 1 := nar_of_at T hat
    show _ ↔ l.length = ψ.arity - 1 ∧ M i l
    rw [holds_proj_iff]
    have e0 := hE.1
    split_ifs at e0 ⊢ with h1
    · simp only [ih']
      constructor
      · rintro ⟨a, hl, h⟩
        have hl' : l.length = ψ.arity - 1 := by
          simp only [List.length_append, List.length_singleton] at hl
          omega
        exact ⟨hl', (e0 l (by rw [hari]; exact hl')).mpr ⟨a, h⟩⟩
      · rintro ⟨hl, h⟩
        obtain ⟨a, ha⟩ := (e0 l (by rw [hari]; exact hl)).mp h
        exact ⟨a, by simp only [List.length_append, List.length_singleton]; omega, ha⟩
    · rw [ih']
      constructor
      · rintro ⟨hl, h⟩
        exact ⟨by omega, (e0 l (by rw [hari]; omega)).mpr h⟩
      · rintro ⟨hl, h⟩
        exact ⟨by omega, (e0 l (by rw [hari]; omega)).mp h⟩
  | cyl S U ihS ihU =>
    intro i hat hU hE hN l
    obtain ⟨hatS, hatU⟩ := hat.binary rfl
    have hi : i < T.size := by
      have := lt_size_of_at hat
      have := size_pos (cyl S U)
      omega
    have hari : nar T i = (cyl S U).arity := nar_of_at T hat
    have hS := arity_le_maxAr_of_get T hatS.get
    have hU' := arity_le_maxAr_of_get T hatU.get
    have hblk : ∀ r, r < 4 * Ord.maxAr T → r < bw T := by
      intro r hr
      unfold bw
      omega
    simp only [gen] at hE hN
    rw [holds_cyl_iff]
    split_ifs at hE hN ⊢ with c1 c2
    · simp only [List.forall_mem_cons, List.forall_mem_append] at hE hN
      obtain ⟨e0, ⟨hL, hES⟩, hEU⟩ := hE
      obtain ⟨hNS, hNU⟩ := hN
      have ihS' := ihS (i + 1) hatS hU.2.1 hES hNS
      have ihU' := ihU (i + 1 + S.size) hatU hU.2.2 hEU hNU
      have hch := chain_sound (by rw [nar_of_at T hatU, c1.2])
        (fun r hr => nar_blk T hi (hblk r (by omega))) hL
      have hcyl : (cyl S U).arity = S.arity := by
        simp only [Term.arity]
        rw [if_pos c1]
      rw [hcyl] at hari
      rw [hcyl, ihS']
      simp only [ihU', List.length_singleton, c1.2, true_and]
      have hLc := hch (S.arity - 1) (by omega)
      rw [Nat.sub_add_cancel c1.1] at hLc
      constructor
      · rintro ⟨⟨hl, h1⟩, a, ha, h2⟩
        exact ⟨hl, (e0 l (by rw [hari]; exact hl)).mpr ⟨h1, (hLc l hl).mpr ⟨a, ha, h2⟩⟩⟩
      · rintro ⟨hl, h⟩
        obtain ⟨h1, h2⟩ := (e0 l (by rw [hari]; exact hl)).mp h
        obtain ⟨a, ha, h3⟩ := (hLc l hl).mp h2
        exact ⟨⟨hl, h1⟩, a, ha, h3⟩
    · simp only [List.forall_mem_cons, List.forall_mem_append] at hE hN
      obtain ⟨e0, ⟨hL, hES⟩, hEU⟩ := hE
      obtain ⟨hNS, hNU⟩ := hN
      have ihS' := ihS (i + 1) hatS hU.2.1 hES hNS
      have ihU' := ihU (i + 1 + S.size) hatU hU.2.2 hEU hNU
      have hch := chain_sound (by rw [nar_of_at T hatS, c2.1])
        (fun r hr => nar_blk T hi (hblk r (by omega))) hL
      have hcyl : (cyl S U).arity = U.arity := by
        simp only [Term.arity]
        rw [if_neg c1, if_pos c2]
      rw [hcyl] at hari
      rw [hcyl, ihU']
      simp only [ihS', List.length_singleton, c2.1, true_and]
      have hLc := hch (U.arity - 1) (by omega)
      rw [Nat.sub_add_cancel c2.2] at hLc
      constructor
      · rintro ⟨⟨hl, h1⟩, a, ha, h2⟩
        exact ⟨hl, (e0 l (by rw [hari]; exact hl)).mpr ⟨h1, (hLc l hl).mpr ⟨a, ha, h2⟩⟩⟩
      · rintro ⟨hl, h⟩
        obtain ⟨h1, h2⟩ := (e0 l (by rw [hari]; exact hl)).mp h
        obtain ⟨a, ha, h3⟩ := (hLc l hl).mp h2
        exact ⟨⟨hl, h1⟩, a, ha, h3⟩
    · simp only [List.forall_mem_cons, List.forall_mem_append] at hN
      have hcyl : (cyl S U).arity = 0 := by
        simp only [Term.arity]
        rw [if_neg c1, if_neg c2]
      have h0 := hN.1
      simp only [Bool.false_eq_true, iff_false] at h0
      constructor
      · intro h
        exact h.elim
      · rintro ⟨hl, h⟩
        rw [hcyl] at hl
        rw [List.eq_nil_of_length_eq_zero hl] at h
        exact h0 h
  | inter S U ihS ihU =>
    intro i hat hU hE hN l
    obtain ⟨hatS, hatU⟩ := hat.binary rfl
    have hari : nar T i = (inter S U).arity := nar_of_at T hat
    simp only [gen] at hE hN
    show (S.arity = U.arity ∧ Holds (atI T M) S l ∧ Holds (atI T M) U l) ↔ _
    split_ifs at hE hN with c
    · simp only [List.forall_mem_cons, List.forall_mem_append] at hE hN
      obtain ⟨e0, hES, hEU⟩ := hE
      obtain ⟨hNS, hNU⟩ := hN
      have ihS' := ihS (i + 1) hatS hU.2.1 hES hNS
      have ihU' := ihU (i + 1 + S.size) hatU hU.2.2 hEU hNU
      have hi : (inter S U).arity = S.arity := by
        simp only [Term.arity]
        rw [if_pos c]
      rw [hi] at hari ⊢
      rw [ihS', ihU']
      constructor
      · rintro ⟨-, ⟨hl, h1⟩, -, h2⟩
        exact ⟨hl, (e0 l (by rw [hari]; exact hl)).mpr ⟨h1, h2⟩⟩
      · rintro ⟨hl, h⟩
        obtain ⟨h1, h2⟩ := (e0 l (by rw [hari]; exact hl)).mp h
        exact ⟨c, ⟨hl, h1⟩, by rw [← c]; exact hl, h2⟩
    · simp only [List.forall_mem_cons, List.forall_mem_append] at hN
      have hi : (inter S U).arity = 0 := by
        simp only [Term.arity]
        rw [if_neg c]
      have h0 := hN.1
      simp only [Bool.false_eq_true, iff_false] at h0
      constructor
      · rintro ⟨h, -⟩
        exact absurd h c
      · rintro ⟨hl, h⟩
        rw [hi] at hl
        rw [List.eq_nil_of_length_eq_zero hl] at h
        exact absurd h h0
  | test S U ihS ihU => intro i _ hU; simp [Term.Uses, Alg.algOps] at hU

end Sound

/-- **A model of the normal system gives a model of the term.** -/
theorem sat_of_normSys {T : Term τ} (hT : T.Uses Alg.algOps) {A : Type} [Nonempty A]
    {M : ℕ → List A → Prop} (h : (normSys T).Holds M) : Sat T := by
  obtain ⟨hE, hN⟩ := h
  have hE' : ∀ e ∈ (gen T.size (bw T) T 0).1, e.Holds (nar T) M :=
    fun e he => hE e (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl he))))
  have hA : ∀ e ∈ atomEqs T, e.Holds (nar T) M :=
    fun e he => hE e (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr he))))
  have hC : ∀ j < T.arity, (Eqn.proj (cl T j) (cl T (j + 1))).Holds (nar T) M :=
    fun j hj => hE _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr
      ⟨j, List.mem_range.mpr hj, rfl⟩)))
  have hN' : ∀ pb ∈ (gen T.size (bw T) T 0).2, (M pb.1 [] ↔ pb.2 = true) :=
    fun pb hpb => hN pb (List.mem_cons_of_mem _ hpb)
  have h0 : M (cl T 0) [] := (hN (cl T 0, true) (List.mem_cons_self ..)).mpr rfl
  have key := gen_sound T M hA T 0 (at_root T) hT hE' hN'
  have climb : ∀ j, j ≤ T.arity → ∃ l : List A, l.length = j ∧ M (cl T j) l := by
    intro j
    induction j with
    | zero => intro _; exact ⟨[], rfl, h0⟩
    | succ j ih =>
      intro hj
      obtain ⟨l, hl, hM⟩ := ih (by omega)
      have := hC j (by omega)
      obtain ⟨a, ha⟩ := (this l (by rw [nar_cl T (by omega)]; exact hl)).mp hM
      exact ⟨l ++ [a], by simp [hl], ha⟩
  obtain ⟨l, hl, hM⟩ := climb T.arity le_rfl
  have hcl : cl T T.arity = 0 := by simp [cl]
  rw [hcl] at hM
  exact ⟨A, inferInstance, atI T M, l, (key l).mpr ⟨hl, hM⟩⟩

/-- **The normal system of a satisfiable term of the fragment has a model** (on a non-empty
domain). -/
theorem normSys_of_sat {T : Term τ} (hT : T.Uses Alg.algOps) (h : Sat T) :
    ∃ (A : Type) (_ : Nonempty A) (M : ℕ → List A → Prop), (normSys T).Holds M := by
  obtain ⟨A, hA, I, l0, h0⟩ := h
  exact ⟨A, hA, occM T I, normSys_of_model T I hT h0⟩
/-! ## Well-formedness and bounds -/

theorem preds_two_lt {e : Eqn} {p q B : ℕ}
    (he : e = Eqn.copy p q ∨ e = Eqn.neg p q ∨ e = Eqn.swap p q ∨ e = Eqn.eq p q ∨
      e = Eqn.proj p q) (hp : p < B) (hq : q < B) : ∀ x ∈ e.preds, x < B := by
  rcases he with rfl | rfl | rfl | rfl | rfl <;> intro x hx <;>
    simp only [Eqn.preds, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl <;> assumption

theorem preds_three_lt {p q r B : ℕ} (hp : p < B) (hq : q < B) (hr : r < B) :
    ∀ x ∈ (Eqn.inter p q r).preds, x < B := by
  intro x hx
  simp only [Eqn.preds, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

theorem liftEqs_wf {ar : ℕ → ℕ} {v b k : ℕ} (hv : ar v = 1)
    (har : ∀ r, r < 4 * (k - 1) → ar (b + r) = blkAr r) :
    ∀ e ∈ liftEqs v b k, e.WF ar ∧ ∀ p ∈ e.preds, p = v ∨ (b ≤ p ∧ p < b + 4 * (k - 1)) := by
  intro e he
  obtain ⟨j, hj, he⟩ := mem_liftEqs_iff.mp he
  have arLc : ar (Lc v b (j + 1)) = j + 1 := by
    rcases j with _ | j
    · rw [Lc_one, hv]
    · rw [Lc_add_two, har _ (by omega), blkAr_Lc]
  have arLp : ar (Lp b (j + 1)) = j + 2 := by rw [Lp_eq, har _ (by omega), blkAr_Lp]
  have arNg : ar (Ng b (j + 1)) = j + 2 := by rw [Ng_eq, har _ (by omega), blkAr_Ng]
  have arEx : ar (Ex b (j + 1)) = j + 1 := by rw [Ex_eq, har _ (by omega), blkAr_Ex]
  have arLc2 : ar (Lc v b (j + 2)) = j + 2 := by rw [Lc_add_two, har _ (by omega), blkAr_Lc]
  have pLc : Lc v b (j + 1) = v ∨ (b ≤ Lc v b (j + 1) ∧ Lc v b (j + 1) < b + 4 * (k - 1)) := by
    rcases j with _ | j
    · left
      rw [Lc_one]
    · right
      rw [Lc_add_two]
      omega
  have pLp : b ≤ Lp b (j + 1) ∧ Lp b (j + 1) < b + 4 * (k - 1) := by rw [Lp_eq]; omega
  have pNg : b ≤ Ng b (j + 1) ∧ Ng b (j + 1) < b + 4 * (k - 1) := by rw [Ng_eq]; omega
  have pEx : b ≤ Ex b (j + 1) ∧ Ex b (j + 1) < b + 4 * (k - 1) := by rw [Ex_eq]; omega
  have pLc2 : b ≤ Lc v b (j + 2) ∧ Lc v b (j + 2) < b + 4 * (k - 1) := by
    rw [Lc_add_two]
    omega
  rcases he with rfl | rfl | rfl | rfl | rfl
  · refine ⟨show ar (Lp b (j + 1)) = ar (Lc v b (j + 1)) + 1 by rw [arLp, arLc], ?_⟩
    intro p hp
    simp only [Eqn.preds, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact pLc
    · exact Or.inr pLp
  · refine ⟨show ar (Ng b (j + 1)) = ar (Lp b (j + 1)) by rw [arNg, arLp], ?_⟩
    intro p hp
    simp only [Eqn.preds, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inr pNg
    · exact Or.inr pLp
  · refine ⟨show ar (Ng b (j + 1)) = ar (Ex b (j + 1)) + 1 by rw [arNg, arEx], ?_⟩
    intro p hp
    simp only [Eqn.preds, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inr pEx
    · exact Or.inr pNg
  · refine ⟨show ar (Lc v b (j + 1)) = ar (Ex b (j + 1)) by rw [arLc, arEx], ?_⟩
    intro p hp
    simp only [Eqn.preds, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact pLc
    · exact Or.inr pEx
  · refine ⟨show ar (Lc v b (j + 2)) = ar (Lp b (j + 1)) ∧ 2 ≤ ar (Lc v b (j + 2)) by
      rw [arLc2, arLp]; omega, ?_⟩
    intro p hp
    simp only [Eqn.preds, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inr pLc2
    · exact Or.inr pLp

theorem gen_wf (T : Term τ) : ∀ ψ : Term τ, ∀ i, At (Ord.subterms T) i ψ →
    ψ.Uses Alg.algOps →
    (∀ e ∈ (gen T.size (bw T) ψ i).1, e.WF (nar T) ∧
      ∀ p ∈ e.preds, p < T.size + T.size * bw T) ∧
    (∀ pb ∈ (gen T.size (bw T) ψ i).2, nar T pb.1 = 0 ∧ pb.1 < T.size) := by
  intro ψ
  induction ψ with
  | atom R => intro i _ _; simp [gen]
  | diag => intro i _ hU; simp [Term.Uses, Alg.algOps] at hU
  | swap ψ ih =>
    intro i hat hU
    have hat' := hat.unary rfl
    obtain ⟨ih1, ih2⟩ := ih (i + 1) hat' hU.2
    have hlt := lt_size_of_at hat
    have hs := size_pos ψ
    simp only [Term.size] at hlt
    have h1 : nar T i = ψ.arity := nar_of_at (ψ := swap ψ) T hat
    have h2 : nar T (i + 1) = ψ.arity := nar_of_at T hat'
    simp only [gen, List.forall_mem_cons]
    refine ⟨⟨⟨?_, ?_⟩, ih1⟩, ih2⟩
    · split_ifs with h
      · exact ⟨by rw [h1, h2], by rw [h1]; exact h⟩
      · show nar T i = nar T (i + 1)
        rw [h1, h2]
    · split_ifs <;> exact preds_two_lt (p := i) (q := i + 1) (by simp) (by omega) (by omega)
  | eq ψ ih =>
    intro i hat hU
    have hat' := hat.unary rfl
    obtain ⟨ih1, ih2⟩ := ih (i + 1) hat' hU.2
    have hlt := lt_size_of_at hat
    have hs := size_pos ψ
    simp only [Term.size] at hlt
    have h1 : nar T i = ψ.arity := nar_of_at (ψ := eq ψ) T hat
    have h2 : nar T (i + 1) = ψ.arity := nar_of_at T hat'
    simp only [gen, List.forall_mem_cons]
    refine ⟨⟨⟨?_, ?_⟩, ih1⟩, ih2⟩
    · split_ifs with h
      · exact ⟨by rw [h1, h2], by rw [h1]; exact h⟩
      · show nar T i = nar T (i + 1)
        rw [h1, h2]
    · split_ifs <;> exact preds_two_lt (p := i) (q := i + 1) (by simp) (by omega) (by omega)
  | subst ψ ih => intro i _ hU; simp [Term.Uses, Alg.algOps] at hU
  | neg ψ ih =>
    intro i hat hU
    have hat' := hat.unary rfl
    obtain ⟨ih1, ih2⟩ := ih (i + 1) hat' hU.2
    have hlt := lt_size_of_at hat
    have hs := size_pos ψ
    simp only [Term.size] at hlt
    have h1 : nar T i = ψ.arity := nar_of_at (ψ := neg ψ) T hat
    have h2 : nar T (i + 1) = ψ.arity := nar_of_at T hat'
    simp only [gen, List.forall_mem_cons]
    refine ⟨⟨⟨show nar T i = nar T (i + 1) by rw [h1, h2], ?_⟩, ih1⟩, ih2⟩
    exact preds_two_lt (p := i) (q := i + 1) (by simp) (by omega) (by omega)
  | join S U ihS ihU => intro i _ hU; simp [Term.Uses, Alg.algOps] at hU
  | proj ψ ih =>
    intro i hat hU
    have hat' := hat.unary rfl
    obtain ⟨ih1, ih2⟩ := ih (i + 1) hat' hU.2
    have hlt := lt_size_of_at hat
    have hs := size_pos ψ
    simp only [Term.size] at hlt
    have h1 : nar T i = ψ.arity - 1 := nar_of_at T hat
    have h2 : nar T (i + 1) = ψ.arity := nar_of_at T hat'
    simp only [gen, List.forall_mem_cons]
    refine ⟨⟨⟨?_, ?_⟩, ih1⟩, ih2⟩
    · split_ifs with h
      · show nar T (i + 1) = nar T i + 1
        rw [h1, h2]
        omega
      · show nar T i = nar T (i + 1)
        rw [h1, h2]
        omega
    · split_ifs <;> exact preds_two_lt (p := i) (q := i + 1) (by simp) (by omega) (by omega)
  | cyl S U ihS ihU =>
    intro i hat hU
    obtain ⟨hatS, hatU⟩ := hat.binary rfl
    obtain ⟨ihS1, ihS2⟩ := ihS (i + 1) hatS hU.2.1
    obtain ⟨ihU1, ihU2⟩ := ihU (i + 1 + S.size) hatU hU.2.2
    have hlt := lt_size_of_at hat
    have hsS := size_pos S
    have hsU := size_pos U
    simp only [Term.size] at hlt
    have hi : i < T.size := by omega
    have hS := arity_le_maxAr_of_get T hatS.get
    have hU' := arity_le_maxAr_of_get T hatU.get
    have hblk : ∀ r, r < 4 * Ord.maxAr T → r < bw T := by
      intro r hr
      unfold bw
      omega
    have har : ∀ k, k ≤ Ord.maxAr T → ∀ r, r < 4 * (k - 1) →
        nar T (blk T.size (bw T) i + r) = blkAr r :=
      fun k hk r hr => nar_blk T hi (hblk r (by omega))
    have hblkb : ∀ k, k ≤ Ord.maxAr T →
        blk T.size (bw T) i + 4 * (k - 1) ≤ T.size + T.size * bw T := by
      intro k hk
      have := blk_lt T hi (r := 4 * (k - 1) - 1 + 1 - 1) (by unfold bw; omega)
      rcases Nat.eq_zero_or_pos (4 * (k - 1)) with h0 | h0
      · rw [h0]
        unfold blk
        have : i * bw T ≤ T.size * bw T := Nat.mul_le_mul_right _ (by omega)
        omega
      · have h' := blk_lt T hi (r := 4 * (k - 1) - 1) (by unfold bw; omega)
        omega
    have hrange : ∀ k, k ≤ Ord.maxAr T → ∀ v, v < T.size → ∀ p,
        (p = v ∨ (blk T.size (bw T) i ≤ p ∧ p < blk T.size (bw T) i + 4 * (k - 1))) →
        p < T.size + T.size * bw T := by
      intro k hk v hv p hp
      have := hblkb k hk
      rcases hp with rfl | ⟨-, hp⟩ <;> omega
    have hLc : ∀ k, 1 ≤ k → k ≤ Ord.maxAr T → ∀ v, nar T v = 1 → v < T.size →
        nar T (Lc v (blk T.size (bw T) i) k) = k ∧
          Lc v (blk T.size (bw T) i) k < T.size + T.size * bw T := by
      intro k hk1 hk v hv hvn
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · have : k = 1 := by omega
        subst this
        rw [Lc_one]
        exact ⟨hv, by omega⟩
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        rw [Lc_add_two, nar_blk T hi (hblk _ (by omega)), blkAr_Lc]
        refine ⟨rfl, ?_⟩
        have := blk_lt T hi (r := 4 * j + 3) (by unfold bw; omega)
        exact this
    have hcyl0 : nar T i = (cyl S U).arity := nar_of_at T hat
    simp only [gen]
    split_ifs with c1 c2
    · have hav : nar T (i + 1 + S.size) = 1 := by rw [nar_of_at T hatU, c1.2]
      have hL := liftEqs_wf hav (har S.arity hS)
      have hcyl : (cyl S U).arity = S.arity := by
        simp only [Term.arity]
        rw [if_pos c1]
      obtain ⟨hLa, hLb⟩ := hLc S.arity c1.1 hS _ hav (by omega)
      simp only [List.forall_mem_cons, List.forall_mem_append]
      refine ⟨⟨⟨?_, ?_⟩, ⟨fun e he => ⟨(hL e he).1, fun p hp =>
        hrange S.arity hS _ (by omega) p ((hL e he).2 p hp)⟩, ihS1⟩, ihU1⟩, ihS2, ihU2⟩
      · show nar T i = nar T (i + 1) ∧ nar T i = nar T (Lc _ _ S.arity)
        rw [hcyl0, hcyl, nar_of_at T hatS, hLa]
        exact ⟨rfl, rfl⟩
      · exact preds_three_lt (by omega) (by omega) hLb
    · have hav : nar T (i + 1) = 1 := by rw [nar_of_at T hatS, c2.1]
      have hL := liftEqs_wf hav (har U.arity hU')
      have hcyl : (cyl S U).arity = U.arity := by
        simp only [Term.arity]
        rw [if_neg c1, if_pos c2]
      obtain ⟨hLa, hLb⟩ := hLc U.arity c2.2 hU' _ hav (by omega)
      simp only [List.forall_mem_cons, List.forall_mem_append]
      refine ⟨⟨⟨?_, ?_⟩, ⟨fun e he => ⟨(hL e he).1, fun p hp =>
        hrange U.arity hU' _ (by omega) p ((hL e he).2 p hp)⟩, ihS1⟩, ihU1⟩, ihS2, ihU2⟩
      · show nar T i = nar T (i + 1 + S.size) ∧ nar T i = nar T (Lc _ _ U.arity)
        rw [hcyl0, hcyl, nar_of_at T hatU, hLa]
        exact ⟨rfl, rfl⟩
      · exact preds_three_lt (by omega) (by omega) hLb
    · simp only [List.forall_mem_cons, List.forall_mem_append]
      refine ⟨⟨ihS1, ihU1⟩, ⟨?_, hi⟩, ihS2, ihU2⟩
      rw [hcyl0]
      simp only [Term.arity]
      rw [if_neg c1, if_neg c2]
  | inter S U ihS ihU =>
    intro i hat hU
    obtain ⟨hatS, hatU⟩ := hat.binary rfl
    obtain ⟨ihS1, ihS2⟩ := ihS (i + 1) hatS hU.2.1
    obtain ⟨ihU1, ihU2⟩ := ihU (i + 1 + S.size) hatU hU.2.2
    have hlt := lt_size_of_at hat
    have hsS := size_pos S
    have hsU := size_pos U
    simp only [Term.size] at hlt
    have hi0 : nar T i = (inter S U).arity := nar_of_at T hat
    simp only [gen]
    split_ifs with c
    · simp only [List.forall_mem_cons, List.forall_mem_append]
      refine ⟨⟨⟨?_, preds_three_lt (by omega) (by omega) (by omega)⟩, ihS1, ihU1⟩, ihS2, ihU2⟩
      show nar T i = nar T (i + 1) ∧ nar T i = nar T (i + 1 + S.size)
      have : (inter S U).arity = S.arity := by
        simp only [Term.arity]
        rw [if_pos c]
      rw [hi0, this, nar_of_at T hatS, nar_of_at T hatU, c]
      exact ⟨rfl, rfl⟩
    · simp only [List.forall_mem_cons, List.forall_mem_append]
      refine ⟨⟨ihS1, ihU1⟩, ⟨?_, by omega⟩, ihS2, ihU2⟩
      rw [hi0]
      simp only [Term.arity]
      rw [if_neg c]
  | test S U ihS ihU => intro i _ hU; simp [Term.Uses, Alg.algOps] at hU

/-- **The normal system is well formed.** -/
theorem normSys_wf {T : Term τ} (hT : T.Uses Alg.algOps) : (normSys T).WF := by
  obtain ⟨g1, g2⟩ := gen_wf T T 0 (at_root T) hT
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [normSys, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with (he | he) | ⟨j, hj, rfl⟩
    · exact (g1 e he).1
    · obtain ⟨i, j, R, rfl, -, hi, hj⟩ := mem_atomEqs he
      show nar T i = nar T j
      rw [nar_of_get T hi, nar_of_get T hj]
    · show nar T (cl T (j + 1)) = nar T (cl T j) + 1
      rw [nar_cl T (by omega), nar_cl T (by omega)]
  · intro pb hpb
    simp only [normSys, List.mem_cons] at hpb
    rcases hpb with rfl | hpb
    · exact nar_cl T (Nat.zero_le _)
    · exact (g2 pb hpb).1

/-- **The symbols of the normal system** are below `T.size + T.size * bw T + T.arity`. -/
theorem preds_lt {T : Term τ} (hT : T.Uses Alg.algOps) :
    ∀ p ∈ (normSys T).preds, p < T.size + T.size * bw T + T.arity := by
  obtain ⟨g1, g2⟩ := gen_wf T T 0 (at_root T) hT
  have hn := size_pos T
  have hcl : ∀ j ≤ T.arity, cl T j < T.size + T.size * bw T + T.arity := by
    intro j hj
    unfold cl
    split_ifs <;> omega
  intro p hp
  simp only [Sys.preds, List.mem_toFinset, List.mem_append, List.mem_flatMap,
    List.mem_map] at hp
  rcases hp with ⟨e, he, hpe⟩ | ⟨pb, hpb, rfl⟩
  · simp only [normSys, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with (he | he) | ⟨j, hj, rfl⟩
    · have := (g1 e he).2 p hpe
      omega
    · obtain ⟨i, j, R, rfl, -, hi, hj⟩ := mem_atomEqs he
      have h1 := lt_of_get hi
      have h2 := lt_of_get hj
      rw [Ord.length_subterms] at h1 h2
      simp only [Eqn.preds, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with rfl | rfl <;> omega
    · simp only [Eqn.preds, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with rfl | rfl
      · exact hcl j (by omega)
      · exact hcl (j + 1) (by omega)
  · simp only [normSys, List.mem_cons] at hpb
    rcases hpb with rfl | hpb
    · exact hcl 0 (Nat.zero_le _)
    · have := (g2 pb hpb).2
      omega

theorem card_preds_le {T : Term τ} (hT : T.Uses Alg.algOps) :
    (normSys T).preds.card ≤ T.size + T.size * bw T + T.arity := by
  calc (normSys T).preds.card ≤ (Finset.range (T.size + T.size * bw T + T.arity)).card := by
        apply Finset.card_le_card
        intro p hp
        exact Finset.mem_range.mpr (preds_lt hT p hp)
    _ = _ := Finset.card_range _

/-- The equations of the normal system live at arity at most `maxAr T + 2`. -/
theorem maxAr_normSys_le (T : Term τ) : (normSys T).maxAr ≤ Ord.maxAr T + 2 := by
  unfold Sys.maxAr
  apply foldr_max_le
  intro x hx
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
  cases e <;> exact nar_le T _

/-! ## Counting complete atomic 2-types -/

theorem card_UT (S : Sys) : Fintype.card (UT S) = 2 ^ S.U1.card * 2 ^ S.B2.card := by
  rw [Fintype.card_congr (UT.equiv S)]
  simp [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

theorem card_Ty (S : Sys) :
    Fintype.card (Ty S) = 2 * Fintype.card (UT S) ^ 2 * (2 ^ S.B2.card) ^ 2 := by
  rw [Fintype.card_congr (Ty.equiv S)]
  simp [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  ring

theorem U1_B2_card_le (S : Sys) : S.U1.card + S.B2.card ≤ S.preds.card := by
  have hdisj : Disjoint S.U1 S.B2 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Sys.U1, Sys.B2, Finset.mem_filter] at h1 h2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_union, Sys.U1, Sys.B2, Finset.mem_filter, Sys.preds,
    List.mem_toFinset, List.mem_append] at hp ⊢
  rcases hp with h | h
  · exact Or.inl h.1
  · exact Or.inl h.1

theorem card_Ty_le (S : Sys) : Fintype.card (Ty S) ≤ 2 ^ (1 + 4 * S.preds.card) := by
  rw [card_Ty, card_UT]
  have := U1_B2_card_le S
  calc 2 * (2 ^ S.U1.card * 2 ^ S.B2.card) ^ 2 * (2 ^ S.B2.card) ^ 2
      = 2 ^ (1 + 2 * S.U1.card + 4 * S.B2.card) := by ring
    _ ≤ 2 ^ (1 + 4 * S.preds.card) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem preds_sec_subset (S : Sys) : S.sec.preds ⊆ S.preds := by
  intro p hp
  simp only [Sys.preds, Sys.sec, Sys.higher, List.mem_toFinset, List.mem_append,
    List.mem_flatMap, List.mem_filter, List.map_nil, List.not_mem_nil, or_false] at hp ⊢
  obtain ⟨e, ⟨he, -⟩, hpe⟩ := hp
  exact Or.inl ⟨e, he, hpe⟩

theorem preds_iterate_subset (S : Sys) (j : ℕ) : (Sys.sec^[j] S).preds ⊆ S.preds := by
  induction j generalizing S with
  | zero => exact subset_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact (ih S.sec).trans (preds_sec_subset S)

/-- The complete atomic 2-types and the nullary symbols of all the iterated sections are bounded
in terms of the symbols of the system. -/
theorem iterate_bounds (S : Sys) (j : ℕ) :
    Fintype.card (Ty (Sys.sec^[j] S)) ≤ 2 ^ (1 + 4 * S.preds.card) ∧
      (Sys.sec^[j] S).N0.card ≤ S.preds.card := by
  have hsub := preds_iterate_subset S j
  refine ⟨(card_Ty_le _).trans (Nat.pow_le_pow_right (by norm_num)
    (by have := Finset.card_le_card hsub; omega)), ?_⟩
  exact (Finset.card_filter_le _ _).trans (Finset.card_le_card hsub)
end AlgUpper

end OpenProblems
