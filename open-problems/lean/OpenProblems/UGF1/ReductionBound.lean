import OpenProblems.UGF1.Reduction

/-!
# 005: the size bound of the reduction to propositional interpolation

**Theorem `int:thm:reduction` of 005**, the DAG-size bound, for the construction of
`Reduction.lean` (`interpG (leftSepR c N) φ ψ`). Write `m = |φ| + |ψ| + 4`.

* `pItp_dag_le_add`: the propositional interpolant used for an implication of size at most `N`
  has DAG-size at most `c N + 2` (at most `c N` if the implication is valid; it is `⊥`
  otherwise).
* `dagS_subF_trP_le`: the translation of a propositional formula has at most `a + 4` times its
  DAG-size, where `a` bounds the common arities: each propositional node gives at most four
  nodes (`trNodes`).
* `size_FG_le`: the propositional formulas `F_π̄` and `¬G_{π̄,π'}` have combined size at most
  `2^(220 m³)` (the proof of the theorem: both have size `2^(n^O(1))`).
* The translated interpolants of a round are shared (`itpNodes`): round `i + 1` adds their nodes
  and, for every pair and variable, a top part of singly exponential size
  (`cost_sepAtR_succ_le`); `dag_boundsR` sums up.
* `dag_interpR_le`: if `N ≥ 2^(220 m³)`, the DAG-size of `interpG (leftSepR c N) φ ψ` is at most
  `2^(245 m³) (1 + c N)`.
* `reduction`: **Theorem `int:thm:reduction`**, with the polynomial `redP n = 245 (n + 4)³`: for
  every `c` with `PL.InterpBound c` and UGF₁ sentences with `φ ⊨ ψ` and `|φ| + |ψ| ≤ n`, the
  sentence `interpG (leftSepR c (2^(redP n))) φ ψ` is a UGF₁ interpolant of DAG-size at most
  `2^(redP n) (1 + c (2^(redP n)))`. `reduction_exists` states this in the form
  `c_UGF₁(n) ≤ 2^(p(n)) (1 + c(2^(p(n))))` of the theorem. With `c = c_PL` this is the theorem
  (`Conditional.lean`).
-/

universe u

namespace OpenProblems

open Dissertation UGF Fml Dissertation.UGF.Setup

open scoped Classical

namespace UGF1

variable {τ : Vocab}

/-! ### Arithmetic -/

theorem le_mulY {a i Y : ℕ} (hY : 1 ≤ Y) (ha : a ≤ 2 ^ i) : a ≤ 2 ^ i * Y :=
  calc a ≤ 2 ^ i := ha
    _ = 2 ^ i * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ i * Y := Nat.mul_le_mul_left _ hY

theorem mulY_le {a b i j k Y : ℕ} (ha : a ≤ 2 ^ i) (hb : b ≤ 2 ^ j * Y) (h : i + j ≤ k) :
    a * b ≤ 2 ^ k * Y :=
  calc a * b ≤ 2 ^ i * (2 ^ j * Y) := Nat.mul_le_mul ha hb
    _ = 2 ^ (i + j) * Y := by rw [pow_add]; ring
    _ ≤ 2 ^ k * Y := Nat.mul_le_mul_right _ (two_pow_le_two_pow h)

theorem addY_le {a b i k Y : ℕ} (ha : a ≤ 2 ^ i * Y) (hb : b ≤ 2 ^ i * Y) (h : i + 1 ≤ k) :
    a + b ≤ 2 ^ k * Y :=
  calc a + b ≤ 2 ^ i * Y + 2 ^ i * Y := Nat.add_le_add ha hb
    _ = 2 ^ (i + 1) * Y := by rw [pow_succ]; ring
    _ ≤ 2 ^ k * Y := Nat.mul_le_mul_right _ (two_pow_le_two_pow h)

theorem monoY {a i k Y : ℕ} (ha : a ≤ 2 ^ i * Y) (h : i ≤ k) : a ≤ 2 ^ k * Y :=
  ha.trans (Nat.mul_le_mul_right _ (two_pow_le_two_pow h))

/-! ### The DAG-size of the propositional interpolants -/

theorem PL.card_subF_le_dag {α : Type} (F : PL α) : F.subF.card ≤ F.dag := by
  unfold PL.dag
  omega

/-- The propositional interpolant used for an implication of size at most `N` has DAG-size at
most `c N + 2`: at most `c N` if the implication is valid; otherwise it is `⊥`. -/
theorem pItp_dag_le_add {c : ℕ → ℕ} (hc : PL.InterpBound c) {N : ℕ} {β : Type} {F G : PL β}
    (hN : F.size + G.size ≤ N) : (pItp c N F G).dag ≤ c N + 2 := by
  by_cases h : PL.Entails F G
  · exact (pItp_dag_le hc hN h).trans (Nat.le_add_right _ _)
  · have hno : ¬ ∃ I, PL.IsInterp F G I := fun ⟨I, hI⟩ => h fun v hv => hI.2.2 v (hI.2.1 v hv)
    have hno' : ¬ ∃ I, PL.IsInterp F G I ∧ I.dag ≤ c N := fun ⟨I, hI, _⟩ => hno ⟨I, hI⟩
    have e : pItp c N F G = PL.bot := by
      unfold pItp
      rw [dif_neg hno', dif_neg hno]
    rw [e]
    simp [PL.dag, PL.subF]

/-! ### The DAG-size of the translation -/

section TrDag

variable (S0 : Finset τ.Sym) (w v : ℕ) {k : ℕ}

/-- The formulas created by the translation for one propositional node (a disjunction
`F ∨ G` is translated as `¬(¬F ∧ ¬G)`). -/
noncomputable def trNodes : PL (PV τ k) → Finset (Fml τ ℕ)
  | .var b => {trA S0 w v b}
  | .top => {eq v v}
  | .bot => {neg (eq v v), eq v v}
  | .neg F => {neg (trP S0 w v F)}
  | .conj F G => {conj (trP S0 w v F) (trP S0 w v G)}
  | .disj F G => {neg (conj (neg (trP S0 w v F)) (neg (trP S0 w v G))),
      conj (neg (trP S0 w v F)) (neg (trP S0 w v G)), neg (trP S0 w v F), neg (trP S0 w v G)}

variable {S0 w v}

theorem subF_trA (b : PV τ k) : (trA S0 w v b).subF = {trA S0 w v b} := by
  rcases trA_cases (S0 := S0) (w := w) (v := v) b with ⟨R₀, -, f, -, h⟩ | h <;> rw [h] <;> rfl

theorem subF_trP_subset :
    ∀ F : PL (PV τ k), (trP S0 w v F).subF ⊆ F.subF.biUnion (trNodes S0 w v)
  | .var b => by
    intro χ hχ
    change χ ∈ (trA S0 w v b).subF at hχ
    rw [subF_trA] at hχ
    exact Finset.mem_biUnion.2 ⟨.var b, PL.self_mem_subF _, hχ⟩
  | .top => fun χ hχ => Finset.mem_biUnion.2 ⟨.top, PL.self_mem_subF _, by
      simpa [trP, subF, trNodes] using hχ⟩
  | .bot => fun χ hχ => Finset.mem_biUnion.2 ⟨.bot, PL.self_mem_subF _, by
      simpa [trP, subF, trNodes] using hχ⟩
  | .neg F => by
    intro χ hχ
    simp only [trP, subF, Finset.mem_insert] at hχ
    rcases hχ with rfl | hχ
    · exact Finset.mem_biUnion.2 ⟨.neg F, PL.self_mem_subF _, by simp [trNodes]⟩
    · refine Finset.biUnion_subset_biUnion_of_subset_left _ ?_ (subF_trP_subset F hχ)
      simp only [PL.subF]
      exact Finset.subset_insert _ _
  | .conj F G => by
    intro χ hχ
    simp only [trP, subF, Finset.mem_insert, Finset.mem_union] at hχ
    rcases hχ with rfl | hχ | hχ
    · exact Finset.mem_biUnion.2 ⟨.conj F G, PL.self_mem_subF _, by simp [trNodes]⟩
    · refine Finset.biUnion_subset_biUnion_of_subset_left _ ?_ (subF_trP_subset F hχ)
      simp only [PL.subF]
      exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
    · refine Finset.biUnion_subset_biUnion_of_subset_left _ ?_ (subF_trP_subset G hχ)
      simp only [PL.subF]
      exact Finset.subset_union_right.trans (Finset.subset_insert _ _)
  | .disj F G => by
    intro χ hχ
    have hT : ∀ χ' ∈ trNodes S0 w v (.disj F G),
        χ' ∈ (PL.disj F G).subF.biUnion (trNodes S0 w v) :=
      fun χ' h => Finset.mem_biUnion.2 ⟨.disj F G, PL.self_mem_subF _, h⟩
    simp only [trP, disj, subF, Finset.mem_insert, Finset.mem_union] at hχ
    rcases hχ with rfl | rfl | (rfl | hχ) | (rfl | hχ)
    · exact hT _ (by simp [trNodes])
    · exact hT _ (by simp [trNodes])
    · exact hT _ (by simp [trNodes])
    · refine Finset.biUnion_subset_biUnion_of_subset_left _ ?_ (subF_trP_subset F hχ)
      simp only [PL.subF]
      exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
    · exact hT _ (by simp [trNodes])
    · refine Finset.biUnion_subset_biUnion_of_subset_left _ ?_ (subF_trP_subset G hχ)
      simp only [PL.subF]
      exact Finset.subset_union_right.trans (Finset.subset_insert _ _)

theorem dagS_single (χ : Fml τ ℕ) : dagS ({χ} : Finset (Fml τ ℕ)) = χ.label := by
  simp [dagS]

theorem dagS_trNodes_le {a : ℕ} (ha : ∀ R ∈ S0, τ.arity R ≤ a) :
    ∀ G : PL (PV τ k), dagS (trNodes S0 w v G) ≤ a + 4
  | .var b => by
    show dagS {trA S0 w v b} ≤ a + 4
    rw [dagS_single]
    rcases trA_cases (S0 := S0) (w := w) (v := v) b with ⟨R₀, hR₀, f, -, h⟩ | h <;> rw [h] <;>
      simp only [Fml.label]
    · have := ha R₀ hR₀
      omega
    · omega
  | .top => by
    show dagS {eq v v} ≤ a + 4
    rw [dagS_single]
    simp only [Fml.label]
    omega
  | .bot => by
    show dagS (insert (neg (eq v v)) {eq v v}) ≤ a + 4
    refine (dagS_insert_le _ _).trans ?_
    rw [dagS_single]
    simp only [Fml.label]
    omega
  | .neg F => by
    show dagS {neg (trP S0 w v F)} ≤ a + 4
    rw [dagS_single]
    simp only [Fml.label]
    omega
  | .conj F G => by
    show dagS {conj (trP S0 w v F) (trP S0 w v G)} ≤ a + 4
    rw [dagS_single]
    simp only [Fml.label]
    omega
  | .disj F G => by
    simp only [trNodes]
    refine (dagS_insert_le _ _).trans ?_
    refine (Nat.add_le_add_left (dagS_insert_le _ _) _).trans ?_
    refine (Nat.add_le_add_left (Nat.add_le_add_left (dagS_insert_le _ _) _) _).trans ?_
    rw [dagS_single]
    simp only [Fml.label]
    omega

/-- **The translation keeps the DAG-size up to the factor `a + 4`.** -/
theorem dagS_subF_trP_le {a : ℕ} (ha : ∀ R ∈ S0, τ.arity R ≤ a) (F : PL (PV τ k)) :
    dagS (trP S0 w v F).subF ≤ F.dag * (a + 4) := by
  refine (dagS_mono (subF_trP_subset F)).trans ((dagS_biUnion_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (a + 4) fun G _ => dagS_trNodes_le ha G).trans ?_
  rw [Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (PL.card_subF_le_dag F)

end TrDag

theorem dagS_trI_le {c : ℕ → ℕ} (hc : PL.InterpBound c) {N : ℕ} {S : Setup τ}
    {Z : Finset (Pair τ)} {p : Pair τ} {κ : Σ k : ℕ, Fin (k + 1) → Finset (extV τ ℕ).Sym}
    {v a : ℕ} (ha : S.aS ≤ a)
    (hN : ∀ r ∈ S.nL.I, (FP S r κ.2).size + (PL.neg (GP S Z p.2 κ.2)).size ≤ N) :
    dagS (trI c N S Z p κ v).subF ≤ (c N + 2) * (a + 4) := by
  unfold trI
  split_ifs with hd
  · refine (dagS_subF_trP_le (fun R hR => (arity_le_aS hR).trans ha) _).trans ?_
    exact Nat.mul_le_mul_right _ (pItp_dag_le_add hc (hN _ hd.choose_spec.1))
  · show dagS {eq v v} ≤ _
    rw [dagS_single]
    simp only [Fml.label]
    have : 2 * 4 ≤ (c N + 2) * (a + 4) := Nat.mul_le_mul (by omega) (by omega)
    omega

/-! ### The size of the propositional implications -/

/-- **The propositional implications have singly exponential size.** -/
theorem size_FG_le (S : Setup τ) {m : ℕ} (hm : 4 ≤ m) (hw8 : S.w ≤ 8 * m)
    (hBL : S.nL.SizeLe (8 * m)) (hLL : S.nL.len ≤ 2 * m) (hBR : S.nR.SizeLe (8 * m))
    (hLR : S.nR.len ≤ 2 * m) (hP : S.piR.card ≤ 2 ^ (16 * m ^ 2)) {r : ExReq (extV τ ℕ) ℕ}
    (hr : r ∈ S.nL.I) {k : ℕ} (hk : k + 1 ≤ S.w) (ty : Fin (k + 1) → Finset (extV τ ℕ).Sym)
    (Z : Finset (Pair τ)) (π' : Finset (extV τ ℕ).Sym) :
    (FP S r ty).size + (PL.neg (GP S Z π' ty)).size ≤ 2 ^ (220 * m ^ 3) := by
  have h1 := size_FP_le hBL hLL hr ty
  have h2 := size_GP_le (Z := Z) (π' := π') hBR hLR hP ty
  have hneg : (PL.neg (GP S Z π' ty)).size = (GP S Z π' ty).size + 1 := rfl
  obtain ⟨X, hX⟩ : ∃ X, X = m ^ 3 := ⟨_, rfl⟩
  rw [← hX]
  have hm2 : 16 ≤ m ^ 2 := by nlinarith
  have hmX : m ^ 2 ≤ X := by rw [hX]; nlinarith
  have h16 : 16 * m ≤ X := by rw [hX]; nlinarith
  have hk8 : k + 1 ≤ 8 * m := hk.trans hw8
  have e1 : (k + 1) ^ (8 * m) ≤ 2 ^ (64 * X) :=
    calc (k + 1) ^ (8 * m) ≤ (2 ^ (8 * m)) ^ (8 * m) :=
          Nat.pow_le_pow_left (le_two_pow_of_le hk8) _
      _ = 2 ^ (8 * m * (8 * m)) := (pow_mul 2 _ _).symm
      _ ≤ 2 ^ (64 * X) := two_pow_le_two_pow (by nlinarith)
  have e2 : 8 * m + 2 ≤ 2 ^ X := le_two_pow_of_le (by omega)
  have e3 : (k + 1) ^ (8 * m) * (8 * m + 2) + 2 ≤ 2 ^ (66 * X) :=
    add_le_two_pow (two_pow_mul_two_pow_le e1 e2 (show 64 * X + X ≤ 65 * X by omega))
      (le_two_pow_of_le (show 2 ≤ 65 * X by omega)) (by omega)
  have e4 : (2 * m + 1) * ((k + 1) ^ (8 * m) * (8 * m + 2) + 2) + 2 ≤ 2 ^ (68 * X) :=
    add_le_two_pow (two_pow_mul_two_pow_le (le_two_pow_of_le (show 2 * m + 1 ≤ X by omega)) e3
      (show X + 66 * X ≤ 67 * X by omega)) (le_two_pow_of_le (show 2 ≤ 67 * X by omega))
      (by omega)
  have e5 : 2 * m * ((k + 1) ^ (8 * m) * (8 * m + 2) + 2) + 2 ≤ 2 ^ (68 * X) :=
    add_le_two_pow (two_pow_mul_two_pow_le (le_two_pow_of_le (show 2 * m ≤ X by omega)) e3
      (show X + 66 * X ≤ 67 * X by omega)) (le_two_pow_of_le (show 2 ≤ 67 * X by omega))
      (by omega)
  have e6 : (2 ^ (16 * m ^ 2)) ^ (k + 1) ≤ 2 ^ (128 * X) := by
    rw [← pow_mul]
    refine two_pow_le_two_pow ?_
    calc 16 * m ^ 2 * (k + 1) ≤ 16 * m ^ 2 * (8 * m) := Nat.mul_le_mul_left _ hk8
      _ = 128 * X := by rw [hX]; ring
  have e7 : (2 ^ (16 * m ^ 2)) ^ (k + 1) * (2 * m * ((k + 1) ^ (8 * m) * (8 * m + 2) + 2) + 2) +
      1 + 1 ≤ 2 ^ (198 * X) := by
    have f1 := two_pow_mul_two_pow_le e6 e5 (show 128 * X + 68 * X ≤ 196 * X by omega)
    have f2 : 2 ≤ 2 ^ (196 * X) := le_two_pow_of_le (by omega)
    have f3 := add_le_two_pow f1 f2 (show 196 * X + 1 ≤ 197 * X by omega)
    exact (show _ ≤ 2 ^ (197 * X) by omega).trans (two_pow_le_two_pow (by omega))
  have e8 := add_le_two_pow (e4.trans (two_pow_le_two_pow (show 68 * X ≤ 198 * X by omega))) e7
    (show 198 * X + 1 ≤ 199 * X by omega)
  rw [hneg]
  calc _ ≤ (2 * m + 1) * ((k + 1) ^ (8 * m) * (8 * m + 2) + 2) + 2 +
        ((2 ^ (16 * m ^ 2)) ^ (k + 1) * (2 * m * ((k + 1) ^ (8 * m) * (8 * m + 2) + 2) + 2) +
          1 + 1) := by omega
    _ ≤ 2 ^ (199 * X) := e8
    _ ≤ 2 ^ (220 * X) := two_pow_le_two_pow (by omega)

/-! ### The cost of one round -/

section Cost

variable {c : ℕ → ℕ} {N : ℕ} {S : Setup τ}

theorem card_keysR_le (π : Finset (extV τ ℕ).Sym) :
    (keysR S π).card ≤ S.w * (S.piL.card + 1) ^ S.w := by
  unfold keysR
  rw [Finset.card_sigma]
  refine (Finset.sum_le_card_nsmul _ _ ((S.piL.card + 1) ^ S.w) fun k hk => ?_).trans ?_
  · have hk' : k < S.w := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (by omega) hk')
  · rw [Nat.nsmul_eq_mul]
    refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
    rw [Finset.card_range]

theorem cost_psep_le (A : Finset (Fml τ ℕ)) {Z : Finset (Pair τ)} {sep : SepFam τ}
    {p : Pair τ} {κ : Σ k : ℕ, Fin (k + 1) → Finset (extV τ ℕ).Sym} (hκ : κ ∈ keysR S p.1)
    {γ : Σ R : τ.Sym, Fin (τ.arity R) → Fin (κ.1 + 1)} (hγ : γ ∈ S.fsAtoms κ.1) {v : ℕ}
    (hv : v < S.w) (hI : trI c N S Z p κ v ∈ A) {B a : ℕ}
    (hsep : ∀ π ∈ S.piL, ∀ π' ∈ S.piR, ∀ x < S.w, cost A (sep (π, π') x) ≤ B)
    (ha : S.aS ≤ a) (haw : S.w ≤ a) :
    cost A (psep c N S Z sep p κ γ v) ≤
      2 * a + 7 + (a * a + a) * (S.piR.card * (B + 1) + 3 + 5) := by
  obtain ⟨k, ty⟩ := κ
  obtain ⟨-, hkw, hpi, -⟩ := mem_keysR.1 hκ
  have hk : k + 1 ≤ S.w := hkw
  have hka : k + 1 ≤ a := by omega
  set D := S.piR.card * (B + 1) + 3 with hD
  have hys : (S.ysK k v).card ≤ a := by
    unfold ysK
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hγa : τ.arity γ.1 ≤ a := (arity_le_aS (mem_fsAtoms.1 hγ).1).trans ha
  have hrel : cost A (rel γ.1 (xv S.w v ∘ γ.2)) ≤ a + 1 :=
    (cost_le_size A _).trans (by simp only [size]; omega)
  have htrI : cost A (trI c N S Z p ⟨k, ty⟩ v) = 0 := cost_eq_zero hI
  have hbody : cost A (bodyR S Z sep ty v) ≤ (a * a + a) * (D + 5) + 3 := by
    unfold bodyR
    refine (cost_conjL_le A v _ (D + 4) fun φ hφ => ?_).trans ?_
    · rcases List.mem_append.1 hφ with hφ | hφ
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hφ
        refine (cost_le_size A _).trans ?_
        simp only [size]
        omega
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
        have := cost_Dsep_le A (Z := Z) (π := ty j) (x := xv S.w v j)
          (fun π' hπ' => hsep (ty j) (hpi j) π' hπ' _ (xv_lt hv hk j))
        omega
    · simp only [List.length_append, List.length_map, Finset.length_toList, Finset.card_univ,
        Fintype.card_fin]
      have h2 := card_dist_le (τ := τ) S.w v k
      have h3 : (k + 1) * (k + 1) ≤ a * a := Nat.mul_le_mul hka hka
      have h4 : (dist S.w v k : List (Fml τ ℕ)).length + (k + 1) ≤ a * a + a := by omega
      have := Nat.mul_le_mul_right (D + 4 + 1) h4
      calc _ ≤ (a * a + a) * (D + 4 + 1) + 3 := by omega
        _ = (a * a + a) * (D + 5) + 3 := by ring
  show cost A (ex (S.ysK k v) (conj (rel γ.1 (xv S.w v ∘ γ.2))
    (conj (trI c N S Z p ⟨k, ty⟩ v) (bodyR S Z sep ty v)))) ≤ _
  have e1 := cost_ex_le A (S.ysK k v) (conj (rel γ.1 (xv S.w v ∘ γ.2))
    (conj (trI c N S Z p ⟨k, ty⟩ v) (bodyR S Z sep ty v)))
  have e2 := cost_conj_le A (rel γ.1 (xv S.w v ∘ γ.2))
    (conj (trI c N S Z p ⟨k, ty⟩ v) (bodyR S Z sep ty v))
  have e3 := cost_conj_le A (trI c N S Z p ⟨k, ty⟩ v) (bodyR S Z sep ty v)
  omega

/-- The bound for the cost of the top part of the new separators. -/
def redRB (a f P K B : ℕ) : ℕ :=
  P * (P * (B + 1) + 3 + 13) + 10 +
    (K * (f * (2 * a + 7 + (a * a + a) * (P * (B + 1) + 3 + 5) + 4) + 4 + 4) + 4) + 4

theorem cost_leftSepR_le (A : Finset (Fml τ ℕ)) (hw : 0 < S.w) {Z : Finset (Pair τ)}
    {sep : SepFam τ} {p : Pair τ} {v : ℕ} (hv : v < S.w)
    (hI : ∀ κ ∈ keysR S p.1, trI c N S Z p κ v ∈ A) {B a f P K : ℕ}
    (hsep : ∀ π ∈ S.piL, ∀ π' ∈ S.piR, ∀ x < S.w, cost A (sep (π, π') x) ≤ B)
    (ha : S.aS ≤ a) (haw : S.w ≤ a) (hP1 : S.piL.card ≤ P) (hP2 : S.piR.card ≤ P)
    (hK : (keysR S p.1).card ≤ K) (hf : ∀ k < S.w, (S.fsAtoms k).card ≤ f) :
    cost A (leftSepR c N S Z sep p v) ≤ redRB a f P K B := by
  show cost A (if S.leftDef Z p then
    disj (S.Hsep Z sep) (disjL v ((keysR S p.1).toList.map fun κ =>
      disjL v ((S.fsAtoms κ.1).toList.map fun γ => psep c N S Z sep p κ γ v))) else eq v v) ≤ _
  unfold redRB
  split_ifs with hd
  · refine (cost_disj_le A _ _).trans ?_
    have hH := cost_Hsep_le A (Z := Z) (fun π hπ π' hπ' => hsep π hπ π' hπ' 0 hw)
    set PB := 2 * a + 7 + (a * a + a) * (P * (B + 1) + 3 + 5) with hPB
    have hps : ∀ κ ∈ keysR S p.1, ∀ γ ∈ S.fsAtoms κ.1,
        cost A (psep c N S Z sep p κ γ v) ≤ PB := by
      intro κ hκ γ hγ
      refine (cost_psep_le A hκ hγ hv (hI κ hκ) hsep ha haw).trans ?_
      rw [hPB]
      gcongr
    have hin : ∀ κ ∈ keysR S p.1, cost A (disjL v ((S.fsAtoms κ.1).toList.map fun γ =>
        psep c N S Z sep p κ γ v)) ≤ f * (PB + 4) + 4 := by
      intro κ hκ
      have h1 := cost_disjL_le A v ((S.fsAtoms κ.1).toList.map fun γ =>
        psep c N S Z sep p κ γ v) PB (fun φ hφ => by
          obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hφ
          exact hps κ hκ γ (Finset.mem_toList.1 hγ))
      rw [List.length_map, Finset.length_toList] at h1
      have h2 := hf κ.1 (mem_keysR.1 hκ).2.1
      have h3 := Nat.mul_le_mul_right (PB + 4) h2
      omega
    have hout := cost_disjL_le A v ((keysR S p.1).toList.map fun κ =>
      disjL v ((S.fsAtoms κ.1).toList.map fun γ => psep c N S Z sep p κ γ v))
      (f * (PB + 4) + 4) (fun φ hφ => by
        obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hφ
        exact hin κ (Finset.mem_toList.1 hκ))
    rw [List.length_map, Finset.length_toList] at hout
    have e1 : S.piL.card * (S.piR.card * (B + 1) + 3 + 13) + 10 ≤
        P * (P * (B + 1) + 3 + 13) + 10 := by gcongr
    have e2 := Nat.mul_le_mul_right (f * (PB + 4) + 4 + 4) hK
    omega
  · exact (cost_le_size A _).trans (by simp only [size]; omega)

theorem redRB_le {a f P K B x y zf zK : ℕ} (hx : 4 ≤ x) (ha : a ≤ 2 ^ x) (hB : B + 1 ≤ 2 ^ x)
    (hP : P ≤ 2 ^ y) (hf : f ≤ 2 ^ zf) (hK : K ≤ 2 ^ zK) (hxy : x ≤ y) (hyz : y ≤ zK) :
    redRB a f P K B ≤ 2 ^ (zK + zf + 3 * x + y + 8) := by
  unfold redRB
  have t0 : P * (B + 1) ≤ 2 ^ (y + x) := two_pow_mul_two_pow_le hP hB le_rfl
  have c16 : 16 ≤ 2 ^ (y + x) := le_two_pow_mono (show 16 ≤ 2 ^ 4 by norm_num) (by omega)
  have t1 : P * (B + 1) + 3 + 13 ≤ 2 ^ (y + x + 1) := by
    have := add_le_two_pow t0 c16 (le_refl (y + x + 1))
    omega
  have t2 : P * (P * (B + 1) + 3 + 13) + 10 ≤ 2 ^ (2 * y + x + 2) := by
    have h1 := two_pow_mul_two_pow_le hP t1 (show y + (y + x + 1) ≤ 2 * y + x + 1 by omega)
    have h2 : 10 ≤ 2 ^ (2 * y + x + 1) :=
      le_two_pow_mono (show 10 ≤ 2 ^ 4 by norm_num) (by omega)
    exact add_le_two_pow h1 h2 le_rfl
  have t3 : a * a + a ≤ 2 ^ (2 * x + 1) :=
    add_le_two_pow (two_pow_mul_two_pow_le ha ha (by omega)) (le_two_pow_mono ha (by omega)) le_rfl
  have t4 : P * (B + 1) + 3 + 5 ≤ 2 ^ (y + x + 1) := by omega
  have t5 : (a * a + a) * (P * (B + 1) + 3 + 5) ≤ 2 ^ (3 * x + y + 2) :=
    two_pow_mul_two_pow_le t3 t4 (by omega)
  have t6 : 2 * a + 7 ≤ 2 ^ (3 * x + y + 2) := by
    have h7 : 7 ≤ 2 ^ x := le_two_pow_mono (show 7 ≤ 2 ^ 4 by norm_num) hx
    have e : 2 ^ (x + 2) = 4 * 2 ^ x := by rw [pow_add]; ring
    have : 2 * a + 7 ≤ 2 ^ (x + 2) := by omega
    exact this.trans (two_pow_le_two_pow (by omega))
  have t7 : 2 * a + 7 + (a * a + a) * (P * (B + 1) + 3 + 5) + 4 ≤ 2 ^ (3 * x + y + 4) := by
    have h1 := add_le_two_pow t6 t5 le_rfl
    have h2 : 4 ≤ 2 ^ (3 * x + y + 3) := le_two_pow_mono (show 4 ≤ 2 ^ 2 by norm_num) (by omega)
    exact add_le_two_pow h1 h2 le_rfl
  have t8 : f * (2 * a + 7 + (a * a + a) * (P * (B + 1) + 3 + 5) + 4) + 4 + 4 ≤
      2 ^ (zf + 3 * x + y + 5) := by
    have h1 := two_pow_mul_two_pow_le hf t7 (show zf + (3 * x + y + 4) ≤ zf + 3 * x + y + 4 by
      omega)
    have h2 : 8 ≤ 2 ^ (zf + 3 * x + y + 4) :=
      le_two_pow_mono (show 8 ≤ 2 ^ 3 by norm_num) (by omega)
    have := add_le_two_pow h1 h2 le_rfl
    omega
  have t9 : K * (f * (2 * a + 7 + (a * a + a) * (P * (B + 1) + 3 + 5) + 4) + 4 + 4) + 4 ≤
      2 ^ (zK + zf + 3 * x + y + 6) := by
    have h1 := two_pow_mul_two_pow_le hK t8
      (show zK + (zf + 3 * x + y + 5) ≤ zK + zf + 3 * x + y + 5 by omega)
    have h2 : 4 ≤ 2 ^ (zK + zf + 3 * x + y + 5) :=
      le_two_pow_mono (show 4 ≤ 2 ^ 2 by norm_num) (by omega)
    exact add_le_two_pow h1 h2 le_rfl
  have t10 := add_le_two_pow (t2.trans (two_pow_le_two_pow
    (show 2 * y + x + 2 ≤ zK + zf + 3 * x + y + 6 by omega))) t9 le_rfl
  have h4 : 4 ≤ 2 ^ (zK + zf + 3 * x + y + 7) :=
    le_two_pow_mono (show 4 ≤ 2 ^ 2 by norm_num) (by omega)
  have := add_le_two_pow t10 h4 le_rfl
  omega

variable (c N S) in
/-- The nodes of the translated interpolants used in round `i + 1`, for both sides. -/
noncomputable def itpNodes (i : ℕ) : Finset (Fml τ ℕ) :=
  ((S.pairs ×ˢ Finset.range S.w).biUnion fun q =>
    (keysR S q.1.1).biUnion fun κ => (trI c N S (S.Zr i) q.1 κ q.2).subF) ∪
  ((S.pairs ×ˢ Finset.range S.w).biUnion fun q =>
    (keysR S.swap q.1.swap.1).biUnion fun κ =>
      (trI c N S.swap (swapZ (S.Zr i)) q.1.swap κ q.2).subF)

theorem subClosed_itpNodes (i : ℕ) : SubClosed (itpNodes c N S i) :=
  (subClosed_biUnion _ fun _ _ => subClosed_biUnion _ fun _ _ => subClosed_subF _).union
    (subClosed_biUnion _ fun _ _ => subClosed_biUnion _ fun _ _ => subClosed_subF _)

theorem dagS_itpNodes_le (i : ℕ) {K T : ℕ} (hK : ∀ π, (keysR S π).card ≤ K)
    (hK' : ∀ π, (keysR S.swap π).card ≤ K)
    (hT : ∀ q ∈ S.pairs, ∀ v < S.w, ∀ κ ∈ keysR S q.1,
      dagS (trI c N S (S.Zr i) q κ v).subF ≤ T)
    (hT' : ∀ q ∈ S.pairs, ∀ v < S.w, ∀ κ ∈ keysR S.swap q.swap.1,
      dagS (trI c N S.swap (swapZ (S.Zr i)) q.swap κ v).subF ≤ T) :
    dagS (itpNodes c N S i) ≤ 2 * (S.pairs.card * S.w * (K * T)) := by
  have hb : ∀ (L : Pair τ → Finset (Σ k : ℕ, Fin (k + 1) → Finset (extV τ ℕ).Sym))
      (g : Pair τ → (Σ k : ℕ, Fin (k + 1) → Finset (extV τ ℕ).Sym) → ℕ → Fml τ ℕ),
      (∀ π, (L π).card ≤ K) → (∀ q ∈ S.pairs, ∀ v < S.w, ∀ κ ∈ L q, dagS (g q κ v).subF ≤ T) →
      dagS ((S.pairs ×ˢ Finset.range S.w).biUnion fun q =>
        (L q.1).biUnion fun κ => (g q.1 κ q.2).subF) ≤ S.pairs.card * S.w * (K * T) := by
    intro L g hL hg
    refine (dagS_biUnion_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (K * T) fun q hq => ?_).trans ?_
    · obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
      refine (dagS_biUnion_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ T fun κ hκ =>
        hg q.1 hq1 q.2 (Finset.mem_range.1 hq2) κ hκ).trans ?_
      rw [Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (hL q.1)
    · rw [Nat.nsmul_eq_mul, Finset.card_product, Finset.card_range]
  unfold itpNodes
  refine (dagS_union_le _ _).trans ?_
  refine (Nat.add_le_add (hb (fun π => keysR S π.1) (fun q κ v => trI c N S (S.Zr i) q κ v)
    (fun π => hK π.1) hT) (hb (fun π => keysR S.swap π.swap.1)
    (fun q κ v => trI c N S.swap (swapZ (S.Zr i)) q.swap κ v) (fun π => hK' π.swap.1) hT')).trans ?_
  omega

/-- **One round adds the translated interpolants and a singly exponential top part.** -/
theorem cost_sepAtR_succ_le (hw : 0 < S.w) (i : ℕ) {p : Pair τ} (hp : p ∈ S.pairs) {v : ℕ}
    (hv : v < S.w) {a f P K : ℕ} (ha : S.aS ≤ a) (haw : S.w ≤ a) (hP1 : S.piL.card ≤ P)
    (hP2 : S.piR.card ≤ P) (hK : ∀ π, (keysR S π).card ≤ K)
    (hK' : ∀ π, (keysR S.swap π).card ≤ K) (hf : ∀ k < S.w, (S.fsAtoms k).card ≤ f) :
    cost (nodesG (leftSepR c N) S i ∪ itpNodes c N S i) (sepAtG (leftSepR c N) S (i + 1) p v) ≤
      redRB a f P K 1 + 1 := by
  have hpv : (p, v) ∈ S.pairs ×ˢ Finset.range S.w :=
    Finset.mem_product.2 ⟨hp, Finset.mem_range.2 hv⟩
  have hsep : ∀ π ∈ S.piL, ∀ π' ∈ S.piR, ∀ x < S.w,
      cost (nodesG (leftSepR c N) S i ∪ itpNodes c N S i)
        (sepAtG (leftSepR c N) S i (π, π') x) ≤ 1 := fun π hπ π' hπ' x hx => by
    rw [cost_eq_zero (Finset.mem_union_left (itpNodes c N S i)
      (sepAtG_mem_nodesG (L := leftSepR c N) (mem_pairs hπ hπ') hx i))]
    omega
  by_cases h1 : p ∈ S.Zr i
  · by_cases h2 : S.leftDef (S.Zr i) p
    · rw [sepAtG_succ_of_left h1 h2]
      have hI : ∀ κ ∈ keysR S p.1,
          trI c N S (S.Zr i) p κ v ∈ nodesG (leftSepR c N) S i ∪ itpNodes c N S i :=
        fun κ hκ => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.2
          ⟨(p, v), hpv, Finset.mem_biUnion.2 ⟨κ, hκ, self_mem_subF _⟩⟩))
      have := cost_leftSepR_le _ hw hv hI hsep ha haw hP1 hP2 (hK p.1) hf
      omega
    · rw [sepAtG_succ_of_right h1 h2]
      have hI : ∀ κ ∈ keysR S.swap p.swap.1, trI c N S.swap (swapZ (S.Zr i)) p.swap κ v ∈
          nodesG (leftSepR c N) S i ∪ itpNodes c N S i :=
        fun κ hκ => Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨(p, v), hpv, Finset.mem_biUnion.2 ⟨κ, hκ, self_mem_subF _⟩⟩))
      have hsep' : ∀ π ∈ S.swap.piL, ∀ π' ∈ S.swap.piR, ∀ x < S.swap.w,
          cost (nodesG (leftSepR c N) S i ∪ itpNodes c N S i)
            ((fun (q : Pair τ) (x : ℕ) => neg (sepAtG (leftSepR c N) S i q.swap x))
              (π, π') x) ≤ 1 := by
        intro π hπ π' hπ' x hx
        show cost (nodesG (leftSepR c N) S i ∪ itpNodes c N S i)
          (neg (sepAtG (leftSepR c N) S i (π', π) x)) ≤ 1
        refine (cost_neg_le _ _).trans ?_
        rw [cost_eq_zero (Finset.mem_union_left (itpNodes c N S i)
          (sepAtG_mem_nodesG (L := leftSepR c N) (mem_pairs (S := S) hπ' hπ) hx i))]
      have := cost_leftSepR_le (S := S.swap) (Z := swapZ (S.Zr i))
        (sep := fun (q : Pair τ) (x : ℕ) => neg (sepAtG (leftSepR c N) S i q.swap x)) _ hw hv hI
        hsep' ha haw hP2 hP1 (hK' p.swap.1) hf
      exact (cost_neg_le _ _).trans (by omega)
  · rw [sepAtG_succ_of_not_mem h1, cost_eq_zero (Finset.mem_union_left (itpNodes c N S i)
      (sepAtG_mem_nodesG (L := leftSepR c N) hp hv i))]
    omega

/-- **The DAG recurrence** for the new separators. -/
theorem dagS_nodesR_le (hw : 0 < S.w) {a f P K T : ℕ} (ha : S.aS ≤ a) (haw : S.w ≤ a)
    (hP1 : S.piL.card ≤ P) (hP2 : S.piR.card ≤ P) (hK : ∀ π, (keysR S π).card ≤ K)
    (hK' : ∀ π, (keysR S.swap π).card ≤ K) (hf : ∀ k < S.w, (S.fsAtoms k).card ≤ f)
    (hT : ∀ i, ∀ q ∈ S.pairs, ∀ v < S.w, ∀ κ ∈ keysR S q.1,
      dagS (trI c N S (S.Zr i) q κ v).subF ≤ T)
    (hT' : ∀ i, ∀ q ∈ S.pairs, ∀ v < S.w, ∀ κ ∈ keysR S.swap q.swap.1,
      dagS (trI c N S.swap (swapZ (S.Zr i)) q.swap κ v).subF ≤ T) (i : ℕ) :
    dagS (nodesG (leftSepR c N) S i) ≤ (i + 1) * (S.pairs.card * S.w * (a + 5) +
      (2 * (S.pairs.card * S.w * (K * T)) + S.pairs.card * S.w * (redRB a f P K 1 + 1))) := by
  refine dagS_nodesG_le ?_ (fun i => ?_) i
  · refine dagS_nodesG_zero_le.trans ?_
    have : S.pairs.card * S.w * (S.aS + 5) ≤ S.pairs.card * S.w * (a + 5) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · have h := dagS_nodesG_succ_le (L := leftSepR c N) (S := S) i (subClosed_itpNodes i)
      (dagS_itpNodes_le i hK hK' (hT i) (hT' i))
      (fun p hp v hv => cost_sepAtR_succ_le hw i hp hv ha haw hP1 hP2 hK hK' hf)
    omega

end Cost

/-! ### The arithmetic -/

section Arith

variable {c : ℕ → ℕ} {N : ℕ}

/-- The bounds for one setup whose parameters are bounded in terms of `m`, when the translated
interpolants have at most `Y (9 m + 4)` nodes and labels. -/
theorem dag_boundsR (S : Setup τ) {m Y : ℕ} (hm : 4 ≤ m) (hY : 1 ≤ Y) (hw : 0 < S.w)
    (hw8 : S.w ≤ 8 * m) (ha : S.aS ≤ m) (h0 : S.S0.card ≤ m)
    (hpL : S.piL.card ≤ 2 ^ (16 * m ^ 2)) (hpR : S.piR.card ≤ 2 ^ (16 * m ^ 2))
    (hT : ∀ i, ∀ q ∈ S.pairs, ∀ v < S.w, ∀ κ ∈ keysR S q.1,
      dagS (trI c N S (S.Zr i) q κ v).subF ≤ Y * (9 * m + 4))
    (hT' : ∀ i, ∀ q ∈ S.pairs, ∀ v < S.w, ∀ κ ∈ keysR S.swap q.swap.1,
      dagS (trI c N S.swap (swapZ (S.Zr i)) q.swap κ v).subF ≤ Y * (9 * m + 4)) :
    dagS (nodesG (leftSepR c N) S S.Z0.card) ≤ 2 ^ (240 * m ^ 3) * Y := by
  obtain ⟨X, hX⟩ : ∃ X, X = m ^ 3 := ⟨_, rfl⟩
  rw [← hX]
  have hm2 : 16 ≤ m ^ 2 := by nlinarith
  have hmX : m ^ 2 ≤ X := by rw [hX]; nlinarith
  have h16 : 16 * m ≤ X := by rw [hX]; nlinarith
  have hP16 : 2 ^ (16 * m ^ 2) ≤ 2 ^ (16 * X) := two_pow_le_two_pow (by omega)
  have hKgen : ∀ S' : Setup τ, S'.w ≤ 8 * m → S'.piL.card ≤ 2 ^ (16 * m ^ 2) →
      ∀ π, (keysR S' π).card ≤ 2 ^ (137 * X) := by
    intro S' hw' hp' π
    refine (card_keysR_le (S := S') π).trans ?_
    have k1 : S'.w ≤ 2 ^ X := le_two_pow_of_le (by omega)
    have k2 : S'.piL.card + 1 ≤ 2 ^ (17 * m ^ 2) :=
      add_le_two_pow hp' Nat.one_le_two_pow (by omega)
    have k3 : (S'.piL.card + 1) ^ S'.w ≤ 2 ^ (136 * X) :=
      calc (S'.piL.card + 1) ^ S'.w ≤ (2 ^ (17 * m ^ 2)) ^ S'.w := Nat.pow_le_pow_left k2 _
        _ ≤ (2 ^ (17 * m ^ 2)) ^ (8 * m) := Nat.pow_le_pow_right Nat.one_le_two_pow hw'
        _ = 2 ^ (17 * m ^ 2 * (8 * m)) := (pow_mul 2 _ _).symm
        _ = 2 ^ (136 * X) := by
          congr 1
          rw [hX]
          ring
    exact two_pow_mul_two_pow_le k1 k3 (by omega)
  have hfb : ∀ k < S.w, (S.fsAtoms k).card ≤ 2 ^ (9 * X) := by
    intro k hk
    refine (card_fsAtoms_le (S := S) k).trans ?_
    have f1 : S.S0.card ≤ 2 ^ X := le_two_pow_of_le (by omega)
    have hk8 : k + 1 ≤ 8 * m := by omega
    have f2 : (k + 1) ^ S.aS ≤ 2 ^ (8 * X) :=
      calc (k + 1) ^ S.aS ≤ (8 * m) ^ S.aS := Nat.pow_le_pow_left hk8 _
        _ ≤ (8 * m) ^ m := Nat.pow_le_pow_right (by omega) ha
        _ ≤ (2 ^ (8 * m)) ^ m := Nat.pow_le_pow_left (le_two_pow_of_le le_rfl) _
        _ = 2 ^ (8 * m * m) := (pow_mul 2 _ _).symm
        _ ≤ 2 ^ (8 * X) := two_pow_le_two_pow (by nlinarith)
    exact two_pow_mul_two_pow_le f1 f2 (by omega)
  have hpairs : S.pairs.card ≤ 2 ^ (32 * X) := by
    show (S.piL ×ˢ S.piR).card ≤ _
    rw [Finset.card_product]
    exact two_pow_mul_two_pow_le (hpL.trans hP16) (hpR.trans hP16) (by omega)
  have hwX : S.w ≤ 2 ^ X := le_two_pow_of_le (by omega)
  have hpw : S.pairs.card * S.w ≤ 2 ^ (33 * X) := two_pow_mul_two_pow_le hpairs hwX (by omega)
  have hrec := dagS_nodesR_le (c := c) (N := N) hw (a := 9 * m) (f := 2 ^ (9 * X))
    (P := 2 ^ (16 * X)) (K := 2 ^ (137 * X)) (T := Y * (9 * m + 4)) (by omega) (by omega)
    (hpL.trans hP16) (hpR.trans hP16) (hKgen S hw8 hpL) (hKgen S.swap hw8 hpR) hfb hT hT'
    S.Z0.card
  refine hrec.trans ?_
  have u1 : S.pairs.card * S.w * (9 * m + 5) ≤ 2 ^ (34 * X) * Y :=
    le_mulY hY (two_pow_mul_two_pow_le hpw (le_two_pow_of_le (show 9 * m + 5 ≤ X by omega))
      (by omega))
  have u2 : 2 * (S.pairs.card * S.w * (2 ^ (137 * X) * (Y * (9 * m + 4)))) ≤
      2 ^ (172 * X) * Y := by
    have h1 : S.pairs.card * S.w * (2 ^ (137 * X) * (9 * m + 4)) ≤ 2 ^ (171 * X) :=
      two_pow_mul_two_pow_le hpw (two_pow_mul_two_pow_le (le_refl (2 ^ (137 * X)))
        (le_two_pow_of_le (show 9 * m + 4 ≤ X by omega)) le_rfl) (by omega)
    have e : 2 * (S.pairs.card * S.w * (2 ^ (137 * X) * (Y * (9 * m + 4)))) =
        2 * (S.pairs.card * S.w * (2 ^ (137 * X) * (9 * m + 4))) * Y := by ring
    rw [e]
    refine Nat.mul_le_mul_right _ ?_
    calc 2 * (S.pairs.card * S.w * (2 ^ (137 * X) * (9 * m + 4))) ≤ 2 * 2 ^ (171 * X) :=
          Nat.mul_le_mul_left 2 h1
      _ = 2 ^ (171 * X + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (172 * X) := two_pow_le_two_pow (by omega)
  have hRB : redRB (9 * m) (2 ^ (9 * X)) (2 ^ (16 * X)) (2 ^ (137 * X)) 1 + 1 ≤
      2 ^ (167 * X) := by
    have := redRB_le (a := 9 * m) (f := 2 ^ (9 * X)) (P := 2 ^ (16 * X)) (K := 2 ^ (137 * X))
      (B := 1) (x := X) (y := 16 * X) (zf := 9 * X) (zK := 137 * X) (by omega)
      (le_two_pow_of_le (by omega)) (le_two_pow_of_le (by omega)) le_rfl le_rfl le_rfl
      (by omega) (by omega)
    exact add_le_two_pow (this.trans (two_pow_le_two_pow (by omega))) Nat.one_le_two_pow
      (show 166 * X + 1 ≤ 167 * X by omega)
  have u3 : S.pairs.card * S.w *
      (redRB (9 * m) (2 ^ (9 * X)) (2 ^ (16 * X)) (2 ^ (137 * X)) 1 + 1) ≤ 2 ^ (200 * X) * Y :=
    le_mulY hY (two_pow_mul_two_pow_le hpw hRB (by omega))
  have u4 := addY_le (monoY u2 (show 172 * X ≤ 200 * X by omega)) u3
    (show 200 * X + 1 ≤ 201 * X by omega)
  have u5 := addY_le (monoY u1 (show 34 * X ≤ 201 * X by omega)) u4
    (show 201 * X + 1 ≤ 202 * X by omega)
  have hZ : S.Z0.card + 1 ≤ 2 ^ (33 * X) := by
    have h1 := card_Z0_le (S := S)
    have h2 : S.piL.card * S.piR.card ≤ 2 ^ (32 * X) :=
      two_pow_mul_two_pow_le (hpL.trans hP16) (hpR.trans hP16) (by omega)
    exact add_le_two_pow (h1.trans h2) Nat.one_le_two_pow (by omega)
  exact mulY_le hZ u5 (show 33 * X + 202 * X ≤ 240 * X by omega)

theorem cost_propSepR_le (S : Setup τ) {m : ℕ} (hm : 4 ≤ m) (hw : 0 < S.w)
    (hpL : S.piL.card ≤ 2 ^ (16 * m ^ 2)) (hpR : S.piR.card ≤ 2 ^ (16 * m ^ 2)) :
    cost (nodesG (leftSepR c N) S S.Z0.card) (propSepG (leftSepR c N) S) ≤ 2 ^ (33 * m ^ 2) := by
  have hm2 : 16 ≤ m ^ 2 := by nlinarith
  refine (cost_propSepG_le hw (P := 2 ^ (16 * m ^ 2)) hpL hpR).trans ?_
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

/-- The bound for the translated interpolants of a setup whose parameters are bounded in terms
of `m`, when `N ≥ 2^(220 m³)`. -/
theorem trI_bound (hc : PL.InterpBound c) {S : Setup τ} {m : ℕ} (hm : 4 ≤ m)
    (hw8 : S.w ≤ 8 * m) (hBL : S.nL.SizeLe (8 * m)) (hLL : S.nL.len ≤ 2 * m)
    (hBR : S.nR.SizeLe (8 * m)) (hLR : S.nR.len ≤ 2 * m) (hP : S.piR.card ≤ 2 ^ (16 * m ^ 2))
    (ha : S.aS ≤ m) (hN : 2 ^ (220 * m ^ 3) ≤ N) {Z : Finset (Pair τ)} {q : Pair τ}
    {κ : Σ k : ℕ, Fin (k + 1) → Finset (extV τ ℕ).Sym} (hκ : κ ∈ keysR S q.1) (v : ℕ) :
    dagS (trI c N S Z q κ v).subF ≤ (c N + 2) * (9 * m + 4) :=
  dagS_trI_le hc (a := 9 * m) (by omega) fun _ hr =>
    (size_FG_le S hm hw8 hBL hLL hBR hLR hP hr (mem_keysR.1 hκ).2.1 κ.2 Z q.2).trans hN

end Arith

/-! ### Theorem `int:thm:reduction` -/

section Main

variable {φ ψ : Fml τ ℕ}

/-- The parameters of the setups: the normal forms have requirements of size at most `8 m` and
at most `2 m` requirements, and there are at most `2^(16 m²)` admissible 1-types. -/
theorem setupOf_bounds (G G' : Finset (Fml τ ℕ)) :
    (setupOf φ ψ G G').nL.SizeLe (8 * (φ.size + ψ.size + 4)) ∧
    (setupOf φ ψ G G').nL.len ≤ 2 * (φ.size + ψ.size + 4) ∧
    (setupOf φ ψ G G').nR.SizeLe (8 * (φ.size + ψ.size + 4)) ∧
    (setupOf φ ψ G G').nR.len ≤ 2 * (φ.size + ψ.size + 4) ∧
    (setupOf φ ψ G G').piL.card ≤ 2 ^ (16 * (φ.size + ψ.size + 4) ^ 2) ∧
    (setupOf φ ψ G G').piR.card ≤ 2 ^ (16 * (φ.size + ψ.size + 4) ^ 2) := by
  obtain ⟨h1, h2⟩ := nfOf_sizeLe (gOf G) (φ := φ) (M := φ.size + ψ.size + 1) (by omega)
  obtain ⟨h1', h2'⟩ := nfOf_sizeLe (gOf G') (φ := neg ψ) (M := φ.size + ψ.size + 1)
    (by simp only [size]; omega)
  have e : 8 * (φ.size + ψ.size + 1) + 24 = 8 * (φ.size + ψ.size + 4) := by ring
  rw [e] at h1 h1'
  simp only [size] at h2'
  refine ⟨by rw [setupOf_nL]; exact h1, by rw [setupOf_nL]; omega,
    by rw [setupOf_nR]; exact h1', by rw [setupOf_nR]; omega, ?_, ?_⟩
  · exact (card_piOf_le _ _).trans (Nat.pow_le_pow_right (by omega) (card_σL_le G G'))
  · exact (card_piOf_le _ _).trans (Nat.pow_le_pow_right (by omega) (card_σR_le G G'))

/-- **The DAG-size bound** for the construction with parameter `N`, if `N` bounds the sizes of
the propositional implications: at most `2^(245 m³) (1 + c N)`, where `m = |φ| + |ψ| + 4`. -/
theorem dag_interpR_le {c : ℕ → ℕ} (hc : PL.InterpBound c) {N : ℕ}
    (hN : 2 ^ (220 * (φ.size + ψ.size + 4) ^ 3) ≤ N) :
    (interpG (leftSepR c N) φ ψ).dag ≤ 2 ^ (245 * (φ.size + ψ.size + 4) ^ 3) * (1 + c N) := by
  obtain ⟨m, hm⟩ : ∃ m, m = φ.size + ψ.size + 4 := ⟨_, rfl⟩
  rw [← hm] at hN ⊢
  have hm4 : 4 ≤ m := by omega
  have hY : 1 ≤ c N + 2 := by omega
  have hb : ∀ G G' : Finset (Fml τ ℕ),
      dagS (nodesG (leftSepR c N) (setupOf φ ψ G G') (setupOf φ ψ G G').Z0.card) ≤
        2 ^ (240 * m ^ 3) * (c N + 2) ∧
      cost (nodesG (leftSepR c N) (setupOf φ ψ G G') (setupOf φ ψ G G').Z0.card)
        (propSepG (leftSepR c N) (setupOf φ ψ G G')) ≤ 2 ^ (33 * m ^ 2) := by
    intro G G'
    obtain ⟨hBL, hLL, hBR, hLR, hpL, hpR⟩ := setupOf_bounds (φ := φ) (ψ := ψ) G G'
    rw [← hm] at hBL hLL hBR hLR hpL hpR
    have hw := w_setupOf_pos (φ := φ) (ψ := ψ) G G'
    have hw8 : (setupOf φ ψ G G').w ≤ 8 * m := by rw [hm]; exact w_setupOf_le G G'
    have ha : (setupOf φ ψ G G').aS ≤ m := (aS_setupOf_le G G').trans (by omega)
    have h0 : (setupOf φ ψ G G').S0.card ≤ m := by
      rw [setupOf_S0]
      exact card_commonS_le.trans (by omega)
    exact ⟨dag_boundsR _ hm4 hY hw hw8 ha h0 hpL hpR
      (fun _ _ _ v _ _ hκ => trI_bound hc hm4 hw8 hBL hLL hBR hLR hpR ha hN hκ v)
      (fun _ _ _ v _ _ hκ => trI_bound (S := (setupOf φ ψ G G').swap) hc hm4 hw8 hBR hLR hBL hLL
        hpL ha hN hκ v),
      cost_propSepR_le _ hm4 hw hpL hpR⟩
  have hd := dag_interpG_le (L := leftSepR c N) (φ := φ) (ψ := ψ) _ _ (fun G G' => (hb G G').1)
    (fun G G' => (hb G G').2)
  refine hd.trans ?_
  obtain ⟨X, hX⟩ : ∃ X, X = m ^ 3 := ⟨_, rfl⟩
  rw [← hX]
  have hm2 : 16 ≤ m ^ 2 := by nlinarith
  have hmX : m ^ 2 ≤ X := by rw [hX]; nlinarith
  have h16 : 16 * m ≤ X := by rw [hX]; nlinarith
  have r1 : (runs φ).card ≤ 2 ^ X := (card_runs_le φ).trans (two_pow_le_two_pow (by omega))
  have r2 : (runs (neg ψ)).card ≤ 2 ^ X :=
    (card_runs_le (neg ψ)).trans (two_pow_le_two_pow (by simp only [size]; omega))
  have a1 : (runs φ).card * (runs (neg ψ)).card * (2 ^ (240 * X) * (c N + 2)) ≤
      2 ^ (242 * X) * (c N + 2) :=
    mulY_le (two_pow_mul_two_pow_le r1 r2 le_rfl) le_rfl (by omega)
  have hC1 : 2 ^ (33 * m ^ 2) + 1 ≤ 2 ^ (33 * X + 1) :=
    add_le_two_pow (two_pow_le_two_pow (by omega)) Nat.one_le_two_pow le_rfl
  have b1 : (runs (neg ψ)).card * (2 ^ (33 * m ^ 2) + 1) ≤ 2 ^ (34 * X + 1) :=
    two_pow_mul_two_pow_le r2 hC1 (by omega)
  have b2 : (runs (neg ψ)).card * (2 ^ (33 * m ^ 2) + 1) + 9 + 4 ≤ 2 ^ (34 * X + 2) := by
    have h13 : 13 ≤ 2 ^ (34 * X + 1) := le_two_pow_mono (show 13 ≤ 2 ^ 4 by norm_num) (by omega)
    have e : 2 ^ (34 * X + 2) = 2 ^ (34 * X + 1) * 2 := pow_succ _ _
    omega
  have b3 : (runs φ).card * ((runs (neg ψ)).card * (2 ^ (33 * m ^ 2) + 1) + 9 + 4) ≤
      2 ^ (35 * X + 2) := two_pow_mul_two_pow_le r1 b2 (by omega)
  have b4 : (runs φ).card * ((runs (neg ψ)).card * (2 ^ (33 * m ^ 2) + 1) + 9 + 4) + 10 ≤
      2 ^ (242 * X) * (c N + 2) :=
    le_mulY hY (add_le_two_pow (b3.trans (two_pow_le_two_pow (show 35 * X + 2 ≤ 241 * X by
      omega))) (le_two_pow_mono (show 10 ≤ 2 ^ 4 by norm_num) (by omega))
      (show 241 * X + 1 ≤ 242 * X by omega))
  have c1 := Nat.mul_le_mul_left 2 (addY_le a1 b4 (show 242 * X + 1 ≤ 243 * X by omega))
  refine c1.trans ?_
  calc 2 * (2 ^ (243 * X) * (c N + 2)) ≤ 2 * (2 ^ (243 * X) * (2 * (1 + c N))) := by
        gcongr
        omega
    _ = 2 ^ (243 * X + 2) * (1 + c N) := by rw [pow_add]; ring
    _ ≤ 2 ^ (245 * X) * (1 + c N) := Nat.mul_le_mul_right _ (two_pow_le_two_pow (by omega))

/-- The polynomial `p` of Theorem `int:thm:reduction`. -/
def redP (n : ℕ) : ℕ := 245 * (n + 4) ^ 3

/-- **Theorem `int:thm:reduction`, the DAG-size bound**: for `|φ| + |ψ| ≤ n`, the construction
with parameter `2^(redP n)` has DAG-size at most `2^(redP n) (1 + c(2^(redP n)))`. -/
theorem reduction_dag_le {c : ℕ → ℕ} (hc : PL.InterpBound c) {n : ℕ}
    (hn : φ.size + ψ.size ≤ n) :
    (interpG (leftSepR c (2 ^ redP n)) φ ψ).dag ≤ 2 ^ redP n * (1 + c (2 ^ redP n)) := by
  have hm : (φ.size + ψ.size + 4) ^ 3 ≤ (n + 4) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  refine (dag_interpR_le hc (two_pow_le_two_pow (by unfold redP; omega))).trans ?_
  exact Nat.mul_le_mul_right _ (two_pow_le_two_pow (by unfold redP; omega))

/-- **005, Theorem `int:thm:reduction`.** Let `c` be any function such that every valid
propositional implication of size at most `N` has a propositional interpolant of DAG-size at
most `c N` (`PL.InterpBound c`; the least such function is `c_PL`). Let `φ ⊨ ψ` be valid, where
`φ, ψ` are UGF₁ sentences with `|φ| + |ψ| ≤ n`. Then `interpG (leftSepR c (2^(redP n))) φ ψ` is
a UGF₁ interpolant (a sentence over the common symbols, entailed by `φ` and entailing `ψ`) of
DAG-size at most `2^(redP n) (1 + c(2^(redP n)))`, where `redP n = 245 (n + 4)³`. -/
theorem reduction (hτ : ∀ R, 0 < τ.arity R) (hφ : φ.IsUGF1) (hφs : φ.IsSentence)
    (hψ : ψ.IsUGF1) (hψs : ψ.IsSentence) {c : ℕ → ℕ} (hc : PL.InterpBound c) {n : ℕ}
    (hn : φ.size + ψ.size ≤ n) (h : Entails.{u} φ ψ) :
    (interpG (leftSepR c (2 ^ redP n)) φ ψ).IsUGF1 ∧
      (interpG (leftSepR c (2 ^ redP n)) φ ψ).IsSentence ∧
      (interpG (leftSepR c (2 ^ redP n)) φ ψ).syms ⊆ φ.syms ∩ ψ.syms ∧
      Entails.{u} φ (interpG (leftSepR c (2 ^ redP n)) φ ψ) ∧
      Entails.{u} (interpG (leftSepR c (2 ^ redP n)) φ ψ) ψ ∧
      (interpG (leftSepR c (2 ^ redP n)) φ ψ).dag ≤ 2 ^ redP n * (1 + c (2 ^ redP n)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := reduction_interpolant hτ hφ hφs hψ hψs hc (2 ^ redP n) h
  exact ⟨h1, h2, h3, h4, h5, reduction_dag_le hc hn⟩

/-- **Theorem `int:thm:reduction`** in the form `c_UGF₁(n) ≤ 2^(p(n)) (1 + c(2^(p(n))))`: every
valid implication between UGF₁ sentences of combined size at most `n` has a UGF₁ interpolant of
DAG-size at most `2^(redP n) (1 + c(2^(redP n)))`. -/
theorem reduction_exists (hτ : ∀ R, 0 < τ.arity R) {c : ℕ → ℕ} (hc : PL.InterpBound c)
    (n : ℕ) (hφ : φ.IsUGF1) (hφs : φ.IsSentence) (hψ : ψ.IsUGF1) (hψs : ψ.IsSentence)
    (hn : φ.size + ψ.size ≤ n) (h : Entails.{u} φ ψ) :
    ∃ θ : Fml τ ℕ, θ.IsUGF1 ∧ θ.IsSentence ∧ θ.syms ⊆ φ.syms ∩ ψ.syms ∧
      Entails.{u} φ θ ∧ Entails.{u} θ ψ ∧ θ.dag ≤ 2 ^ redP n * (1 + c (2 ^ redP n)) :=
  ⟨_, reduction hτ hφ hφs hψ hψs hc hn h⟩

end Main

end UGF1

end OpenProblems
