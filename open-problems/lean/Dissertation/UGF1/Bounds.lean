import Dissertation.UGF1.Size

/-!
# UGF₁ (manuscript 005): the size recurrence of the separators

The generic part of the proof of Theorem `int:thm:ordinaryupper` and Corollary `int:cor:rank`:
bounds on the separators of an elimination `S : Setup τ` in terms of its parameters.

* `thetaK`: the formula `Θ_T` as a function of its *key*: the number of positions, the positive
  common full-support atoms and the list of 1-types (`theta_eq_thetaK`). So `leftSep` has at most
  `keys.card` disjuncts, whatever the number of tables (`card_image_theta_le`).
* `size_sepAt_le`: the separators of round `i` have size at most `BB i`, where
  `BB (i+1) = FB (BB i)` and `FB` is an explicit polynomial in the parameters (`FB_le`:
  `FB B ≤ 100 Q^4 (B+1)`).
* `qr_sepAt_le`: the separators of round `i` have quantifier rank at most `i (aS + 1)`.

**Not yet author-audited.**
-/

namespace Dissertation

namespace UGF

open Fml

open scoped Classical

variable {τ : Vocab}

/-! ### Quantifier rank of the derived connectives -/

section QR

variable {σ : Vocab} {V : Type} [DecidableEq V]

theorem qr_bigConj_le (e : Fml σ V) :
    ∀ (l : List (Fml σ V)) (B : ℕ), e.qr ≤ B → (∀ φ ∈ l, φ.qr ≤ B) → (bigConj e l).qr ≤ B
  | [], _, he, _ => he
  | [φ], _, _, h => h φ (List.mem_singleton_self φ)
  | φ :: ψ :: l, B, he, h => by
    have ih := qr_bigConj_le e (ψ :: l) B he fun χ hχ => h χ (List.mem_cons_of_mem _ hχ)
    simp only [bigConj, qr]
    exact max_le (h φ (List.mem_cons_self ..)) ih

theorem qr_bigDisj_le (e : Fml σ V) :
    ∀ (l : List (Fml σ V)) (B : ℕ), e.qr ≤ B → (∀ φ ∈ l, φ.qr ≤ B) → (bigDisj e l).qr ≤ B
  | [], _, he, _ => he
  | [φ], _, _, h => h φ (List.mem_singleton_self φ)
  | φ :: ψ :: l, B, he, h => by
    have ih := qr_bigDisj_le e (ψ :: l) B he fun χ hχ => h χ (List.mem_cons_of_mem _ hχ)
    simp only [bigDisj, disj, qr]
    exact max_le (h φ (List.mem_cons_self ..)) ih

theorem qr_exU (x : V) (φ : Fml σ V) : (exU x φ).qr = φ.qr + 1 := by
  simp only [exU, qr, Finset.card_singleton]
  omega

theorem qr_topS (x : V) : (topS x : Fml σ V).qr = 1 := by simp [topS, qr_exU, qr]

theorem qr_botS (x : V) : (botS x : Fml σ V).qr = 1 := by simp [botS, qr, qr_topS]

end QR

namespace Setup

variable (S : Setup τ)

/-! ### Keys of the formulas `Θ_T` -/

/-- The largest arity of a common symbol. -/
noncomputable def aS : ℕ := S.S0.sup τ.arity

/-- A key: a number of positions `k + 1`, a set of positive common full-support atoms, and a
list of 1-types. -/
abbrev Key (τ : Vocab) :=
  Σ k : ℕ, Finset (Σ R : τ.Sym, Fin (τ.arity R) → Fin (k + 1)) ×
    (Fin (k + 1) → Finset (extV τ ℕ).Sym)

/-- The keys of the live tables with admissible 1-types. A live table has at most `aS`
positions (`vis_key_mem`). -/
noncomputable def keys : Finset (Key τ) :=
  (Finset.range (min S.aS S.w)).sigma fun k =>
    (S.fsAtoms k).powerset ×ˢ Fintype.piFinset fun _ : Fin (k + 1) => S.piL

/-- The guard of `Θ` for a key. -/
noncomputable def gamK (k : ℕ) (c : Finset (Σ R : τ.Sym, Fin (τ.arity R) → Fin (k + 1)))
    (v : ℕ) : Fml τ ℕ :=
  if h : c.Nonempty then rel h.choose.1 (xv S.w v ∘ h.choose.2) else eq v v

/-- A literal of `ρ₀` for a key. -/
noncomputable def litK (k : ℕ) (c : Finset (Σ R : τ.Sym, Fin (τ.arity R) → Fin (k + 1)))
    (v : ℕ) (q : Σ R : τ.Sym, Fin (τ.arity R) → Fin (k + 1)) : Fml τ ℕ :=
  if q ∈ c then rel q.1 (xv S.w v ∘ q.2) else neg (rel q.1 (xv S.w v ∘ q.2))

/-- The bound variables of `Θ` for a key. -/
noncomputable def ysK (k v : ℕ) : Finset ℕ :=
  (Finset.univ.filter fun j : Fin (k + 1) => j ≠ 0).image (xv S.w v)

/-- The matrix of `Θ` after the guard, for a key. -/
noncomputable def bodyK (Z : Finset (Pair τ)) (sep : SepFam τ) (k : ℕ)
    (c : Finset (Σ R : τ.Sym, Fin (τ.arity R) → Fin (k + 1)))
    (ty : Fin (k + 1) → Finset (extV τ ℕ).Sym) (v : ℕ) : Fml τ ℕ :=
  conjL v ((S.fsAtoms k).toList.map (S.litK k c v) ++ dist S.w v k ++
    (Finset.univ : Finset (Fin (k + 1))).toList.map fun j => S.Dsep Z sep (ty j) (xv S.w v j))

/-- `Θ` for a key. -/
noncomputable def thetaK (Z : Finset (Pair τ)) (sep : SepFam τ) (κ : Key τ) (v : ℕ) :
    Fml τ ℕ :=
  ex (S.ysK κ.1 v) (conj (S.gamK κ.1 κ.2.1 v) (S.bodyK Z sep κ.1 κ.2.1 κ.2.2 v))

/-- **`Θ_T` depends only on the key of `T`.** -/
theorem theta_eq_thetaK (Z : Finset (Pair τ)) (sep : SepFam τ) (T : LT τ) (v : ℕ) :
    S.theta Z sep T v = S.thetaK Z sep ⟨T.1, S.cfs T, fun j => typ S.σL T.2 j⟩ v := rfl

variable {S}

theorem arity_le_aS {R : τ.Sym} (h : R ∈ S.S0) : τ.arity R ≤ S.aS := Finset.le_sup h

theorem card_le_of_surj {a k : ℕ} {f : Fin a → Fin (k + 1)} (hf : Function.Surjective f) :
    k + 1 ≤ a := by
  have := Fintype.card_le_of_surjective f hf
  simpa using this

theorem vis_key_mem {r : ExReq (extV τ ℕ) ℕ} {π : Finset (extV τ ℕ).Sym} {T : LT τ}
    (hT : T ∈ S.vis r π) : (⟨T.1, S.cfs T, fun j => typ S.σL T.2 j⟩ : Key τ) ∈ S.keys := by
  obtain ⟨⟨hkw, -⟩, -, ⟨-, q, hq0, hqs, -⟩, -, -, hpi⟩ := mem_vis.1 hT
  have hka : T.1 + 1 ≤ S.aS := (card_le_of_surj hqs).trans (arity_le_aS hq0)
  refine Finset.mem_sigma.2 ⟨Finset.mem_range.2 (lt_min (show T.1 < S.aS by omega) hkw), ?_⟩
  refine Finset.mem_product.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩
  exact Fintype.mem_piFinset.2 fun j => hpi j

theorem card_image_theta_le (Z : Finset (Pair τ)) (sep : SepFam τ) (r : ExReq (extV τ ℕ) ℕ)
    (π : Finset (extV τ ℕ).Sym) (v : ℕ) :
    ((S.vis r π).image fun T => S.theta Z sep T v).card ≤ S.keys.card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le (s := S.keys)
    (f := fun κ => S.thetaK Z sep κ v))
  intro φ hφ
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hφ
  exact Finset.mem_image.2 ⟨_, vis_key_mem hT, (S.theta_eq_thetaK Z sep T v).symm⟩

/-! ### Counting -/

theorem card_fsAtoms_le (k : ℕ) : (S.fsAtoms k).card ≤ S.S0.card * (k + 1) ^ S.aS := by
  unfold fsAtoms
  rw [Finset.card_sigma]
  refine (Finset.sum_le_card_nsmul _ _ ((k + 1) ^ S.aS) fun R hR => ?_).trans
    (by rw [Nat.nsmul_eq_mul])
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact Nat.pow_le_pow_right (by omega) (arity_le_aS hR)

theorem card_keys_le :
    S.keys.card ≤ S.aS * (2 ^ (S.S0.card * S.aS ^ S.aS) * (S.piL.card + 1) ^ S.aS) := by
  unfold keys
  rw [Finset.card_sigma]
  refine (Finset.sum_le_card_nsmul _ _ (2 ^ (S.S0.card * S.aS ^ S.aS) *
    (S.piL.card + 1) ^ S.aS) fun k hk => ?_).trans ?_
  · have hk' : k + 1 ≤ S.aS := (lt_min_iff.1 (Finset.mem_range.1 hk)).1
    rw [Finset.card_product, Finset.card_powerset, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    refine Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) ?_) ?_
    · refine (card_fsAtoms_le k).trans (Nat.mul_le_mul_left _ ?_)
      exact Nat.pow_le_pow_left hk' _
    · exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (by omega) hk')
  · rw [Nat.nsmul_eq_mul, Finset.card_range]
    exact Nat.mul_le_mul_right _ (min_le_left _ _)

theorem card_piOf_le (σ : Finset (extV τ ℕ).Sym) (n : NF (extV τ ℕ) ℕ) :
    (piOf σ n).card ≤ 2 ^ σ.card := by
  rw [← Finset.card_powerset]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem card_Z0_le : S.Z0.card ≤ S.piL.card * S.piR.card := by
  rw [← Finset.card_product]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem swap_aS : S.swap.aS = S.aS := rfl

theorem swap_fsAtoms : S.swap.fsAtoms = S.fsAtoms := rfl

/-! ### Size bounds -/

/-- The size bound for `leftSep`, as a function of the parameters: the largest arity `a` of a
common symbol, a bound `f` on the number of full-support atoms over the common symbols, bounds
`P` on the numbers of admissible 1-types and `K` on the number of keys, and a bound `B` on the
earlier separators. -/
def LfB (a f P K B : ℕ) : ℕ :=
  (P * ((P * (B + 1) + 3) + 13) + 10) +
    K * ((2 * a + 8 + (f + a * a + a) * (a + 5 + (P * (B + 1) + 3))) + 4) + 8

/-- One round of the recurrence. -/
def FB (a f P K B : ℕ) : ℕ := B + LfB a f P K (B + 1) + 1

theorem LfB_mono {a f P K B a' f' P' K' B' : ℕ} (ha : a ≤ a') (hf : f ≤ f') (hP : P ≤ P')
    (hK : K ≤ K') (hB : B ≤ B') : LfB a f P K B ≤ LfB a' f' P' K' B' := by
  unfold LfB
  gcongr

theorem size_Dsep_le {Z : Finset (Pair τ)} {sep : SepFam τ} {B : ℕ}
    (hsep : ∀ q, ∀ x < S.w, (sep q x).size ≤ B) (π : Finset (extV τ ℕ).Sym) {x : ℕ}
    (hx : x < S.w) : (S.Dsep Z sep π x).size ≤ S.piR.card * (B + 1) + 3 := by
  unfold Dsep
  refine (size_conjL_le x _ B fun φ hφ => ?_).trans ?_
  · obtain ⟨π', -, rfl⟩ := List.mem_map.1 hφ
    exact hsep _ x hx
  · rw [List.length_map, Finset.length_toList]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)) _

theorem size_Hsep_le (hw : 0 < S.w) {Z : Finset (Pair τ)} {sep : SepFam τ} {B : ℕ}
    (hsep : ∀ q, ∀ x < S.w, (sep q x).size ≤ B) :
    (S.Hsep Z sep).size ≤ S.piL.card * ((S.piR.card * (B + 1) + 3) + 13) + 10 := by
  unfold Hsep
  refine (size_disjS_le 0 _ (S.piR.card * (B + 1) + 3 + 6) fun φ hφ => ?_).trans ?_
  · obtain ⟨π, -, rfl⟩ := List.mem_map.1 hφ
    rw [size_exU]
    exact Nat.add_le_add_right (size_Dsep_le hsep π hw) _
  · rw [List.length_map, Finset.length_toList]
    have h1 := Nat.mul_le_mul_right (S.piR.card * (B + 1) + 3 + 6 + 4)
      (Finset.card_filter_le S.piL fun π => π ∉ dom Z)
    have h2 : S.piL.card * (S.piR.card * (B + 1) + 3 + 6 + 4) ≤
        S.piL.card * (S.piR.card * (B + 1) + 3 + 13) := Nat.mul_le_mul_left _ (by omega)
    omega

theorem card_dist_le (w v k : ℕ) : (dist w v k : List (Fml τ ℕ)).length ≤ (k + 1) * (k + 1) := by
  unfold dist
  rw [List.length_map, Finset.length_toList]
  refine (Finset.card_filter_le _ _).trans ?_
  simp

theorem size_thetaK_le {Z : Finset (Pair τ)} {sep : SepFam τ} {B : ℕ}
    (hsep : ∀ q, ∀ x < S.w, (sep q x).size ≤ B) {κ : Key τ} (hκ : κ ∈ S.keys) {v : ℕ}
    (hv : v < S.w) :
    (S.thetaK Z sep κ v).size ≤
      2 * S.aS + 8 + (S.S0.card * S.aS ^ S.aS + S.aS * S.aS + S.aS) *
        (S.aS + 5 + (S.piR.card * (B + 1) + 3)) := by
  obtain ⟨k, c, ty⟩ := κ
  have hk : k < min S.aS S.w := Finset.mem_range.1 (Finset.mem_sigma.1 hκ).1
  obtain ⟨hka', hkw'⟩ := lt_min_iff.1 hk
  have hka : k + 1 ≤ S.aS := hka'
  have hkw : k + 1 ≤ S.w := hkw'
  have hc : c ⊆ S.fsAtoms k :=
    Finset.mem_powerset.1 (Finset.mem_product.1 (Finset.mem_sigma.1 hκ).2).1
  set D := S.piR.card * (B + 1) + 3 with hD
  -- the bound variables
  have hys : (S.ysK k v).card ≤ S.aS := by
    unfold ysK
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  -- the guard
  have hgam : (S.gamK k c v).size ≤ S.aS + 3 := by
    unfold gamK
    split_ifs with h
    · have := arity_le_aS (Finset.mem_sigma.1 (hc h.choose_spec)).1
      simp only [size]
      omega
    · simp [size]
  -- the matrix
  have hbody : (S.bodyK Z sep k c ty v).size ≤
      (S.S0.card * S.aS ^ S.aS + S.aS * S.aS + S.aS) * (S.aS + 5 + D) + 3 := by
    unfold bodyK
    refine (size_conjL_le v _ (S.aS + 4 + D) fun φ hφ => ?_).trans ?_
    · simp only [List.mem_append] at hφ
      rcases hφ with (hφ | hφ) | hφ
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hφ
        have := arity_le_aS (Finset.mem_sigma.1 (Finset.mem_toList.1 hq)).1
        unfold litK
        split_ifs <;> simp only [size] <;> omega
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hφ
        simp only [size]
        omega
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
        have := size_Dsep_le (Z := Z) hsep (ty j) (xv_lt hv hkw j)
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
  unfold thetaK
  simp only [size]
  nlinarith

theorem size_leftSep_le (hw : 0 < S.w) {P K B : ℕ} (hP1 : S.piL.card ≤ P) (hP2 : S.piR.card ≤ P)
    (hK : S.keys.card ≤ K) {Z : Finset (Pair τ)} {sep : SepFam τ}
    (hsep : ∀ q, ∀ x < S.w, (sep q x).size ≤ B) (p : Pair τ) {v : ℕ} (hv : v < S.w) :
    (S.leftSep Z sep p v).size ≤ LfB S.aS (S.S0.card * S.aS ^ S.aS) P K B := by
  unfold leftSep LfB
  split_ifs with hd
  · rw [size_disj]
    have hH := size_Hsep_le hw (Z := Z) hsep
    have hT : ∀ φ ∈ ((S.vis hd.choose p.1).image fun T => S.theta Z sep T v).toList,
        φ.size ≤ 2 * S.aS + 8 + (S.S0.card * S.aS ^ S.aS + S.aS * S.aS + S.aS) *
          (S.aS + 5 + (P * (B + 1) + 3)) := by
      intro φ hφ
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hφ)
      rw [S.theta_eq_thetaK]
      refine (size_thetaK_le hsep (vis_key_mem hT) hv).trans ?_
      gcongr
    have hL := size_disjL_le v _ _ hT
    rw [Finset.length_toList] at hL
    have hc := card_image_theta_le (S := S) Z sep hd.choose p.1 v
    have e1 : S.piL.card * (S.piR.card * (B + 1) + 3 + 13) + 10 ≤
        P * (P * (B + 1) + 3 + 13) + 10 := by gcongr
    have e2 := Nat.mul_le_mul_right (2 * S.aS + 8 + (S.S0.card * S.aS ^ S.aS + S.aS * S.aS +
      S.aS) * (S.aS + 5 + (P * (B + 1) + 3)) + 4) (hc.trans hK)
    omega
  · simp [size]

/-- The bound on the separators of round `i`. -/
noncomputable def BB : ℕ → ℕ
  | 0 => S.aS + 5
  | i + 1 => FB S.aS (S.S0.card * S.aS ^ S.aS) (S.piL.card + S.piR.card)
      (S.keys.card + S.swap.keys.card) (BB i)

theorem size_diagSep_le (p : Pair τ) (v : ℕ) : (S.diagSep p v).size ≤ S.aS + 5 := by
  unfold diagSep
  split_ifs with h1 h2
  · have := arity_le_aS h1.choose_spec.1
    simp only [size]
    omega
  · have := arity_le_aS h2.choose_spec.1
    simp only [size]
    omega
  · simp [size]

/-- **The size recurrence.** The separators of round `i` have size at most `BB i`. -/
theorem size_sepAt_le (hw : 0 < S.w) : ∀ i p, ∀ v < S.w, (S.sepAt i p v).size ≤ S.BB i
  | 0, p, v, _ => size_diagSep_le p v
  | i + 1, p, v, hv => by
    have ih := size_sepAt_le hw i
    set P := S.piL.card + S.piR.card
    set K := S.keys.card + S.swap.keys.card
    have hmono : LfB S.aS (S.S0.card * S.aS ^ S.aS) P K (S.BB i) ≤
        LfB S.aS (S.S0.card * S.aS ^ S.aS) P K (S.BB i + 1) :=
      LfB_mono le_rfl le_rfl le_rfl le_rfl (Nat.le_succ _)
    show (S.sepAt (i + 1) p v).size ≤ FB S.aS (S.S0.card * S.aS ^ S.aS) P K (S.BB i)
    unfold FB
    simp only [sepAt]
    split_ifs with h1 h2
    · have := size_leftSep_le hw (P := P) (K := K) (by omega) (by omega) (by omega)
        (Z := S.Zr i) (sep := S.sepAt i) ih p hv
      omega
    · have hsep' : ∀ q : Pair τ, ∀ x < S.swap.w,
          ((fun (q : Pair τ) (x : ℕ) => neg (S.sepAt i q.swap x)) q x).size ≤
          S.BB i + 1 := fun q x hx => by
        show (S.sepAt i q.swap x).size + 1 ≤ S.BB i + 1
        have := ih q.swap x hx
        omega
      have := size_leftSep_le (S := S.swap) hw (P := P) (K := K)
        (show S.piR.card ≤ P by omega) (show S.piL.card ≤ P by omega)
        (show S.swap.keys.card ≤ K by omega) (Z := swapZ (S.Zr i))
        (sep := fun (q : Pair τ) (x : ℕ) => neg (S.sepAt i q.swap x)) hsep' p.swap hv
      simp only [size]
      rw [swap_aS] at this
      have h' : S.swap.S0 = S.S0 := rfl
      rw [h'] at this
      omega
    · have := ih p v hv
      omega

/-- **The quantifier rank recurrence.** -/
theorem qr_sepAt_le : ∀ i p v, (S.sepAt i p v).qr ≤ i * (S.aS + 1)
  | 0, p, v => by
    unfold sepAt diagSep
    split_ifs <;> simp [qr]
  | i + 1, p, v => by
    have ih := qr_sepAt_le i
    have hD : ∀ (S' : Setup τ) (Z : Finset (Pair τ)) (sep : SepFam τ), (∀ q x, (sep q x).qr ≤
        i * (S.aS + 1)) → ∀ π x, (S'.Dsep Z sep π x).qr ≤ i * (S.aS + 1) := by
      intro S' Z sep hs π x
      exact qr_bigConj_le _ _ _ (by simp [qr]) fun φ hφ => by
        obtain ⟨π', -, rfl⟩ := List.mem_map.1 hφ
        exact hs _ x
    have hL : ∀ (S' : Setup τ), S'.aS = S.aS → ∀ (Z : Finset (Pair τ)) (sep : SepFam τ),
        (∀ q x, (sep q x).qr ≤ i * (S.aS + 1)) → ∀ p v,
        (S'.leftSep Z sep p v).qr ≤ (i + 1) * (S.aS + 1) := by
      intro S' ha Z sep hs p v
      unfold leftSep
      split_ifs with hd
      · simp only [disj, qr]
        refine max_le ?_ ?_
        · refine qr_bigDisj_le _ _ _ (by simp [qr_botS]; nlinarith) fun φ hφ => ?_
          obtain ⟨π, -, rfl⟩ := List.mem_map.1 hφ
          rw [qr_exU]
          have := hD S' Z sep hs π 0
          nlinarith
        · refine qr_bigDisj_le _ _ _ (by simp [qr]) fun φ hφ => ?_
          obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hφ)
          obtain ⟨⟨hkw, -⟩, -, ⟨-, q, hq0, hqs, -⟩, -, -, -⟩ := mem_vis.1 hT
          have hka : T.1 + 1 ≤ S.aS := ha ▸ (card_le_of_surj hqs).trans (arity_le_aS hq0)
          simp only [theta, qr]
          have hys : (S'.ysT T v).card ≤ S.aS := by
            unfold ysT
            refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
            simp only [Finset.card_univ, Fintype.card_fin]
            omega
          have hg : (S'.gam T v).qr = 0 := by
            unfold gam
            split_ifs <;> rfl
          have hb : (S'.thetaBody Z sep T v).qr ≤ i * (S.aS + 1) := by
            refine qr_bigConj_le _ _ _ (by simp [qr]) fun φ hφ => ?_
            simp only [List.mem_append] at hφ
            rcases hφ with (hφ | hφ) | hφ
            · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hφ
              unfold lit
              split_ifs <;> simp [qr]
            · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hφ
              simp [qr]
            · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
              exact hD S' Z sep hs _ _
          rw [hg]
          have hm : max 0 (S'.thetaBody Z sep T v).qr ≤ i * (S.aS + 1) :=
            max_le (Nat.zero_le _) hb
          nlinarith
      · simp [qr]
    simp only [sepAt]
    split_ifs with h1 h2
    · exact hL S rfl _ _ (fun q x => ih q x) p v
    · simp only [qr]
      exact hL S.swap rfl _ (fun (q : Pair τ) (x : ℕ) => neg (S.sepAt i q.swap x))
        (fun q x => by simp only [qr]; exact ih q.swap x) p.swap v
    · have := ih p v
      nlinarith

end Setup

end UGF

end Dissertation
