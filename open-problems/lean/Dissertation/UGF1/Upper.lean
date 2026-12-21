import Dissertation.UGF1.Bounds

/-!
# UGF₁ (manuscript 005): the upper bounds on ordinary size and quantifier rank

* `ordinaryupper`: **Theorem `int:thm:ordinaryupper`**, the size part: every interpolant
  returned by `interp` has size at most `2 ^ 2 ^ (35 (n + 4)²)`, where `n = |φ| + |ψ|`.
* `rank`: **Corollary `int:cor:rank`**: it has quantifier rank at most `2 ^ (33 (n + 4)²)`.
* `ordinaryupper_interpolant`: both bounds together with Theorem `int:thm:cip`.

The running time claims of the theorem are not formalized (out of scope).

The proof follows 005: polynomially many symbols, exponentially many 1-types and rounds,
and growth by a doubly exponential factor per round (`Setup.size_sepAt_le`, `Setup.BB_le`).
The number of disjuncts `Θ_T` in one elimination is at most the number of keys
(`Setup.card_image_theta_le`).

**Not yet author-audited.**
-/

namespace Dissertation

namespace UGF

universe u

open Fml

open scoped Classical

variable {τ : Vocab}

/-! ### Arithmetic -/

section Arith

theorem lt_two_pow' (x : ℕ) : x < 2 ^ x := Nat.lt_two_pow_self

theorem two_pow_le_two_pow {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem pow_self_le (m : ℕ) : m ^ m ≤ 2 ^ (m * m) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (lt_two_pow' m).le m

theorem cube_le (m : ℕ) (hm : 4 ≤ m) : 32 * m ^ 3 ≤ 2 ^ (2 * m ^ 2) := by
  have h1 : m ^ 3 ≤ 2 ^ (3 * m) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (lt_two_pow' m).le 3
  have h2 : 3 * m + 5 ≤ 2 * m ^ 2 := by nlinarith
  calc 32 * m ^ 3 ≤ 2 ^ 5 * 2 ^ (3 * m) := by
        have : (32 : ℕ) = 2 ^ 5 := by norm_num
        rw [this]
        exact Nat.mul_le_mul_left _ h1
    _ = 2 ^ (3 * m + 5) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ (2 * m ^ 2) := two_pow_le_two_pow h2

theorem fB_le (m : ℕ) : m * m ^ m ≤ 2 ^ (2 * m ^ 2) := by
  have h1 := pow_self_le m
  have h2 : m ≤ 2 ^ (m * m) := (lt_two_pow' m).le.trans (two_pow_le_two_pow (Nat.le_mul_self m))
  calc m * m ^ m ≤ 2 ^ (m * m) * 2 ^ (m * m) := Nat.mul_le_mul h2 h1
    _ = 2 ^ (2 * m ^ 2) := by rw [← pow_add]; ring_nf

/-- `16 F^k ≤ F^(k+1)` for `F ≥ 16`. -/
theorem sixteen_mul_pow_le {F : ℕ} (h : 16 ≤ F) (k : ℕ) : 16 * F ^ k ≤ F ^ (k + 1) :=
  (Nat.mul_le_mul_right (F ^ k) h).trans (le_of_eq (by ring))

/-- A bound on the number of symbols of either side, for `m = n + 4`. -/
def sigB (m : ℕ) : ℕ := 16 * m ^ 2

/-- A bound on the number of keys of either side. -/
def keyB (m : ℕ) : ℕ := m * (2 ^ (m * m ^ m) * (2 ^ sigB m + 1) ^ m)

/-- The parameter `Q` of the recurrence. -/
def QB (m : ℕ) : ℕ := m + m * m ^ m + 2 * 2 ^ sigB m + 2 * keyB m + 1

/-- A bound on the number of rounds. -/
def NB (m : ℕ) : ℕ := 2 ^ sigB m * 2 ^ sigB m

/-- A bound on `BB N + 1`, for the last round `N`. -/
def BBB (m : ℕ) : ℕ := (100 * QB m ^ 4 + 1) ^ NB m * (m + 6)

/-- A bound on the size of the sentence `ϑ` of one pair of runs. -/
def PSB (m : ℕ) : ℕ := 2 * 2 ^ sigB m * (2 * 2 ^ sigB m * (BBB m + 1) + 7) + 11

/-- The size bound of Theorem `int:thm:ordinaryupper`, before simplification. -/
def sizeB (n : ℕ) : ℕ := 2 ^ n * (2 ^ (n + 1) * (PSB (n + 4) + 1) + 13) + 10

theorem sig_le (n : ℕ) : (2 * n + 5) * (8 * n + 32) + n ≤ sigB (n + 4) := by
  unfold sigB
  nlinarith

theorem keys_bound_mono {a s p m P : ℕ} (ha : a ≤ m) (hs : s ≤ m) (hp : p ≤ P) (hm : 1 ≤ m) :
    a * (2 ^ (s * a ^ a) * (p + 1) ^ a) ≤ m * (2 ^ (m * m ^ m) * (P + 1) ^ m) := by
  have h1 : a ^ a ≤ m ^ m := (Nat.pow_le_pow_left ha a).trans (Nat.pow_le_pow_right hm ha)
  have h2 : s * a ^ a ≤ m * m ^ m := Nat.mul_le_mul hs h1
  have h3 : (p + 1) ^ a ≤ (P + 1) ^ m :=
    (Nat.pow_le_pow_left (by omega) a).trans (Nat.pow_le_pow_right (by omega) ha)
  exact Nat.mul_le_mul ha (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) h2) h3)

theorem keyB_le (m : ℕ) (hm : 4 ≤ m) : keyB m ≤ 2 ^ 2 ^ (2 * m ^ 2 + 1) := by
  unfold keyB sigB
  have h1 : m ≤ 2 ^ m := (lt_two_pow' m).le
  have h2 : 2 ^ (m * m ^ m) ≤ 2 ^ 2 ^ (2 * m ^ 2) := two_pow_le_two_pow (fB_le m)
  have h3 : (2 ^ (16 * m ^ 2) + 1) ^ m ≤ 2 ^ ((16 * m ^ 2 + 1) * m) := by
    rw [pow_mul 2 (16 * m ^ 2 + 1) m]
    refine Nat.pow_le_pow_left ?_ m
    rw [pow_succ 2 (16 * m ^ 2)]
    have : 1 ≤ 2 ^ (16 * m ^ 2) := Nat.one_le_two_pow
    omega
  have h4 : (16 * m ^ 2 + 1) * m + m ≤ 2 ^ (2 * m ^ 2) := by
    have := cube_le m hm
    nlinarith
  calc m * (2 ^ (m * m ^ m) * (2 ^ (16 * m ^ 2) + 1) ^ m)
      ≤ 2 ^ m * (2 ^ 2 ^ (2 * m ^ 2) * 2 ^ ((16 * m ^ 2 + 1) * m)) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
    _ = 2 ^ (2 ^ (2 * m ^ 2) + ((16 * m ^ 2 + 1) * m + m)) := by
        rw [← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ (2 ^ (2 * m ^ 2) + 2 ^ (2 * m ^ 2)) := two_pow_le_two_pow (by omega)
    _ = 2 ^ 2 ^ (2 * m ^ 2 + 1) := by congr 1; ring

theorem QB_le (m : ℕ) (hm : 4 ≤ m) : QB m ≤ 2 ^ 2 ^ (2 * m ^ 2 + 2) := by
  unfold QB
  have hk := keyB_le m hm
  obtain ⟨E, hE⟩ : ∃ E, E = 2 ^ 2 ^ (2 * m ^ 2 + 1) := ⟨_, rfl⟩
  rw [← hE] at hk
  have e0 : 2 ^ (2 * m ^ 2) ≤ 2 ^ (2 * m ^ 2 + 1) := two_pow_le_two_pow (by omega)
  have e1 : 2 ^ (2 * m ^ 2 + 1) ≤ E := hE ▸ (lt_two_pow' _).le
  have h1 : m ≤ E := ((lt_two_pow' m).le.trans (two_pow_le_two_pow (by nlinarith))).trans
    (e0.trans e1)
  have h2 : m * m ^ m ≤ E := (fB_le m).trans (e0.trans e1)
  have h3 : 2 * 2 ^ sigB m ≤ E := by
    rw [hE]
    unfold sigB
    rw [← pow_succ']
    refine two_pow_le_two_pow ?_
    have c1 := cube_le m hm
    have c2 : 4 * m ^ 2 ≤ m ^ 3 :=
      (Nat.mul_le_mul_right (m ^ 2) hm).trans (le_of_eq (by ring))
    have c3 : 1 ≤ m ^ 2 := by nlinarith
    omega
  have h8 : 8 ≤ E := by
    have : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [this]
    refine le_trans (two_pow_le_two_pow ?_) e1
    nlinarith
  have h5 : 2 ^ 2 ^ (2 * m ^ 2 + 2) = E * E := by
    rw [hE, ← pow_add]
    congr 1
    ring
  rw [h5]
  have : 8 * E ≤ E * E := Nat.mul_le_mul_right E h8
  omega

theorem BBB_le (m : ℕ) (hm : 4 ≤ m) : BBB m ≤ 2 ^ 2 ^ (34 * m ^ 2 + 6) := by
  have hm2 : 16 ≤ m ^ 2 := by nlinarith
  have hQ := QB_le m hm
  obtain ⟨e, he⟩ : ∃ e, e = 2 * m ^ 2 + 2 := ⟨_, rfl⟩
  rw [← he] at hQ
  -- the base of the power
  have h1 : 100 * QB m ^ 4 + 1 ≤ 2 ^ 2 ^ (e + 3) := by
    have h0 : QB m ^ 4 ≤ 2 ^ (2 ^ e * 4) := by
      rw [pow_mul 2 (2 ^ e) 4]
      exact Nat.pow_le_pow_left hQ 4
    have h2 : 2 ^ (2 ^ e * 4) * 128 = 2 ^ (2 ^ e * 4 + 7) := by
      rw [pow_add 2 (2 ^ e * 4) 7]
      norm_num
    have h3 : 2 ^ e * 4 + 7 ≤ 2 ^ (e + 3) := by
      have h8 : 2 ^ 3 ≤ 2 ^ e := two_pow_le_two_pow (by omega)
      have h9 : (2 : ℕ) ^ (e + 3) = 2 ^ e * 8 := by
        rw [pow_add 2 e 3]
        norm_num
      have h10 : (2 : ℕ) ^ 3 = 8 := by norm_num
      rw [h9]
      omega
    have h4 := two_pow_le_two_pow h3
    have h5 : 1 ≤ 2 ^ (2 ^ e * 4) := Nat.one_le_two_pow
    omega
  -- the power
  have h6 : (100 * QB m ^ 4 + 1) ^ NB m ≤ 2 ^ 2 ^ (34 * m ^ 2 + 5) := by
    have h7 : NB m = 2 ^ (32 * m ^ 2) := by
      unfold NB sigB
      rw [← pow_add]
      congr 1
      ring
    have h8 : 2 ^ (e + 3) * 2 ^ (32 * m ^ 2) = 2 ^ (34 * m ^ 2 + 5) := by
      rw [← pow_add, he]
      congr 1
      ring
    rw [h7]
    calc (100 * QB m ^ 4 + 1) ^ 2 ^ (32 * m ^ 2)
        ≤ (2 ^ 2 ^ (e + 3)) ^ 2 ^ (32 * m ^ 2) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ 2 ^ (34 * m ^ 2 + 5) := by rw [← pow_mul, h8]
  have h9 : m + 6 ≤ 2 ^ 2 ^ (34 * m ^ 2 + 5) := by
    have a1 : m + 6 < 2 ^ (m + 6) := lt_two_pow' _
    have a2 : 2 ^ (m + 6) ≤ 2 ^ (34 * m ^ 2 + 5) := two_pow_le_two_pow (by nlinarith)
    have a3 : 2 ^ (34 * m ^ 2 + 5) < 2 ^ 2 ^ (34 * m ^ 2 + 5) := lt_two_pow' _
    omega
  unfold BBB
  calc (100 * QB m ^ 4 + 1) ^ NB m * (m + 6)
      ≤ 2 ^ 2 ^ (34 * m ^ 2 + 5) * 2 ^ 2 ^ (34 * m ^ 2 + 5) := Nat.mul_le_mul h6 h9
    _ = 2 ^ 2 ^ (34 * m ^ 2 + 6) := by rw [← pow_add]; congr 1; ring

theorem sizeB_le (n : ℕ) : sizeB n ≤ 2 ^ 2 ^ (35 * (n + 4) ^ 2) := by
  unfold sizeB PSB
  obtain ⟨m, hm⟩ : ∃ m, m = n + 4 := ⟨_, rfl⟩
  rw [← hm]
  have hm4 : 4 ≤ m := by omega
  have hm2 : 16 ≤ m ^ 2 := by nlinarith
  have hmm : m ≤ m ^ 2 := by nlinarith
  have hB := BBB_le m hm4
  obtain ⟨F, hF⟩ : ∃ F, F = 2 ^ 2 ^ (34 * m ^ 2 + 6) := ⟨_, rfl⟩
  rw [← hF] at hB
  have hF1 : 2 ^ (34 * m ^ 2 + 6) ≤ F := hF ▸ (lt_two_pow' _).le
  have hs : 2 * 2 ^ sigB m ≤ F := by
    refine le_trans ?_ hF1
    unfold sigB
    rw [← pow_succ']
    exact two_pow_le_two_pow (by omega)
  have hn : 2 ^ (n + 1) ≤ F := (two_pow_le_two_pow (by omega)).trans hF1
  have hn' : 2 ^ n ≤ F := (two_pow_le_two_pow (by omega)).trans hn
  have h16 : 16 ≤ F := by
    have : (16 : ℕ) = 2 ^ 4 := by norm_num
    rw [this]
    exact (two_pow_le_two_pow (by omega)).trans hF1
  have hF8 : F ^ 8 ≤ 2 ^ 2 ^ (35 * m ^ 2) := by
    have e : F ^ 8 = 2 ^ 2 ^ (34 * m ^ 2 + 9) := by
      rw [hF, ← pow_mul]
      congr 1
      ring
    rw [e]
    exact two_pow_le_two_pow (two_pow_le_two_pow (by omega))
  refine le_trans ?_ hF8
  have p1 : 16 * F ^ 1 ≤ F ^ 2 := sixteen_mul_pow_le h16 1
  have p2 : 16 * F ^ 2 ≤ F ^ 3 := sixteen_mul_pow_le h16 2
  have p3 : 16 * F ^ 3 ≤ F ^ 4 := sixteen_mul_pow_le h16 3
  have p4 : 16 * F ^ 4 ≤ F ^ 5 := sixteen_mul_pow_le h16 4
  have p5 : 16 * F ^ 5 ≤ F ^ 6 := sixteen_mul_pow_le h16 5
  have p6 : 16 * F ^ 6 ≤ F ^ 7 := sixteen_mul_pow_le h16 6
  have p7 : 16 * F ^ 7 ≤ F ^ 8 := sixteen_mul_pow_le h16 7
  have a1 : BBB m + 1 ≤ 2 * F := by omega
  have a2 : 2 * 2 ^ sigB m * (BBB m + 1) ≤ F * (2 * F) := Nat.mul_le_mul hs a1
  have a3 : 2 * 2 ^ sigB m * (2 * 2 ^ sigB m * (BBB m + 1) + 7) ≤ F * (F * (2 * F) + 7) :=
    Nat.mul_le_mul hs (by omega)
  have a4 : 2 * 2 ^ sigB m * (2 * 2 ^ sigB m * (BBB m + 1) + 7) + 11 + 1 ≤
      F * (F * (2 * F) + 7) + 12 := by omega
  have a5 : 2 ^ (n + 1) * (2 * 2 ^ sigB m * (2 * 2 ^ sigB m * (BBB m + 1) + 7) + 11 + 1) ≤
      F * (F * (F * (2 * F) + 7) + 12) := Nat.mul_le_mul hn a4
  have a6 : 2 ^ n * (2 ^ (n + 1) * (2 * 2 ^ sigB m * (2 * 2 ^ sigB m * (BBB m + 1) + 7) +
      11 + 1) + 13) ≤ F * (F * (F * (F * (2 * F) + 7) + 12) + 13) :=
    Nat.mul_le_mul hn' (by omega)
  linarith

end Arith

namespace Setup

variable {S : Setup τ}

/-! ### Closing the recurrence -/

theorem FB_le {a f P K B Q : ℕ} (ha : a ≤ Q) (hf : f ≤ Q) (hP : P ≤ Q) (hK : K ≤ Q)
    (hQ : 1 ≤ Q) : FB a f P K B ≤ 100 * Q ^ 4 * (B + 1) := by
  have h1 : FB a f P K B ≤ FB Q Q Q Q B := by
    unfold FB
    have := LfB_mono ha hf hP hK (le_refl (B + 1))
    omega
  refine h1.trans ?_
  unfold FB LfB
  have e1 : Q ≤ Q ^ 2 := by nlinarith
  have e2 : Q ^ 2 ≤ Q ^ 3 := by nlinarith
  have e3 : Q ^ 3 ≤ Q ^ 4 := by nlinarith
  have g1 : B ≤ Q ^ 2 * B := by nlinarith
  have g2 : Q ^ 2 * B ≤ Q ^ 3 * B := Nat.mul_le_mul_right B e2
  have g3 : Q ^ 3 * B ≤ Q ^ 4 * B := Nat.mul_le_mul_right B e3
  nlinarith

theorem BB_le {Q : ℕ} (ha : S.aS ≤ Q) (hf : S.S0.card * S.aS ^ S.aS ≤ Q)
    (hP : S.piL.card + S.piR.card ≤ Q) (hK : S.keys.card + S.swap.keys.card ≤ Q) (hQ : 1 ≤ Q) :
    ∀ i, S.BB i + 1 ≤ (100 * Q ^ 4 + 1) ^ i * (S.aS + 6)
  | 0 => by simp [BB]
  | i + 1 => by
    have ih := BB_le ha hf hP hK hQ i
    have h := FB_le (B := S.BB i) ha hf hP hK hQ
    show FB S.aS (S.S0.card * S.aS ^ S.aS) (S.piL.card + S.piR.card)
      (S.keys.card + S.swap.keys.card) (S.BB i) + 1 ≤ _
    rw [pow_succ]
    have : (100 * Q ^ 4 + 1) * (S.BB i + 1) ≤ (100 * Q ^ 4 + 1) *
        ((100 * Q ^ 4 + 1) ^ i * (S.aS + 6)) := Nat.mul_le_mul_left _ ih
    nlinarith

/-! ### The sentence `ϑ` -/

theorem size_propSepL_le (hw : 0 < S.w) {P B : ℕ} (hP1 : S.piL.card ≤ P)
    (hP2 : S.piR.card ≤ P) {Z : Finset (Pair τ)} {sep : SepFam τ}
    (hsep : ∀ q, ∀ x < S.w, (sep q x).size ≤ B) (t : TReq (extV τ ℕ) ℕ) :
    (S.propSepL Z sep t).size ≤ P * (P * (B + 1) + 7) + 10 := by
  unfold propSepL
  rw [size_exU]
  have h1 := size_disjL_le 0 ((S.piL.filter fun π => Sat (tI (oneT π)) t.lam fun _ => 0).toList.map
    fun π => S.Dsep Z sep π 0) (P * (B + 1) + 3) fun φ hφ => by
      obtain ⟨π, -, rfl⟩ := List.mem_map.1 hφ
      refine (size_Dsep_le hsep π hw).trans ?_
      gcongr
  rw [List.length_map, Finset.length_toList] at h1
  have h2 : (S.piL.filter fun π => Sat (tI (oneT π)) t.lam fun _ => 0).card *
      (P * (B + 1) + 3 + 4) ≤ P * (P * (B + 1) + 7) :=
    Nat.mul_le_mul ((Finset.card_filter_le _ _).trans hP1) (by omega)
  omega

theorem size_propSep_le (hw : 0 < S.w) {P : ℕ} (hP1 : S.piL.card ≤ P) (hP2 : S.piR.card ≤ P) :
    S.propSep.size ≤ P * (P * (S.BB S.Z0.card + 2) + 7) + 11 := by
  have hb := size_sepAt_le hw S.Z0.card
  have hmono : P * (P * (S.BB S.Z0.card + 1) + 7) ≤ P * (P * (S.BB S.Z0.card + 2) + 7) :=
    Nat.mul_le_mul_left P (Nat.add_le_add_right (Nat.mul_le_mul_left P (by omega)) 7)
  have e2 : P * (P * (S.BB S.Z0.card + 1 + 1) + 7) = P * (P * (S.BB S.Z0.card + 2) + 7) := by
    ring
  unfold propSep
  split_ifs with h1 h2
  · have := size_propSepL_le hw hP1 hP2 (Z := S.Zs) hb h1.choose
    omega
  · have hsep' : ∀ q : Pair τ, ∀ x < S.swap.w,
        ((fun (q : Pair τ) (x : ℕ) => neg (S.sepAt S.Z0.card q.swap x)) q x).size ≤
        S.BB S.Z0.card + 1 := fun q x hx => by
      show (S.sepAt S.Z0.card q.swap x).size + 1 ≤ _
      have := hb q.swap x hx
      omega
    have := size_propSepL_le (S := S.swap) hw hP2 hP1 (Z := swapZ S.Zs) hsep' h2.choose
    simp only [size]
    omega
  · simp [size]

theorem qr_propSep_le : S.propSep.qr ≤ S.Z0.card * (S.aS + 1) + 1 := by
  have hb := qr_sepAt_le (S := S) S.Z0.card
  have hL : ∀ (S' : Setup τ) (Z : Finset (Pair τ)) (sep : SepFam τ),
      (∀ q x, (sep q x).qr ≤ S.Z0.card * (S.aS + 1)) → ∀ t,
      (S'.propSepL Z sep t).qr ≤ S.Z0.card * (S.aS + 1) + 1 := by
    intro S' Z sep hs t
    unfold propSepL
    rw [qr_exU]
    refine Nat.add_le_add_right (qr_bigDisj_le _ _ _ (by simp [qr]) fun φ hφ => ?_) 1
    obtain ⟨π, -, rfl⟩ := List.mem_map.1 hφ
    exact qr_bigConj_le _ _ _ (by simp [qr]) fun φ hφ => by
      obtain ⟨π', -, rfl⟩ := List.mem_map.1 hφ
      exact hs _ _
  unfold propSep
  split_ifs with h1 h2
  · exact hL S _ _ hb _
  · simp only [qr]
    exact hL S.swap _ (fun (q : Pair τ) (x : ℕ) => neg (S.sepAt S.Z0.card q.swap x))
      (fun q x => by simp only [qr]; exact hb q.swap x) _
  · simp [qr]

/-- The size of `ϑ` for a setup whose parameters are bounded in terms of `m`. -/
theorem size_propSep_le_PSB {m : ℕ} (hm : 4 ≤ m) (hw : 0 < S.w) (ha : S.aS ≤ m)
    (h0 : S.S0.card ≤ m) (hL : S.σL.card ≤ sigB m) (hR : S.σR.card ≤ sigB m) :
    S.propSep.size ≤ PSB m := by
  have hpL : S.piL.card ≤ 2 ^ sigB m :=
    (card_piOf_le S.σL S.nL).trans (Nat.pow_le_pow_right (by omega) hL)
  have hpR : S.piR.card ≤ 2 ^ sigB m :=
    (card_piOf_le S.σR S.nR).trans (Nat.pow_le_pow_right (by omega) hR)
  have hkL : S.keys.card ≤ keyB m :=
    card_keys_le.trans (keys_bound_mono ha h0 hpL (by omega))
  have hkR : S.swap.keys.card ≤ keyB m :=
    (card_keys_le (S := S.swap)).trans (keys_bound_mono ha h0 hpR (by omega))
  have hfm : S.S0.card * S.aS ^ S.aS ≤ m * m ^ m :=
    Nat.mul_le_mul h0 ((Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right (by omega) ha))
  have hQ1 : S.aS ≤ QB m := by unfold QB; omega
  have hQ2 : S.S0.card * S.aS ^ S.aS ≤ QB m := by unfold QB; omega
  have hQ3 : S.piL.card + S.piR.card ≤ QB m := by unfold QB; omega
  have hQ4 : S.keys.card + S.swap.keys.card ≤ QB m := by unfold QB; omega
  have hB := BB_le hQ1 hQ2 hQ3 hQ4 (by unfold QB; omega) S.Z0.card
  have hZ : S.Z0.card ≤ NB m := card_Z0_le.trans (Nat.mul_le_mul hpL hpR)
  have hB' : S.BB S.Z0.card + 1 ≤ BBB m := by
    refine hB.trans ?_
    unfold BBB
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hZ) (by omega)
  have hP := size_propSep_le hw (P := 2 * 2 ^ sigB m) (by omega) (by omega)
  refine hP.trans ?_
  unfold PSB
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (show S.BB S.Z0.card + 2 ≤ BBB m + 1 by omega)) 7)) 11

/-- The quantifier rank of `ϑ` for a setup whose parameters are bounded in terms of `m`. -/
theorem qr_propSep_le_NB {m : ℕ} (ha : S.aS ≤ m) (hL : S.σL.card ≤ sigB m)
    (hR : S.σR.card ≤ sigB m) : S.propSep.qr ≤ NB m * (m + 1) + 1 := by
  have hpL : S.piL.card ≤ 2 ^ sigB m :=
    (card_piOf_le S.σL S.nL).trans (Nat.pow_le_pow_right (by omega) hL)
  have hpR : S.piR.card ≤ 2 ^ sigB m :=
    (card_piOf_le S.σR S.nR).trans (Nat.pow_le_pow_right (by omega) hR)
  have hZ : S.Z0.card ≤ NB m := card_Z0_le.trans (Nat.mul_le_mul hpL hpR)
  exact qr_propSep_le.trans (Nat.add_le_add_right (Nat.mul_le_mul hZ (by omega)) 1)

end Setup

/-! ### Parameters of `setupOf` -/

section Params

variable {φ ψ : Fml τ ℕ}

theorem card_runs_le (φ : Fml τ ℕ) : (runs φ).card ≤ 2 ^ φ.size := by
  have h1 : (runs φ).card ≤ 2 ^ (closedSubs φ).card := by
    rw [← Finset.card_powerset]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have h2 : (closedSubs φ).card ≤ φ.size :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_subF_le φ)
  exact h1.trans (Nat.pow_le_pow_right (by omega) h2)

theorem card_commonS_le : (commonS φ ψ).card ≤ φ.size + ψ.size :=
  (Finset.card_le_card Finset.inter_subset_left).trans ((card_symsF_le φ).trans (by omega))

theorem aS_setupOf_le (G G' : Finset (Fml τ ℕ)) :
    (setupOf φ ψ G G').aS ≤ φ.size + ψ.size := by
  unfold Setup.aS
  rw [setupOf_S0]
  refine Finset.sup_le fun R hR => ?_
  have := arity_lt_size_of_mem_symsF (Finset.mem_inter.1 hR).1
  omega

theorem w_setupOf_pos (G G' : Finset (Fml τ ℕ)) : 0 < (setupOf φ ψ G G').w := by
  rw [setupOf_w]
  exact Nat.lt_of_lt_of_le Nat.one_pos ((one_le_wOfL _).trans (le_max_left _ _))

theorem card_σL_le (G G' : Finset (Fml τ ℕ)) :
    (setupOf φ ψ G G').σL.card ≤ sigB (φ.size + ψ.size + 4) := by
  rw [setupOf_σL]
  obtain ⟨h1, h2⟩ := nfOf_sizeLe (gOf G) (φ := φ) (M := φ.size + ψ.size + 1) (by omega)
  have h3 := card_symsF_NF_le h1
  have h6 : (nfOf (gOf G) φ).len * (8 * (φ.size + ψ.size + 1) + 24) ≤
      (2 * (φ.size + ψ.size) + 5) * (8 * (φ.size + ψ.size) + 32) := by
    have : (nfOf (gOf G) φ).len ≤ 2 * (φ.size + ψ.size) + 5 := by omega
    nlinarith
  refine ((Finset.card_union_le _ _).trans (Nat.add_le_add (h3.trans h6)
    (Finset.card_image_le.trans card_commonS_le))).trans (sig_le _)

theorem card_σR_le (G G' : Finset (Fml τ ℕ)) :
    (setupOf φ ψ G G').σR.card ≤ sigB (φ.size + ψ.size + 4) := by
  rw [setupOf_σR]
  obtain ⟨h1, h2⟩ := nfOf_sizeLe (gOf G') (φ := neg ψ) (M := φ.size + ψ.size + 1)
    (by simp only [size]; omega)
  have h3 := card_symsF_NF_le h1
  have h6 : (nfOf (gOf G') (neg ψ)).len * (8 * (φ.size + ψ.size + 1) + 24) ≤
      (2 * (φ.size + ψ.size) + 5) * (8 * (φ.size + ψ.size) + 32) := by
    have : (nfOf (gOf G') (neg ψ)).len ≤ 2 * (φ.size + ψ.size) + 5 := by
      simp only [size] at h2
      omega
    nlinarith
  refine ((Finset.card_union_le _ _).trans (Nat.add_le_add (h3.trans h6)
    (Finset.card_image_le.trans card_commonS_le))).trans (sig_le _)

theorem size_propSep_setupOf_le (G G' : Finset (Fml τ ℕ)) :
    (setupOf φ ψ G G').propSep.size ≤ PSB (φ.size + ψ.size + 4) :=
  Setup.size_propSep_le_PSB (by omega) (w_setupOf_pos G G')
    ((aS_setupOf_le G G').trans (by omega))
    (by rw [setupOf_S0]; exact card_commonS_le.trans (by omega))
    (card_σL_le G G') (card_σR_le G G')

theorem qr_propSep_setupOf_le (G G' : Finset (Fml τ ℕ)) :
    (setupOf φ ψ G G').propSep.qr ≤
      NB (φ.size + ψ.size + 4) * (φ.size + ψ.size + 4 + 1) + 1 :=
  Setup.qr_propSep_le_NB ((aS_setupOf_le G G').trans (by omega)) (card_σL_le G G')
    (card_σR_le G G')

end Params

/-! ### The bounds -/

section Bounds

variable {φ ψ : Fml τ ℕ}

theorem interp_eq_some {θ : Fml τ ℕ} (h : interp φ ψ = some θ) : θ = interpF φ ψ := by
  unfold interp at h
  by_cases hp : ∃ G ∈ runs φ, ∃ G' ∈ runs (neg ψ), (setupOf φ ψ G G').Passes
  · rw [if_pos hp] at h
    exact absurd h (by simp)
  · rw [if_neg hp] at h
    exact (Option.some.inj h).symm

theorem size_interpF_le (B : ℕ) (h : ∀ G G', (setupOf φ ψ G G').propSep.size ≤ B) :
    (interpF φ ψ).size ≤ (runs φ).card * ((runs (neg ψ)).card * (B + 1) + 9 + 4) + 10 := by
  unfold interpF
  refine (size_disjS_le 0 _ ((runs (neg ψ)).card * (B + 1) + 9) fun χ hχ => ?_).trans ?_
  · obtain ⟨G, -, rfl⟩ := List.mem_map.1 hχ
    refine (size_conjS_le 0 _ B fun χ hχ => ?_).trans ?_
    · obtain ⟨G', -, rfl⟩ := List.mem_map.1 hχ
      exact h G G'
    · rw [List.length_map, Finset.length_toList]
  · rw [List.length_map, Finset.length_toList]

theorem qr_interpF_le (B : ℕ) (hB : 1 ≤ B) (h : ∀ G G', (setupOf φ ψ G G').propSep.qr ≤ B) :
    (interpF φ ψ).qr ≤ B := by
  unfold interpF
  refine qr_bigDisj_le _ _ _ (by rw [qr_botS]; exact hB) fun χ hχ => ?_
  obtain ⟨G, -, rfl⟩ := List.mem_map.1 hχ
  refine qr_bigConj_le _ _ _ (by rw [qr_topS]; exact hB) fun χ hχ => ?_
  obtain ⟨G', -, rfl⟩ := List.mem_map.1 hχ
  exact h G G'

theorem size_interpF_bound : (interpF φ ψ).size ≤ sizeB (φ.size + ψ.size) := by
  have h := size_interpF_le (φ := φ) (ψ := ψ) _ size_propSep_setupOf_le
  have h1 : (runs φ).card ≤ 2 ^ (φ.size + ψ.size) :=
    (card_runs_le φ).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (runs (neg ψ)).card ≤ 2 ^ (φ.size + ψ.size + 1) :=
    (card_runs_le (neg ψ)).trans (Nat.pow_le_pow_right (by omega) (by simp only [size]; omega))
  refine h.trans ?_
  unfold sizeB
  have h3 := Nat.mul_le_mul_right (PSB (φ.size + ψ.size + 4) + 1) h2
  exact Nat.add_le_add_right (Nat.mul_le_mul h1 (by omega)) 10

theorem qr_interpF_bound : (interpF φ ψ).qr ≤ 2 ^ (33 * (φ.size + ψ.size + 4) ^ 2) := by
  refine qr_interpF_le _ Nat.one_le_two_pow fun G G' => (qr_propSep_setupOf_le G G').trans ?_
  obtain ⟨m, hm⟩ : ∃ m, m = φ.size + ψ.size + 4 := ⟨_, rfl⟩
  rw [← hm]
  have hm4 : 4 ≤ m := by omega
  have hmm : m + 2 ≤ m ^ 2 := by nlinarith
  have e1 : NB m = 2 ^ (32 * m ^ 2) := by
    unfold NB sigB
    rw [← pow_add]
    congr 1
    ring
  have e2 : 2 ^ (33 * m ^ 2) = 2 ^ (32 * m ^ 2) * 2 ^ (m ^ 2) := by
    rw [← pow_add]
    congr 1
    ring
  have h1 : m + 2 ≤ 2 ^ (m ^ 2) :=
    (lt_two_pow' (m + 2)).le.trans (two_pow_le_two_pow hmm)
  have h2 : 1 ≤ 2 ^ (32 * m ^ 2) := Nat.one_le_two_pow
  rw [e1, e2]
  calc 2 ^ (32 * m ^ 2) * (m + 1) + 1 ≤ 2 ^ (32 * m ^ 2) * (m + 1) + 2 ^ (32 * m ^ 2) := by
        omega
    _ = 2 ^ (32 * m ^ 2) * (m + 2) := by ring
    _ ≤ 2 ^ (32 * m ^ 2) * 2 ^ (m ^ 2) := Nat.mul_le_mul_left _ h1

/-- **005, Theorem `int:thm:ordinaryupper`** (the size bound): an interpolant returned by the
procedure `interp` has size at most `2 ^ 2 ^ (35 (|φ| + |ψ| + 4)²)`. -/
theorem ordinaryupper {θ : Fml τ ℕ} (h : interp φ ψ = some θ) :
    θ.size ≤ 2 ^ 2 ^ (35 * (φ.size + ψ.size + 4) ^ 2) := by
  rw [interp_eq_some h]
  exact size_interpF_bound.trans (sizeB_le _)

/-- **005, Corollary `int:cor:rank`**: an interpolant returned by the procedure `interp` has
quantifier rank at most `2 ^ (33 (|φ| + |ψ| + 4)²)`. -/
theorem rank {θ : Fml τ ℕ} (h : interp φ ψ = some θ) :
    θ.qr ≤ 2 ^ (33 * (φ.size + ψ.size + 4) ^ 2) := by
  rw [interp_eq_some h]
  exact qr_interpF_bound

variable (hτ : ∀ R, 0 < τ.arity R) (hφ : φ.IsUGF1) (hφs : φ.IsSentence) (hψ : ψ.IsUGF1)
  (hψs : ψ.IsSentence)

include hτ hφ hφs hψ hψs

/-- **005, Theorem `int:thm:ordinaryupper` and Corollary `int:cor:rank`** together with
Theorem `int:thm:cip`: if `φ ⊨ ψ`, the procedure returns a UGF₁ interpolant of size at most
`2 ^ 2 ^ (35 (n + 4)²)` and quantifier rank at most `2 ^ (33 (n + 4)²)`, where
`n = |φ| + |ψ|`. -/
theorem ordinaryupper_interpolant (h : Entails.{u} φ ψ) :
    ∃ θ, interp φ ψ = some θ ∧ θ.IsUGF1 ∧ θ.IsSentence ∧ θ.syms ⊆ φ.syms ∩ ψ.syms ∧
      Entails.{u} φ θ ∧ Entails.{u} θ ψ ∧
      θ.size ≤ 2 ^ 2 ^ (35 * (φ.size + ψ.size + 4) ^ 2) ∧
      θ.qr ≤ 2 ^ (33 * (φ.size + ψ.size + 4) ^ 2) := by
  obtain ⟨h1, h2⟩ := cip.{u} hτ hφ hφs hψ hψs
  obtain ⟨θ, hθ⟩ := Option.isSome_iff_exists.1 (h1.2 h)
  obtain ⟨a1, a2, a3, a4, a5⟩ := h2 θ hθ
  exact ⟨θ, hθ, a1, a2, a3, a4, a5, ordinaryupper hθ, rank hθ⟩

end Bounds

end UGF

end Dissertation
