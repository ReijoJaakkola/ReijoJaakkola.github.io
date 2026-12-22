import OpenProblems.AlgUpper.Complete

/-!
# 001, upper bound: the size bound in closed form

The constants of Section `alg:sec:quant` in closed form: with `s = s₀(d)` and `W = s⁵`,
`e_k ≤ 2^{W^{k+1}}` (`ee_le`) and `Sz d k x ≤ x^{2^{(W^{k+2}+1)(k+1)}}` for `x ≥ max(2, d)`
(`Sz_le`). For `d = 2^{1+4P}` this gives the fourfold exponential bound
`Sz d k s₀(d) ≤ 2^2^2^2^(12 + 8P + k)` (`Sz_tower`).
-/

noncomputable section

namespace OpenProblems

namespace AlgUpper

theorem key_W (d : ℕ) : (s0 d + 3) * (13 + 3 * LL d + 3 * d) ≤ s0 d ^ 5 := by
  have hs := sixteen_le_s0 d
  have hd := d_le_s0 d
  have hLL : LL d ≤ s0 d + s0 d ^ 3 := by
    unfold LL
    have h1 : s0 d ^ 2 * d ≤ s0 d ^ 2 * s0 d := Nat.mul_le_mul_left _ hd
    have e : s0 d ^ 2 * s0 d = s0 d ^ 3 := by ring
    omega
  have h1 : s0 d + 3 ≤ 2 * s0 d := by omega
  have h2 : 13 + 3 * LL d + 3 * d ≤ 4 * s0 d ^ 3 := by
    have h3 : 16 * 16 * s0 d ≤ s0 d * s0 d * s0 d :=
      Nat.mul_le_mul_right (s0 d) (Nat.mul_le_mul hs hs)
    have e : s0 d ^ 3 = s0 d * s0 d * s0 d := by ring
    omega
  calc (s0 d + 3) * (13 + 3 * LL d + 3 * d) ≤ (2 * s0 d) * (4 * s0 d ^ 3) := Nat.mul_le_mul h1 h2
    _ = 8 * s0 d ^ 4 := by ring
    _ ≤ s0 d * s0 d ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = s0 d ^ 5 := by ring

theorem one_le_W (d : ℕ) : 2 ≤ s0 d ^ 5 := by
  have hs := sixteen_le_s0 d
  calc 2 ≤ s0 d := by omega
    _ ≤ s0 d ^ 5 := Nat.le_self_pow (by norm_num) _

/-- `e_k ≤ 2^{W^{k+1}}` with `W = s₀⁵`. -/
theorem ee_le (d : ℕ) : ∀ k, ee d k ≤ 2 ^ ((s0 d ^ 5) ^ (k + 1))
  | 0 => by
    show 2 ≤ 2 ^ ((s0 d ^ 5) ^ (0 + 1))
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ((s0 d ^ 5) ^ (0 + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ (by have := one_le_W d; omega))
  | k + 1 => by
    have ih := ee_le d k
    have hW := one_le_W d
    have hE : 1 ≤ (s0 d ^ 5) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have hb : 100 * DD d * (4 * ee d k) ^ (d + 1) ≤
        2 ^ (7 + 3 * (LL d + 1) + ((s0 d ^ 5) ^ (k + 1) + 2) * (d + 1)) := by
      have h2 : DD d = 2 ^ (3 * (LL d + 1)) := by
        unfold DD
        rw [pow_mul]
        norm_num
      have h3 : 4 * ee d k ≤ 2 ^ ((s0 d ^ 5) ^ (k + 1) + 2) := by
        rw [pow_add]
        calc 4 * ee d k ≤ 4 * 2 ^ ((s0 d ^ 5) ^ (k + 1)) := Nat.mul_le_mul_left 4 ih
          _ = 2 ^ ((s0 d ^ 5) ^ (k + 1)) * 2 ^ 2 := by ring
      have h4 : (4 * ee d k) ^ (d + 1) ≤ 2 ^ (((s0 d ^ 5) ^ (k + 1) + 2) * (d + 1)) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left h3 _
      calc 100 * DD d * (4 * ee d k) ^ (d + 1)
          ≤ 2 ^ 7 * 2 ^ (3 * (LL d + 1)) * 2 ^ (((s0 d ^ 5) ^ (k + 1) + 2) * (d + 1)) := by
            rw [h2]
            exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) h4
        _ = 2 ^ (7 + 3 * (LL d + 1) + ((s0 d ^ 5) ^ (k + 1) + 2) * (d + 1)) := by
            rw [← pow_add, ← pow_add]
    show (100 * DD d * (4 * ee d k) ^ (d + 1)) ^ (s0 d + 3) ≤ 2 ^ ((s0 d ^ 5) ^ (k + 1 + 1))
    calc (100 * DD d * (4 * ee d k) ^ (d + 1)) ^ (s0 d + 3)
        ≤ (2 ^ (7 + 3 * (LL d + 1) + ((s0 d ^ 5) ^ (k + 1) + 2) * (d + 1))) ^ (s0 d + 3) :=
          Nat.pow_le_pow_left hb _
      _ = 2 ^ ((7 + 3 * (LL d + 1) + ((s0 d ^ 5) ^ (k + 1) + 2) * (d + 1)) * (s0 d + 3)) := by
          rw [← pow_mul]
      _ ≤ 2 ^ ((s0 d ^ 5) ^ (k + 1 + 1)) := by
          apply Nat.pow_le_pow_right (by norm_num)
          have hk := key_W d
          have e1 : (s0 d ^ 5) ^ (k + 1 + 1) = s0 d ^ 5 * (s0 d ^ 5) ^ (k + 1) := by ring
          rw [e1]
          have h5 : 7 + 3 * (LL d + 1) + ((s0 d ^ 5) ^ (k + 1) + 2) * (d + 1) ≤
              (13 + 3 * LL d + 3 * d) * (s0 d ^ 5) ^ (k + 1) := by
            have m1 := Nat.mul_le_mul_left (LL d) hE
            have m2 := Nat.mul_le_mul_left d hE
            nlinarith
          calc (7 + 3 * (LL d + 1) + ((s0 d ^ 5) ^ (k + 1) + 2) * (d + 1)) * (s0 d + 3)
              ≤ (13 + 3 * LL d + 3 * d) * (s0 d ^ 5) ^ (k + 1) * (s0 d + 3) :=
                Nat.mul_le_mul_right _ h5
            _ = (s0 d + 3) * (13 + 3 * LL d + 3 * d) * (s0 d ^ 5) ^ (k + 1) := by ring
            _ ≤ s0 d ^ 5 * (s0 d ^ 5) ^ (k + 1) := Nat.mul_le_mul_right _ hk

theorem one_add_pow_le {x m : ℕ} (hx : 2 ≤ x) : 1 + x ^ m ≤ x ^ (m + 1) := by
  rw [pow_succ]
  have : 1 ≤ x ^ m := Nat.one_le_pow _ _ (by omega)
  nlinarith

/-- **The size bound in closed form**: `Sz d k x ≤ x^{2^{(W^{k+2}+1)(k+1)}}`, `W = s₀⁵`. -/
theorem Sz_le (d : ℕ) (hd1 : 1 ≤ d) : ∀ k x, 2 ≤ x → d ≤ x →
    Sz d k x ≤ x ^ 2 ^ (((s0 d ^ 5) ^ (k + 2) + 1) * (k + 1))
  | 0, x, hx, _ => by
    show x ^ ee d 1 ≤ _
    apply Nat.pow_le_pow_right (by omega)
    calc ee d 1 ≤ 2 ^ ((s0 d ^ 5) ^ (1 + 1)) := ee_le d 1
      _ ≤ 2 ^ (((s0 d ^ 5) ^ (0 + 2) + 1) * (0 + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by simp)
  | k + 1, x, hx, hdx => by
    have hW := one_le_W d
    have he_le : ee d (k + 2) ≤ 2 ^ ((s0 d ^ 5) ^ (k + 3)) := ee_le d (k + 2)
    have he1 : 1 ≤ ee d (k + 2) := one_le_ee d (k + 2)
    have hxe : x ≤ x ^ ee d (k + 2) := Nat.le_self_pow (by omega) x
    have hy2 : 2 ≤ d * x ^ ee d (k + 2) :=
      le_trans hx (hxe.trans (Nat.le_mul_of_pos_left _ hd1))
    have hdy : d ≤ d * x ^ ee d (k + 2) := Nat.le_mul_of_pos_right _ (by omega)
    have ih := Sz_le d hd1 k (d * x ^ ee d (k + 2)) hy2 hdy
    set Tk := 2 ^ (((s0 d ^ 5) ^ (k + 2) + 1) * (k + 1)) with hTk
    set e := ee d (k + 2) with he
    have hyx : d * x ^ e ≤ x ^ (e + 1) := by
      rw [pow_succ]
      calc d * x ^ e ≤ x * x ^ e := Nat.mul_le_mul_right _ hdx
        _ = x ^ e * x := by ring
    have h1 : Sz d k (d * x ^ e) ≤ x ^ ((e + 1) * Tk) :=
      ih.trans (by rw [pow_mul]; exact Nat.pow_le_pow_left hyx _)
    have h2 : 1 + Sz d k (d * x ^ e) ≤ x ^ ((e + 1) * Tk + 1) :=
      (Nat.add_le_add_left h1 1).trans (one_add_pow_le hx)
    show x ^ e * (1 + Sz d k (d * x ^ e)) ≤ _
    calc x ^ e * (1 + Sz d k (d * x ^ e)) ≤ x ^ e * x ^ ((e + 1) * Tk + 1) :=
          Nat.mul_le_mul_left _ h2
      _ = x ^ (e + ((e + 1) * Tk + 1)) := by rw [← pow_add]
      _ ≤ x ^ 2 ^ (((s0 d ^ 5) ^ (k + 1 + 2) + 1) * (k + 1 + 1)) := by
          apply Nat.pow_le_pow_right (by omega)
          have hA : 1 ≤ (s0 d ^ 5) ^ (k + 3) := Nat.one_le_pow _ _ (by omega)
          have c1 : e + 2 ≤ 2 ^ ((s0 d ^ 5) ^ (k + 3) + 1) := by
            have : 2 ≤ 2 ^ ((s0 d ^ 5) ^ (k + 3)) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ ((s0 d ^ 5) ^ (k + 3)) := Nat.pow_le_pow_right (by norm_num) hA
            rw [pow_succ]
            omega
          have c2 : Tk + 1 ≤ 2 ^ (((s0 d ^ 5) ^ (k + 3) + 1) * (k + 1)) := by
            have hlt : (s0 d ^ 5) ^ (k + 2) < (s0 d ^ 5) ^ (k + 3) :=
              Nat.pow_lt_pow_right (by omega) (by omega)
            have hle : ((s0 d ^ 5) ^ (k + 2) + 1) * (k + 1) + 1 ≤
                ((s0 d ^ 5) ^ (k + 3) + 1) * (k + 1) := by nlinarith
            have h2T : Tk * 2 ≤ 2 ^ (((s0 d ^ 5) ^ (k + 3) + 1) * (k + 1)) := by
              rw [hTk, ← pow_succ]
              exact Nat.pow_le_pow_right (by norm_num) hle
            have : 1 ≤ Tk := Nat.one_le_two_pow
            omega
          have c3 : e + ((e + 1) * Tk + 1) ≤ (e + 2) * (Tk + 1) := by nlinarith
          calc e + ((e + 1) * Tk + 1) ≤ (e + 2) * (Tk + 1) := c3
            _ ≤ 2 ^ ((s0 d ^ 5) ^ (k + 3) + 1) * 2 ^ (((s0 d ^ 5) ^ (k + 3) + 1) * (k + 1)) :=
                Nat.mul_le_mul c1 c2
            _ = 2 ^ (((s0 d ^ 5) ^ (k + 1 + 2) + 1) * (k + 1 + 1)) := by
                rw [← pow_add]
                congr 1
                ring

/-- The bound at the starting value `x = s₀(d)`. -/
theorem Sz_s0_le (d k : ℕ) (hd1 : 1 ≤ d) :
    Sz d k (s0 d) ≤ 2 ^ 2 ^ 2 ^ (40 * (d + 1) ^ 2 * (k + 2) + 1) := by
  have hs := sixteen_le_s0 d
  have h0 := Sz_le d hd1 k (s0 d) (by omega) (d_le_s0 d)
  obtain ⟨a, ha⟩ : ∃ a, a = 20 * (d + 1) ^ 2 * (k + 2) := ⟨_, rfl⟩
  -- `W^{k+2} = 2^a`
  have hW : (s0 d ^ 5) ^ (k + 2) = 2 ^ a := by
    rw [ha]
    unfold s0
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have hak : k + 1 ≤ a := by
    have : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [ha]
    nlinarith
  have hexp : ((s0 d ^ 5) ^ (k + 2) + 1) * (k + 1) ≤ 2 ^ (2 * a) := by
    rw [hW]
    have h1 : 2 ^ a + 1 ≤ 2 ^ (a + 1) := by
      rw [pow_succ]
      have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      omega
    have h2 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    calc (2 ^ a + 1) * (k + 1) ≤ 2 ^ (a + 1) * 2 ^ k := Nat.mul_le_mul h1 h2
      _ = 2 ^ (a + 1 + k) := by rw [← pow_add]
      _ ≤ 2 ^ (2 * a) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 4 * (d + 1) ^ 2 ≤ 2 ^ a := by
    have : 4 * (d + 1) ^ 2 ≤ a := by
      rw [ha]
      nlinarith
    exact this.trans Nat.lt_two_pow_self.le
  have hs0 : s0 d = 2 ^ (4 * (d + 1) ^ 2) := rfl
  have e : 40 * (d + 1) ^ 2 * (k + 2) + 1 = 2 * a + 1 := by rw [ha]; ring
  rw [e]
  calc Sz d k (s0 d) ≤ s0 d ^ 2 ^ (((s0 d ^ 5) ^ (k + 2) + 1) * (k + 1)) := h0
    _ ≤ s0 d ^ 2 ^ 2 ^ (2 * a) :=
        Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) hexp)
    _ = 2 ^ (4 * (d + 1) ^ 2 * 2 ^ 2 ^ (2 * a)) := by rw [hs0, ← pow_mul]
    _ ≤ 2 ^ (2 ^ a * 2 ^ 2 ^ (2 * a)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ h4)
    _ = 2 ^ 2 ^ (a + 2 ^ (2 * a)) := by rw [← pow_add]
    _ ≤ 2 ^ 2 ^ 2 ^ (2 * a + 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        apply Nat.pow_le_pow_right (by norm_num)
        have : a ≤ 2 ^ (2 * a) := le_trans (Nat.lt_two_pow_self.le)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [pow_succ]
        omega

/-- **The fourfold exponential bound** for `d = 2^{1+4P}`:
`Sz d k s₀(d) ≤ 2^2^2^2^(12 + 8P + k)`. -/
theorem Sz_tower (P k : ℕ) :
    Sz (2 ^ (1 + 4 * P)) k (s0 (2 ^ (1 + 4 * P))) ≤ 2 ^ 2 ^ 2 ^ 2 ^ (12 + 8 * P + k) := by
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ (1 + 4 * P) := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by rw [hD]; exact Nat.one_le_two_pow
  rw [← hD]
  refine (Sz_s0_le D k hD1).trans ?_
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.pow_le_pow_right (by norm_num)
  have hd2 : (D + 1) ^ 2 ≤ 2 ^ (4 + 8 * P) := by
    have : D + 1 ≤ 2 * D := by omega
    calc (D + 1) ^ 2 ≤ (2 * D) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 2 ^ (4 + 8 * P) := by rw [hD]; ring
  have hk2 : k + 2 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self
  have h5 : 40 * (D + 1) ^ 2 * (k + 2) ≤ 40 * 2 ^ (4 + 8 * P) * 2 ^ (k + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 40 hd2) hk2
  have h6 : 1 ≤ 2 ^ (4 + 8 * P) * 2 ^ (k + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e1 : 2 ^ (12 + 8 * P + k) = 128 * (2 ^ (4 + 8 * P) * 2 ^ (k + 1)) := by ring
  have e2 : 40 * 2 ^ (4 + 8 * P) * 2 ^ (k + 1) = 40 * (2 ^ (4 + 8 * P) * 2 ^ (k + 1)) := by ring
  omega

end AlgUpper

end OpenProblems