import CQC.Lemma4

/-!
# Validity on an infinite computation (Section 6)

We assume abstract properties of the rows of a nonhalting computation (these are proved for
Turing machines in `CQC.Machine`): the initial row is `[a*]`, row `n` has length
`2 ⌊n/16⌋ + 1`, every position of a successor row is produced by a rule occurring in the
previous row (property 2 of Section 3), and every row has a live symbol.  From these and the
extension property we derive inequality (4).
-/

open Finset

namespace CQC
open Obs Idx

variable {Sym : Type} [DecidableEq Sym] [Fintype Sym]

/-- `u` occurs in `w` at position `k`. -/
def Occurs (u w : List Sym) (k : ℕ) : Prop :=
  ∀ r (hr : r < u.length), ∃ hk : k + r < w.length, w[k + r] = u[r]

/-- Properties of the rows of a nonhalting computation used in Section 6. -/
structure NonhaltRows (S : RuleSystem Sym) (w : ℕ → List Sym) : Prop where
  init : w 0 = [S.init]
  len : ∀ n, (w n).length = 2 * (n / 16) + 1
  cover : ∀ n y, y < (w (n + 1)).length →
    ∃ ρ ∈ S.rules, ∃ k, Occurs ρ.1 (w n) k ∧ k + ρ.2.1 = y ∧ (w (n + 1))[y]? = some ρ.2.2
  live : ∀ n, ∃ k, ∃ hk : k < (w n).length, S.live (w n)[k] = true
  small : ∀ ρ ∈ S.rules, 1 ≤ ρ.1.length ∧ ρ.1.length ≤ 3 ∧ ρ.2.1 ≤ 2

/-! ### Lists III and IV as predicates -/

/-- The list III bounds. -/
structure ListIII (h : Finset (Obs Sym) → ℝ) (δ0 : ℝ) : Prop where
  W1 : ∀ i, H h {W i} (Gset i) ≤ δ0
  W2 : ∀ i, MI h {W i} (Yset i) ∅ ≤ δ0
  W3 : ∀ i, MI h (Lset i) (Gset i) ∅ ≤ δ0
  W4 : ∀ i, H h {W (bar i)} ({W i} ∪ Lset i) ≤ δ0

/-- The list IV bounds. -/
structure ListIV (S : RuleSystem Sym) (h : Finset (Obs Sym) → ℝ) (δ0 : ℝ) : Prop where
  rule : ∀ i, ∀ ρ ∈ S.rules, ruleTerm h i ρ ≤ δ0
  live : ∀ i a, S.live a = true → liveTerm h i a ≤ δ0

theorem listIII_of_delta (S : RuleSystem Sym) {h : Finset (Obs Sym) → ℝ} (hp : IsPoly h) :
    ListIII h (delta S h) :=
  ⟨fun i => val_le_delta S hp (Code.W1 i), fun i => val_le_delta S hp (Code.W2 i),
    fun i => val_le_delta S hp (Code.W3 i), fun i => val_le_delta S hp (Code.W4 i)⟩

theorem listIV_of_delta (S : RuleSystem Sym) {h : Finset (Obs Sym) → ℝ} (hp : IsPoly h) :
    ListIV S h (delta S h) :=
  ⟨fun _ _ hρ => ruleTerm_le_delta S hp hρ, fun _ _ ha => liveTerm_le_delta S hp ha⟩

/-! ### Membership lemmas -/

theorem mem_Bu {i : Idx} {u : List Sym} {k : ℕ} {x : Obs Sym} (hx : x ∈ Bu i u k) :
    ∃ r, ∃ hr : r < u.length, x = D (pl i) u[r] (k + r) ∨ x = D (mi i) u[r] (k + r) := by
  induction u generalizing k with
  | nil => simp [Bu] at hx
  | cons a u ih =>
    simp only [Bu, Bset, mem_union, mem_singleton] at hx
    rcases hx with (hx | hx) | hx
    · exact ⟨0, by simp, Or.inl (by simpa using hx)⟩
    · exact ⟨0, by simp, Or.inr (by simpa using hx)⟩
    · obtain ⟨r, hr, h1⟩ := ih hx
      refine ⟨r + 1, by simpa using hr, ?_⟩
      have e : k + 1 + r = k + (r + 1) := by omega
      simpa [e] using h1

theorem D_pl_mem_Bu {i : Idx} {u : List Sym} {k r : ℕ} (hr : r < u.length) :
    D (pl i) u[r] (k + r) ∈ Bu i u k ∧ D (mi i) u[r] (k + r) ∈ Bu i u k := by
  induction u generalizing k r with
  | nil => simp at hr
  | cons a u ih =>
    cases r with
    | zero => simp [Bu, Bset]
    | succ r =>
      have hr' : r < u.length := by simpa using hr
      have e : k + (r + 1) = k + 1 + r := by omega
      obtain ⟨h1, h2⟩ := ih (k := k + 1) hr'
      simp only [Bu, List.getElem_cons_succ, e]
      exact ⟨mem_union_right _ h1, mem_union_right _ h2⟩

theorem D_mem_Dl {j : Idx} {w : List Sym} {s r : ℕ} (hr : r < w.length) :
    D j w[r] (s + r) ∈ Dl j w s := by
  induction w generalizing s r with
  | nil => simp at hr
  | cons a w ih =>
    cases r with
    | zero => simp [Dl]
    | succ r =>
      have hr' : r < w.length := by simpa using hr
      have e : s + (r + 1) = s + 1 + r := by omega
      simp only [Dl, List.getElem_cons_succ, e]
      exact mem_union_right _ (ih hr')

theorem mem_Dl {j : Idx} {w : List Sym} {s : ℕ} {x : Obs Sym} (hx : x ∈ Dl j w s) :
    ∃ r, ∃ hr : r < w.length, x = D j w[r] (s + r) := by
  induction w generalizing s with
  | nil => simp [Dl] at hx
  | cons a w ih =>
    simp only [Dl, mem_union, mem_singleton] at hx
    rcases hx with hx | hx
    · exact ⟨0, by simp, by simpa using hx⟩
    · obtain ⟨r, hr, h1⟩ := ih hx
      refine ⟨r + 1, by simpa using hr, ?_⟩
      have e : s + 1 + r = s + (r + 1) := by omega
      simpa [e] using h1

theorem Bu_subset {i : Idx} {u w : List Sym} {k : ℕ} (hocc : Occurs u w k) :
    Bu i u k ⊆ Dl (pl i) w 0 ∪ Dl (mi i) w 0 := by
  intro x hx
  obtain ⟨r, hr, hx⟩ := mem_Bu hx
  obtain ⟨hk, hw⟩ := hocc r hr
  have m1 := D_mem_Dl (j := pl i) (s := 0) hk
  have m2 := D_mem_Dl (j := mi i) (s := 0) hk
  rw [hw, zero_add] at m1 m2
  rcases hx with rfl | rfl
  · exact mem_union_left _ m1
  · exact mem_union_right _ m2

theorem Bset_subset {i : Idx} {w : List Sym} {k : ℕ} (hk : k < w.length) :
    Bset i w[k] k ⊆ Dl (pl i) w 0 ∪ Dl (mi i) w 0 := by
  have m1 := D_mem_Dl (j := pl i) (s := 0) hk
  have m2 := D_mem_Dl (j := mi i) (s := 0) hk
  rw [zero_add] at m1 m2
  intro x hx
  simp only [Bset, mem_union, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact mem_union_left _ m1
  · exact mem_union_right _ m2

/-! ### Sums over words -/

section Sums

variable {h : Finset (Obs Sym) → ℝ}

namespace IsPoly

variable (hp : IsPoly h)
include hp

theorem H_Bu_le (i : Idx) (u : List Sym) (k : ℕ) (T : Finset (Obs Sym)) (c : ℝ)
    (hc : ∀ r (hr : r < u.length),
      H h {D (pl i) u[r] (k + r)} T ≤ c ∧ H h {D (mi i) u[r] (k + r)} T ≤ c) :
    H h (Bu i u k) T ≤ 2 * u.length * c := by
  induction u generalizing k with
  | nil => simp [Bu, H_empty_left]
  | cons a u ih =>
    have h0 := hc 0 (by simp)
    simp only [List.getElem_cons_zero, add_zero] at h0
    have ih' := ih (k + 1) (fun r hr => by
      have := hc (r + 1) (by simpa using hr)
      simp only [List.getElem_cons_succ] at this
      have e : k + (r + 1) = k + 1 + r := by omega
      rwa [e] at this)
    have u1 := hp.H_union_le (Bset i a k) (Bu i u (k + 1)) T
    have u2 := hp.H_union_le {D (pl i) a k} {D (mi i) a k} T
    simp only [Bu, List.length_cons, Bset] at u1 u2 ⊢
    push_cast
    linarith [h0.1, h0.2]

theorem H_Dl_le (j : Idx) (w : List Sym) (s : ℕ) (T : Finset (Obs Sym)) (c : ℝ)
    (hc : ∀ r (hr : r < w.length), H h {D j w[r] (s + r)} T ≤ c) :
    H h (Dl j w s) T ≤ w.length * c := by
  induction w generalizing s with
  | nil => simp [Dl, H_empty_left]
  | cons a w ih =>
    have h0 := hc 0 (by simp)
    simp only [List.getElem_cons_zero, add_zero] at h0
    have ih' := ih (s + 1) (fun r hr => by
      have := hc (r + 1) (by simpa using hr)
      simp only [List.getElem_cons_succ] at this
      have e : s + (r + 1) = s + 1 + r := by omega
      rwa [e] at this)
    have u1 := hp.H_union_le {D j a s} (Dl j w (s + 1)) T
    simp only [Dl, List.length_cons] at u1 ⊢
    push_cast
    linarith

end IsPoly

end Sums

/-! ### Propagation of list IV, inequalities (9) and (10) -/

theorem pow_le_pow_100 {a b : ℕ} (hab : a ≤ b) : (100 : ℝ) ^ a ≤ 100 ^ b :=
  pow_le_pow_right₀ (by norm_num) hab

section Propagate

variable (S : RuleSystem Sym) {h : Finset (Obs Sym) → ℝ} (hp : IsPoly h) {δ0 : ℝ}
  (hδ0 : 0 ≤ δ0) (hI : ListI h δ0) (hIII : ListIII h δ0) (hIV : ListIV S h δ0)
  (hsmall : ∀ ρ ∈ S.rules, 1 ≤ ρ.1.length ∧ ρ.1.length ≤ 3 ∧ ρ.2.1 ≤ 2)
  {Npos : ℕ} (hb : L4Bounds h δ0 Npos)
include hp hδ0 hI hIII hIV hsmall hb

/-- Inequalities (9) and (10). -/
theorem propagate : ∀ k, k + 2 ≤ Npos →
    (∀ i, ∀ ρ ∈ S.rules,
      H h {D i ρ.2.2 (k + ρ.2.1)} ({W i} ∪ Bu i ρ.1 k) ≤ 20 * 100 ^ (k + 2) * δ0) ∧
    (∀ i a, S.live a = true →
      H h (Yset i) ({W i} ∪ {X i} ∪ Bset i a k) ≤ 20 * 100 ^ (k + 2) * δ0) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h1 : δ0 ≤ 20 * 100 ^ (0 + 2) * δ0 := by norm_num; linarith
    refine ⟨fun i ρ hρ => ?_, fun i a ha => ?_⟩
    · have := hIV.rule i ρ hρ
      simp only [ruleTerm, zero_add] at this ⊢; linarith
    · have := hIV.live i a ha
      simp only [liveTerm] at this; linarith
  | succ k ih =>
    intro hk
    obtain ⟨ih9, ih10⟩ := ih (by omega)
    set g : ℝ := 100 ^ (k + 2) * δ0 with hg
    have hg0 : 0 ≤ g := by positivity
    have hδg : δ0 ≤ g := le_mul_of_one_le_left hδ0 (one_le_pow₀ (by norm_num))
    have hgoal : (20 : ℝ) * 100 ^ (k + 1 + 2) * δ0 = 2000 * g := by
      rw [hg, show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]; ring
    -- every bound at a position `≤ k + 3` is at most `100 g`
    have pb : ∀ s, s ≤ k + 3 → (100 : ℝ) ^ s * δ0 ≤ 100 * g := by
      intro s hs
      have := pow_le_pow_100 hs
      rw [hg, ← mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_right this hδ0
    have B1b : ∀ a s, s ≤ k + 3 → B1 h a s (100 * g) := by
      intro a s hs
      obtain ⟨h1, h2⟩ := (hb a).1 s (by omega)
      exact ⟨fun i => le_trans (h1 i) (pb s hs), fun i j hij => le_trans (h2 i j hij) (pb s hs)⟩
    have B2b : ∀ a s, s ≤ k + 2 → B2 h a s (100 * g) := by
      intro a s hs i j hij
      obtain ⟨h1, h2⟩ := (hb a).2 s (by omega) i j hij
      exact ⟨le_trans h1 (pb (s + 1) (by omega)), le_trans h2 (pb (s + 1) (by omega))⟩
    refine ⟨fun i ρ hρ => ?_, fun i a ha => ?_⟩
    · -- inequality (9) at `k + 1`
      obtain ⟨u, b, a⟩ := ρ
      obtain ⟨hu1, hu3, hb2⟩ := hsmall _ hρ
      simp only at hu1 hu3 hb2 ⊢
      rw [show k + 1 + b = k + b + 1 by omega, hgoal]
      set A : Finset (Obs Sym) := {D i a (k + b + 1)}
      set C : Finset (Obs Sym) := {W i} ∪ Bu i u (k + 1)
      set L := Lset (Sym := Sym) i
      set G := Gset (Sym := Sym) i
      set P3 : Finset (Obs Sym) := {D (bar i) a (k + b)}
      have r1 := hp.H_remove A C L G
      have r2 := hp.H_chain3 A (C ∪ L) {W (bar i)} (Bu (bar i) u k) P3
      -- obtaining `W_ī`
      have w1 := hp.H_anti (A := {W (bar i)}) (B := {W i} ∪ L) (B' := C ∪ L) (by
        intro x hx; simp only [C, mem_union] at hx ⊢; tauto)
      have w2 := hIII.W4 i
      -- moving the inputs to the opposite indices
      have bu := hp.H_Bu_le (bar i) u k (C ∪ L ∪ {W (bar i)}) (100 * g) (fun r hr => by
        have hm := D_pl_mem_Bu (i := i) (k := k + 1) hr
        have e : k + 1 + r = k + r + 1 := by omega
        rw [e] at hm
        obtain ⟨-, q1⟩ := B2b u[r] (k + r) (by omega) (pl i) (bar (pl i)) (bar_ne _).symm
        obtain ⟨-, q2⟩ := B2b u[r] (k + r) (by omega) (mi i) (bar (mi i)) (bar_ne _).symm
        rw [bar_pl] at q1
        rw [bar_mi] at q2
        refine ⟨le_trans (hp.H_anti ?_) q1, le_trans (hp.H_anti ?_) q2⟩
        · intro x hx; simp only [mem_union, mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp [L, Lset, bar_pl]
          · simp [C, hm.1]
        · intro x hx; simp only [mem_union, mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp [L, Lset, bar_mi]
          · simp [C, hm.2])
      -- the induction hypothesis at `ī`
      have i1 := hp.H_anti (A := P3) (B := {W (bar i)} ∪ Bu (bar i) u k)
        (B' := C ∪ L ∪ {W (bar i)} ∪ Bu (bar i) u k) (by
          intro x hx; simp only [mem_union] at hx ⊢; tauto)
      have i2 := ih9 (bar i) (u, b, a) hρ
      -- transferring the result back
      have f1 := hp.H_anti (A := A) (B := {Z i (bar i)} ∪ P3)
        (B' := C ∪ L ∪ {W (bar i)} ∪ Bu (bar i) u k ∪ P3) (by
          intro x hx; simp only [mem_union, mem_singleton] at hx
          rcases hx with rfl | hx
          · simp [L, Lset]
          · simp [hx])
      have f2 := (B2b a (k + b) (by omega) i (bar i) (bar_ne i).symm).1
      -- removing `L_i`
      have m1 := hIII.W3 i
      have g1 := hp.H_union_le A C G
      have g2 := hp.H_union_le {W i} (Bu i u (k + 1)) G
      have g3 := hp.H_anti (A := A) (B := {X i}) (B' := G) (by simp [G, Gset])
      have g4 := (B1b a (k + b + 1) (by omega)).1 i
      have g5 := hIII.W1 i
      have g6 := hp.H_Bu_le i u (k + 1) G (100 * g) (fun r hr => by
        have q1 := (B1b u[r] (k + 1 + r) (by omega)).1 (pl i)
        have q2 := (B1b u[r] (k + 1 + r) (by omega)).1 (mi i)
        refine ⟨le_trans (hp.H_anti ?_) q1, le_trans (hp.H_anti ?_) q2⟩ <;>
          simp [G, Gset, Yset])
      have hlen : (u.length : ℝ) ≤ 3 := by exact_mod_cast hu3
      have hb' : (2 : ℝ) * u.length * (100 * g) ≤ 600 * g := by nlinarith
      have hb'' : (2 : ℝ) * u.length * (100 * g) ≤ 600 * g := hb'
      simp only [C] at r1 r2 w1 bu i1 f1 g1 g2 ⊢
      linarith
    · -- inequality (10) at `k + 1`
      rw [hgoal]
      set Y := Yset (Sym := Sym) i
      set C : Finset (Obs Sym) := {W i} ∪ {X i} ∪ Bset i a (k + 1)
      set L := Lset (Sym := Sym) i
      set G := Gset (Sym := Sym) i
      have r1 := hp.H_remove Y C L G
      have r2 := hp.H_chain4 Y (C ∪ L) {W (bar i)} {X (bar i)} (Bset (bar i) a k)
        (Yset (bar i))
      have w1 := hp.H_anti (A := {W (bar i)}) (B := {W i} ∪ L) (B' := C ∪ L) (by
        intro x hx; simp only [C, mem_union] at hx ⊢; tauto)
      have w2 := hIII.W4 i
      have x1 := hp.H_anti (A := {X (bar i)}) (B := {X i} ∪ {Z i (bar i)})
        (B' := C ∪ L ∪ {W (bar i)}) (by
          intro x hx; simp only [mem_union, mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp [C]
          · simp [L, Lset])
      have x2 := hI.XZ1 i (bar i) (bar_ne i).symm
      set T := C ∪ L ∪ {W (bar i)} ∪ {X (bar i)}
      have bb : H h (Bset (bar i) a k) T ≤ 2 * (100 * g) := by
        obtain ⟨-, q1⟩ := B2b a k (by omega) (pl i) (bar (pl i)) (bar_ne _).symm
        obtain ⟨-, q2⟩ := B2b a k (by omega) (mi i) (bar (mi i)) (bar_ne _).symm
        rw [bar_pl] at q1
        rw [bar_mi] at q2
        have u0 := hp.H_union_le {D (pl (bar i)) a k} {D (mi (bar i)) a k} T
        have s1 : H h {D (pl (bar i)) a k} T ≤ 100 * g := le_trans (hp.H_anti (by
            intro x hx; simp only [mem_union, mem_singleton] at hx
            rcases hx with rfl | rfl
            · simp [T, L, Lset, bar_pl]
            · simp [T, C, Bset])) q1
        have s2 : H h {D (mi (bar i)) a k} T ≤ 100 * g := le_trans (hp.H_anti (by
            intro x hx; simp only [mem_union, mem_singleton] at hx
            rcases hx with rfl | rfl
            · simp [T, L, Lset, bar_mi]
            · simp [T, C, Bset])) q2
        simp only [Bset]; linarith
      have i1 := hp.H_anti (A := Yset (bar i)) (B := {W (bar i)} ∪ {X (bar i)} ∪ Bset (bar i) a k)
        (B' := T ∪ Bset (bar i) a k) (by
          intro x hx; simp only [T, mem_union] at hx ⊢; tauto)
      have i2 := ih10 (bar i) a ha
      have y0 := hp.H_union_le {X (pl i)} {X (mi i)} (T ∪ Bset (bar i) a k ∪ Yset (bar i))
      have y1 := hp.H_anti (A := {X (pl i)}) (B := {X (bar (pl i))} ∪ {Z (pl i) (bar (pl i))})
        (B' := T ∪ Bset (bar i) a k ∪ Yset (bar i)) (by
          intro x hx; simp only [mem_union, mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp [Yset, bar_pl]
          · simp [T, L, Lset])
      have y2 := hp.H_anti (A := {X (mi i)}) (B := {X (bar (mi i))} ∪ {Z (mi i) (bar (mi i))})
        (B' := T ∪ Bset (bar i) a k ∪ Yset (bar i)) (by
          intro x hx; simp only [mem_union, mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp [Yset, bar_mi]
          · simp [T, L, Lset])
      have y3 := hI.XZ2 (pl i) (bar (pl i)) (bar_ne _).symm
      have y4 := hI.XZ2 (mi i) (bar (mi i)) (bar_ne _).symm
      have m1 := hIII.W3 i
      have g1 := hp.H_union_le Y C G
      have g0 : H h Y G = 0 := H_zero_of_subset (by simp [Y, G, Gset])
      have g2 := hp.H_union_le ({W i} ∪ {X i}) (Bset i a (k + 1)) G
      have g3 := hp.H_union_le {W i} {X i} G
      have g4 : H h {X i} G = 0 := H_zero_of_subset (by simp [G, Gset])
      have g5 := hIII.W1 i
      have g6 := hp.H_union_le {D (pl i) a (k + 1)} {D (mi i) a (k + 1)} G
      have g7 := hp.H_anti (A := {D (pl i) a (k + 1)}) (B := {X (pl i)}) (B' := G)
        (by simp [G, Gset, Yset])
      have g8 := hp.H_anti (A := {D (mi i) a (k + 1)}) (B := {X (mi i)}) (B' := G)
        (by simp [G, Gset, Yset])
      have g9 := (B1b a (k + 1) (by omega)).1 (pl i)
      have g10 := (B1b a (k + 1) (by omega)).1 (mi i)
      have hY : Y = {X (pl i)} ∪ {X (mi i)} := rfl
      have hB : Bset i a (k + 1) = {D (pl i) a (k + 1)} ∪ {D (mi i) a (k + 1)} := rfl
      have hB' : Bset (bar i) a k = {D (pl (bar i)) a k} ∪ {D (mi (bar i)) a k} := rfl
      rw [← hY] at y0
      rw [← hB] at g6
      simp only [C] at g1 g2 r1 r2 w1 ⊢
      linarith

end Propagate

/-! ### One step of growth, inequalities (11)–(13) -/

/-- `R_i(w) = H(X_i | D_i(w))`. -/
def Rw (h : Finset (Obs Sym) → ℝ) (i : Idx) (w : List Sym) : ℝ := H h {X i} (Dl i w 0)

/-- `R(w) = ∑_i R_i(w)`. -/
def Rsum (h : Finset (Obs Sym) → ℝ) (w : List Sym) : ℝ := ∑ i : Idx, Rw h i w

section Growth

variable (S : RuleSystem Sym) {h : Finset (Obs Sym) → ℝ} (hp : IsPoly h) {δ0 : ℝ}
  (hδ0 : 0 ≤ δ0) (hI : ListI h δ0) (hIII : ListIII h δ0) (hIV : ListIV S h δ0)
  (hsmall : ∀ ρ ∈ S.rules, 1 ≤ ρ.1.length ∧ ρ.1.length ≤ 3 ∧ ρ.2.1 ≤ 2)
  {Npos : ℕ} (hb : L4Bounds h δ0 Npos)
include hp hδ0 hI hIII hIV hsmall hb

theorem growth_index (w w' : List Sym) (t : ℕ) (hw : w.length = 2 * t + 1)
    (hw' : w'.length ≤ 2 * t + 3) (hpos : 2 * t + 2 ≤ Npos)
    (hcov : ∀ y, y < w'.length →
      ∃ ρ ∈ S.rules, ∃ k, Occurs ρ.1 w k ∧ k + ρ.2.1 = y ∧ w'[y]? = some ρ.2.2)
    (hlive : ∃ k, ∃ hk : k < w.length, S.live w[k] = true) (i : Idx) :
    Rw h (pl i) w + Rw h (mi i) w - 1000000 * (t + 1) * 100 ^ (2 * t) * δ0 ≤ Rw h i w' := by
  have hprop := propagate S hp hδ0 hI hIII hIV hsmall hb
  have hP1 : (1 : ℝ) ≤ 100 ^ (2 * t) := one_le_pow₀ (by norm_num)
  -- (11)
  have a1 := hp.H_ge_split (Yset i) {W i} (Dl (pl i) w 0 ∪ Dl (mi i) w 0)
  have a2 : H h (Yset i) {W i} = H h (Yset i) ∅ - MI h {W i} (Yset i) ∅ := by
    rw [MI_comm]; exact H_eq_sub_MI _ _
  have a3 : H h (Yset i) ∅ =
      H h {X (pl i)} ∅ + H h {X (mi i)} ∅ - MI h {X (pl i)} {X (mi i)} ∅ :=
    H_union_eq _ _
  have a4 := hI.XX (pl i) (mi i) (pl_ne_mi i)
  have a5 := hIII.W2 i
  have a6 := hp.H_union_le (Dl (pl i) w 0) (Dl (mi i) w 0) ∅
  have a7 := H_swap0 (h := h) (Dl (pl i) w 0) {X (pl i)}
  have a8 := H_swap0 (h := h) (Dl (mi i) w 0) {X (mi i)}
  have dl : ∀ j, H h (Dl j w 0) {X j} ≤ (2 * t + 1) * (100 ^ (2 * t) * δ0) := by
    intro j
    have := hp.H_Dl_le j w 0 {X j} (100 ^ (2 * t) * δ0) (fun r hr => by
      rw [zero_add]
      have q := ((hb w[r]).1 r (by omega)).1 j
      have : (100 : ℝ) ^ r ≤ 100 ^ (2 * t) := pow_le_pow_100 (by omega)
      exact le_trans q (mul_le_mul_of_nonneg_right this hδ0))
    rw [hw] at this; push_cast at this; exact this
  have a9 := dl (pl i)
  have a10 := dl (mi i)
  -- (12)
  have b1 := hp.H_le_via (Yset i) ({W i} ∪ (Dl (pl i) w 0 ∪ Dl (mi i) w 0)) (Dl i w' 0) {X i}
  have b2 := hp.H_Dl_le i w' 0 ({W i} ∪ (Dl (pl i) w 0 ∪ Dl (mi i) w 0))
    (20 * (10000 * 100 ^ (2 * t)) * δ0) (fun y hy => by
    obtain ⟨⟨u, b, a⟩, hρ, k, hocc, hky, hsym⟩ := hcov y hy
    obtain ⟨hu1, hu3, hb2⟩ := hsmall _ hρ
    simp only at hocc hky hsym hu1 hu3 hb2
    have hkw : k < w.length := by
      obtain ⟨hk, -⟩ := hocc 0 (by omega); omega
    have ha : w'[y] = a := by
      rw [List.getElem?_eq_getElem hy] at hsym; exact Option.some_injective _ hsym
    rw [zero_add, ha, ← hky]
    have q := (hprop k (by omega)).1 i (u, b, a) hρ
    simp only at q
    refine le_trans (hp.H_anti ?_) (le_trans q ?_)
    · intro x hx; simp only [mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (mem_union.mp (Bu_subset hocc hx))
    · have : (100 : ℝ) ^ (k + 2) ≤ 10000 * 100 ^ (2 * t) := by
        rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, ← pow_add]
        exact pow_le_pow_100 (by omega)
      nlinarith)
  obtain ⟨k, hk, hlk⟩ := hlive
  have b3 := hp.H_anti (A := Yset i) (B := {W i} ∪ {X i} ∪ Bset i w[k] k)
    (B' := {W i} ∪ (Dl (pl i) w 0 ∪ Dl (mi i) w 0) ∪ {X i}) (by
      intro x hx; simp only [mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inr hx
      · exact Or.inl (Or.inr (mem_union.mp (Bset_subset hk hx))))
  have b4 := (hprop k (by omega)).2 i w[k] hlk
  have b5 : (100 : ℝ) ^ (k + 2) ≤ 10000 * 100 ^ (2 * t) := by
    rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_100 (by omega)
  have b6 : 20 * 100 ^ (k + 2) * δ0 ≤ 20 * (10000 * 100 ^ (2 * t)) * δ0 := by nlinarith
  -- numerics
  have hw2 : (w'.length : ℝ) ≤ 2 * t + 3 := by exact_mod_cast hw'
  have ht : (0 : ℝ) ≤ t := by positivity
  have hQ0 : (0 : ℝ) ≤ 100 ^ (2 * t) * δ0 := by positivity
  have n1 : (w'.length : ℝ) * (20 * (10000 * 100 ^ (2 * t)) * δ0) ≤
      (2 * t + 3) * (20 * (10000 * 100 ^ (2 * t)) * δ0) :=
    mul_le_mul_of_nonneg_right hw2 (by positivity)
  have hQ : δ0 ≤ 100 ^ (2 * t) * δ0 := le_mul_of_one_le_left hδ0 hP1
  have htQ : (0 : ℝ) ≤ t * (100 ^ (2 * t) * δ0) := mul_nonneg ht hQ0
  have n2 : 2 * δ0 + 2 * ((2 * t + 1) * (100 ^ (2 * t) * δ0)) +
      (2 * t + 4) * (20 * (10000 * 100 ^ (2 * t)) * δ0) ≤
      1000000 * (t + 1) * 100 ^ (2 * t) * δ0 := by
    nlinarith
  unfold Rw
  linarith

theorem growth (w w' : List Sym) (t : ℕ) (hw : w.length = 2 * t + 1)
    (hw' : w'.length ≤ 2 * t + 3) (hpos : 2 * t + 2 ≤ Npos)
    (hcov : ∀ y, y < w'.length →
      ∃ ρ ∈ S.rules, ∃ k, Occurs ρ.1 w k ∧ k + ρ.2.1 = y ∧ w'[y]? = some ρ.2.2)
    (hlive : ∃ k, ∃ hk : k < w.length, S.live w[k] = true) :
    2 * Rsum h w - 6 * (1000000 * (t + 1) * 100 ^ (2 * t) * δ0) ≤ Rsum h w' := by
  have hi := fun i => growth_index S hp hδ0 hI hIII hIV hsmall hb w w' t hw hw' hpos hcov hlive i
  have hsum := Finset.sum_le_sum (s := (univ : Finset Idx)) (fun i _ => hi i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  have e1 : ∑ i : Idx, Rw h (pl i) w = Rsum h w := Equiv.sum_comp plEquiv (fun i => Rw h i w)
  have e2 : ∑ i : Idx, Rw h (mi i) w = Rsum h w := Equiv.sum_comp miEquiv (fun i => Rw h i w)
  have e3 : ∑ _i : Idx, (1000000 * (t + 1) * 100 ^ (2 * t) * δ0 : ℝ) =
      6 * (1000000 * (t + 1) * 100 ^ (2 * t) * δ0) := by
    simp [Finset.sum_const]
  rw [e1, e2, e3] at hsum
  have e4 : ∑ i : Idx, Rw h i w' = Rsum h w' := rfl
  linarith

end Growth

/-! ### Summation -/

/-- `∑_{t<T} (t+1) y^t ≤ 1/(1-y)^2` for `0 ≤ y < 1`. -/
theorem sum_weighted_geom (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) (T : ℕ) :
    ∑ t ∈ range T, ((t : ℝ) + 1) * y ^ t ≤ 1 / (1 - y) ^ 2 := by
  have h1y : 0 < 1 - y := by linarith
  have key : ∀ T : ℕ, ∑ t ∈ range T, ((t : ℝ) + 1) * y ^ t =
      1 / (1 - y) ^ 2 - y ^ T * ((T + 1) / (1 - y) + y / (1 - y) ^ 2) := by
    intro T
    induction T with
    | zero => field_simp; ring
    | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  rw [key T]
  have : 0 ≤ y ^ T * ((T + 1) / (1 - y) + y / (1 - y) ^ 2) := by positivity
  linarith

end CQC

namespace CQC
open Obs Idx

variable {Sym : Type} [DecidableEq Sym] [Fintype Sym]

/-! ### Transfers to an extension -/

theorem notD_pos {x : Obs Sym} (hx : NotD x) : x.pos ≤ 2 := by
  cases x with
  | D i a r => exact absurd rfl (hx i a r)
  | _ => simp [Obs.pos]

theorem ListIII.transfer {h h' : Finset (Obs Sym) → ℝ} {δ0 : ℝ} {P : Obs Sym → Prop}
    (hIII : ListIII h δ0) (hag : AgreeOn h h' P) (hP : ∀ x, NotD x → P x) : ListIII h' δ0 := by
  have pX : ∀ i, P (X i) := fun i => hP _ (by intro _ _ _; simp)
  have pW : ∀ i, P (W i) := fun i => hP _ (by intro _ _ _; simp)
  have pZ : ∀ i j, P (Z i j) := fun i j => hP _ (by intro _ _ _; simp)
  constructor
  · intro i; rw [hag.H (by simp [pW]) (by simp [Gset, Yset, pX])]; exact hIII.W1 i
  · intro i; rw [hag.MI (by simp [pW]) (by simp [Yset, pX]) (by simp)]; exact hIII.W2 i
  · intro i; rw [hag.MI (by simp [Lset, pZ]) (by simp [Gset, Yset, pX]) (by simp)]
    exact hIII.W3 i
  · intro i; rw [hag.H (by simp [pW]) (by simp [Lset, pW, pZ])]; exact hIII.W4 i

theorem ListIV.transfer {S : RuleSystem Sym} {h h' : Finset (Obs Sym) → ℝ} {δ0 : ℝ}
    (hIV : ListIV S h δ0) (hag : AgreeOn h h' (fun x => x.pos ≤ 2))
    (hsmall : ∀ ρ ∈ S.rules, 1 ≤ ρ.1.length ∧ ρ.1.length ≤ 3 ∧ ρ.2.1 ≤ 2) :
    ListIV S h' δ0 := by
  constructor
  · intro i ρ hρ
    obtain ⟨_, hu3, hb2⟩ := hsmall ρ hρ
    have hBu : ∀ x ∈ Bu i ρ.1 0, x.pos ≤ 2 := by
      intro x hx
      obtain ⟨r, hr, hx⟩ := mem_Bu hx
      rcases hx with rfl | rfl <;> simp [Obs.pos] <;> omega
    unfold ruleTerm
    rw [hag.H (by simp [Obs.pos, hb2]) (by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · rw [mem_singleton] at hx; subst hx; simp [Obs.pos]
      · exact hBu x hx)]
    exact hIV.rule i ρ hρ
  · intro i a ha
    unfold liveTerm
    rw [hag.H (by simp [Yset, Obs.pos]) (by simp [Bset, Obs.pos])]
    exact hIV.live i a ha

/-! ### The nonhalting direction of Theorem 2 -/

/-- The error constant of one row step in a block `t`, as in (13). -/
noncomputable def cst (t : ℕ) : ℝ := 6 * (1000000 * ((t : ℝ) + 1) * 100 ^ (2 * t))

theorem cst_nonneg (t : ℕ) : 0 ≤ cst t := by unfold cst; positivity

/-- The discounted error series is at most `12 000 000`. -/
theorem sum_cst_le (T : ℕ) :
    ∑ t ∈ Finset.range T, (2 ^ 16 - 1) * cst t / 2 ^ (16 * (t + 1)) ≤ 12000000 := by
  set y : ℝ := 10000 / 65536 with hy
  have hterm : ∀ t : ℕ, (2 ^ 16 - 1) * cst t / 2 ^ (16 * (t + 1)) ≤
      6000000 * (((t : ℝ) + 1) * y ^ t) := by
    intro t
    have e1 : (100 : ℝ) ^ (2 * t) = 10000 ^ t := by rw [pow_mul]; norm_num
    have e2 : (2 : ℝ) ^ (16 * (t + 1)) = 65536 ^ t * 65536 := by
      rw [show 16 * (t + 1) = 16 * t + 16 by ring, pow_add, pow_mul]; norm_num
    have e3 : y ^ t = 10000 ^ t / 65536 ^ t := by rw [hy, div_pow]
    have hpos : (0 : ℝ) < 65536 ^ t := by positivity
    unfold cst
    rw [e1, e2, e3]
    rw [div_le_iff₀ (by positivity)]
    field_simp
    have h0 : (0 : ℝ) ≤ ((t : ℝ) + 1) * 10000 ^ t := by positivity
    nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.range T) (fun t _ => hterm t)
  rw [← Finset.mul_sum] at hsum
  have hgeom := sum_weighted_geom y (by rw [hy]; norm_num) (by rw [hy]; norm_num) T
  have hbound : 6000000 * (1 / (1 - y) ^ 2) ≤ (12000000 : ℝ) := by rw [hy]; norm_num
  nlinarith

set_option maxRecDepth 20000 in
/-- **Theorem 2, nonhalting direction (abstract form).** If the rows satisfy the properties
of a nonhalting computation, inequality (4) holds for every member of an AK-closed class of
polymatroids. -/
theorem ineq4_of_nonhalt (S : RuleSystem Sym) (w : ℕ → List Sym) (hw : NonhaltRows S w)
    {K : (Finset (Obs Sym) → ℝ) → Prop} (hK : AKClosed K) (hKp : ∀ h, K h → IsPoly h)
    {h : Finset (Obs Sym) → ℝ} (hKh : K h) : Ineq4 S h := by
  have hp := hKp h hKh
  have hδ0 : 0 ≤ delta S h := delta_nonneg S hp
  have hS0 : 0 ≤ ∑ i : Idx, H h {X i} ∅ := sum_nonneg fun i _ => hp.H_nonneg _ _
  -- the bound for every number `T` of blocks
  have key : ∀ T : ℕ, lhs S h ≤
      (∑ i : Idx, H h {X i} ∅) / 2 ^ (16 * T) + 12000000 * delta S h := by
    intro T
    obtain ⟨h', hK', hag, hb⟩ := lemma4 S hK hKp hKh (2 * T + 4) (by omega)
    have hp' := hKp h' hK'
    have hI' : ListI h' (delta S h) :=
      (listI_of_delta S hp).transfer hag (fun x hx => notD_pos hx)
    have hIII' : ListIII h' (delta S h) :=
      (listIII_of_delta S hp).transfer hag (fun x hx => notD_pos hx)
    have hIV' : ListIV S h' (delta S h) := (listIV_of_delta S hp).transfer hag hw.small
    -- one row step, (13)
    have hrec : ∀ n, n < 16 * T →
        2 * Rsum h' (w n) - cst (n / 16) * delta S h ≤ Rsum h' (w (n + 1)) := by
      intro n hn
      have := growth S hp' hδ0 hI' hIII' hIV' hw.small hb (w n) (w (n + 1)) (n / 16)
        (hw.len n) (by rw [hw.len]; omega) (by omega) (hw.cover n) (hw.live n)
      unfold cst; linarith
    -- one block of sixteen steps
    have blk : ∀ t, t < T → ∀ p, p ≤ 16 →
        2 ^ p * Rsum h' (w (16 * t)) - (2 ^ p - 1) * (cst t * delta S h) ≤
          Rsum h' (w (16 * t + p)) := by
      intro t ht p
      induction p with
      | zero => intro _; simp
      | succ p ih =>
        intro hp16
        have r1 := hrec (16 * t + p) (by omega)
        rw [show (16 * t + p) / 16 = t by omega] at r1
        have ih' := ih (by omega)
        rw [← add_assoc, pow_succ]
        linarith
    -- accumulate over blocks
    have acc : ∀ T', T' ≤ T → Rsum h' (w 0) ≤ Rsum h' (w (16 * T')) / 2 ^ (16 * T') +
        delta S h * ∑ t ∈ Finset.range T', (2 ^ 16 - 1) * cst t / 2 ^ (16 * (t + 1)) := by
      intro T'
      induction T' with
      | zero => intro _; simp
      | succ T' ih =>
        intro hT'
        have ih' := ih (by omega)
        have hb' := blk T' (by omega) 16 le_rfl
        rw [show 16 * T' + 16 = 16 * (T' + 1) by ring] at hb'
        have hpos : (0 : ℝ) < 2 ^ (16 * (T' + 1)) := by positivity
        have hpow : (2 : ℝ) ^ (16 * (T' + 1)) = 2 ^ (16 * T') * 2 ^ 16 := by
          rw [← pow_add, mul_add, mul_one]
        have hdiv := div_le_div_of_nonneg_right hb' (le_of_lt hpos)
        rw [sub_div] at hdiv
        have e : 2 ^ 16 * Rsum h' (w (16 * T')) / 2 ^ (16 * (T' + 1)) =
            Rsum h' (w (16 * T')) / 2 ^ (16 * T') := by
          rw [hpow]; field_simp
        have e2 : (2 ^ 16 - 1) * (cst T' * delta S h) / 2 ^ (16 * (T' + 1)) =
            delta S h * ((2 ^ 16 - 1) * cst T' / 2 ^ (16 * (T' + 1))) := by ring
        rw [e, e2] at hdiv
        rw [Finset.sum_range_succ, mul_add (delta S h)]
        linarith
    have hacc := acc T le_rfl
    -- the initial row
    have h0 : Rsum h' (w 0) = lhs S h := by
      rw [hw.init]
      unfold Rsum Rw lhs
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Dl, Finset.union_empty]
      exact hag.H (by simp [Obs.pos]) (by simp [Obs.pos])
    -- the last row
    have hlast : Rsum h' (w (16 * T)) ≤ ∑ i : Idx, H h {X i} ∅ := by
      unfold Rsum Rw
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [← hag.H (by simp [Obs.pos]) (by simp)]
      exact hp'.H_le_H_empty _ _
    have hS := sum_cst_le T
    have hpT : (0 : ℝ) < 2 ^ (16 * T) := by positivity
    have hl := div_le_div_of_nonneg_right hlast (le_of_lt hpT)
    have hm := mul_le_mul_of_nonneg_left hS hδ0
    rw [h0] at hacc
    linarith
  -- letting the number of blocks tend to infinity
  unfold Ineq4
  refine le_of_forall_pos_lt_add (fun ε hε => ?_)
  obtain ⟨T, hT⟩ := exists_nat_gt ((∑ i : Idx, H h {X i} ∅) / ε)
  have h2T : (T : ℝ) < 2 ^ (16 * T) := by
    have h1 : (T : ℝ) < 2 ^ T := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ T ≤ 2 ^ (16 * T) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hpT : (0 : ℝ) < 2 ^ (16 * T) := by positivity
  have h3 := lt_trans hT h2T
  rw [div_lt_iff₀ hε] at h3
  have h4 : (∑ i : Idx, H h {X i} ∅) / 2 ^ (16 * T) < ε := by
    rw [div_lt_iff₀ hpT]; linarith
  have := key T
  linarith

end CQC
