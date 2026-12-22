import OpenProblems.AlgUpper.PumpA

/-!
# 001, upper bound: the re-rounding loop

Lemma `alg:quant:pump`, paragraphs "Classes and gaps in their cardinalities" and "A test for each
unbounded coordinate". Starting from a rounding with threshold at least `x` at every vertex, the
loop chooses a gap threshold `t` for the class and edge-class counts (`exists_gap_eight`); if a
test fails, the failing class is re-rounded above `t⁶` (`exists_reround`), which strictly
decreases the potential `Φ`. Since `Φ ≤ s₀` at the start, at most `s₀` rounds are needed, and the
final threshold satisfies `t ≤ x^{D F (6 D F)^{s₀}}` with `F = c^{d+1}` (`pump_state`).

In the manuscript the failing class is split into subclasses and the bound on the number of rounds
comes from the forest of classes; here equal keys are merged and the number of rounds is bounded
by the potential.
-/

noncomputable section

open Classical

namespace OpenProblems

namespace AlgUpper

section Loop

variable {S : Sys} {A : Type} {M : ℕ → List A → Prop}

variable (S M) in
/-- The final state of the pump: the rounding gap with exponent `c` at every vertex, thresholds
between `x` and `t`, the gap `t ↦ t⁸` for the class and edge-class counts, and passing tests. -/
structure Final (c x : ℕ) (u : A → ℕ) (t : ℕ) : Prop where
  gap : GapAt S M c u
  lo : ∀ a, x ≤ u a
  hi : ∀ a, u a ≤ t
  xt : x ≤ t
  gapC : ∀ κ, cs S M u κ ≤ t ∨ ((t ^ 8 : ℕ) : ℕ∞) ≤ cs S M u κ
  gapE : ∀ κ τ κ', EC S M u κ τ κ' ≤ t ∨ ((t ^ 8 : ℕ) : ℕ∞) ≤ EC S M u κ τ κ'
  tests : TestsOK S M u t

/-- The index type of the counts that get a common gap. -/
abbrev GIdx (S : Sys) := Key S ⊕ (Key S × Ty S × Key S)

theorem card_GIdx_le {d : ℕ} (hd : Fintype.card (Ty S) ≤ d) :
    Fintype.card (GIdx S) ≤ LL d := by
  have hK := card_Key_le_s0 hd
  rw [Fintype.card_sum, Fintype.card_prod (Key S) (Ty S × Key S), Fintype.card_prod (Ty S) (Key S)]
  unfold LL
  have : Fintype.card (Key S) * (Fintype.card (Ty S) * Fintype.card (Key S)) ≤
      s0 d ^ 2 * d := by
    calc Fintype.card (Key S) * (Fintype.card (Ty S) * Fintype.card (Key S))
        ≤ s0 d * (d * s0 d) := by gcongr
      _ = s0 d ^ 2 * d := by ring
  omega

/-- A common gap for the class counts and the edge-class counts. -/
theorem exists_count_gap (u : A → ℕ) (y : ℕ) (hy : 1 ≤ y) :
    ∃ t, y ≤ t ∧ t ≤ y ^ (8 ^ Fintype.card (GIdx S)) ∧
      (∀ κ, cs S M u κ ≤ t ∨ ((t ^ 8 : ℕ) : ℕ∞) ≤ cs S M u κ) ∧
      ∀ κ τ κ', EC S M u κ τ κ' ≤ t ∨ ((t ^ 8 : ℕ) : ℕ∞) ≤ EC S M u κ τ κ' := by
  obtain ⟨t, h1, h2, h3⟩ := exists_gap_eight
    (Sum.elim (cs S M u) (fun z : Key S × Ty S × Key S => EC S M u z.1 z.2.1 z.2.2)) y hy
  exact ⟨t, h1, h2, fun κ => h3 (Sum.inl κ), fun κ τ κ' => h3 (Sum.inr (κ, τ, κ'))⟩

/-- The degree bound of a failing test, `|H| + |X| + |Key| t ≤ t⁶`. -/
theorem fail_bound_le {d : ℕ} (hd : Fintype.card (Ty S) ≤ d) (u : A → ℕ) (b t : ℕ)
    (hb : ∀ a, u a ≤ b) (hbt : b ≤ t) (hs : s0 d ≤ t) :
    (Hs S M u t).encard + (Xs S M u t).encard + ((Fintype.card (Key S) * t : ℕ) : ℕ∞) ≤
      ((t ^ 6 : ℕ) : ℕ∞) := by
  have hK : Fintype.card (Key S) ≤ t := (card_Key_le_s0 hd).trans hs
  have hdt : d ≤ t := by
    have : d ≤ s0 d := by
      unfold s0
      calc d ≤ 2 ^ d := Nat.lt_two_pow_self.le
        _ ≤ 2 ^ (4 * (d + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    omega
  have ht2 : 2 ≤ t := by
    have : 2 ≤ s0 d := by
      unfold s0
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (4 * (d + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    omega
  have hH := encard_Hs_le (S := S) (M := M) u t
  have hH2 : (Hs S M u t).encard ≤ ((t * t : ℕ) : ℕ∞) :=
    hH.trans (by exact_mod_cast Nat.mul_le_mul_right t hK)
  have hHf : (Hs S M u t).Finite := Set.finite_of_encard_le_coe hH
  have hX := encard_Xs_le (S := S) (M := M) u t b d hb hd hHf
  have hdb : d * b ≤ t * t := Nat.mul_le_mul hdt hbt
  have hK2 : Fintype.card (Key S) ^ 2 * d * t ≤ t ^ 2 * t * t := by
    have : Fintype.card (Key S) ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left hK 2
    exact Nat.mul_le_mul_right t (Nat.mul_le_mul this hdt)
  have hX2 : (Xs S M u t).encard ≤ ((t * t * (t * t) + t ^ 2 * t * t : ℕ) : ℕ∞) := by
    refine hX.trans ?_
    rw [Nat.cast_add, Nat.cast_mul (t * t)]
    exact add_le_add (mul_le_mul' hH2 (by exact_mod_cast hdb)) (by exact_mod_cast hK2)
  calc (Hs S M u t).encard + (Xs S M u t).encard + ((Fintype.card (Key S) * t : ℕ) : ℕ∞)
      ≤ ((t * t : ℕ) : ℕ∞) + ((t * t * (t * t) + t ^ 2 * t * t : ℕ) : ℕ∞) +
          ((t * t : ℕ) : ℕ∞) :=
        add_le_add (add_le_add hH2 hX2) (by exact_mod_cast Nat.mul_le_mul_right t hK)
    _ ≤ ((t ^ 6 : ℕ) : ℕ∞) := by
        rw [← Nat.cast_add, ← Nat.cast_add]
        apply Nat.cast_le.mpr
        have h4 : t ^ 2 * t ^ 2 * 4 ≤ t ^ 2 * t ^ 2 * (t * t) :=
          Nat.mul_le_mul_left _ (by nlinarith)
        have h5 : t * t ≤ t ^ 2 * t ^ 2 := by nlinarith
        nlinarith

/-- **One round of re-rounding.** If a test fails, the failing class is re-rounded above `t⁶`; the
new state has the rounding gap, thresholds in `[x, t^{6 c^{|Ty|}}]`, and a smaller potential. -/
theorem step {d : ℕ} (hd : Fintype.card (Ty S) ≤ d) (c : ℕ) (hc : 1 ≤ c) (x : ℕ)
    (u : A → ℕ) (b t : ℕ) (hgap : GapAt S M c u) (hlo : ∀ a, x ≤ u a) (hb : ∀ a, u a ≤ b)
    (hx : 1 ≤ x) (hbt : b ≤ t) (hs : s0 d ≤ t)
    (hgapE : ∀ κ τ κ', EC S M u κ τ κ' ≤ t ∨ ((t ^ 8 : ℕ) : ℕ∞) ≤ EC S M u κ τ κ')
    (hxt : x ≤ t) (hfail : ¬ TestsOK S M u t) :
    ∃ u' : A → ℕ, GapAt S M c u' ∧ (∀ a, x ≤ u' a) ∧
      (∀ a, u' a ≤ t ^ (6 * c ^ Fintype.card (Ty S))) ∧ Φ S M d u' < Φ S M d u := by
  have hu1 : ∀ a, 1 ≤ u a := fun a => hx.trans (hlo a)
  obtain ⟨a0, τ0, hτ0, hall⟩ := exists_fail u t hu1 hgapE hfail
  have hdeg := fail_bound_le (M := M) hd u b t hb hbt hs
  have ht1 : 1 ≤ t := hx.trans hxt
  obtain ⟨u', hout, hin⟩ := exists_reround (M := M) c hc u (key S M u a0) (t ^ 6)
    (Nat.one_le_pow _ _ ht1)
  have ht6 : t ≤ t ^ 6 := Nat.le_self_pow (by norm_num) t
  refine ⟨u', ?_, ?_, ?_, ?_⟩
  · intro a τ
    by_cases ha : key S M u a = key S M u a0
    · exact (hin a ha).2.2 τ
    · rw [hout a ha]
      exact hgap a τ
  · intro a
    by_cases ha : key S M u a = key S M u a0
    · exact hxt.trans (ht6.trans (hin a ha).1)
    · rw [hout a ha]
      exact hlo a
  · intro a
    by_cases ha : key S M u a = key S M u a0
    · rw [← pow_mul] at hin
      exact (hin a ha).2.1
    · rw [hout a ha]
      calc u a ≤ t := (hb a).trans hbt
        _ ≤ t ^ (6 * c ^ Fintype.card (Ty S)) :=
          Nat.le_self_pow (Nat.mul_ne_zero (by norm_num) (Nat.pow_pos hc).ne') t
  · apply Φ_lt d hd u u' (key S M u a0) ⟨a0, rfl⟩
    · intro a ha
      have hm : mask S M u' a = mask S M u a := by
        unfold mask
        rw [hout a ha]
      unfold key
      rw [hm]
    · intro a ha
      refine ⟨(congrArg Prod.fst ha : _), (congrArg (fun κ : Key S => κ.2.1) ha : _), ?_⟩
      have hm0 : (key S M u a0).2.2 = mask S M u a := by
        rw [← ha]
        rfl
      rw [hm0]
      show mask S M u a ⊂ mask S M u' a
      have hle : u a ≤ u' a := ((hb a).trans hbt).trans (ht6.trans (hin a ha).1)
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro τ hτ
        rw [mem_mask] at hτ ⊢
        exact hτ.trans (by exact_mod_cast hle)
      · intro heq
        have h1 : τ0 ∈ mask S M u' a := by
          rw [mem_mask]
          exact ((hall a ha).trans hdeg).trans (by exact_mod_cast (hin a ha).1)
        rw [← heq] at h1
        have h2 : mask S M u a = mask S M u a0 := key_mask ha
        rw [h2] at h1
        exact hτ0 h1

/-- **The loop.** -/
theorem loop {d : ℕ} (hd : Fintype.card (Ty S) ≤ d) (c : ℕ) (hc : 1 ≤ c) (x : ℕ)
    (hx : s0 d ≤ x) :
    ∀ (n : ℕ) (u : A → ℕ) (b j : ℕ), Φ S M d u ≤ n → Φ S M d u + j ≤ s0 d →
      GapAt S M c u → (∀ a, x ≤ u a ∧ u a ≤ b) → x ≤ b →
      b ≤ x ^ (c ^ (d + 1) * (6 * DD d * c ^ (d + 1)) ^ j) →
      ∃ (u : A → ℕ) (t : ℕ), Final S M c x u t ∧
        t ≤ x ^ (DD d * c ^ (d + 1) * (6 * DD d * c ^ (d + 1)) ^ s0 d) := by
  have hx1 : 1 ≤ x := le_trans (Nat.one_le_two_pow) hx
  have hcard := card_GIdx_le (S := S) hd
  have h8 : 8 ^ Fintype.card (GIdx S) ≤ DD d := by
    unfold DD
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcF : c ^ Fintype.card (Ty S) ≤ c ^ (d + 1) := Nat.pow_le_pow_right hc (by omega)
  intro n
  induction n with
  | zero =>
    intro u b j hΦ hΦj hgap hu hxb hbx
    obtain ⟨t, hbt, htb, hgC, hgE⟩ := exists_count_gap (S := S) (M := M) u b (hx1.trans hxb)
    have hxt : x ≤ t := hxb.trans hbt
    by_cases hT : TestsOK S M u t
    · refine ⟨u, t, ⟨hgap, fun a => (hu a).1, fun a => (hu a).2.trans hbt, hxt, hgC, hgE, hT⟩,
        ?_⟩
      calc t ≤ b ^ (8 ^ Fintype.card (GIdx S)) := htb
        _ ≤ b ^ DD d := Nat.pow_le_pow_right (hx1.trans hxb) h8
        _ ≤ (x ^ (c ^ (d + 1) * (6 * DD d * c ^ (d + 1)) ^ j)) ^ DD d :=
            Nat.pow_le_pow_left hbx _
        _ ≤ x ^ (DD d * c ^ (d + 1) * (6 * DD d * c ^ (d + 1)) ^ s0 d) := by
            rw [← pow_mul]
            apply Nat.pow_le_pow_right hx1
            have hj : j ≤ s0 d := by omega
            have : (6 * DD d * c ^ (d + 1)) ^ j ≤ (6 * DD d * c ^ (d + 1)) ^ s0 d := by
              apply Nat.pow_le_pow_right _ hj
              have : 0 < DD d := by unfold DD; positivity
              have : 0 < c ^ (d + 1) := Nat.pow_pos hc
              positivity
            calc c ^ (d + 1) * (6 * DD d * c ^ (d + 1)) ^ j * DD d
                = DD d * c ^ (d + 1) * (6 * DD d * c ^ (d + 1)) ^ j := by ring
              _ ≤ _ := Nat.mul_le_mul_left _ this
    · exfalso
      obtain ⟨u', -, -, -, hlt⟩ := step (M := M) hd c hc x u b t hgap (fun a => (hu a).1)
        (fun a => (hu a).2) hx1 hbt (hx.trans hxt) hgE hxt hT
      omega
  | succ n ih =>
    intro u b j hΦ hΦj hgap hu hxb hbx
    obtain ⟨t, hbt, htb, hgC, hgE⟩ := exists_count_gap (S := S) (M := M) u b (hx1.trans hxb)
    have hxt : x ≤ t := hxb.trans hbt
    have htx : t ≤ x ^ (c ^ (d + 1) * (6 * DD d * c ^ (d + 1)) ^ j * DD d) := by
      calc t ≤ b ^ (8 ^ Fintype.card (GIdx S)) := htb
        _ ≤ b ^ DD d := Nat.pow_le_pow_right (hx1.trans hxb) h8
        _ ≤ (x ^ (c ^ (d + 1) * (6 * DD d * c ^ (d + 1)) ^ j)) ^ DD d :=
            Nat.pow_le_pow_left hbx _
        _ = _ := by rw [← pow_mul]
    by_cases hT : TestsOK S M u t
    · refine ⟨u, t, ⟨hgap, fun a => (hu a).1, fun a => (hu a).2.trans hbt, hxt, hgC, hgE, hT⟩,
        htx.trans ?_⟩
      apply Nat.pow_le_pow_right hx1
      have hj : j ≤ s0 d := by omega
      have : (6 * DD d * c ^ (d + 1)) ^ j ≤ (6 * DD d * c ^ (d + 1)) ^ s0 d := by
        apply Nat.pow_le_pow_right _ hj
        have : 0 < DD d := by unfold DD; positivity
        have : 0 < c ^ (d + 1) := Nat.pow_pos hc
        positivity
      calc c ^ (d + 1) * (6 * DD d * c ^ (d + 1)) ^ j * DD d
          = DD d * c ^ (d + 1) * (6 * DD d * c ^ (d + 1)) ^ j := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ this
    · obtain ⟨u', hgap', hlo', hhi', hlt⟩ := step (M := M) hd c hc x u b t hgap
        (fun a => (hu a).1) (fun a => (hu a).2) hx1 hbt (hx.trans hxt) hgE hxt hT
      have ht1 : 1 ≤ t := hx1.trans hxt
      refine ih u' (t ^ (6 * c ^ Fintype.card (Ty S))) (j + 1) (by omega) (by omega) hgap'
        (fun a => ⟨hlo' a, hhi' a⟩) ?_ ?_
      · exact hxt.trans (Nat.le_self_pow
          (Nat.mul_ne_zero (by norm_num) (Nat.pow_pos hc).ne') t)
      · calc t ^ (6 * c ^ Fintype.card (Ty S)) ≤ t ^ (6 * c ^ (d + 1)) :=
            Nat.pow_le_pow_right ht1 (Nat.mul_le_mul_left _ hcF)
          _ ≤ (x ^ (c ^ (d + 1) * (6 * DD d * c ^ (d + 1)) ^ j * DD d)) ^ (6 * c ^ (d + 1)) :=
            Nat.pow_le_pow_left htx _
          _ = x ^ (c ^ (d + 1) * (6 * DD d * c ^ (d + 1)) ^ (j + 1)) := by
            rw [← pow_mul]
            congr 1
            ring

/-- **The state of Lemma `alg:quant:pump`.** For every model `M` (of any cardinality) and every
`x ≥ s₀`, there are thresholds `u` and a gap threshold `t` forming a final state, with
`t ≤ x^{D F (6 D F)^{s₀}}`, `F = c^{d+1}`. -/
theorem pump_state {d : ℕ} (hd : Fintype.card (Ty S) ≤ d) (c : ℕ) (hc : 1 ≤ c) (x : ℕ)
    (hx : s0 d ≤ x) :
    ∃ (u : A → ℕ) (t : ℕ), Final S M c x u t ∧
      t ≤ x ^ (DD d * c ^ (d + 1) * (6 * DD d * c ^ (d + 1)) ^ s0 d) := by
  have hx1 : 1 ≤ x := le_trans (Nat.one_le_two_pow) hx
  have h := fun a => exists_round (prof S M a) x c hx1 hc
  choose u hu using h
  have hcF : c ^ Fintype.card (Ty S) ≤ c ^ (d + 1) := Nat.pow_le_pow_right hc (by omega)
  have hΦ : Φ S M d u ≤ s0 d := by
    refine (Φ_le d u).trans ?_
    calc Fintype.card (Key S) * (2 ^ d + 1) ^ d ≤ d * 4 ^ d * (2 ^ d + 1) ^ d :=
          Nat.mul_le_mul_right _ (card_Key_le hd)
      _ ≤ s0 d := key_pot_le d
  refine loop (M := M) hd c hc x hx (Φ S M d u) u (x ^ (c ^ (d + 1))) 0 le_rfl (by omega)
    (fun a τ => (hu a).2.2 τ) (fun a => ⟨(hu a).1, (hu a).2.1.trans ?_⟩) ?_ ?_
  · exact Nat.pow_le_pow_right hx1 hcF
  · exact Nat.le_self_pow (Nat.pow_pos hc).ne' x
  · simp

end Loop

end AlgUpper

end OpenProblems
