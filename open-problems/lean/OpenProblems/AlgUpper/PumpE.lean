import OpenProblems.AlgUpper.PumpD

/-!
# 001, upper bound: Lemma `alg:quant:pump`

The pumping lemma at one level (`pump_node`): for every model `M` of a normal system `S` (of any
cardinality) and every `x ≥ s₀`, there is a node of a certificate that passes the local checks,
whose computed profiles are the rounded profiles of actual vertices, which keeps the number of
elements of every set of unary types up to `x` and makes it infinite from `t²` on, and whose size
is at most `t²⁶`, where `t ≤ x^{D F (6 D F)^{s₀}}` and `F = c^{d+1}`. The thresholds have the
rounding gap with exponent `c` at every vertex, which is what the children of the node need.

Paragraph "Completion and bounds": `Pre.cnt_small`, `Pre.cnt_top`, `Pre.size_le`; the default
types come from a counting argument (`exists_dflt`), and the finite choices from the tests
(`exists_pre`).
-/

noncomputable section

open Classical

namespace OpenProblems

namespace AlgUpper

variable {S : Sys} {A : Type} {M : ℕ → List A → Prop}

namespace Pre

variable {u : A → ℕ} {t : ℕ} (P : Pre S A M u t)

/-! ### Counts of unary types -/

/-- A set of unary types with at most `t` elements is counted exactly. -/
theorem cnt_small (U : UT S → Prop) (h : {a | U (utOf S M a)}.encard ≤ t) :
    P.node.cnt U = {a | U (utOf S M a)}.encard := by
  have hsm : ∀ a, U (utOf S M a) → cs S M u (key S M u a) ≤ t := by
    intro a ha
    refine le_trans (Set.encard_le_encard ?_) h
    intro b hb
    have hb' : key S M u b = key S M u a := hb
    show U (utOf S M b)
    rw [show utOf S M b = utOf S M a from congrArg Prod.fst hb']
    exact ha
  unfold Node.cnt
  rw [fcard]
  have hz : (∑ ρ, if U (P.node.cut (P.node.rcl ρ)) then P.node.mult ρ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro ρ _
    rw [if_neg]
    rw [P.cut_rcl]
    intro hU
    exact P.rv_large ρ (hsm _ hU)
  rw [hz, add_zero]
  rw [show {i : Fin P.node.nH | U (P.node.hut i)} = {i : Fin P.nH | U (utOf S M (P.hv i))} from rfl,
    P.card_core (fun a => U (utOf S M a))]
  congr 1
  ext a
  simp only [Set.mem_setOf_eq]
  exact ⟨fun h => h.2, fun hU => ⟨hsm a hU, hU⟩⟩

/-- A set of unary types with an element in a tail class is counted as infinite. -/
theorem cnt_top (U : UT S → Prop) {a : A} (hU : U (utOf S M a))
    (ha : ¬ cs S M u (key S M u a) ≤ t) : P.node.cnt U = ⊤ := by
  obtain ⟨a', ha', hk⟩ := P.rep _ (key_mem_Lk ha)
  obtain ⟨ρ, hri, hrv, -⟩ := P.exists_inf ha' (Finset.mem_insert_self _ _)
  unfold Node.cnt
  apply top_le_iff.mp
  refine le_trans ?_ le_add_self
  refine le_trans ?_ (Finset.single_le_sum (f := fun ρ => if U (P.node.cut (P.node.rcl ρ)) then
    P.node.mult ρ else 0) (fun _ _ => zero_le) (Finset.mem_univ ρ))
  show ⊤ ≤ if U (P.node.cut (P.node.rcl ρ)) then P.node.mult ρ else 0
  rw [P.cut_rcl, hrv, show utOf S M a' = utOf S M a from congrArg Prod.fst hk, if_pos hU]
  show ⊤ ≤ if P.ri ρ then ⊤ else 1
  rw [hri]
  exact le_refl _

/-! ### Size -/

theorem card_V_le : P.V.card ≤ 1 + P.nH ^ 2 := by
  unfold V
  calc (insert none _ : Finset (Option (Fin P.nH × Fin P.nH))).card
      ≤ ((Finset.univ.filter (fun ij : Fin P.nH × Fin P.nH =>
          key S M u (P.hv ij.1) = key S M u (P.hv ij.2))).image some).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ (Finset.univ.filter (fun ij : Fin P.nH × Fin P.nH =>
          key S M u (P.hv ij.1) = key S M u (P.hv ij.2))).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
    _ ≤ (Finset.univ : Finset (Fin P.nH × Fin P.nH)).card + 1 :=
        Nat.add_le_add_right (Finset.card_filter_le _ _) 1
    _ = 1 + P.nH ^ 2 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        ring

theorem nR_le : P.nR ≤ P.X.card + P.Sel.card * (1 + P.nH ^ 2) := by
  unfold nR R
  calc (P.X ×ˢ ({false} ×ˢ {none}) ∪ P.Sel ×ˢ ({true} ×ˢ P.V)).card
      ≤ (P.X ×ˢ ({false} ×ˢ ({none} : Finset (Option (Fin P.nH × Fin P.nH))))).card +
          (P.Sel ×ˢ ({true} ×ˢ P.V)).card := Finset.card_union_le _ _
    _ = P.X.card + P.Sel.card * P.V.card := by
        simp [Finset.card_product]
    _ ≤ P.X.card + P.Sel.card * (1 + P.nH ^ 2) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ P.card_V_le) _

/-- The slot counts of a record in one fixed type add up to at most its threshold. -/
theorem sum_slot_le (ρ : Fin P.nR) (τ : Ty S) : ∑ r, P.slot ρ τ r ≤ u (P.rv ρ) := by
  by_cases hc : τ ∈ mask S M u (P.rv ρ) ∧ τ.dia = false
  · have h1 : ((∑ r, P.slot ρ τ r : ℕ) : ℕ∞) = {b | ¬ cs S M u (key S M u b) ≤ t ∧
        tpOf S M (P.rv ρ) b = τ}.encard := by
      push_cast
      rw [← sum_cls (fun b => tpOf S M (P.rv ρ) b = τ)]
      apply Finset.sum_congr rfl
      intro r _
      unfold slot
      rw [if_pos hc]
      exact ENat.natCast_toNat (fixed_finite hc.1 _)
    have h2 : {b | ¬ cs S M u (key S M u b) ≤ t ∧ tpOf S M (P.rv ρ) b = τ}.encard ≤
        prof S M (P.rv ρ) τ := Set.encard_le_encard (fun b hb => hb.2)
    have h3 := h2.trans (mem_mask.mp hc.1)
    rw [← h1] at h3
    exact_mod_cast h3
  · have : ∀ r, P.slot ρ τ r = 0 := fun r => by
      unfold slot
      rw [if_neg hc]
    simp [this]

/-- **The size of the node.** -/
theorem size_le (d : ℕ) (hd : Fintype.card (Ty S) ≤ d) (hN0 : S.N0.card ≤ d) (hdt : d ≤ t)
    (ht : 16 ≤ t) (hb : ∀ a, u a ≤ t) (hK : (Lk S M u t).card ≤ t) (hH : P.H.card ≤ t ^ 2)
    (hX : P.X.card ≤ 2 * t ^ 4) (hSel : P.Sel.card ≤ 3 * t ^ 3) :
    P.node.size ≤ t ^ 26 ∧ P.nH + P.nR ≤ t ^ 8 := by
  have hnH : P.nH ≤ t ^ 2 := hH
  have hnR : P.nR ≤ 8 * t ^ 7 := by
    have h1 := P.nR_le
    have h2 : P.Sel.card * (1 + P.nH ^ 2) ≤ 3 * t ^ 3 * (1 + (t ^ 2) ^ 2) :=
      Nat.mul_le_mul hSel (Nat.add_le_add_left (Nat.pow_le_pow_left hnH 2) 1)
    have h3 : t ^ 3 ≤ t ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h4 : t ^ 4 ≤ t ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h5 : 3 * t ^ 3 * (1 + (t ^ 2) ^ 2) = 3 * t ^ 3 + 3 * t ^ 7 := by ring
    omega
  have hslots : (∑ ρ, ∑ τ, ∑ r, P.node.rslot ρ τ r) ≤ P.nR * (d * t) := by
    calc (∑ ρ, ∑ τ, ∑ r, P.node.rslot ρ τ r) ≤ ∑ _ρ : Fin P.nR, d * t := by
          apply Finset.sum_le_sum
          intro ρ _
          calc ∑ τ, ∑ r, P.node.rslot ρ τ r ≤ ∑ _τ : Ty S, t := by
                apply Finset.sum_le_sum
                intro τ _
                exact (P.sum_slot_le ρ τ).trans (hb _)
            _ = Fintype.card (Ty S) * t := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
            _ ≤ d * t := Nat.mul_le_mul_right _ hd
      _ = P.nR * (d * t) := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ,
            Fintype.card_fin]
  have hdt2 : d * t ≤ t ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hdt
  have ht7 : 1 ≤ t ^ 7 := Nat.one_le_pow _ _ (by omega)
  have ht17 : t ≤ t ^ 7 := Nat.le_self_pow (by norm_num) t
  have ht27 : t ^ 2 ≤ t ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hin : P.nH + (Lk S M u t).card + P.nR + Fintype.card (Ty S) + S.N0.card + 1 ≤
      13 * t ^ 7 := by omega
  constructor
  · show (P.nH + (Lk S M u t).card + P.nR + Fintype.card (Ty S) + S.N0.card + 1) ^ 3 +
        ∑ ρ, ∑ τ, ∑ r, P.node.rslot ρ τ r ≤ t ^ 26
    have hc : (P.nH + (Lk S M u t).card + P.nR + Fintype.card (Ty S) + S.N0.card + 1) ^ 3 ≤
        (13 * t ^ 7) ^ 3 := Nat.pow_le_pow_left hin 3
    have hs : P.nR * (d * t) ≤ 8 * t ^ 7 * t ^ 2 := Nat.mul_le_mul hnR hdt2
    have e1 : (13 * t ^ 7) ^ 3 = 2197 * t ^ 21 := by ring
    have e2 : 8 * t ^ 7 * t ^ 2 = 8 * t ^ 9 := by ring
    have h9 : t ^ 9 ≤ t ^ 21 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h5 : 2205 ≤ t ^ 5 := by
      calc 2205 ≤ 16 ^ 5 := by norm_num
        _ ≤ t ^ 5 := Nat.pow_le_pow_left ht 5
    have e3 : t ^ 26 = t ^ 21 * t ^ 5 := by ring
    have h6 : 2205 * t ^ 21 ≤ t ^ 21 * t ^ 5 := by
      rw [mul_comm 2205]
      exact Nat.mul_le_mul_left _ h5
    omega
  · have h8 : 9 * t ^ 7 ≤ t ^ 8 := by
      have e : t ^ 8 = t ^ 7 * t := by ring
      rw [e, mul_comm 9]
      exact Nat.mul_le_mul_left _ (by omega)
    omega

end Pre

/-! ### The default types -/

/-- The neighbours of a vertex along its fixed coordinates. -/
theorem encard_fixed_nbrs_le (u : A → ℕ) (a : A) {d : ℕ} (hd : Fintype.card (Ty S) ≤ d) :
    {b | tpOf S M a b ∈ mask S M u a}.encard ≤ ((d * u a : ℕ) : ℕ∞) := by
  have hsub : {b | tpOf S M a b ∈ mask S M u a} = ⋃ τ ∈ mask S M u a, {b | tpOf S M a b = τ} := by
    ext b
    simp
  rw [hsub]
  calc (⋃ τ ∈ mask S M u a, {b | tpOf S M a b = τ}).encard
      ≤ ∑ τ ∈ mask S M u a, {b | tpOf S M a b = τ}.encard := encard_biUnion_le _ _
    _ ≤ ∑ _τ ∈ mask S M u a, (u a : ℕ∞) := Finset.sum_le_sum (fun τ hτ => mem_mask.mp hτ)
    _ = ((mask S M u a).card : ℕ∞) * (u a : ℕ∞) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((d * u a : ℕ) : ℕ∞) := by
        push_cast
        gcongr
        exact_mod_cast (Finset.card_le_univ _).trans hd

/-- **The default type of a pair of tail classes** (paragraph "Filling the tail"): between two
large classes there is a pair of distinct vertices whose type is unbounded at both ends. -/
theorem exists_dflt (u : A → ℕ) (t d : ℕ) (hd : Fintype.card (Ty S) ≤ d) (hdt : d ≤ t)
    (ht : 2 ≤ t) (hb : ∀ a, u a ≤ t)
    (hgapC : ∀ κ, cs S M u κ ≤ t ∨ ((t ^ 8 : ℕ) : ℕ∞) ≤ cs S M u κ)
    (κ κ' : Key S) (hκ : κ ∈ Lk S M u t) (hκ' : κ' ∈ Lk S M u t) :
    ∃ τ, compatK S κ τ κ' ∧ τ ∉ κ.2.2 ∧ τ.rev ∉ κ'.2.2 := by
  have hbig : ∀ κ ∈ Lk S M u t, ((t ^ 8 : ℕ) : ℕ∞) ≤ cs S M u κ := by
    intro κ hκ
    rcases hgapC κ with h | h
    · exact absurd h (mem_Lk.mp hκ).2
    · exact h
  have hdeg : ∀ a, {b | tpOf S M a b ∈ mask S M u a}.encard ≤ ((d * t : ℕ) : ℕ∞) := fun a =>
    (encard_fixed_nbrs_le u a hd).trans (by exact_mod_cast Nat.mul_le_mul_left d (hb a))
  set N := d * t + 1 with hN
  have hNt : (N : ℕ∞) ≤ ((t ^ 8 : ℕ) : ℕ∞) := by
    have : N ≤ t ^ 8 := by
      have h1 : d * t + 1 ≤ t * t + 1 := by
        have := Nat.mul_le_mul_right t hdt
        omega
      have h2 : t * t + 1 ≤ t ^ 8 := by
        have : t ^ 2 < t ^ 8 := Nat.pow_lt_pow_right (by omega) (by norm_num)
        rw [pow_two] at this
        omega
      omega
    exact_mod_cast this
  obtain ⟨Ps, hPs, hPc⟩ := Set.exists_subset_encard_eq ((hNt.trans (hbig κ' hκ')) :
    (N : ℕ∞) ≤ {b | key S M u b = κ'}.encard)
  have hPf : Ps.Finite := Set.finite_of_encard_eq_coe hPc
  let Pf := hPf.toFinset
  let Y : Set A := Ps ∪ ⋃ b ∈ Pf, {a | tpOf S M b a ∈ mask S M u b}
  have hY : Y.encard ≤ ((N + N * (d * t) : ℕ) : ℕ∞) := by
    calc Y.encard ≤ Ps.encard + (⋃ b ∈ Pf, {a | tpOf S M b a ∈ mask S M u b}).encard :=
          Set.encard_union_le _ _
      _ ≤ (N : ℕ∞) + ∑ b ∈ Pf, {a | tpOf S M b a ∈ mask S M u b}.encard :=
          add_le_add (le_of_eq hPc) (encard_biUnion_le _ _)
      _ ≤ (N : ℕ∞) + ∑ _b ∈ Pf, ((d * t : ℕ) : ℕ∞) :=
          add_le_add le_rfl (Finset.sum_le_sum (fun b _ => hdeg b))
      _ = ((N + N * (d * t) : ℕ) : ℕ∞) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← Set.encard_coe_eq_coe_finsetCard,
            hPf.coe_toFinset, hPc]
          push_cast
          ring
  have hY8 : ((N + N * (d * t) : ℕ) : ℕ∞) < ((t ^ 8 : ℕ) : ℕ∞) := by
    have : N + N * (d * t) < t ^ 8 := by
      have h1 : N + N * (d * t) = (d * t + 1) * (d * t + 1) := by rw [hN]; ring
      have h2 : d * t + 1 ≤ t * t + 1 := by
        have := Nat.mul_le_mul_right t hdt
        omega
      have h3 : (d * t + 1) * (d * t + 1) ≤ (t * t + 1) * (t * t + 1) := Nat.mul_le_mul h2 h2
      have h4 : (t * t + 1) * (t * t + 1) < t ^ 8 := by
        have e : (t * t + 1) * (t * t + 1) = t ^ 4 + 2 * t ^ 2 + 1 := by ring
        have h5 : t ^ 4 * 4 ≤ t ^ 4 * t ^ 4 := Nat.mul_le_mul_left _ (by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ t ^ 2 := Nat.pow_le_pow_left ht 2
            _ ≤ t ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num))
        have h6 : t ^ 2 ≤ t ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
        have h7 : 16 ≤ t ^ 4 := by
          calc 16 = 2 ^ 4 := by norm_num
            _ ≤ t ^ 4 := Nat.pow_le_pow_left ht 4
        have e2 : t ^ 8 = t ^ 4 * t ^ 4 := by ring
        omega
      omega
    exact_mod_cast this
  -- a vertex of `κ` outside `Y`
  obtain ⟨a, hka, haY⟩ : ∃ a, key S M u a = κ ∧ a ∉ Y := by
    by_contra hcon
    push_neg at hcon
    have : {a | key S M u a = κ} ⊆ Y := fun a ha => hcon a ha
    have h1 := (hbig κ hκ).trans (Set.encard_le_encard this)
    exact absurd (h1.trans hY) (not_le.mpr hY8)
  -- a vertex of `Ps` along an unbounded coordinate of `a`
  obtain ⟨b, hbP, hbm⟩ : ∃ b ∈ Ps, tpOf S M a b ∉ mask S M u a := by
    by_contra hcon
    push_neg at hcon
    have h1 : Ps.encard ≤ ((d * t : ℕ) : ℕ∞) :=
      (Set.encard_le_encard (fun b hb => hcon b hb)).trans (hdeg a)
    rw [hPc] at h1
    have : N ≤ d * t := by exact_mod_cast h1
    omega
  have hab : a ≠ b := fun h => haY (Or.inl (h ▸ hbP))
  have hkb : key S M u b = κ' := hPs hbP
  have hba : tpOf S M b a ∉ mask S M u b := by
    intro h
    apply haY
    right
    simp only [Set.mem_iUnion]
    exact ⟨b, hPf.mem_toFinset.mpr hbP, h⟩
  refine ⟨tpOf S M a b, ?_, ?_, ?_⟩
  · rw [← hka, ← hkb]
    exact Pre.compatK_of_tp hab
  · rw [← hka]
    exact hbm
  · rw [← hkb, tpOf_rev]
    exact hba

/-! ### The finite choices and the pumping lemma -/

theorem d_le_s0 (d : ℕ) : d ≤ s0 d := by
  unfold s0
  calc d ≤ 2 ^ d := Nat.lt_two_pow_self.le
    _ ≤ 2 ^ (4 * (d + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem sixteen_le_s0 (d : ℕ) : 16 ≤ s0 d := by
  unfold s0
  have h1 : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos d)
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ (4 * (d + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The finite choices** of the paragraphs "Choosing vertices to copy" and "Filling the tail",
with their sizes. -/
theorem exists_pre [Nonempty A] {d c x : ℕ} (hd : Fintype.card (Ty S) ≤ d) (hx : s0 d ≤ x)
    {u : A → ℕ} {t : ℕ} (hF : Final S M c x u t) :
    ∃ P : Pre S A M u t, P.H.card ≤ t ^ 2 ∧ P.X.card ≤ 2 * t ^ 4 ∧ P.Sel.card ≤ 3 * t ^ 3 := by
  have hs : s0 d ≤ t := hx.trans hF.xt
  have hK : Fintype.card (Key S) ≤ t := (card_Key_le_s0 hd).trans hs
  have hdt : d ≤ t := (d_le_s0 d).trans hs
  have ht16 : 16 ≤ t := (sixteen_le_s0 d).trans hs
  have hb : ∀ a, u a ≤ t := hF.hi
  -- the core and the marked set
  have hH2 : (Hs S M u t).encard ≤ ((t ^ 2 : ℕ) : ℕ∞) :=
    (encard_Hs_le (S := S) (M := M) u t).trans (by
      exact_mod_cast (show Fintype.card (Key S) * t ≤ t ^ 2 by
        rw [pow_two]; exact Nat.mul_le_mul_right t hK))
  have hHf : (Hs S M u t).Finite := Set.finite_of_encard_le_coe hH2
  have hX2 : (Xs S M u t).encard ≤ ((2 * t ^ 4 : ℕ) : ℕ∞) := by
    refine (encard_Xs_le (S := S) (M := M) u t t d hb hd hHf).trans ?_
    have h1 : (Hs S M u t).encard * ((d * t : ℕ) : ℕ∞) ≤ ((t ^ 2 * (t * t) : ℕ) : ℕ∞) := by
      rw [Nat.cast_mul (t ^ 2)]
      exact mul_le_mul' hH2 (by exact_mod_cast Nat.mul_le_mul_right t hdt)
    have h2 : Fintype.card (Key S) ^ 2 * d * t ≤ t ^ 2 * t * t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.pow_le_pow_left hK 2) hdt)
    calc (Hs S M u t).encard * ((d * t : ℕ) : ℕ∞) +
          ((Fintype.card (Key S) ^ 2 * d * t : ℕ) : ℕ∞)
        ≤ ((t ^ 2 * (t * t) : ℕ) : ℕ∞) + ((t ^ 2 * t * t : ℕ) : ℕ∞) :=
          add_le_add h1 (by exact_mod_cast h2)
      _ = ((2 * t ^ 4 : ℕ) : ℕ∞) := by
          rw [← Nat.cast_add]
          congr 1
          ring
  have hXf : (Xs S M u t).Finite := Set.finite_of_encard_le_coe hX2
  have h48 : 2 * t ^ 4 * t < t ^ 8 := by
    have e : t ^ 8 = t ^ 5 * t ^ 3 := by ring
    have e2 : 2 * t ^ 4 * t = t ^ 5 * 2 := by ring
    rw [e, e2]
    apply (Nat.mul_lt_mul_left (by positivity)).mpr
    calc 2 < 16 ^ 3 := by norm_num
      _ ≤ t ^ 3 := Nat.pow_le_pow_left ht16 3
  have hX8 : (Xs S M u t).encard < ((t ^ 8 : ℕ) : ℕ∞) := by
    refine lt_of_le_of_lt hX2 ?_
    have : 2 * t ^ 4 < t ^ 8 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) h48
    exact_mod_cast this
  have hbig : ∀ κ ∈ Lk S M u t, ((t ^ 8 : ℕ) : ℕ∞) ≤ cs S M u κ := by
    intro κ hκ
    rcases hF.gapC κ with h | h
    · exact absurd h (mem_Lk.mp hκ).2
    · exact h
  have a0 : A := Classical.arbitrary A
  -- representatives of the tail classes
  have hrep : ∀ κ : Key S, ∃ a : A, κ ∈ Lk S M u t → key S M u a = κ ∧ a ∈ Os S M u t := by
    intro κ
    by_cases hκ : κ ∈ Lk S M u t
    · obtain ⟨a, ha, hO⟩ := exists_Os_of_large u t κ (mem_Lk.mp hκ).2
        (lt_of_lt_of_le hX8 (hbig κ hκ))
      exact ⟨a, fun _ => ⟨ha, hO⟩⟩
    · exact ⟨a0, fun h => absurd h hκ⟩
  choose rep hrep using hrep
  -- witnesses of the large edge classes with a fixed type
  have hwit : ∀ z : Key S × Ty S × Key S, ∃ a : A,
      (z.1 ∈ Lk S M u t ∧ z.2.1 ∈ z.1.2.2 ∧ ¬ EC S M u z.1 z.2.1 z.2.2 ≤ t) →
        a ∈ Os S M u t ∧ ∃ b, key S M u a = z.1 ∧ key S M u b = z.2.2 ∧ tpOf S M a b = z.2.1 := by
    rintro ⟨κ, τ, κ'⟩
    by_cases hz : κ ∈ Lk S M u t ∧ τ ∈ κ.2.2 ∧ ¬ EC S M u κ τ κ' ≤ t
    · have hE8 : ((t ^ 8 : ℕ) : ℕ∞) ≤ EC S M u κ τ κ' := (hF.gapE κ τ κ').resolve_left hz.2.2
      have hlt : (Xs S M u t).encard * (t : ℕ∞) < EC S M u κ τ κ' := by
        refine lt_of_lt_of_le ?_ hE8
        calc (Xs S M u t).encard * (t : ℕ∞) ≤ ((2 * t ^ 4 : ℕ) : ℕ∞) * (t : ℕ∞) :=
              mul_le_mul' hX2 le_rfl
          _ < ((t ^ 8 : ℕ) : ℕ∞) := by
              rw [← Nat.cast_mul]
              exact_mod_cast h48
      obtain ⟨a, b', h1, h2, h3, h4⟩ := exists_Os_of_large_edge u t t hb κ κ' τ hz.2.1
        (mem_Lk.mp hz.1).2 hXf hlt
      exact ⟨a, fun _ => ⟨h4, b', h1, h2, h3⟩⟩
    · exact ⟨a0, fun h => absurd h hz⟩
  choose wit hwit using hwit
  -- the vertices provided by Test 1
  have ht1 : ∀ p : A × Ty S, ∃ q : A × A, (cs S M u (key S M u p.1) ≤ t →
      p.2 ∉ mask S M u p.1 → key S M u q.1 = key S M u p.1 ∧ q.2 ∈ Os S M u t ∧
        tpOf S M q.1 q.2 = p.2) := by
    rintro ⟨h, τ⟩
    by_cases hc : cs S M u (key S M u h) ≤ t ∧ τ ∉ mask S M u h
    · obtain ⟨h0, a, h1, h2, h3⟩ := hF.tests.1 h hc.1 τ hc.2
      exact ⟨(h0, a), fun _ _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨(a0, a0), fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose t1f ht1f using ht1
  -- destinations (Test 2)
  have hdest : ∀ (κ : Key S) (τ : Ty S), ∃ κ' : Key S, (κ ∈ Lk S M u t → τ ∉ κ.2.2 →
      κ' ∈ Lk S M u t ∧ compatK S κ τ κ' ∧
        (τ.rev ∉ κ'.2.2 ∨ ((t ^ 8 : ℕ) : ℕ∞) ≤ EC S M u κ τ κ')) := by
    intro κ τ
    by_cases hc : κ ∈ Lk S M u t ∧ τ ∉ κ.2.2
    · obtain ⟨⟨a, ha⟩, hl⟩ := mem_Lk.mp hc.1
      have hτ : τ ∉ mask S M u a := by
        rw [show mask S M u a = κ.2.2 from congrArg (fun κ : Key S => κ.2.2) ha]
        exact hc.2
      obtain ⟨b, hb', hcomp, hor⟩ := hF.tests.2 a (by rw [ha]; exact hl) τ hτ
      refine ⟨key S M u b, fun _ _ => ⟨key_mem_Lk hb', ?_, ?_⟩⟩
      · rw [← ha]
        exact hcomp
      · rw [← ha]
        exact hor
    · exact ⟨κ, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose dest hdest using hdest
  -- default types
  have hdflt : ∀ κ κ' : Key S, ∃ τ : Ty S, (κ ∈ Lk S M u t → κ' ∈ Lk S M u t →
      compatK S κ τ κ' ∧ τ ∉ κ.2.2 ∧ τ.rev ∉ κ'.2.2) := by
    intro κ κ'
    by_cases hc : κ ∈ Lk S M u t ∧ κ' ∈ Lk S M u t
    · obtain ⟨τ, hτ⟩ := exists_dflt u t d hd hdt (by omega) hb hF.gapC κ κ' hc.1 hc.2
      exact ⟨τ, fun _ _ => hτ⟩
    · exact ⟨tpOf S M a0 a0, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose dflt hdflt using hdflt
  -- the sets
  let H := hHf.toFinset
  let X := hXf.toFinset
  let W := Finset.univ.filter (fun z : Key S × Ty S × Key S =>
    z.1 ∈ Lk S M u t ∧ z.2.1 ∈ z.1.2.2 ∧ ¬ EC S M u z.1 z.2.1 z.2.2 ≤ t)
  let T1 := (H ×ˢ (Finset.univ : Finset (Ty S))).filter (fun p => p.2 ∉ mask S M u p.1)
  let Sel := (Lk S M u t).image rep ∪ W.image wit ∪ T1.image (fun p => (t1f p).2)
  have memH : ∀ a, a ∈ H ↔ cs S M u (key S M u a) ≤ t := fun a => hHf.mem_toFinset
  refine ⟨⟨H, X, Sel, memH, fun a => hXf.mem_toFinset, ?_, ?_, ?_, ?_, dest, ?_, dflt, ?_⟩,
    ?_, ?_, ?_⟩
  · -- selected vertices are unmarked tail vertices
    intro a ha
    simp only [Sel, Finset.mem_union, Finset.mem_image] at ha
    rcases ha with (⟨κ, hκ, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨p, hp, rfl⟩
    · exact (hrep κ hκ).2
    · exact (hwit z (Finset.mem_filter.mp hz).2).1
    · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      have hpH : p.1 ∈ H := (Finset.mem_product.mp hp1).1
      exact (ht1f p ((memH p.1).mp hpH) hp2).2.1
  · intro κ hκ
    have hs : rep κ ∈ Sel := by
      simp only [Sel, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl ⟨κ, hκ, rfl⟩)
    exact ⟨rep κ, hs, (hrep κ hκ).1⟩
  · intro κ hκ τ κ' hτ hE
    have hz : (κ, τ, κ') ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hκ, hτ, hE⟩
    obtain ⟨-, b, h1, h2, h3⟩ := hwit (κ, τ, κ') ⟨hκ, hτ, hE⟩
    have hs : wit (κ, τ, κ') ∈ Sel := by
      simp only [Sel, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨_, hz, rfl⟩)
    exact ⟨wit (κ, τ, κ'), hs, b, h1, h2, h3⟩
  · intro h hh τ hτ
    have hp : (h, τ) ∈ T1 := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hh, Finset.mem_univ _⟩, hτ⟩
    obtain ⟨h1, -, h3⟩ := ht1f (h, τ) ((memH h).mp hh) hτ
    refine ⟨(t1f (h, τ)).1, ?_, (t1f (h, τ)).2, ?_, h1, h3⟩
    · rw [memH, h1]
      exact (memH h).mp hh
    · simp only [Sel, Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨(h, τ), hp, rfl⟩
  · intro κ hκ τ hτ
    exact hdest κ τ hκ hτ
  · intro κ hκ κ' hκ'
    exact hdflt κ κ' hκ hκ'
  · -- |H| ≤ t²
    have : (H.card : ℕ∞) ≤ ((t ^ 2 : ℕ) : ℕ∞) := by
      rw [← hHf.encard_eq_coe_toFinset_card]
      exact hH2
    exact_mod_cast this
  · have : (X.card : ℕ∞) ≤ ((2 * t ^ 4 : ℕ) : ℕ∞) := by
      rw [← hXf.encard_eq_coe_toFinset_card]
      exact hX2
    exact_mod_cast this
  · -- |Sel| ≤ 3 t³
    have hH' : H.card ≤ t ^ 2 := by
      have : (H.card : ℕ∞) ≤ ((t ^ 2 : ℕ) : ℕ∞) := by
        rw [← hHf.encard_eq_coe_toFinset_card]
        exact hH2
      exact_mod_cast this
    have c1 : ((Lk S M u t).image rep).card ≤ t :=
      Finset.card_image_le.trans ((Finset.card_le_univ _).trans hK)
    have c2 : (W.image wit).card ≤ t ^ 3 := by
      refine Finset.card_image_le.trans ((Finset.card_le_univ _).trans ?_)
      rw [Fintype.card_prod (Key S) (Ty S × Key S), Fintype.card_prod (Ty S) (Key S)]
      calc Fintype.card (Key S) * (Fintype.card (Ty S) * Fintype.card (Key S)) ≤ t * (t * t) :=
            Nat.mul_le_mul hK (Nat.mul_le_mul (hd.trans hdt) hK)
        _ = t ^ 3 := by ring
    have c3 : (T1.image (fun p => (t1f p).2)).card ≤ t ^ 3 := by
      refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
      rw [Finset.card_product, Finset.card_univ]
      calc H.card * Fintype.card (Ty S) ≤ t ^ 2 * t := Nat.mul_le_mul hH' (hd.trans hdt)
        _ = t ^ 3 := by ring
    have ht3 : t ≤ t ^ 3 := Nat.le_self_pow (by norm_num) t
    calc Sel.card ≤ ((Lk S M u t).image rep ∪ W.image wit).card +
          (T1.image (fun p => (t1f p).2)).card := Finset.card_union_le _ _
      _ ≤ ((Lk S M u t).image rep).card + (W.image wit).card +
          (T1.image (fun p => (t1f p).2)).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 3 * t ^ 3 := by omega

/-- **Lemma `alg:quant:pump`** (one level). For every model `M` of a normal system `S`, of any
cardinality, and every `x ≥ s₀`, there are thresholds `u` with the rounding gap of exponent `c`
and a node of a certificate that passes the local checks, whose computed profiles are the rounded
profiles of the corresponding vertices, which counts every set of unary types exactly up to `x`
and as infinite from `t²` on, and has size at most `t²⁶`, for some
`x ≤ t ≤ x^{D F (6 D F)^{s₀}}`, `F = c^{d+1}`. -/
theorem pump_node [Nonempty A] (hS : S.WF) (hM : S.Holds M) {d : ℕ}
    (hd : Fintype.card (Ty S) ≤ d) (hN0 : S.N0.card ≤ d) (c : ℕ) (hc : 1 ≤ c) (x : ℕ)
    (hx : s0 d ≤ x) :
    ∃ (u : A → ℕ) (t : ℕ) (P : Pre S A M u t), GapAt S M c u ∧ (∀ a, x ≤ u a ∧ u a ≤ t) ∧
      x ≤ t ∧ t ≤ x ^ (DD d * c ^ (d + 1) * (6 * DD d * c ^ (d + 1)) ^ s0 d) ∧ P.node.OK ∧
      (∀ i τ, P.node.profH i τ = rprof S M u (P.hv i) τ) ∧
      (∀ ρ τ, P.node.profR ρ τ = rprof S M u (P.rv ρ) τ) ∧
      (∀ U : UT S → Prop,
        ({a | U (utOf S M a)}.encard ≤ x → P.node.cnt U = {a | U (utOf S M a)}.encard) ∧
        (((t ^ 2 : ℕ) : ℕ∞) < {a | U (utOf S M a)}.encard → P.node.cnt U = ⊤)) ∧
      P.node.size ≤ t ^ 26 ∧ P.nH + P.nR ≤ t ^ 8 := by
  obtain ⟨u, t, hF, htx⟩ := pump_state (M := M) hd c hc x hx
  obtain ⟨P, hH, hX, hSel⟩ := exists_pre hd hx hF
  have hs : s0 d ≤ t := hx.trans hF.xt
  have hK : Fintype.card (Key S) ≤ t := (card_Key_le_s0 hd).trans hs
  have hdt : d ≤ t := (d_le_s0 d).trans hs
  have ht16 : 16 ≤ t := (sixteen_le_s0 d).trans hs
  have hu1 : ∀ a, 1 ≤ u a := fun a => le_trans (by omega) ((sixteen_le_s0 d).trans
    (hx.trans (hF.lo a)))
  obtain ⟨hsize, hcount⟩ := P.size_le d hd hN0 hdt ht16 hF.hi
    ((Finset.card_le_univ _).trans hK) hH hX hSel
  refine ⟨u, t, P, hF.gap, fun a => ⟨hF.lo a, hF.hi a⟩, hF.xt, htx,
    P.node_OK hS hM hu1 (by omega), P.profH_eq, P.profR_eq, fun U => ⟨?_, ?_⟩, hsize, hcount⟩
  · intro hU
    exact P.cnt_small U (hU.trans (by exact_mod_cast hF.xt))
  · intro hU
    by_contra hne
    have hall : ∀ a, U (utOf S M a) → cs S M u (key S M u a) ≤ t := by
      intro a ha
      by_contra hl
      exact hne (P.cnt_top U ha hl)
    have h1 : {a | U (utOf S M a)}.encard ≤ (P.H : Set A).encard := by
      apply Set.encard_le_encard
      intro a ha
      exact (P.memH a).mpr (hall a ha)
    rw [Set.encard_coe_eq_coe_finsetCard] at h1
    have h2 : (P.H.card : ℕ∞) ≤ ((t ^ 2 : ℕ) : ℕ∞) := by exact_mod_cast hH
    exact absurd (h1.trans h2) (not_le.mpr hU)
end AlgUpper

end OpenProblems
