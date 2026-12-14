import CQC.Final.Universal

/-!
# The halting reduction is primitive recursive

`primrec_wCode`: the code of the wrapper machine is a primitive recursive function of the letter
indices of the input word (the simulation table is a constant list). `primrec_wIdx`: the letter
indices of the input word for `n` are a primitive recursive function of `n` (the binary digits of
`n`, reversed, after a constant). Hence `primrec_uCode`.
-/

open Turing

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace CQC.Embed

variable {Γ₀ Λ₀ : Type} [Inhabited Γ₀] [Inhabited Λ₀] [Fintype Γ₀] [DecidableEq Γ₀]
  [DecidableEq Λ₀] (M₀ : TM0.Machine Γ₀ Λ₀) (S₀ : Finset Λ₀)

/-- The simulation table, as a constant list. -/
noncomputable def uTable : List (ℕ × ℕ × ℕ) :=
  (List.range (S₀.card * Fintype.card Γ₀)).map
    (fun j => uEntry M₀ S₀ (j / Fintype.card Γ₀) (j % Fintype.card Γ₀))

theorem uEntry_eq_table (q s : ℕ) : uEntry M₀ S₀ q s =
    if q < S₀.card ∧ s < Fintype.card Γ₀ then
      (uTable M₀ S₀).getD (q * Fintype.card Γ₀ + s) (0, 0, 1) else (0, 0, 1) := by
  split_ifs with h
  · obtain ⟨hq, hs⟩ := h
    have hidx : q * Fintype.card Γ₀ + s < S₀.card * Fintype.card Γ₀ := by
      calc q * Fintype.card Γ₀ + s < (q + 1) * Fintype.card Γ₀ := by rw [add_mul, one_mul]; omega
        _ ≤ S₀.card * Fintype.card Γ₀ := Nat.mul_le_mul_right _ hq
    rw [uTable, List.getD_eq_getElem _ _ (by simpa using hidx), List.getElem_map,
      List.getElem_range]
    have hG : 0 < Fintype.card Γ₀ := by omega
    congr 1
    · exact (Nat.div_eq_of_lt_le (by rw [mul_comm]; omega)
        (by rw [add_mul, one_mul, mul_comm]; omega)).symm
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  · unfold uEntry
    by_cases hq : q < S₀.card
    · rw [dif_pos hq, dif_neg (fun hs => h ⟨hq, hs⟩)]
    · rw [dif_neg hq]

theorem primrec_uEntry : Primrec₂ (uEntry M₀ S₀) := by
  have : Primrec₂ (fun q s => if q < S₀.card ∧ s < Fintype.card Γ₀ then
      (uTable M₀ S₀).getD (q * Fintype.card Γ₀ + s) (0, 0, 1) else (0, 0, 1)) := by
    refine Primrec.ite ?_ ?_ (Primrec.const _)
    · exact PrimrecPred.and (Primrec.nat_lt.comp Primrec.fst (Primrec.const _))
        (Primrec.nat_lt.comp Primrec.snd (Primrec.const _))
    · exact (Primrec.list_getD _).comp (Primrec.const _)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.fst (Primrec.const _)) Primrec.snd)
  exact this.of_eq fun q s => (uEntry_eq_table M₀ S₀ q s).symm

theorem primrec_wEntry :
    Primrec (fun x : List ℕ × ℕ × ℕ => wEntry M₀ S₀ x.1 x.2.1 x.2.2) := by
  have hq : Primrec (fun x : List ℕ × ℕ × ℕ => x.2.1) := Primrec.fst.comp Primrec.snd
  have hs : Primrec (fun x : List ℕ × ℕ × ℕ => x.2.2) := Primrec.snd.comp Primrec.snd
  have hw : Primrec (fun x : List ℕ × ℕ × ℕ => x.1) := Primrec.fst
  have hlen : Primrec (fun x : List ℕ × ℕ × ℕ => x.1.length) := Primrec.list_length.comp hw
  refine Primrec.of_eq (f := fun x : List ℕ × ℕ × ℕ =>
    if x.2.1 < S₀.card then uEntry M₀ S₀ x.2.1 x.2.2
    else if x.2.1 = S₀.card then (S₀.card, x.2.2, 1)
    else if x.2.1 < S₀.card + 1 + x.1.length then
      ((if x.2.1 + 1 < S₀.card + 1 + x.1.length then x.2.1 + 1 else S₀.card + 1 + x.1.length),
        x.1.getD (x.2.1 - (S₀.card + 1)) 0, 2)
    else ((if x.2.1 + 1 < S₀.card + 1 + 2 * x.1.length then x.2.1 + 1 else qIdx S₀ default),
      x.2.2, 0)) ?_ (fun x => rfl)
  have hq1 : Primrec (fun x : List ℕ × ℕ × ℕ => x.2.1 + 1) :=
    Primrec.nat_add.comp hq (Primrec.const 1)
  have hA : Primrec (fun x : List ℕ × ℕ × ℕ => S₀.card + 1 + x.1.length) :=
    Primrec.nat_add.comp (Primrec.const _) hlen
  have hB : Primrec (fun x : List ℕ × ℕ × ℕ => S₀.card + 1 + 2 * x.1.length) :=
    Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_mul.comp (Primrec.const 2) hlen)
  refine Primrec.ite (Primrec.nat_lt.comp hq (Primrec.const _))
    ((primrec_uEntry M₀ S₀).comp hq hs) ?_
  refine Primrec.ite (Primrec.eq.comp hq (Primrec.const _))
    (Primrec.pair (Primrec.const _) (Primrec.pair hs (Primrec.const _))) ?_
  refine Primrec.ite (Primrec.nat_lt.comp hq hA) ?_ ?_
  · refine Primrec.pair (Primrec.ite (Primrec.nat_lt.comp hq1 hA) hq1 hA) (Primrec.pair ?_
      (Primrec.const _))
    exact (Primrec.list_getD 0).comp hw (Primrec.nat_sub.comp hq (Primrec.const _))
  · exact Primrec.pair (Primrec.ite (Primrec.nat_lt.comp hq1 hB) hq1 (Primrec.const _))
      (Primrec.pair hs (Primrec.const _))

/-- **The wrapper code is primitive recursive in the word.** -/
theorem primrec_wCode : Primrec (wCode M₀ S₀) := by
  have hlen : Primrec (fun ws : List ℕ => ws.length) := Primrec.list_length
  have h1 : Primrec (fun ws : List ℕ => S₀.card + 2 * ws.length) :=
    Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_mul.comp (Primrec.const 2) hlen)
  have h4 : Primrec (fun ws : List ℕ => if ws = [] then qIdx S₀ default else S₀.card + 1) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const [])) (Primrec.const _)
      (Primrec.const _)
  have h6 : Primrec (fun ws : List ℕ =>
      (List.range ((S₀.card + 1 + 2 * ws.length) * (Fintype.card Γ₀ - 1 + 1))).map
        (fun j => wEntry M₀ S₀ ws (j / (Fintype.card Γ₀ - 1 + 1))
          (j % (Fintype.card Γ₀ - 1 + 1)))) := by
    refine Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_mul.comp (Primrec.const 2) hlen))
      (Primrec.const _))) ?_
    exact (primrec_wEntry M₀ S₀).comp (Primrec.pair Primrec.fst (Primrec.pair
      (Primrec.nat_div.comp Primrec.snd (Primrec.const _))
      (Primrec.nat_mod.comp Primrec.snd (Primrec.const _))))
  exact Primrec.pair h1 (Primrec.pair (Primrec.const _) (Primrec.pair (Primrec.const _)
    (Primrec.pair h4 (Primrec.pair (Primrec.const _) h6))))

end CQC.Embed

namespace CQC.Univ

open Embed PartrecToTM2

/-! ### Binary digits -/

/-- The binary digits of `n`, least significant first. -/
def digs : ℕ → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 = 1) :: digs ((n + 1) / 2)

theorem digs_pos {n : ℕ} (h : 0 < n) : digs n = decide (n % 2 = 1) :: digs (n / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [digs]

theorem trNum_bit1 (m : Num) : trNum (Num.bit1 m) = Γ'.bit1 :: trNum m := by
  cases m <;> rfl

theorem trNum_bit0 (m : Num) (hm : m ≠ 0) : trNum (Num.bit0 m) = Γ'.bit0 :: trNum m := by
  cases m with
  | zero => exact absurd rfl hm
  | pos p => rfl

theorem ofNat'_ne_zero {m : ℕ} (h : 0 < m) : Num.ofNat' m ≠ 0 := by
  intro h0
  have := congrArg (fun x : Num => (x : ℕ)) h0
  simp only [Num.ofNat'_eq, Num.to_of_nat, Num.cast_zero] at this
  omega

theorem trNat_eq (n : ℕ) : trNat n = (digs n).map (fun b => cond b Γ'.bit1 Γ'.bit0) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [digs]
    · have hbit : Nat.bit (decide (n % 2 = 1)) (n / 2) = n := by
        rw [Nat.bit_val]
        cases h : decide (n % 2 = 1) <;> simp at h <;> simp <;> omega
      have hlt : n / 2 < n := Nat.div_lt_self hn (by norm_num)
      have key : trNum (Num.ofNat' n) =
          cond (decide (n % 2 = 1)) Γ'.bit1 Γ'.bit0 :: trNum (Num.ofNat' (n / 2)) := by
        conv_lhs => rw [← hbit]
        rw [Num.ofNat'_bit]
        cases hb : decide (n % 2 = 1)
        · simp only [cond_false]
          rw [trNum_bit0]
          apply ofNat'_ne_zero
          simp at hb
          omega
        · simp only [cond_true]
          rw [trNum_bit1]
      rw [digs_pos hn, List.map_cons, ← ih _ hlt]
      unfold trNat
      rw [← Num.ofNat'_eq, ← Num.ofNat'_eq, key]

/-- One step of the digit computation. -/
def digStep (p : ℕ × List Bool) : ℕ × List Bool :=
  if p.1 = 0 then p else (p.1 / 2, p.2 ++ [decide (p.1 % 2 = 1)])

theorem digStep_iter : ∀ k m (acc : List Bool), m ≤ k → digStep^[k] (m, acc) = (0, acc ++ digs m) := by
  intro k
  induction k with
  | zero =>
    intro m acc hm
    obtain rfl : m = 0 := by omega
    simp [digs]
  | succ k ih =>
    intro m acc hm
    rw [Function.iterate_succ_apply]
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · have : digStep (0, acc) = (0, acc) := by simp [digStep]
      rw [this, ih 0 acc (by omega)]
    · have : digStep (m, acc) = (m / 2, acc ++ [decide (m % 2 = 1)]) := by
        simp [digStep, hpos.ne']
      rw [this, ih _ _ (by omega), digs_pos hpos]
      simp

theorem digs_eq_iterate (n : ℕ) : digs n = (digStep^[n] (n, [])).2 := by
  rw [digStep_iter n n [] le_rfl]
  simp

theorem primrec_digs : Primrec digs := by
  have hstep : Primrec digStep := by
    refine Primrec.of_eq (f := fun p : ℕ × List Bool =>
      if p.1 = 0 then p else (p.1 / 2, p.2 ++ [decide (p.1 % 2 = 1)])) ?_ (fun p => rfl)
    refine Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) Primrec.id ?_
    refine Primrec.pair (Primrec.nat_div.comp Primrec.fst (Primrec.const 2)) ?_
    refine Primrec.list_concat.comp Primrec.snd ?_
    exact (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2))
      (Primrec.const 1)).decide
  have : Primrec (fun n : ℕ => (digStep^[n] (n, [])).2) :=
    Primrec.snd.comp (Primrec.nat_iterate Primrec.id
      (Primrec.pair Primrec.id (Primrec.const [])) (hstep.comp Primrec.snd).to₂)
  exact this.of_eq fun n => (digs_eq_iterate n).symm

/-! ### The input word -/

/-- The cells of the input word. -/
def cell (top : Bool) (a : Γ') : G0 := (top, Function.update (fun _ => none) K'.main (some a))

theorem wU_eq (n : ℕ) :
    wU n = cell true Γ'.cons :: (trNat n).reverse.map (cell false) := by
  unfold wU TM2to1.trInit
  simp only [trList]
  rw [List.reverse_append]
  rfl

theorem wIdx_eq (n : ℕ) : wIdx n = gIdx (cell true Γ'.cons) ::
    (digs n).reverse.map (fun b => if b then gIdx (cell false Γ'.bit1)
      else gIdx (cell false Γ'.bit0)) := by
  unfold wIdx
  rw [wU_eq, trNat_eq]
  simp only [List.map_cons, List.map_reverse, List.map_map, List.cons.injEq, true_and]
  congr 1
  apply List.map_congr_left
  intro b _
  cases b <;> rfl

theorem primrec_wIdx : Primrec wIdx := by
  refine Primrec.of_eq ?_ (fun n => (wIdx_eq n).symm)
  refine Primrec.list_cons.comp (Primrec.const _) ?_
  refine Primrec.list_map (Primrec.list_reverse.comp primrec_digs) ?_
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true)) (Primrec.const _)
    (Primrec.const _)

/-- **The halting reduction is primitive recursive.** -/
theorem primrec_uCode : Primrec uCode :=
  (primrec_wCode M0 S0).comp primrec_wIdx

/-- The many-one reduction of the halting problem for partial recursive codes. -/
noncomputable def haltRed (c : Nat.Partrec.Code) : MCode := uCode (Nat.pair (Encodable.encode c) 0)

theorem computable_haltRed : Computable haltRed :=
  (primrec_uCode.comp (Primrec₂.natPair.comp Primrec.encode (Primrec.const 0))).to_comp

/-- **Blank-tape halting of the note's machines is undecidable** (the hypothesis
`¬ ComputablePred haltsCode` of `theorem1_undecidable` is a theorem). -/
theorem haltsCode_not_computable : ¬ ComputablePred haltsCode := fun h =>
  ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible ⟨haltRed, computable_haltRed, code_eval_dom_iff⟩ h)

end CQC.Univ
