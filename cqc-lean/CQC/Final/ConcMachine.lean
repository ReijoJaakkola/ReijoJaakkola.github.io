import CQC.Final.ConcQ

/-!
# The rule system of a coded machine, with natural-number data

Symbols of the machine `c.decode` are coded by `symCode`. This file defines the corresponding
operations on codes (`cNb`, `cLU`, `cOut`, `incP`, `cLiveB`, `cValidB`), the list of all symbol
codes `cSyms`, the list of words `cWords` and the list of coded rules `crules`, and proves that
they correspond to the definitions of `Machine.lean`:
`mem_crules : x ∈ crules c ↔ ∃ ρ ∈ c.decode.rules, rcode ρ = x` and `nodup_crules`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace CQC

namespace Conc

open Machine

/-! ### Symbol codes -/

def sL (n : ℕ) : ℕ := n.unpair.1
def sH (n : ℕ) : ℕ := n.unpair.2.unpair.1
def sLf (n : ℕ) : ℕ := n.unpair.2.unpair.2.unpair.1
def sRf (n : ℕ) : ℕ := n.unpair.2.unpair.2.unpair.2.unpair.1
def sP (n : ℕ) : ℕ := n.unpair.2.unpair.2.unpair.2.unpair.2
def mkS (l h x y p : ℕ) : ℕ := Nat.pair l (Nat.pair h (Nat.pair x (Nat.pair y p)))

@[simp] theorem sL_mkS (l h x y p : ℕ) : sL (mkS l h x y p) = l := by simp [sL, mkS]
@[simp] theorem sH_mkS (l h x y p : ℕ) : sH (mkS l h x y p) = h := by simp [sH, mkS]
@[simp] theorem sLf_mkS (l h x y p : ℕ) : sLf (mkS l h x y p) = x := by simp [sLf, mkS]
@[simp] theorem sRf_mkS (l h x y p : ℕ) : sRf (mkS l h x y p) = y := by simp [sRf, mkS]
@[simp] theorem sP_mkS (l h x y p : ℕ) : sP (mkS l h x y p) = p := by simp [sP, mkS]

theorem mkS_acc (n : ℕ) : mkS (sL n) (sH n) (sLf n) (sRf n) (sP n) = n := by
  simp [mkS, sL, sH, sLf, sRf, sP, Nat.pair_unpair]

theorem mkS_lt {l h x y p L H X Y P : ℕ} (hl : l < L) (hh : h < H) (hx : x < X) (hy : y < Y)
    (hp : p < P) : mkS l h x y p < mkS L H X Y P := by
  unfold mkS
  have h1 : Nat.pair y p < Nat.pair Y P :=
    (Nat.pair_lt_pair_left p hy).trans (Nat.pair_lt_pair_right Y hp)
  have h2 : Nat.pair x (Nat.pair y p) < Nat.pair X (Nat.pair Y P) :=
    (Nat.pair_lt_pair_left _ hx).trans (Nat.pair_lt_pair_right X h1)
  have h3 : Nat.pair h (Nat.pair x (Nat.pair y p)) < Nat.pair H (Nat.pair X (Nat.pair Y P)) :=
    (Nat.pair_lt_pair_left _ hh).trans (Nat.pair_lt_pair_right H h2)
  exact (Nat.pair_lt_pair_left _ hl).trans (Nat.pair_lt_pair_right L h3)

/-- The code of the head field. -/
def headCode {a : ℕ} : Option (Fin a) → ℕ
  | none => 0
  | some q => q.1 + 1

theorem headCode_eq_zero {a : ℕ} {h : Option (Fin a)} : headCode h = 0 ↔ h = none := by
  cases h <;> simp [headCode]

theorem headCode_lt {a : ℕ} (h : Option (Fin a)) : headCode h < a + 1 := by
  cases h with
  | none => simp [headCode]
  | some q => simp [headCode, q.2]

variable {a b : ℕ}

theorem symCode_eq (s : Sym (Fin a) (Fin b)) :
    symCode s = mkS s.letter.1 (headCode s.head) s.lf.toNat s.rf.toNat s.phase.1 := by
  rcases s with ⟨l, h, x, y, p⟩
  cases h <;> rfl

@[simp] theorem sL_symCode (s : Sym (Fin a) (Fin b)) : sL (symCode s) = s.letter.1 := by
  rw [symCode_eq]; simp
@[simp] theorem sH_symCode (s : Sym (Fin a) (Fin b)) : sH (symCode s) = headCode s.head := by
  rw [symCode_eq]; simp
@[simp] theorem sLf_symCode (s : Sym (Fin a) (Fin b)) : sLf (symCode s) = s.lf.toNat := by
  rw [symCode_eq]; simp
@[simp] theorem sRf_symCode (s : Sym (Fin a) (Fin b)) : sRf (symCode s) = s.rf.toNat := by
  rw [symCode_eq]; simp
@[simp] theorem sP_symCode (s : Sym (Fin a) (Fin b)) : sP (symCode s) = s.phase.1 := by
  rw [symCode_eq]; simp

theorem toNat_eq_one {x : Bool} : x.toNat = 1 ↔ x = true := by cases x <;> simp

/-! ### The machine on codes -/

section MachineCodes

variable (c : MCode)

def cBlank : ℕ := c.2.2.1 % (c.2.1 + 1)
def cStart : ℕ := c.2.2.2.1 % (c.1 + 1)
def cHalt (q : ℕ) : Bool := c.2.2.2.2.1.getD q false
def cT (q x : ℕ) : ℕ × ℕ × ℕ := c.2.2.2.2.2.getD (q * (c.2.1 + 1) + x) (0, 0, 1)
def cDq (q x : ℕ) : ℕ := (cT c q x).1 % (c.1 + 1)
def cDa (q x : ℕ) : ℕ := (cT c q x).2.1 % (c.2.1 + 1)
def cDm (q x : ℕ) : ℕ := (cT c q x).2.2

/-- The cell at offset `k - 2` of a word of symbol codes (blank outside). -/
def cNb (u : List ℕ) (k : ℕ) : ℕ × ℕ :=
  if 2 ≤ k ∧ k - 2 < u.length then (sL (u.getD (k - 2) 0), sH (u.getD (k - 2) 0))
  else (cBlank c, 0)

/-- `localUpdate` on cell codes. -/
def cLU (l x r : ℕ × ℕ) : ℕ × ℕ :=
  if x.2 ≠ 0 then
    (cDa c (x.2 - 1) x.1, if cDm c (x.2 - 1) x.1 = 1 then cDq c (x.2 - 1) x.1 + 1 else 0)
  else
    (x.1,
      if l.2 ≠ 0 then (if 2 ≤ cDm c (l.2 - 1) l.1 then cDq c (l.2 - 1) l.1 + 1 else 0)
      else if r.2 ≠ 0 then (if cDm c (r.2 - 1) r.1 = 0 then cDq c (r.2 - 1) r.1 + 1 else 0)
      else 0)

/-- `stepOut` on codes. -/
def cOut (u : List ℕ) (b : ℕ) : ℕ :=
  mkS (cLU c (cNb c u b) (cNb c u (b + 1)) (cNb c u (b + 2))).1
    (cLU c (cNb c u b) (cNb c u (b + 1)) (cNb c u (b + 2))).2
    (decide (b = 0)).toNat (decide (b = 2 ∧ u.length = 1)).toNat 0

/-- Live symbol codes. -/
def cLiveB (n : ℕ) : Bool := decide (sH n ≠ 0) && !cHalt c (sH n - 1)

/-- The initial symbol. -/
def cInit : ℕ := mkS (cBlank c) (cStart c + 1) 1 1 0

/-- `ValidStep` on codes. -/
def cValidP (u : List ℕ) (b : ℕ) : Prop :=
  1 ≤ u.length ∧ u.length ≤ b + 1 ∧ b ≤ 2 ∧
  (∀ n ∈ u, sP n = 15) ∧
  (∀ n ∈ u, sH n = 0 ∨ cLiveB c n = true) ∧
  u.countP (fun n => decide (sH n ≠ 0)) ≤ 1 ∧
  (∀ r < u.length, sLf (u.getD r 0) = 1 → r = 0) ∧
  (∀ r < u.length, sRf (u.getD r 0) = 1 → r + 1 = u.length) ∧
  (b < 2 → sLf (u.getD 0 0) = 1) ∧
  (u.length < b + 1 → sRf (u.getD (u.length - 1) 0) = 1)

/-- `ValidStep` on codes, as a Boolean. -/
def cValidB (u : List ℕ) (b : ℕ) : Bool :=
  decide (1 ≤ u.length) && decide (u.length ≤ b + 1) && decide (b ≤ 2) &&
  u.all (fun n => decide (sP n = 15)) &&
  u.all (fun n => decide (sH n = 0) || cLiveB c n) &&
  decide (u.countP (fun n => decide (sH n ≠ 0)) ≤ 1) &&
  (List.range u.length).all (fun r => !decide (sLf (u.getD r 0) = 1) || decide (r = 0)) &&
  (List.range u.length).all (fun r => !decide (sRf (u.getD r 0) = 1) || decide (r + 1 = u.length)) &&
  (!decide (b < 2) || decide (sLf (u.getD 0 0) = 1)) &&
  (!decide (u.length < b + 1) || decide (sRf (u.getD (u.length - 1) 0) = 1))

theorem cValidB_iff (u : List ℕ) (b : ℕ) : cValidB c u b = true ↔ cValidP c u b := by
  simp only [cValidB, cValidP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
    refine ⟨h1, h2, h3, h4, fun n hn => ?_, h6, fun r hr hl => ?_, fun r hr hl => ?_,
      fun hb => ?_, fun hb => ?_⟩
    · rcases h5 n hn with h | h
      · exact Or.inl h
      · exact Or.inr h
    · rcases h7 r hr with h | h
      · exact absurd hl h
      · exact h
    · rcases h8 r hr with h | h
      · exact absurd hl h
      · exact h
    · rcases h9 with h | h
      · exact absurd hb h
      · exact h
    · rcases h10 with h | h
      · exact absurd hb h
      · exact h
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun n hn => ?_⟩, h6⟩, fun r hr => ?_⟩, fun r hr => ?_⟩,
      ?_⟩, ?_⟩
    · rcases h5 n hn with h | h
      · exact Or.inl h
      · exact Or.inr h
    · by_cases hl : sLf (u.getD r 0) = 1
      · exact Or.inr (h7 r hr hl)
      · exact Or.inl hl
    · by_cases hl : sRf (u.getD r 0) = 1
      · exact Or.inr (h8 r hr hl)
      · exact Or.inl hl
    · by_cases hb : b < 2
      · exact Or.inr (h9 hb)
      · exact Or.inl hb
    · by_cases hb : u.length < b + 1
      · exact Or.inr (h10 hb)
      · exact Or.inl hb

end MachineCodes

/-! ### Correspondence with the decoded machine -/

/-- The symbols of the decoded machine. -/
abbrev SymC (c : MCode) : Type := Sym (Fin (c.1 + 1)) (Fin (c.2.1 + 1))

section Corr

variable (c : MCode)

theorem moveOf_eq_N {m : ℕ} : moveOf m = Move.N ↔ m = 1 := by
  rcases m with _ | _ | m <;> simp [moveOf]

theorem moveOf_eq_R {m : ℕ} : moveOf m = Move.R ↔ 2 ≤ m := by
  rcases m with _ | _ | m <;> simp [moveOf]

theorem moveOf_eq_L {m : ℕ} : moveOf m = Move.L ↔ m = 0 := by
  rcases m with _ | _ | m <;> simp [moveOf]

/-- Codes of cells. -/
def cellCode (x : Fin (c.2.1 + 1) × Option (Fin (c.1 + 1))) : ℕ × ℕ := (x.1.1, headCode x.2)

theorem decode_delta (q : Fin (c.1 + 1)) (x : Fin (c.2.1 + 1)) :
    (c.decode.delta q x).1.1 = cDq c q.1 x.1 ∧ (c.decode.delta q x).2.1.1 = cDa c q.1 x.1 ∧
      (c.decode.delta q x).2.2 = moveOf (cDm c q.1 x.1) := ⟨rfl, rfl, rfl⟩

theorem cNb_eq (w : List (SymC c)) (k : ℕ) :
    cNb c (w.map symCode) k = cellCode c (c.decode.nb w ((k : ℤ) - 2)) := by
  unfold cNb nb
  rw [List.length_map]
  by_cases hk : 2 ≤ k ∧ k - 2 < w.length
  · have hk' : 0 ≤ (k : ℤ) - 2 ∧ ((k : ℤ) - 2).toNat < w.length := by omega
    have e : ((k : ℤ) - 2).toNat = k - 2 := by omega
    rw [if_pos hk, dif_pos hk']
    simp only [cellCode]
    rw [List.getD_eq_getElem _ _ (by simpa using hk.2), List.getElem_map]
    simp [e]
  · have hk' : ¬ (0 ≤ (k : ℤ) - 2 ∧ ((k : ℤ) - 2).toNat < w.length) := by omega
    rw [if_neg hk, dif_neg hk']
    rfl

theorem cLU_eq (l x r : Fin (c.2.1 + 1) × Option (Fin (c.1 + 1))) :
    cLU c (cellCode c l) (cellCode c x) (cellCode c r) = cellCode c (c.decode.localUpdate l x r) := by
  rcases l with ⟨la, _ | lq⟩ <;> rcases x with ⟨xa, _ | xq⟩ <;> rcases r with ⟨ra, _ | rq⟩ <;>
    simp only [cLU, cellCode, headCode, localUpdate, ne_eq, Nat.add_sub_cancel,
      Nat.add_one_ne_zero, not_false_eq_true, not_true_eq_false, ite_true, ite_false,
      decode_delta, moveOf_eq_N, moveOf_eq_R, moveOf_eq_L] <;>
    (try split_ifs) <;> simp_all [headCode, decode_delta]

theorem cOut_eq (w : List (SymC c)) (b : ℕ) : cOut c (w.map symCode) b = symCode (c.decode.stepOut w b) := by
  have e1 : ((b + 1 : ℕ) : ℤ) - 2 = (b : ℤ) - 1 := by push_cast; ring
  have e2 : ((b + 2 : ℕ) : ℤ) - 2 = (b : ℤ) := by push_cast; ring
  unfold cOut
  rw [cNb_eq, cNb_eq, cNb_eq, e1, e2, cLU_eq, symCode_eq]
  simp only [stepOut, List.length_map, cellCode]
  rfl

/-- The phase increment on codes. -/
def incP (n : ℕ) : ℕ := mkS (sL n) (sH n) (sLf n) (sRf n) ((sP n + 1) % 16)

theorem incP_eq (s : SymC c) : incP (symCode s) = symCode (incPhase s) := by
  rw [incP, symCode_eq (incPhase s)]
  simp [incPhase]

theorem cLiveB_eq (s : SymC c) : cLiveB c (symCode s) = c.decode.live s := by
  rcases s with ⟨l, _ | q, x, y, p⟩ <;> simp [cLiveB, live, headCode, cHalt, MCode.decode]

theorem cInit_eq : cInit c = symCode c.decode.initSym := by
  rw [symCode_eq]
  rfl

/-- A list has at most one position with property `p` iff at most one element has `p`. -/
theorem countP_le_one_iff {β : Type} (p : β → Bool) : ∀ l : List β,
    l.countP p ≤ 1 ↔ ∀ i (hi : i < l.length) j (hj : j < l.length), p l[i] → p l[j] → i = j
  | [] => by simp
  | x :: l => by
    have ih := countP_le_one_iff p l
    by_cases hx : p x
    · rw [List.countP_cons_of_pos hx]
      constructor
      · intro h
        have h0 : l.countP p = 0 := by omega
        rw [List.countP_eq_zero] at h0
        intro i hi j hj hpi hpj
        rcases i with _ | i <;> rcases j with _ | j
        · rfl
        · exact absurd hpj (h0 _ (List.getElem_mem _))
        · exact absurd hpi (h0 _ (List.getElem_mem _))
        · exact absurd hpi (h0 _ (List.getElem_mem _))
      · intro h
        have h0 : l.countP p = 0 := by
          rw [List.countP_eq_zero]
          intro y hy hpy
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
          have := h 0 (by simp) (k + 1) (by simp; omega) hx hpy
          omega
        omega
    · rw [List.countP_cons_of_neg hx, ih]
      constructor
      · intro h i hi j hj hpi hpj
        rcases i with _ | i
        · exact absurd hpi hx
        rcases j with _ | j
        · exact absurd hpj hx
        have := h i (by simp at hi; omega) j (by simp at hj; omega) hpi hpj
        omega
      · intro h i hi j hj hpi hpj
        have := h (i + 1) (by simp; omega) (j + 1) (by simp; omega) hpi hpj
        omega

theorem cValidP_iff (w : List (SymC c)) (b : ℕ) : cValidP c (w.map symCode) b ↔ c.decode.ValidStep w b := by
  unfold cValidP ValidStep
  simp only [List.length_map, List.forall_mem_map, sP_symCode, sH_symCode, cLiveB_eq,
    headCode_eq_zero, List.countP_map]
  have hph : ∀ s : SymC c, s.phase.1 = 15 ↔ s.phase = 15 := fun s => by
    rw [Fin.ext_iff]; rfl
  have hcnt : w.countP ((fun n => decide (sH n ≠ 0)) ∘ symCode) ≤ 1 ↔
      ∀ r₁ (h₁ : r₁ < w.length) r₂ (h₂ : r₂ < w.length),
        (w[r₁].head).isSome = true → (w[r₂].head).isSome = true → r₁ = r₂ := by
    have e : ((fun n => decide (sH n ≠ 0)) ∘ symCode) = fun s : SymC c => (s.head).isSome := by
      funext s
      simp only [Function.comp_apply, sH_symCode, ne_eq, headCode_eq_zero]
      cases s.head <;> simp
    rw [e, countP_le_one_iff]
  have hget : ∀ r (hr : r < w.length), (w.map symCode).getD r 0 = symCode w[r] := by
    intro r hr
    rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_map]
  have hlf : (∀ r < w.length, sLf ((w.map symCode).getD r 0) = 1 → r = 0) ↔
      ∀ r (h : r < w.length), w[r].lf = true → r = 0 := by
    constructor
    · intro h r hr hl
      exact h r hr (by rw [hget r hr, sLf_symCode, toNat_eq_one]; exact hl)
    · intro h r hr hl
      rw [hget r hr, sLf_symCode, toNat_eq_one] at hl
      exact h r hr hl
  have hrf : (∀ r < w.length, sRf ((w.map symCode).getD r 0) = 1 → r + 1 = w.length) ↔
      ∀ r (h : r < w.length), w[r].rf = true → r + 1 = w.length := by
    constructor
    · intro h r hr hl
      exact h r hr (by rw [hget r hr, sRf_symCode, toNat_eq_one]; exact hl)
    · intro h r hr hl
      rw [hget r hr, sRf_symCode, toNat_eq_one] at hl
      exact h r hr hl
  simp only [hph, hcnt, hlf, hrf]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun hb h0 => ?_, fun hb h0 => ?_⟩
    · have := h9 hb
      rwa [hget 0 h0, sLf_symCode, toNat_eq_one] at this
    · have := h10 hb
      rwa [hget _ h0, sRf_symCode, toNat_eq_one] at this
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun hb => ?_, fun hb => ?_⟩
    · have h0 : 0 < w.length := by omega
      rw [hget 0 h0, sLf_symCode, toNat_eq_one]
      exact h9 hb h0
    · have h0 : w.length - 1 < w.length := by omega
      rw [hget _ h0, sRf_symCode, toNat_eq_one]
      exact h10 hb h0

theorem cValidB_eq (w : List (SymC c)) (b : ℕ) :
    cValidB c (w.map symCode) b = true ↔ c.decode.ValidStep w b := by
  rw [cValidB_iff, cValidP_iff]

end Corr

end Conc

end CQC
