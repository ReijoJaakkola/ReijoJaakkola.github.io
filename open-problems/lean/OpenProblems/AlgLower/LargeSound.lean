import OpenProblems.AlgLower.LargeSem
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Soundness of the system of Lemma `alg:lem:large`

In every structure, finite or infinite, satisfying `largeSys m`, the sort `A` has exactly
`exp₄(m) = 2^2^2^2^m` elements (`large_card`). The steps follow the proof of the manuscript:

* the labels identify `I` with the `m`-bit words (`lm_cover`, `lm_Iuniq`);
* the tree has at least `2^L` leaves, `L = 2^m`, by induction on the depth (`lm_tree`), and
  distinct leaves have distinct words (`lm_val_inj`), so every word value below `S = 2^L` is
  the value of exactly one leaf (`lm_leaves`);
* `H0` and `H1` are the intended maps (`lm_H0`, `lm_H1`);
* the blocks `D_i` satisfy `|D_0| = 2` and `|D_{i+1}| = |D_i|²` (`lm_block_card`), so
  `|D_i| = 2^2^i`, and `|A| = |D_{S-1}|² = 2^2^S`.
-/

namespace OpenProblems

open Dissertation

namespace AlgLower

open GRA

/-- Iterated exponentials: `expT 0 n = n` and `expT (j + 1) n = 2 ^ expT j n`. -/
def expT : ℕ → ℕ → ℕ
  | 0, n => n
  | j + 1, n => 2 ^ expT j n

/-- `exp₄(m) = 2^2^2^2^m`. -/
abbrev exp4 (m : ℕ) : ℕ := expT 4 m

theorem exp4_eq (m : ℕ) : exp4 m = 2 ^ 2 ^ 2 ^ 2 ^ m := rfl

section Sound

open Classical

variable {α : Type} {J : LInterp voc α} {m : ℕ}

/-- All formulas of `largeSys m` hold in `J`. -/
def LargeModel (J : LInterp voc α) (m : ℕ) : Prop := ∀ φ ∈ largeSys m, φ.Holds J []

/-- The word of `a`: bit `i` is `B(a, p)` for the element `p` of `I` with label value `i`. -/
noncomputable def word (J : LInterp voc α) (m : ℕ) (a : α) : ℕ → Bool :=
  fun i => decide (∃ p, J .I [p] ∧ lv J m p = i ∧ J .B [a, p])

/-- The value of the word of `a`. -/
noncomputable def val (J : LInterp voc α) (m : ℕ) (a : α) : ℕ := bval (word J m a) (2 ^ m)

/-- The block `D_i`. -/
def blk (J : LInterp voc α) (m i : ℕ) (b : α) : Prop := J .D [b] ∧ val J m b = i

theorem lv_lt (p : α) : lv J m p < 2 ^ m := bval_lt _ _

theorem val_lt (a : α) : val J m a < 2 ^ 2 ^ m := bval_lt _ _

variable (hJ : LargeModel J m)
include hJ

theorem lm_Iuniq : ∀ p q, J .I [p] → J .I [q] → lv J m p = lv J m q → q = p :=
  (axIuniq_iff (m := m)).mp (hJ _ (by simp [largeSys]))

theorem lm_cover : ∀ v < 2 ^ m, ∃ p, J .I [p] ∧ lv J m p = v := by
  intro v
  induction v with
  | zero => intro _; exact (axIzero_iff (m := m)).mp (hJ _ (by simp [largeSys]))
  | succ v ih =>
    intro hv
    obtain ⟨p, hp, rfl⟩ := ih (by omega)
    exact (axIsucc_iff (m := m)).mp (hJ _ (by simp [largeSys])) p hp (by omega)

theorem word_lv {a p : α} (hp : J .I [p]) : word J m a (lv J m p) = true ↔ J .B [a, p] := by
  simp only [word, decide_eq_true_eq]
  constructor
  · rintro ⟨q, hq, he, hb⟩
    obtain rfl := lm_Iuniq hJ q p hq hp he
    exact hb
  · intro hb; exact ⟨p, hp, rfl, hb⟩

/-- Two words that differ at some element of `I` have different values. -/
theorem val_ne_of_diff {a b p : α} (hp : J .I [p]) (h : J .B [a, p] ↔ ¬ J .B [b, p]) :
    val J m a ≠ val J m b := by
  intro he
  have := (bval_eq_iff.mp he) (lv J m p) (lv_lt p)
  have h1 := word_lv hJ (a := a) hp
  have h2 := word_lv hJ (a := b) hp
  rw [this] at h1
  tauto

theorem lm_leaf_iff {x : α} : J .Leaf [x] ↔ J .Tn [x] ∧ dv J m x = 2 ^ m := by
  rw [(axLeaf_iff (m := m)).mp (hJ _ (by simp [largeSys])) x]
  have hb := bval_lt (bitsOf J .dep x) m
  have hdv : dv J m x = bval (bitsOf J .dep x) m + 2 ^ m * (bitsOf J .dep x m).toNat :=
    bval_succ _ _
  rw [hdv]
  by_cases hd : J (.dep m) [x]
  · have : bitsOf J .dep x m = true := by simp [bitsOf, hd]
    rw [this]
    simp only [Bool.toNat_true, Nat.mul_one]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, hd, by omega⟩
  · have : bitsOf J .dep x m = false := by simp [bitsOf, hd]
    rw [this]
    simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
    constructor
    · rintro ⟨-, h2, -⟩; exact absurd h2 hd
    · rintro ⟨-, h3⟩; omega

/-- **The tree has at least `2ⁿ` nodes of depth `n`**, for `n ≤ 2^m`, in every model. -/
theorem lm_tree : ∀ n ≤ 2 ^ m, ∃ f : (Fin n → Bool) → α,
    Function.Injective f ∧ ∀ w, J .Tn [f w] ∧ dv J m (f w) = n := by
  have hch := (axChildren_iff (m := m)).mp (hJ _ (by simp [largeSys]))
  have hpar := axParent_iff.mp (hJ _ (by simp [largeSys]))
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨r, hr, hd⟩ := (axRoot_iff (m := m)).mp (hJ _ (by simp [largeSys]))
    exact ⟨fun _ => r, fun w w' _ => funext fun i => i.elim0, fun _ => ⟨hr, hd⟩⟩
  | succ n ih =>
    intro hn
    obtain ⟨f, hf, hft⟩ := ih (by omega)
    have hnd : ∀ w, ¬ J (.dep m) [f w] := by
      intro w hd
      have h1 := (hft w).2
      simp only [dv, bval_succ] at h1
      have : bitsOf J .dep (f w) m = true := by simp [bitsOf, hd]
      rw [this] at h1
      simp at h1
      omega
    have hc : ∀ (w : Fin n → Bool) (b : Bool), ∃ y, J .Ch [f w, y] ∧ J .Tn [y] ∧
        (J .Pc [y] ↔ b = true) ∧ dv J m y = dv J m (f w) + 1 :=
      fun w b => hch (f w) (hft w).1 (hnd w) b
    let c : (Fin n → Bool) → Bool → α := fun w b => Classical.choose (hc w b)
    have hcs : ∀ w b, J .Ch [f w, c w b] ∧ J .Tn [c w b] ∧ (J .Pc [c w b] ↔ b = true) ∧
        dv J m (c w b) = dv J m (f w) + 1 := fun w b => Classical.choose_spec (hc w b)
    refine ⟨fun w' => c (Fin.init w') (w' (Fin.last n)), ?_, fun w' => ?_⟩
    · intro w1 w2 h
      simp only at h
      have hb : w1 (Fin.last n) = w2 (Fin.last n) := by
        have e1 := (hcs (Fin.init w1) (w1 (Fin.last n))).2.2.1
        have e2 := (hcs (Fin.init w2) (w2 (Fin.last n))).2.2.1
        rw [h] at e1
        cases h1 : w1 (Fin.last n) <;> cases h2 : w2 (Fin.last n) <;> simp_all
      have hi : Fin.init w1 = Fin.init w2 := by
        have e1 := (hcs (Fin.init w1) (w1 (Fin.last n))).1
        have e2 := (hcs (Fin.init w2) (w2 (Fin.last n))).1
        rw [h] at e1
        exact hf (hpar _ _ _ e2 e1)
      rw [← Fin.snoc_init_self w1, ← Fin.snoc_init_self w2, hi, hb]
    · have := hcs (Fin.init w') (w' (Fin.last n))
      exact ⟨this.2.1, by rw [this.2.2.2, (hft _).2]⟩

/-- **Distinct leaves have distinct words.** -/
theorem lm_val_inj {a b : α} (ha : J .Leaf [a]) (hb : J .Leaf [b]) (h : val J m a = val J m b) :
    a = b := by
  by_contra hne
  have hw := (axWords_iff (m := m)).mp (hJ _ (by simp [largeSys])) a b ha hb (Ne.symm hne)
  obtain ⟨p, hp, hr⟩ := neq_sound hw
  simp only [holds_rdB] at hr
  exact val_ne_of_diff hJ hp hr h

/-- **Every word value is the value of a leaf.** -/
theorem lm_leaves : ∀ v < 2 ^ 2 ^ m, ∃ a, J .Leaf [a] ∧ val J m a = v := by
  obtain ⟨f, hf, hft⟩ := lm_tree hJ (2 ^ m) le_rfl
  have hleaf : ∀ w, J .Leaf [f w] := fun w => (lm_leaf_iff hJ).mpr (hft w)
  let g : (Fin (2 ^ m) → Bool) → Fin (2 ^ 2 ^ m) := fun w => ⟨val J m (f w), val_lt _⟩
  have hg : Function.Injective g := by
    intro w1 w2 h
    simp only [g, Fin.mk.injEq] at h
    exact hf (lm_val_inj hJ (hleaf w1) (hleaf w2) h)
  have hbij : Function.Bijective g := hg.bijective_of_nat_card_le (by
    rw [Nat.card_fun]; simp)
  intro v hv
  obtain ⟨w, hw⟩ := hbij.2 ⟨v, hv⟩
  exact ⟨f w, hleaf w, congrArg Fin.val hw⟩

theorem lm_leaf_unique {a b : α} (ha : J .Leaf [a]) (hb : J .Leaf [b])
    (h : val J m a = val J m b) : a = b := lm_val_inj hJ ha hb h

/-- **`H0` maps every element of `D` to the leaf with the same word.** -/
theorem lm_H0 (b j : α) : J .H0 [b, j] ↔ J .D [b] ∧ J .Leaf [j] ∧ val J m j = val J m b := by
  have hdom := (axHdom_iff (H := .H0) rfl).mp (hJ _ (by simp [largeSys]))
  have hfun := (axHfun_iff (H := .H0) rfl).mp (hJ _ (by simp [largeSys]))
  have hwit := (axHwit_iff (m := m) (H := .H0) (c := 1) (Rb := rdB) rfl).mp (hJ _ (by simp [largeSys]))
  have key : J .D [b] → ∃ j', J .Leaf [j'] ∧ val J m j' = val J m b ∧ J .H0 [b, j'] := by
    intro hD
    obtain ⟨j', hj', hv⟩ := lm_leaves hJ (val J m b) (val_lt b)
    refine ⟨j', hj', hv, ?_⟩
    by_contra hn
    obtain ⟨p, hp, hr⟩ := neq_sound (hwit b j' hD hj' hn)
    simp only [holds_rdB] at hr
    exact val_ne_of_diff hJ hp hr hv.symm
  constructor
  · intro h
    obtain ⟨hD, hL⟩ := hdom b j h
    obtain ⟨j', _, hv, h'⟩ := key hD
    rw [← hfun b j' j h' h] at hv
    exact ⟨hD, hL, hv⟩
  · rintro ⟨hD, hL, hv⟩
    obtain ⟨j', hj', hv', h'⟩ := key hD
    rw [lm_leaf_unique hJ hL hj' (hv.trans hv'.symm)]
    exact h'

theorem rdBp_iff {j b p : α} (hp : J .I [p]) :
    (rdBp m).Holds J [j, b, p] ↔ inc (word J m j) (lv J m p) = true := by
  rw [holds_rdBp]
  have e1 := word_lv hJ (a := j) hp
  have e2 : (∀ q, J .I [q] → lv J m q < lv J m p → J .B [j, q]) ↔
      ∀ i < lv J m p, word J m j i = true := by
    constructor
    · intro h i hi
      obtain ⟨q, hq, rfl⟩ := lm_cover hJ i (by have := lv_lt (J := J) (m := m) p; omega)
      exact (word_lv hJ hq).mpr (h q hq hi)
    · intro h q hq hlt
      exact (word_lv hJ hq).mp (h _ hlt)
  rw [← e1, e2]
  simp only [inc]
  cases word J m j (lv J m p) <;> by_cases hall : ∀ i < lv J m p, word J m j i = true <;>
    simp [hall]

/-- **`H1` maps every element of `D` to the leaf whose incremented word is its word.** -/
theorem lm_H1 (b j : α) :
    J .H1 [b, j] ↔ J .D [b] ∧ J .Leaf [j] ∧ (val J m j + 1) % 2 ^ 2 ^ m = val J m b := by
  have hdom := (axHdom_iff (H := .H1) rfl).mp (hJ _ (by simp [largeSys]))
  have hfun := (axHfun_iff (H := .H1) rfl).mp (hJ _ (by simp [largeSys]))
  have hwit := (axHwit_iff (m := m) (H := .H1) (c := 2) (Rb := rdBp m) rfl).mp (hJ _ (by simp [largeSys]))
  have hS : 0 < 2 ^ 2 ^ m := Nat.two_pow_pos _
  have key : J .D [b] → ∃ j', J .Leaf [j'] ∧ (val J m j' + 1) % 2 ^ 2 ^ m = val J m b ∧
      J .H1 [b, j'] := by
    intro hD
    have hvb := val_lt (J := J) (m := m) b
    obtain ⟨j', hj', hv⟩ := lm_leaves hJ (if val J m b = 0 then 2 ^ 2 ^ m - 1 else val J m b - 1)
      (by split_ifs <;> omega)
    have hmod : (val J m j' + 1) % 2 ^ 2 ^ m = val J m b := by
      rw [hv]
      split_ifs with h0
      · rw [h0, Nat.sub_add_cancel hS, Nat.mod_self]
      · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hvb]
    refine ⟨j', hj', hmod, ?_⟩
    by_contra hn
    obtain ⟨p, hp, hr⟩ := neq_sound (hwit b j' hD hj' hn)
    simp only [holds_rdB] at hr
    rw [rdBp_iff hJ hp, ← word_lv hJ (a := b) hp] at hr
    have hinc : bval (inc (word J m j')) (2 ^ m) = bval (word J m b) (2 ^ m) := by
      rw [bval_inc]; exact hmod
    have := (bval_eq_iff.mp hinc) (lv J m p) (lv_lt p)
    rw [this] at hr
    tauto
  constructor
  · intro h
    obtain ⟨hD, hL⟩ := hdom b j h
    obtain ⟨j', _, hv, h'⟩ := key hD
    rw [← hfun b j' j h' h] at hv
    exact ⟨hD, hL, hv⟩
  · rintro ⟨hD, hL, hv⟩
    obtain ⟨j', hj', hv', h'⟩ := key hD
    have : val J m j = val J m j' := by
      have h1 := val_lt (J := J) (m := m) j
      have h2 := val_lt (J := J) (m := m) j'
      rcases Nat.lt_or_ge (val J m j + 1) (2 ^ 2 ^ m) with c1 | c1 <;>
        rcases Nat.lt_or_ge (val J m j' + 1) (2 ^ 2 ^ m) with c2 | c2
      · rw [Nat.mod_eq_of_lt c1] at hv; rw [Nat.mod_eq_of_lt c2] at hv'; omega
      · rw [Nat.mod_eq_of_lt c1] at hv
        rw [show val J m j' + 1 = 2 ^ 2 ^ m by omega, Nat.mod_self] at hv'; omega
      · rw [Nat.mod_eq_of_lt c2] at hv'
        rw [show val J m j + 1 = 2 ^ 2 ^ m by omega, Nat.mod_self] at hv; omega
      · omega
    rw [lm_leaf_unique hJ hL hj' this]
    exact h'

/-- The rows of `H0` and `H1` at the leaf of value `i` are the blocks `D_i` and `D_{i+1 mod S}`. -/
theorem lm_rows {j : α} (hj : J .Leaf [j]) :
    row J (.srel .H0) [j] = blk J m (val J m j) ∧
      row J (.srel .H1) [j] = blk J m ((val J m j + 1) % 2 ^ 2 ^ m) := by
  rw [row_srel_bin rfl, row_srel_bin rfl]
  constructor
  · funext b
    simp only [lm_H0 hJ, blk, hj, true_and]
    exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
  · funext b
    simp only [lm_H1 hJ, blk, hj, true_and]
    exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩

/-- **The zero block has two elements.** -/
theorem lm_block_zero : Finite {b // blk J m 0 b} ∧ Nat.card {b // blk J m 0 b} = 2 := by
  obtain ⟨j, hj, hv⟩ := lm_leaves hJ 0 (Nat.two_pow_pos _)
  have hz : ∀ p, J .I [p] → ¬ J .B [j, p] := by
    intro p hp hb
    have h1 := (word_lv hJ hp).mpr hb
    have h2 := (bval_eq_zero_iff.mp hv) (lv J m p) (lv_lt p)
    rw [h1] at h2; exact absurd h2 (by simp)
  have h2 := axZero_iff.mp (hJ _ (by simp [largeSys])) j hj hz
  have hU : RowOK 1 (Base.srel Sym.H0 : Base voc) :=
    ⟨show 2 ≤ Sym.ar .H0 from le_rfl, show Sym.ar .H0 ≤ 1 + 1 from le_rfl⟩
  rw [two_iff (by rfl) hU, (lm_rows hJ hj).1, hv] at h2
  obtain ⟨x, y, hxy, hx, hy, hall⟩ := h2
  let e : Bool → {b // blk J m 0 b} := fun t => cond t ⟨x, hx⟩ ⟨y, hy⟩
  have he : Function.Bijective e := by
    constructor
    · intro t t' h
      cases t <;> cases t' <;>
        simp only [e, Bool.cond_true, Bool.cond_false, Subtype.mk.injEq] at h
      · rfl
      · exact absurd h.symm hxy
      · exact absurd h hxy
      · rfl
    · rintro ⟨z, hz⟩
      rcases hall z hz with rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  exact ⟨Finite.of_equiv _ (Equiv.ofBijective e he),
    by rw [← Nat.card_eq_of_bijective e he]; simp⟩

/-- **Squaring step.** -/
theorem lm_block_succ {i : ℕ} (hi : i + 1 < 2 ^ 2 ^ m) :
    Nonempty ({b // blk J m (i + 1) b} ≃ {b // blk J m i b} × {b // blk J m i b}) := by
  obtain ⟨j, hj, hv⟩ := lm_leaves hJ i (by omega)
  have hn : ¬ ∀ p, J .I [p] → J .B [j, p] := by
    intro hall
    have : bval (word J m j) (2 ^ m) + 1 = 2 ^ 2 ^ m := by
      apply bval_eq_max_iff.mpr
      intro i' hi'
      obtain ⟨p, hp, rfl⟩ := lm_cover hJ i' hi'
      exact (word_lv hJ hp).mpr (hall p hp)
    have : val J m j + 1 = 2 ^ 2 ^ m := this
    omega
  have h2 := axSquare_iff.mp (hJ _ (by simp [largeSys])) j hj hn
  have hU : RowOK 1 (Base.srel Sym.H0 : Base voc) :=
    ⟨show 2 ≤ Sym.ar .H0 from le_rfl, show Sym.ar .H0 ≤ 1 + 1 from le_rfl⟩
  have hW : RowOK 1 (Base.srel Sym.H1 : Base voc) :=
    ⟨show 2 ≤ Sym.ar .H1 from le_rfl, show Sym.ar .H1 ≤ 1 + 1 from le_rfl⟩
  rw [prod_iff (by rfl) hW hU hU rfl rfl, (lm_rows hJ hj).1, (lm_rows hJ hj).2, hv,
    Nat.mod_eq_of_lt hi] at h2
  exact ⟨h2.equiv⟩

/-- **`|D_i| = 2^2^i` for every `i < S`.** -/
theorem lm_block_card : ∀ i < 2 ^ 2 ^ m,
    Finite {b // blk J m i b} ∧ Nat.card {b // blk J m i b} = 2 ^ 2 ^ i := by
  intro i
  induction i with
  | zero => intro _; simpa using lm_block_zero hJ
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨e⟩ := lm_block_succ hJ hi
    refine ⟨Finite.of_equiv _ e.symm, ?_⟩
    rw [Nat.card_congr e, Nat.card_prod, h2, ← Nat.pow_add, ← Nat.two_mul, Nat.pow_succ,
      Nat.mul_comm]

/-- **Lemma `alg:lem:large`, soundness**: in every model, finite or infinite, `|A| = exp₄(m)`. -/
theorem large_card : Finite {a // J .A [a]} ∧ Nat.card {a // J .A [a]} = exp4 m := by
  have hS : 0 < 2 ^ 2 ^ m := Nat.two_pow_pos _
  have hlast := axLast_iff.mp (hJ _ (by simp [largeSys]))
  have hDl : (fun x => J .Dl [x]) = blk J m (2 ^ 2 ^ m - 1) := by
    funext x
    rw [hlast x]
    apply propext
    simp only [blk]
    constructor
    · rintro ⟨hD, hall⟩
      refine ⟨hD, ?_⟩
      have : bval (word J m x) (2 ^ m) + 1 = 2 ^ 2 ^ m := by
        apply bval_eq_max_iff.mpr
        intro i' hi'
        obtain ⟨p, hp, rfl⟩ := lm_cover hJ i' hi'
        exact (word_lv hJ hp).mpr (hall p hp)
      have : val J m x + 1 = 2 ^ 2 ^ m := this
      omega
    · rintro ⟨hD, hv⟩
      refine ⟨hD, fun p hp => (word_lv hJ hp).mp ?_⟩
      have : bval (word J m x) (2 ^ m) + 1 = 2 ^ 2 ^ m := by
        have : val J m x + 1 = 2 ^ 2 ^ m := by omega
        exact this
      exact (bval_eq_max_iff.mp this) _ (lv_lt p)
  have hP : ∀ φ ∈ prod (σ := voc) 0 (.rel .A) (.rel .Dl) (.rel .Dl) (.pr 1 0 2) (.pr 1 1 3),
      φ.Holds J [] := fun φ hφ => hJ φ (by simp only [largeSys]; exact List.mem_append_right _ hφ)
  have hA : RowOK 0 (Base.rel Sym.A : Base voc) :=
    ⟨show 1 ≤ Sym.ar .A from le_rfl, show Sym.ar .A ≤ 0 + 1 from le_rfl⟩
  have hD : RowOK 0 (Base.rel Sym.Dl : Base voc) :=
    ⟨show 1 ≤ Sym.ar .Dl from le_rfl, show Sym.ar .Dl ≤ 0 + 1 from le_rfl⟩
  rw [prod_iff (by rfl) hA hD hD rfl rfl, row_rel_un rfl, row_rel_un rfl, hDl] at hP
  have e := hP.equiv
  obtain ⟨h1, h2⟩ := lm_block_card hJ (2 ^ 2 ^ m - 1) (by omega)
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e, Nat.card_prod, h2, ← Nat.pow_add, ← Nat.two_mul]
  show 2 ^ (2 * 2 ^ (2 ^ 2 ^ m - 1)) = 2 ^ 2 ^ 2 ^ 2 ^ m
  congr 1
  rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hS]

/-- **Lemma `alg:lem:large`, soundness**, as an equivalence `A ≃ Fin exp₄(m)`. -/
theorem large_equiv : Nonempty ({a // J .A [a]} ≃ Fin (exp4 m)) := by
  obtain ⟨h1, h2⟩ := large_card hJ
  exact ⟨Finite.equivFinOfCardEq h2⟩

end Sound

end AlgLower

end OpenProblems
