import OpenProblems.AlgLower.LargeSound

/-!
# The intended model of Lemma `alg:lem:large`

The elements of the intended model are collected in the type `LE m`: the `2^m` addresses, the
tree nodes (words of length at most `L = 2^m`), the elements of the blocks `D_i`
(`|D_i| = 2^2^i`, `i < S = 2^L`) and the elements of `A = D_{S-1} × D_{S-1}`. `LE m` is finite.

The interpretation `lmJ ι hι` lives on an arbitrary type `β` into which `LE m` is injected by
`ι`; elements of `β` outside the image of `ι` satisfy no relation. This is the form needed when
the model is later enlarged by the grid of Lemma `alg:lem:grid`. The address predicates of the
inequality witnesses select the least differing position.
-/

namespace OpenProblems

open Dissertation

namespace AlgLower

open GRA

/-- The elements of the intended model of `largeSys m`. -/
inductive LE (m : ℕ) : Type
  | ip (v : ℕ) (hv : v < 2 ^ m)
  | nd (w : List Bool) (hw : w.length ≤ 2 ^ m)
  | dd (i e : ℕ) (hi : i < 2 ^ 2 ^ m) (he : e < 2 ^ 2 ^ i)
  | aa (x y : ℕ) (hx : x < 2 ^ 2 ^ (2 ^ 2 ^ m - 1)) (hy : y < 2 ^ 2 ^ (2 ^ 2 ^ m - 1))

namespace LE

variable {m : ℕ}

/-- An injective code of `LE m` into a finite type. -/
def code : LE m → Fin (2 ^ m) ⊕ (Fin (2 ^ m + 1) × (Fin (2 ^ m) → Bool)) ⊕
    (Fin (2 ^ 2 ^ m) × Fin (2 ^ 2 ^ 2 ^ 2 ^ m)) ⊕
    (Fin (2 ^ 2 ^ (2 ^ 2 ^ m - 1)) × Fin (2 ^ 2 ^ (2 ^ 2 ^ m - 1)))
  | ip v hv => .inl ⟨v, hv⟩
  | nd w hw => .inr (.inl (⟨w.length, by omega⟩, fun i => w.getD i false))
  | dd i e hi he => .inr (.inr (.inl (⟨i, hi⟩, ⟨e, lt_of_lt_of_le he
      (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hi.le))⟩)))
  | aa x y hx hy => .inr (.inr (.inr (⟨x, hx⟩, ⟨y, hy⟩)))

theorem code_injective : Function.Injective (code (m := m)) := by
  intro a b h
  cases a <;> cases b <;> simp only [code, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
    Prod.mk.injEq, Fin.mk.injEq] at h
  · obtain rfl := h; rfl
  · rename_i w hw w' hw'
    obtain ⟨h1, h2⟩ := h
    have : w = w' := by
      apply List.ext_getElem h1
      intro n hn hn'
      have := congrFun h2 ⟨n, by omega⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn,
        List.getElem?_eq_getElem hn', Option.getD_some] at this
      exact this
    subst this; rfl
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl⟩ := h; rfl

instance : Finite (LE m) := Finite.of_injective _ code_injective

end LE

section Words

open Classical

variable {m : ℕ}

/-- The word of an element: the letters of a tree node, the binary digits of the block index of
an element of `D`, and the zero word otherwise. -/
def wordOf : LE m → ℕ → Bool
  | .nd w _ => fun v => w.getD v false
  | .dd i _ _ _ => fun v => i.testBit v
  | _ => fun _ => false

/-- The value of the word of an element. -/
def valOf (e : LE m) : ℕ := bval (wordOf e) (2 ^ m)

/-- The word compared with the word of the first element by the witnesses of kind `c`: the word
itself for `c ≠ 2` and the incremented word for `c = 2`. -/
def cmpWord (c : ℕ) (e : LE m) : ℕ → Bool := if c = 2 then inc (wordOf e) else wordOf e

/-- The least position below `2^m` where the two compared words differ. -/
noncomputable def dpos (c : ℕ) (e e' : LE m) : ℕ :=
  if h : ∃ v, v < 2 ^ m ∧ wordOf e v ≠ cmpWord c e' v then Nat.find h else 0

theorem dpos_spec {c : ℕ} {e e' : LE m} (h : ∃ v, v < 2 ^ m ∧ wordOf e v ≠ cmpWord c e' v) :
    dpos c e e' < 2 ^ m ∧ wordOf e (dpos c e e') ≠ cmpWord c e' (dpos c e e') := by
  rw [dpos, dite_eq_left h]
  exact Nat.find_spec h

theorem exists_diff_of_bval_ne {f g : ℕ → Bool} {n : ℕ} (h : bval f n ≠ bval g n) :
    ∃ v, v < n ∧ f v ≠ g v := by
  by_contra hn
  exact h (bval_congr fun i hi => by
    by_contra hne
    exact hn ⟨i, hi, hne⟩)

theorem valOf_dd {i e : ℕ} {hi : i < 2 ^ 2 ^ m} {he : e < 2 ^ 2 ^ i} :
    valOf (LE.dd i e hi he) = i := bval_testBit_of_lt hi

/-- Two tree nodes of length `2^m` with the same value are equal. -/
theorem nd_eq_of_valOf {w w' : List Bool} {hw : w.length ≤ 2 ^ m} {hw' : w'.length ≤ 2 ^ m}
    (hl : w.length = 2 ^ m) (hl' : w'.length = 2 ^ m)
    (h : valOf (LE.nd w hw) = valOf (LE.nd w' hw')) : w = w' := by
  have := bval_eq_iff.mp h
  apply List.ext_getElem (hl.trans hl'.symm)
  intro n hn hn'
  have := this n (by omega)
  simp only [wordOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn,
    List.getElem?_eq_getElem hn', Option.getD_some] at this
  exact this

/-- Every value below `S` is the value of a word of length `2^m`. -/
theorem exists_leaf (v : ℕ) (hv : v < 2 ^ 2 ^ m) :
    ∃ w : List Bool, ∃ hw : w.length = 2 ^ m, valOf (LE.nd w (le_of_eq hw)) = v := by
  refine ⟨List.ofFn (fun i : Fin (2 ^ m) => v.testBit i), by simp, ?_⟩
  show bval _ _ = v
  conv_rhs => rw [← bval_testBit_of_lt hv]
  apply bval_congr
  intro i hi
  simp [wordOf, List.getD_eq_getElem?_getD, hi]

theorem mod_succ_inj {a b S : ℕ} (ha : a < S) (hb : b < S) (h : (a + 1) % S = (b + 1) % S) :
    a = b := by
  rcases Nat.lt_or_ge (a + 1) S with c1 | c1 <;> rcases Nat.lt_or_ge (b + 1) S with c2 | c2
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h; omega
  · rw [Nat.mod_eq_of_lt c1, show b + 1 = S by omega, Nat.mod_self] at h; omega
  · rw [Nat.mod_eq_of_lt c2, show a + 1 = S by omega, Nat.mod_self] at h; omega
  · omega
end Words

section Model

open Classical

variable {m : ℕ} {β : Type} (ι : LE m → β)

/-- The block `D_i` in `β`. -/
def blkB (i : ℕ) (x : β) : Prop := ∃ e hi he, x = ι (LE.dd i e hi he)

/-- The sort `A` in `β`. -/
def aB (x : β) : Prop := ∃ a b ha hb, x = ι (LE.aa a b ha hb)

variable {ι} (hι : Function.Injective ι)
include hι

theorem card_blkB {i : ℕ} (hi : i < 2 ^ 2 ^ m) :
    Finite {x // blkB ι i x} ∧ Nat.card {x // blkB ι i x} = 2 ^ 2 ^ i := by
  let f : Fin (2 ^ 2 ^ i) → {x // blkB ι i x} := fun e => ⟨ι (LE.dd i e hi e.2), e, hi, e.2, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro e e' h
      have := hι (congrArg Subtype.val h)
      simp only [LE.dd.injEq, true_and] at this
      exact Fin.ext this
    · rintro ⟨x, e, hi', he, rfl⟩
      exact ⟨⟨e, he⟩, rfl⟩
  exact ⟨Finite.of_equiv _ (Equiv.ofBijective f hf), by rw [← Nat.card_eq_of_bijective f hf]; simp⟩

theorem card_aB :
    Finite {x // aB ι x} ∧
      Nat.card {x // aB ι x} = 2 ^ 2 ^ (2 ^ 2 ^ m - 1) * 2 ^ 2 ^ (2 ^ 2 ^ m - 1) := by
  let f : Fin (2 ^ 2 ^ (2 ^ 2 ^ m - 1)) × Fin (2 ^ 2 ^ (2 ^ 2 ^ m - 1)) → {x // aB ι x} :=
    fun p => ⟨ι (LE.aa p.1 p.2 p.1.2 p.2.2), p.1, p.2, p.1.2, p.2.2, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have := hι (congrArg Subtype.val h)
      simp only [LE.aa.injEq] at this
      exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)
    · rintro ⟨x, a, b, ha, hb, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  exact ⟨Finite.of_equiv _ (Equiv.ofBijective f hf), by rw [← Nat.card_eq_of_bijective f hf]; simp⟩

/-- The squaring bijection `D_{i+1} ≃ D_i × D_i`. -/
noncomputable def eSq (i : ℕ) (hi : i + 1 < 2 ^ 2 ^ m) :
    {x // blkB ι (i + 1) x} ≃ {x // blkB ι i x} × {x // blkB ι i x} :=
  haveI := (card_blkB hι hi).1
  haveI := (card_blkB hι (i := i) (by omega)).1
  Classical.choice (Finite.card_eq.mp (by
    rw [Nat.card_prod, (card_blkB hι hi).2, (card_blkB hι (i := i) (by omega)).2,
      ← Nat.pow_add, ← Nat.two_mul, Nat.pow_succ, Nat.mul_comm]))

/-- The bijection `A ≃ D_{S-1} × D_{S-1}`. -/
noncomputable def eA :
    {x // aB ι x} ≃ {x // blkB ι (2 ^ 2 ^ m - 1) x} × {x // blkB ι (2 ^ 2 ^ m - 1) x} :=
  haveI := (card_aB hι).1
  haveI := (card_blkB hι (i := 2 ^ 2 ^ m - 1) (by have := Nat.two_pow_pos (2 ^ m); omega)).1
  Classical.choice (Finite.card_eq.mp (by
    rw [Nat.card_prod, (card_aB hι).2,
      (card_blkB hι (i := 2 ^ 2 ^ m - 1) (by have := Nat.two_pow_pos (2 ^ m); omega)).2]))

/-- The intended interpretation of `voc` in `β`. -/
noncomputable def lmJ : LInterp voc β := fun s l =>
  match s with
  | .I => ∃ v hv, l = [ι (.ip v hv)]
  | .lab j => ∃ v hv, l = [ι (.ip v hv)] ∧ v.testBit j = true
  | .Tn => ∃ w hw, l = [ι (.nd w hw)]
  | .dep j => ∃ w hw, l = [ι (.nd w hw)] ∧ w.length.testBit j = true
  | .Ch => ∃ w hw b hb, l = [ι (.nd w hw), ι (.nd (w ++ [b]) hb)]
  | .Pc => ∃ w hw, l = [ι (.nd (w ++ [true]) hw)]
  | .Leaf => ∃ w hw, l = [ι (.nd w hw)] ∧ w.length = 2 ^ m
  | .B => ∃ e v hv, l = [ι e, ι (.ip v hv)] ∧ wordOf e v = true
  | .adr c j => ∃ e e', l = [ι e, ι e'] ∧ (dpos c e e').testBit j = true
  | .D => ∃ i e hi he, l = [ι (.dd i e hi he)]
  | .H0 => ∃ i e hi he w hw, l = [ι (.dd i e hi he), ι (.nd w hw)] ∧ w.length = 2 ^ m ∧
      valOf (LE.nd w hw) = i
  | .H1 => ∃ i e hi he w hw, l = [ι (.dd i e hi he), ι (.nd w hw)] ∧ w.length = 2 ^ m ∧
      (valOf (LE.nd w hw) + 1) % 2 ^ 2 ^ m = i
  | .Dl => ∃ i e hi he, l = [ι (.dd i e hi he)] ∧ i = 2 ^ 2 ^ m - 1
  | .A => ∃ a b ha hb, l = [ι (.aa a b ha hb)]
  | .pr 0 0 3 => ∃ j w u, l = [j, w, u] ∧ ∃ w' hw', w'.length = 2 ^ m ∧
      ∃ hi : valOf (LE.nd w' hw') + 1 < 2 ^ 2 ^ m, j = ι (.nd w' hw') ∧
        prodF (eSq hι (valOf (LE.nd w' hw')) hi) w u
  | .pr 0 1 4 => ∃ j u w v, l = [j, u, w, v] ∧ ∃ w' hw', w'.length = 2 ^ m ∧
      ∃ hi : valOf (LE.nd w' hw') + 1 < 2 ^ 2 ^ m, j = ι (.nd w' hw') ∧
        prodM (eSq hι (valOf (LE.nd w' hw')) hi) u w v
  | .pr 1 0 2 => ∃ w u, l = [w, u] ∧ prodF (eA hι) w u
  | .pr 1 1 3 => ∃ u w v, l = [u, w, v] ∧ prodM (eA hι) u w v
  | _ => False

/-! #### Evaluation -/

theorem lm_I {x : β} : lmJ hι .I [x] ↔ ∃ v hv, x = ι (.ip v hv) := by
  simp [lmJ]

theorem lm_Tn {x : β} : lmJ hι .Tn [x] ↔ ∃ w hw, x = ι (.nd w hw) := by
  simp [lmJ]

theorem lm_Leaf {x : β} : lmJ hι .Leaf [x] ↔ ∃ w hw, x = ι (.nd w hw) ∧ w.length = 2 ^ m := by
  simp [lmJ]

theorem lm_D {x : β} : lmJ hι .D [x] ↔ ∃ i e hi he, x = ι (.dd i e hi he) := by
  simp [lmJ]

theorem lm_B {e : LE m} {v : ℕ} {hv : v < 2 ^ m} :
    lmJ hι .B [ι e, ι (.ip v hv)] ↔ wordOf e v = true := by
  simp [lmJ, hι.eq_iff, hv]

theorem lm_lv {v : ℕ} (hv : v < 2 ^ m) : lv (lmJ hι) m (ι (.ip v hv)) = v := by
  have : bitsOf (lmJ hι) .lab (ι (.ip v hv)) = fun j => v.testBit j := by
    funext j
    simp [bitsOf, lmJ, hι.eq_iff, hv]
  rw [lv, this, bval_testBit_of_lt hv]

theorem lm_bitsOf_dep {w : List Bool} {hw : w.length ≤ 2 ^ m} :
    bitsOf (lmJ hι) .dep (ι (.nd w hw)) = fun j => w.length.testBit j := by
  funext j
  simp [bitsOf, lmJ, hι.eq_iff, hw]

theorem lm_dv {w : List Bool} {hw : w.length ≤ 2 ^ m} : dv (lmJ hι) m (ι (.nd w hw)) = w.length := by
  rw [dv, lm_bitsOf_dep hι, bval_testBit_of_lt]
  rw [Nat.pow_succ]; have := Nat.two_pow_pos m; omega

theorem lm_adrv {c : ℕ} {e e' : LE m} : adrv (lmJ hι) m c (ι e) (ι e') = dpos c e e' := by
  have h1 : dpos c e e' < 2 ^ m := by
    by_cases h : ∃ v, v < 2 ^ m ∧ wordOf e v ≠ cmpWord c e' v
    · exact (dpos_spec h).1
    · rw [dpos, dite_eq_right h]; exact Nat.two_pow_pos m
  have : (fun j => decide (lmJ hι (.adr c j) [ι e, ι e'])) = fun j => (dpos c e e').testBit j := by
    funext j
    simp [lmJ, hι.eq_iff]
  rw [adrv, this, bval_testBit_of_lt h1]

theorem lm_Iuniq' {p q : β} (hp : lmJ hι .I [p]) (hq : lmJ hι .I [q])
    (h : lv (lmJ hι) m p = lv (lmJ hι) m q) : q = p := by
  obtain ⟨v, hv, rfl⟩ := (lm_I hι).mp hp
  obtain ⟨v', hv', rfl⟩ := (lm_I hι).mp hq
  rw [lm_lv hι, lm_lv hι] at h
  subst h; rfl

theorem lm_rdBp {e : LE m} {x : β} {v : ℕ} (hv : v < 2 ^ m) :
    (rdBp m).Holds (lmJ hι) [ι e, x, ι (.ip v hv)] ↔ inc (wordOf e) v = true := by
  rw [holds_rdBp, lm_B hι, lm_lv hι]
  have e2 : (∀ q, lmJ hι .I [q] → lv (lmJ hι) m q < v → lmJ hι .B [ι e, q]) ↔
      ∀ j < v, wordOf e j = true := by
    constructor
    · intro h j hj
      have := h (ι (.ip j (by omega))) ((lm_I hι).mpr ⟨j, by omega, rfl⟩)
        (by rw [lm_lv hι]; exact hj)
      exact (lm_B hι).mp this
    · intro h q hq hlt
      obtain ⟨v', hv', rfl⟩ := (lm_I hι).mp hq
      rw [lm_lv hι] at hlt
      exact (lm_B hι).mpr (h v' hlt)
  rw [e2]
  simp only [inc]
  cases wordOf e v <;> by_cases hall : ∀ j < v, wordOf e j = true <;> simp [hall]

/-- The inequality witness holds in the model whenever the compared words differ. -/
theorem lm_neq {c : ℕ} {Rb : Fm voc} {e e' : LE m}
    (hdiff : ∃ v, v < 2 ^ m ∧ wordOf e v ≠ cmpWord c e' v)
    (hRb : ∀ v (hv : v < 2 ^ m),
      Rb.Holds (lmJ hι) [ι e', ι e, ι (.ip v hv)] ↔ cmpWord c e' v = true) :
    (neq m c rdB Rb).Holds (lmJ hι) [ι e, ι e'] := by
  obtain ⟨hd1, hd2⟩ := dpos_spec hdiff
  apply neq_complete (p := ι (.ip (dpos c e e') hd1))
  · intro q hq hlv
    exact (lm_Iuniq' hι ((lm_I hι).mpr ⟨_, hd1, rfl⟩) hq hlv.symm)
  · exact (lm_I hι).mpr ⟨_, hd1, rfl⟩
  · rw [lm_lv hι, lm_adrv hι]
  · rw [holds_rdB, lm_B hι, hRb]
    revert hd2
    cases wordOf e (dpos c e e') <;> cases cmpWord c e' (dpos c e e') <;> simp

/-! #### The axioms -/


theorem lm_axIuniq : (axIuniq m).Holds (lmJ hι) [] :=
  axIuniq_iff.mpr (fun _ _ hp hq h => lm_Iuniq' hι hp hq h)

theorem lm_axIzero : (axIzero m).Holds (lmJ hι) [] :=
  axIzero_iff.mpr ⟨ι (.ip 0 (Nat.two_pow_pos m)), (lm_I hι).mpr ⟨_, _, rfl⟩, lm_lv hι _⟩

theorem lm_axIsucc : (axIsucc m).Holds (lmJ hι) [] := by
  apply axIsucc_iff.mpr
  intro p hp hne
  obtain ⟨v, hv, rfl⟩ := (lm_I hι).mp hp
  rw [lm_lv hι] at hne ⊢
  have hv1 : v + 1 < 2 ^ m := by omega
  exact ⟨ι (.ip (v + 1) hv1), (lm_I hι).mpr ⟨_, _, rfl⟩, lm_lv hι _⟩

theorem lm_axRoot : (axRoot m).Holds (lmJ hι) [] :=
  axRoot_iff.mpr ⟨ι (.nd [] (Nat.zero_le _)), (lm_Tn hι).mpr ⟨_, _, rfl⟩, by rw [lm_dv hι]; rfl⟩

theorem lm_axChildren : (axChildren m).Holds (lmJ hι) [] := by
  apply axChildren_iff.mpr
  intro x hx hnd b
  obtain ⟨w, hw, rfl⟩ := (lm_Tn hι).mp hx
  have hlt : w.length < 2 ^ m := by
    rcases Nat.lt_or_ge w.length (2 ^ m) with h | h
    · exact h
    · exfalso; apply hnd
      have hl : w.length = 2 ^ m := le_antisymm hw h
      exact ⟨w, hw, rfl, by rw [hl]; exact Nat.testBit_two_pow_self⟩
  have hb : (w ++ [b]).length ≤ 2 ^ m := by simp; omega
  refine ⟨ι (.nd (w ++ [b]) hb), ⟨w, hw, b, hb, rfl⟩, (lm_Tn hι).mpr ⟨_, _, rfl⟩, ?_, ?_⟩
  · constructor
    · rintro ⟨w', hw', h⟩
      simp only [List.cons.injEq, and_true] at h
      have h' := hι h
      simp only [LE.nd.injEq] at h'
      have := List.append_inj_right' h' (by simp)
      simpa using this
    · intro hb'
      subst hb'
      exact ⟨w, hb, rfl⟩
  · rw [lm_dv hι, lm_dv hι]; simp

theorem lm_axParent : (axParent : Fm voc).Holds (lmJ hι) [] := by
  apply axParent_iff.mpr
  rintro y x x' ⟨w, hw, b, hb, h1⟩ ⟨w', hw', b', hb', h2⟩
  simp only [List.cons.injEq, and_true] at h1 h2
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨rfl, h3⟩ := h2
  have h4 := hι h3
  simp only [LE.nd.injEq] at h4
  have := List.append_inj_left' h4 (by simp)
  subst this
  rfl

theorem lm_dep_nd {w : List Bool} {hw : w.length ≤ 2 ^ m} {j : ℕ} :
    lmJ hι (.dep j) [ι (.nd w hw)] ↔ w.length.testBit j = true := by
  simp [lmJ, hι.eq_iff, hw]

theorem lm_Leaf_nd {w : List Bool} {hw : w.length ≤ 2 ^ m} :
    lmJ hι .Leaf [ι (.nd w hw)] ↔ w.length = 2 ^ m := by
  simp [lmJ, hι.eq_iff, hw]

theorem lm_axLeaf : (axLeaf m).Holds (lmJ hι) [] := by
  apply axLeaf_iff.mpr
  intro x
  by_cases hx : ∃ w hw, x = ι (.nd w hw)
  · obtain ⟨w, hw, rfl⟩ := hx
    rw [lm_bitsOf_dep hι, bval_testBit, lm_Leaf_nd hι, lm_dep_nd hι]
    have hT : lmJ hι .Tn [ι (.nd w hw)] := (lm_Tn hι).mpr ⟨w, hw, rfl⟩
    constructor
    · intro h
      exact ⟨hT, by rw [h]; exact Nat.testBit_two_pow_self, by rw [h, Nat.mod_self]⟩
    · rintro ⟨-, h2, h3⟩
      rcases Nat.lt_or_ge w.length (2 ^ m) with h5 | h5
      · rw [Nat.mod_eq_of_lt h5] at h3
        rw [h3, Nat.zero_testBit] at h2
        exact absurd h2 (by simp)
      · omega
  · have h1 : ¬ lmJ hι .Leaf [x] := fun h => hx (by
      obtain ⟨w, hw, h, -⟩ := (lm_Leaf hι).mp h; exact ⟨w, hw, h⟩)
    have h2 : ¬ lmJ hι .Tn [x] := fun h => hx ((lm_Tn hι).mp h)
    simp only [h1, h2, false_and]

theorem lm_axWords : (axWords m).Holds (lmJ hι) [] := by
  apply axWords_iff.mpr
  intro a b ha hb hne
  obtain ⟨w, hw, rfl, hl⟩ := (lm_Leaf hι).mp ha
  obtain ⟨w', hw', rfl, hl'⟩ := (lm_Leaf hι).mp hb
  have hv : valOf (LE.nd w hw) ≠ valOf (LE.nd w' hw') := by
    intro h
    have := nd_eq_of_valOf hl hl' h
    subst this
    exact hne rfl
  apply lm_neq hι
  · obtain ⟨v, hv1, hv2⟩ := exists_diff_of_bval_ne hv
    exact ⟨v, hv1, by simpa [cmpWord] using hv2⟩
  · intro v hv
    rw [holds_rdB, lm_B hι]
    simp [cmpWord]

theorem lm_axHdom0 : (axHdom .H0 : Fm voc).Holds (lmJ hι) [] := by
  apply (axHdom_iff rfl).mpr
  rintro b j ⟨i, e, hi, he, w, hw, h, hl, -⟩
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨(lm_D hι).mpr ⟨i, e, hi, he, rfl⟩, (lm_Leaf hι).mpr ⟨w, hw, rfl, hl⟩⟩

theorem lm_axHdom1 : (axHdom .H1 : Fm voc).Holds (lmJ hι) [] := by
  apply (axHdom_iff rfl).mpr
  rintro b j ⟨i, e, hi, he, w, hw, h, hl, -⟩
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨(lm_D hι).mpr ⟨i, e, hi, he, rfl⟩, (lm_Leaf hι).mpr ⟨w, hw, rfl, hl⟩⟩

theorem lm_axHfun0 : (axHfun .H0 : Fm voc).Holds (lmJ hι) [] := by
  apply (axHfun_iff rfl).mpr
  rintro b j j' ⟨i, e, hi, he, w, hw, h, hl, hv⟩ ⟨i', e', hi', he', w', hw', h', hl', hv'⟩
  simp only [List.cons.injEq, and_true] at h h'
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨h1, rfl⟩ := h'
  have h2 := hι h1
  simp only [LE.dd.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  have := nd_eq_of_valOf hl' hl (hv'.trans hv.symm)
  subst this
  rfl

theorem lm_axHfun1 : (axHfun .H1 : Fm voc).Holds (lmJ hι) [] := by
  apply (axHfun_iff rfl).mpr
  rintro b j j' ⟨i, e, hi, he, w, hw, h, hl, hv⟩ ⟨i', e', hi', he', w', hw', h', hl', hv'⟩
  simp only [List.cons.injEq, and_true] at h h'
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨h1, rfl⟩ := h'
  have h2 := hι h1
  simp only [LE.dd.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  have := nd_eq_of_valOf hl' hl (mod_succ_inj (bval_lt _ _) (bval_lt _ _) (hv'.trans hv.symm))
  subst this
  rfl

theorem lm_axHwit0 : (axHwit m .H0 1 rdB).Holds (lmJ hι) [] := by
  apply (axHwit_iff rfl).mpr
  intro b j hD hL hn
  obtain ⟨i, e, hi, he, rfl⟩ := (lm_D hι).mp hD
  obtain ⟨w, hw, rfl, hl⟩ := (lm_Leaf hι).mp hL
  have hv : valOf (LE.dd i e hi he) ≠ valOf (LE.nd w hw) := by
    rw [valOf_dd]
    intro h
    exact hn ⟨i, e, hi, he, w, hw, rfl, hl, h.symm⟩
  apply lm_neq hι
  · obtain ⟨v, hv1, hv2⟩ := exists_diff_of_bval_ne hv
    exact ⟨v, hv1, by simpa [cmpWord] using hv2⟩
  · intro v hv
    rw [holds_rdB, lm_B hι]
    simp [cmpWord]

theorem lm_axHwit1 : (axHwit m .H1 2 (rdBp m)).Holds (lmJ hι) [] := by
  apply (axHwit_iff rfl).mpr
  intro b j hD hL hn
  obtain ⟨i, e, hi, he, rfl⟩ := (lm_D hι).mp hD
  obtain ⟨w, hw, rfl, hl⟩ := (lm_Leaf hι).mp hL
  have hv : bval (wordOf (LE.dd i e hi he)) (2 ^ m) ≠ bval (inc (wordOf (LE.nd w hw))) (2 ^ m) := by
    rw [show bval (wordOf (LE.dd i e hi he)) (2 ^ m) = i from valOf_dd, bval_inc]
    intro h
    exact hn ⟨i, e, hi, he, w, hw, rfl, hl, h.symm⟩
  apply lm_neq hι
  · obtain ⟨v, hv1, hv2⟩ := exists_diff_of_bval_ne hv
    exact ⟨v, hv1, by simpa [cmpWord] using hv2⟩
  · intro v hv
    rw [lm_rdBp hι hv]
    simp [cmpWord]

theorem lm_H0_row {w : List Bool} {hw : w.length ≤ 2 ^ m} (hl : w.length = 2 ^ m) :
    row (lmJ hι) (.srel .H0) [ι (.nd w hw)] = blkB ι (valOf (LE.nd w hw)) := by
  rw [row_srel_bin rfl]
  funext x
  apply propext
  constructor
  · rintro ⟨i, e, hi, he, w', hw', h, -, hv⟩
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨rfl, h2⟩ := h
    have := hι h2
    simp only [LE.nd.injEq] at this
    subst this
    subst hv
    exact ⟨e, hi, he, rfl⟩
  · rintro ⟨e, hi, he, rfl⟩
    exact ⟨_, e, hi, he, w, hw, rfl, hl, rfl⟩

theorem lm_H1_row {w : List Bool} {hw : w.length ≤ 2 ^ m} (hl : w.length = 2 ^ m) :
    row (lmJ hι) (.srel .H1) [ι (.nd w hw)] =
      blkB ι ((valOf (LE.nd w hw) + 1) % 2 ^ 2 ^ m) := by
  rw [row_srel_bin rfl]
  funext x
  apply propext
  constructor
  · rintro ⟨i, e, hi, he, w', hw', h, -, hv⟩
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨rfl, h2⟩ := h
    have := hι h2
    simp only [LE.nd.injEq] at this
    subst this
    subst hv
    exact ⟨e, hi, he, rfl⟩
  · rintro ⟨e, hi, he, rfl⟩
    exact ⟨_, e, hi, he, w, hw, rfl, hl, rfl⟩

theorem lm_axZero : (axZero : Fm voc).Holds (lmJ hι) [] := by
  apply axZero_iff.mpr
  intro j hj hz
  obtain ⟨w, hw, rfl, hl⟩ := (lm_Leaf hι).mp hj
  have hv : valOf (LE.nd w hw) = 0 := by
    apply bval_eq_zero_iff.mpr
    intro v hv
    have := hz (ι (.ip v hv)) ((lm_I hι).mpr ⟨v, hv, rfl⟩)
    rw [lm_B hι] at this
    simpa using this
  have hU : RowOK 1 (Base.srel Sym.H0 : Base voc) :=
    ⟨show 2 ≤ Sym.ar .H0 from le_rfl, show Sym.ar .H0 ≤ 1 + 1 from le_rfl⟩
  rw [two_iff (by rfl) hU, lm_H0_row hι hl, hv]
  have h0 : (0 : ℕ) < 2 ^ 2 ^ m := Nat.two_pow_pos _
  refine ⟨ι (.dd 0 0 h0 (by decide)), ι (.dd 0 1 h0 (by decide)), ?_,
    ⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩, ?_⟩
  · intro h
    have := hι h
    simp at this
  · rintro z ⟨e, hi, he, rfl⟩
    have : e < 2 := by simpa using he
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · left; rfl
    · right; rfl

theorem lm_pr003 {w : List Bool} {hw : w.length ≤ 2 ^ m}
    (hi : valOf (LE.nd w hw) + 1 < 2 ^ 2 ^ m) (hl : w.length = 2 ^ m) (x u : β) :
    lmJ hι (.pr 0 0 3) [ι (.nd w hw), x, u] ↔ prodF (eSq hι _ hi) x u := by
  constructor
  · rintro ⟨j', x', u', h, w', hw', -, hi', hj', hp⟩
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have := hι hj'
    simp only [LE.nd.injEq] at this
    subst this
    exact hp
  · intro hp
    exact ⟨_, _, _, rfl, w, hw, hl, hi, rfl, hp⟩

theorem lm_pr014 {w : List Bool} {hw : w.length ≤ 2 ^ m}
    (hi : valOf (LE.nd w hw) + 1 < 2 ^ 2 ^ m) (hl : w.length = 2 ^ m) (u x v : β) :
    lmJ hι (.pr 0 1 4) [ι (.nd w hw), u, x, v] ↔ prodM (eSq hι _ hi) u x v := by
  constructor
  · rintro ⟨j', u', x', v', h, w', hw', -, hi', hj', hp⟩
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have := hι hj'
    simp only [LE.nd.injEq] at this
    subst this
    exact hp
  · intro hp
    exact ⟨_, _, _, _, rfl, w, hw, hl, hi, rfl, hp⟩

theorem lm_axSquare : (axSquare : Fm voc).Holds (lmJ hι) [] := by
  apply axSquare_iff.mpr
  intro j hj hn
  obtain ⟨w, hw, rfl, hl⟩ := (lm_Leaf hι).mp hj
  have hi : valOf (LE.nd w hw) + 1 < 2 ^ 2 ^ m := by
    have h1 := bval_lt (wordOf (LE.nd w hw)) (2 ^ m)
    have h2 : bval (wordOf (LE.nd w hw)) (2 ^ m) + 1 ≠ 2 ^ 2 ^ m := by
      intro h
      apply hn
      intro p hp
      obtain ⟨v, hv, rfl⟩ := (lm_I hι).mp hp
      rw [lm_B hι]
      exact bval_eq_max_iff.mp h v hv
    show bval _ _ + 1 < _
    omega
  have hU : RowOK 1 (Base.srel Sym.H0 : Base voc) :=
    ⟨show 2 ≤ Sym.ar .H0 from le_rfl, show Sym.ar .H0 ≤ 1 + 1 from le_rfl⟩
  have hW : RowOK 1 (Base.srel Sym.H1 : Base voc) :=
    ⟨show 2 ≤ Sym.ar .H1 from le_rfl, show Sym.ar .H1 ≤ 1 + 1 from le_rfl⟩
  rw [prod_iff (by rfl) hW hU hU rfl rfl, lm_H0_row hι hl, lm_H1_row hι hl, Nat.mod_eq_of_lt hi]
  simp only [List.singleton_append, lm_pr003 hι hi hl, lm_pr014 hι hi hl]
  exact isProd_of_equiv (eSq hι _ hi)

theorem lm_Dl_dd {i e : ℕ} {hi : i < 2 ^ 2 ^ m} {he : e < 2 ^ 2 ^ i} :
    lmJ hι .Dl [ι (.dd i e hi he)] ↔ i = 2 ^ 2 ^ m - 1 := by
  constructor
  · rintro ⟨i', e', hi', he', h, rfl⟩
    simp only [List.cons.injEq, and_true] at h
    have := hι h
    simp only [LE.dd.injEq] at this
    exact this.1
  · intro h
    exact ⟨i, e, hi, he, rfl, h⟩

theorem lm_axLast : (axLast : Fm voc).Holds (lmJ hι) [] := by
  apply axLast_iff.mpr
  intro x
  by_cases hx : ∃ i e hi he, x = ι (.dd i e hi he)
  · obtain ⟨i, e, hi, he, rfl⟩ := hx
    have hD : lmJ hι .D [ι (.dd i e hi he)] := (lm_D hι).mpr ⟨i, e, hi, he, rfl⟩
    rw [lm_Dl_dd hι]
    have hall : (∀ p, lmJ hι .I [p] → lmJ hι .B [ι (.dd i e hi he), p]) ↔
        ∀ v < 2 ^ m, i.testBit v = true := by
      constructor
      · intro h v hv
        have := h _ ((lm_I hι).mpr ⟨v, hv, rfl⟩)
        rw [lm_B hι] at this
        exact this
      · intro h p hp
        obtain ⟨v, hv, rfl⟩ := (lm_I hι).mp hp
        rw [lm_B hι]
        exact h v hv
    rw [hall]
    have := bval_eq_max_iff (f := fun v => i.testBit v) (n := 2 ^ m)
    rw [bval_testBit_of_lt hi] at this
    constructor
    · intro h
      exact ⟨hD, this.mp (by omega)⟩
    · rintro ⟨-, h⟩
      have := this.mpr h
      omega
  · have h1 : ¬ lmJ hι .Dl [x] := by
      rintro ⟨i, e, hi, he, h, -⟩
      exact hx ⟨i, e, hi, he, by simpa using h⟩
    have h2 : ¬ lmJ hι .D [x] := fun h => hx ((lm_D hι).mp h)
    simp only [h1, h2, false_and]

theorem lm_A_fun : (fun x => lmJ hι .A [x]) = aB ι := by
  funext x
  apply propext
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨a, b, ha, hb, by simpa using h⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨a, b, ha, hb, rfl⟩

theorem lm_Dl_fun : (fun x => lmJ hι .Dl [x]) = blkB ι (2 ^ 2 ^ m - 1) := by
  funext x
  apply propext
  constructor
  · rintro ⟨i, e, hi, he, h, rfl⟩
    exact ⟨e, hi, he, by simpa using h⟩
  · rintro ⟨e, hi, he, rfl⟩
    exact ⟨_, e, hi, he, rfl, rfl⟩

theorem lm_pr102 (x u : β) : lmJ hι (.pr 1 0 2) [x, u] ↔ prodF (eA hι) x u := by
  constructor
  · rintro ⟨x', u', h, hp⟩
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hp
  · intro hp
    exact ⟨_, _, rfl, hp⟩

theorem lm_pr113 (u x v : β) : lmJ hι (.pr 1 1 3) [u, x, v] ↔ prodM (eA hι) u x v := by
  constructor
  · rintro ⟨u', x', v', h, hp⟩
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hp
  · intro hp
    exact ⟨_, _, _, rfl, hp⟩

theorem lm_prodA :
    ∀ φ ∈ prod (σ := voc) 0 (.rel .A) (.rel .Dl) (.rel .Dl) (.pr 1 0 2) (.pr 1 1 3),
      φ.Holds (lmJ hι) [] := by
  have hA : RowOK 0 (Base.rel Sym.A : Base voc) :=
    ⟨show 1 ≤ Sym.ar .A from le_rfl, show Sym.ar .A ≤ 0 + 1 from le_rfl⟩
  have hD : RowOK 0 (Base.rel Sym.Dl : Base voc) :=
    ⟨show 1 ≤ Sym.ar .Dl from le_rfl, show Sym.ar .Dl ≤ 0 + 1 from le_rfl⟩
  rw [prod_iff (by rfl) hA hD hD rfl rfl, row_rel_un rfl, row_rel_un rfl, lm_A_fun hι,
    lm_Dl_fun hι]
  simp only [List.nil_append, lm_pr102 hι, lm_pr113 hι]
  exact isProd_of_equiv (eA hι)

/-- **Lemma `alg:lem:large`, completeness**: the intended interpretation is a model of the
system. -/
theorem lm_model : LargeModel (lmJ hι) m := by
  intro φ hφ
  rw [largeSys, List.mem_append] at hφ
  rcases hφ with hφ | hφ
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    exacts [lm_axIuniq hι, lm_axIzero hι, lm_axIsucc hι, lm_axRoot hι, lm_axChildren hι,
      lm_axParent hι, lm_axLeaf hι, lm_axWords hι, lm_axHdom0 hι, lm_axHfun0 hι, lm_axHwit0 hι,
      lm_axHdom1 hι, lm_axHfun1 hι, lm_axHwit1 hι, lm_axZero hι, lm_axSquare hι, lm_axLast hι]
  · exact lm_prodA hι φ hφ

end Model

end AlgLower

end OpenProblems
