import CQC.Final.UnivPrimrec
import CQC.Final.PrimHelp
import CQC.TCS500.Databases

/-!
# The bit codes of TCS500: primitive recursiveness and unique decoding

`code_eq`: `tcode n` in terms of the binary digits `digs`; `primrec_code`.
`code_append_inj`: `tcode` is prefix free; hence so are `seqCode`, `atomBits` and `BagCQ.bits`
(`bits_append_inj`), and the whole input of `bagContainment` determines the signature, the two
numbers and the two queries (`contained_of_bits_eq`).
-/

set_option linter.unusedSectionVars false

namespace CQC

namespace TCS

open TCS500.Full.D hiding code
open Univ

local notation "tcode" => TCS500.Full.D.code

/-! ### Binary digits -/

theorem digs_length : ∀ {n : ℕ}, 0 < n → (digs n).length = n.log2 + 1
  | n, hn => by
    rw [digs_pos hn, List.length_cons]
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have h1 : n = 1 := by omega
      subst h1
      rw [show (1 : ℕ) / 2 = 0 from rfl, Nat.log2_def 1]
      simp [digs]
    · have hlt : n / 2 < n := Nat.div_lt_self hn (by norm_num)
      rw [digs_length (n := n / 2) (by omega), Nat.log2_def n, ite_eq_left_iff.mpr (fun h => absurd h2 h)]

theorem digs_getD : ∀ (n i : ℕ), (digs n).getD i false = n.testBit i
  | 0, i => by simp [digs]
  | n + 1, 0 => by rw [digs_pos (Nat.succ_pos n)]; simp
  | n + 1, i + 1 => by
    rw [digs_pos (Nat.succ_pos n), List.getD_cons_succ, digs_getD ((n + 1) / 2) i,
      Nat.testBit_add_one]

theorem list_eq_range_map (l : List Bool) : l = (List.range l.length).map fun i => l.getD i false := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem?_eq_getElem h1]

theorem bin_eq_digs {n : ℕ} (hn : 0 < n) : bin n = (digs n).reverse := by
  rw [bin, binWidth, ← digs_length hn]
  conv_rhs => rw [list_eq_range_map (digs n)]
  rw [List.map_reverse]
  congr 1
  apply List.map_congr_left
  intro i _
  exact (digs_getD n i).symm

theorem bin_length {n : ℕ} : (bin n).length = n.log2 + 1 := by
  simp [bin, binWidth]

theorem code_eq (n : ℕ) :
    tcode n = List.replicate (digs (n + 1)).length true ++ [false] ++ (digs (n + 1)).reverse := by
  rw [TCS500.Full.D.code, bin_eq_digs (Nat.succ_pos n), digs_length (Nat.succ_pos n)]

theorem primrec_code : Primrec tcode := by
  have hd := primrec_digs.comp Primrec.succ
  exact (Primrec.list_append.comp (Primrec.list_append.comp
    (PrimHelp.primrec_replicate (Primrec.list_length.comp hd) (Primrec.const true))
    (Primrec.const [false])) (Primrec.list_reverse.comp hd)).of_eq fun n => (code_eq n).symm

theorem primrec_seqCode_code : Primrec (seqCode tcode) := by
  unfold seqCode
  exact Primrec.list_append.comp (primrec_code.comp Primrec.list_length)
    (Primrec.list_flatMap Primrec.id (primrec_code.comp Primrec.snd).to₂)

/-! ### Prefix codes -/

/-- A prefix-free encoding. -/
def PF {α : Type} (enc : α → Bits) : Prop := ∀ x y s t, enc x ++ s = enc y ++ t → x = y ∧ s = t

theorem replicate_false_inj : ∀ {j k : ℕ} {s t : Bits},
    List.replicate j true ++ false :: s = List.replicate k true ++ false :: t → j = k ∧ s = t
  | 0, 0, s, t, h => by simpa using h
  | 0, k + 1, s, t, h => by simp [List.replicate_succ] at h
  | j + 1, 0, s, t, h => by simp [List.replicate_succ] at h
  | j + 1, k + 1, s, t, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := replicate_false_inj h
    exact ⟨by rw [h1], h2⟩

theorem bin_inj {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : bin n = bin m) : n = m := by
  rw [bin_eq_digs hn, bin_eq_digs hm, List.reverse_inj] at h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← digs_getD, ← digs_getD, h]

theorem pf_code : PF tcode := by
  intro n m s t h
  have e : ∀ k (u : Bits), tcode k ++ u =
      List.replicate ((k + 1).log2 + 1) true ++ false :: (bin (k + 1) ++ u) := by
    intro k u
    simp [TCS500.Full.D.code]
  rw [e, e] at h
  obtain ⟨h1, h2⟩ := replicate_false_inj h
  have hl : (bin (n + 1)).length = (bin (m + 1)).length := by
    rw [bin_length, bin_length, h1]
  obtain ⟨h3, h4⟩ := List.append_inj h2 hl
  exact ⟨by have := bin_inj (Nat.succ_pos n) (Nat.succ_pos m) h3; omega, h4⟩

theorem pf_flatten_list {α : Type} {enc : α → Bits} (h : PF enc) :
    ∀ (l l' : List α) (s t : Bits), l.length = l'.length →
      (l.map enc).flatten ++ s = (l'.map enc).flatten ++ t → l = l' ∧ s = t
  | [], [], s, t, _, e => ⟨rfl, by simpa using e⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | x :: l, y :: l', s, t, hl, e => by
    simp only [List.map_cons, List.flatten_cons, List.append_assoc] at e
    obtain ⟨rfl, e'⟩ := h x y _ _ e
    obtain ⟨rfl, rfl⟩ := pf_flatten_list h l l' s t (by simpa using hl) e'
    exact ⟨rfl, rfl⟩

theorem pf_flatten_ofFn {α : Type} {enc : α → Bits} (h : PF enc) {n : ℕ} (f g : Fin n → α)
    (s t : Bits) (e : (List.ofFn fun i => enc (f i)).flatten ++ s =
      (List.ofFn fun i => enc (g i)).flatten ++ t) : f = g ∧ s = t := by
  have e' : ((List.ofFn f).map enc).flatten ++ s = ((List.ofFn g).map enc).flatten ++ t := by
    simpa [List.map_ofFn, Function.comp_def] using e
  obtain ⟨h1, h2⟩ := pf_flatten_list h _ _ s t (by simp) e'
  exact ⟨List.ofFn_injective h1, h2⟩

theorem pf_seqCode {α : Type} {enc : α → Bits} (h : PF enc) : PF (seqCode enc) := by
  intro x y s t e
  simp only [seqCode, List.append_assoc] at e
  obtain ⟨hl, e'⟩ := pf_code _ _ _ _ e
  rw [List.flatMap_def, List.flatMap_def] at e'
  exact pf_flatten_list h x y s t hl e'

theorem pf_atomBits {σ : Sig} {V : Type} {enc : V → Bits} (h : PF enc) :
    PF (atomBits (σ := σ) enc) := by
  rintro ⟨i, f⟩ ⟨i', f'⟩ s t e
  simp only [atomBits, allFin, List.append_assoc] at e
  obtain ⟨hi, e'⟩ := pf_code _ _ _ _ e
  have hi' : i = i' := Fin.ext hi
  subst hi'
  obtain ⟨rfl, rfl⟩ := pf_flatten_ofFn h f f' s t e'
  exact ⟨rfl, rfl⟩

/-- The encoding of variables and constants. -/
def encV {k c : ℕ} (v : Fin k ⊕ Fin c) : Bits :=
  match v with
  | .inl i => false :: tcode i.val
  | .inr i => true :: tcode i.val

theorem pf_encV {k c : ℕ} : PF (encV (k := k) (c := c)) := by
  rintro (i | i) (j | j) s t e <;> simp only [encV, List.cons_append, List.cons.injEq] at e
  · obtain ⟨h1, h2⟩ := pf_code _ _ _ _ e.2
    exact ⟨by rw [Fin.ext h1], h2⟩
  · exact absurd e.1 (by simp)
  · exact absurd e.1 (by simp)
  · obtain ⟨h1, h2⟩ := pf_code _ _ _ _ e.2
    exact ⟨by rw [Fin.ext h1], h2⟩

theorem bagBits_eq {σ : Sig} {c r : ℕ} (q : BagCQ σ c r) :
    q.bits = tcode q.vars ++ seqCode (atomBits encV) q.body ++
      (allFin fun i => tcode (q.head i).val).flatten := by
  unfold BagCQ.bits
  have e : (atomBits (σ := σ) fun v : Fin q.vars ⊕ Fin c => match v with
      | .inl i => false :: tcode i.val
      | .inr i => true :: tcode i.val) = atomBits encV := by
    congr 1
    funext v
    cases v <;> rfl
  exact congrArg (fun g => tcode q.vars ++ seqCode g q.body ++
    (allFin fun i => tcode (q.head i).val).flatten) e

theorem pf_code_val {k : ℕ} : PF fun i : Fin k => tcode i.val := by
  intro x y s t e
  obtain ⟨h1, h2⟩ := pf_code _ _ _ _ e
  exact ⟨Fin.ext h1, h2⟩

theorem bits_append_inj {σ : Sig} {c r : ℕ} : PF (BagCQ.bits (σ := σ) (c := c) (r := r)) := by
  rintro ⟨k, body, head, safe⟩ ⟨k', body', head', safe'⟩ s t e
  simp only [bagBits_eq, List.append_assoc] at e
  obtain ⟨hk, e1⟩ := pf_code _ _ _ _ e
  subst hk
  obtain ⟨rfl, e2⟩ := pf_seqCode (pf_atomBits pf_encV) _ _ _ _ e1
  obtain ⟨rfl, rfl⟩ := pf_flatten_ofFn pf_code_val head head' s t e2
  exact ⟨rfl, rfl⟩

/-- The containment property of `bagContainment`. -/
def Contained {σ : Sig} {c r : ℕ} (a b : BagCQ σ c r) : Prop :=
  ∀ d (h : Fin c → Fin d), Function.Injective h → ∀ z db, a.eval h z db ≤ b.eval h z db

/-- The language of `bagContainment`. -/
def Lang (x : Bits) : Prop := ∃ (σ : Sig) (c r : ℕ) (a b : BagCQ σ c r),
  x = seqCode tcode σ ++ tcode c ++ tcode r ++ a.bits ++ b.bits ∧ Contained a b

theorem bagContainment_eq : bagContainment = decidableTM Lang := rfl

/-- **Unique decoding**: the input determines the queries. -/
theorem contained_of_bits_eq {σ σ' : Sig} {c c' r r' : ℕ} (a b : BagCQ σ c r)
    (a' b' : BagCQ σ' c' r')
    (e : seqCode tcode σ ++ tcode c ++ tcode r ++ a.bits ++ b.bits =
      seqCode tcode σ' ++ tcode c' ++ tcode r' ++ a'.bits ++ b'.bits) :
    Contained a b ↔ Contained a' b' := by
  simp only [List.append_assoc] at e
  obtain ⟨hσ, e1⟩ := pf_seqCode pf_code _ _ _ _ e
  subst hσ
  obtain ⟨hc, e2⟩ := pf_code _ _ _ _ e1
  subst hc
  obtain ⟨hr, e3⟩ := pf_code _ _ _ _ e2
  subst hr
  obtain ⟨rfl, e4⟩ := bits_append_inj _ _ _ _ e3
  obtain ⟨rfl, -⟩ := bits_append_inj b b' [] [] (by simpa using e4)
  exact Iff.rfl

end TCS

end CQC
