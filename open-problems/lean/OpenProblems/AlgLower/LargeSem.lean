import OpenProblems.AlgLower.Large

/-!
# The meaning of the formulas of Lemma `alg:lem:large`

For every formula of `largeSys m` this file states its meaning in a structure `J`, in terms of
the value `lv J m p` of the labels of an element of `I` and the value `dv J m x` of the depth of a
tree node. The inequality witness `neq` is characterized in both directions: it always yields an
address at which the two readings differ (`neq_sound`), and conversely such an address gives the
witness when the labels of `I` are unique (`neq_complete`).
-/

namespace OpenProblems

open Dissertation

namespace AlgLower

open GRA

section Sem

open Classical

variable {α : Type} {J : LInterp voc α} {m : ℕ}

/-- The value of the `m` labels of `p`. -/
noncomputable def lv (J : LInterp voc α) (m : ℕ) (p : α) : ℕ := bval (bitsOf J .lab p) m

/-- The value of the `m + 1` depth bits of `x`. -/
noncomputable def dv (J : LInterp voc α) (m : ℕ) (x : α) : ℕ := bval (bitsOf J .dep x) (m + 1)

theorem axIuniq_iff :
    (axIuniq m).Holds J [] ↔
      ∀ p q, J .I [p] → J .I [q] → lv J m p = lv J m q → q = p := by
  simp [axIuniq, lv]

theorem axIzero_iff : (axIzero m).Holds J [] ↔ ∃ p, J .I [p] ∧ lv J m p = 0 := by
  simp [axIzero, lv]

theorem axIsucc_iff :
    (axIsucc m).Holds J [] ↔
      ∀ p, J .I [p] → lv J m p + 1 ≠ 2 ^ m → ∃ q, J .I [q] ∧ lv J m q = lv J m p + 1 := by
  simp [axIsucc, lv]

theorem axRoot_iff : (axRoot m).Holds J [] ↔ ∃ x, J .Tn [x] ∧ dv J m x = 0 := by
  simp [axRoot, dv]

theorem child_iff {b : Bool} {x : α} :
    (child m b).Holds J [x] ↔
      ∃ y, J .Ch [x, y] ∧ J .Tn [y] ∧ (J .Pc [y] ↔ b = true) ∧ dv J m y = dv J m x + 1 := by
  cases b <;> simp [child, dv]

theorem axChildren_iff :
    (axChildren m).Holds J [] ↔
      ∀ x, J .Tn [x] → ¬ J (.dep m) [x] → ∀ b : Bool,
        ∃ y, J .Ch [x, y] ∧ J .Tn [y] ∧ (J .Pc [y] ↔ b = true) ∧ dv J m y = dv J m x + 1 := by
  simp only [axChildren, Fm.holds_all, Fm.holds_imp, Fm.holds_and, Fm.holds_neg, List.nil_append,
    child_iff, Bool.forall_bool]
  simp

theorem axParent_iff :
    (axParent : Fm voc).Holds J [] ↔ ∀ y x x', J .Ch [x, y] → J .Ch [x', y] → x' = x := by
  simp [axParent]

theorem axLeaf_iff :
    (axLeaf m).Holds J [] ↔
      ∀ x, J .Leaf [x] ↔ J .Tn [x] ∧ J (.dep m) [x] ∧ bval (bitsOf J .dep x) m = 0 := by
  simp [axLeaf]

/-- The value of the address predicates `adr c j (a, b)`. -/
noncomputable def adrv (J : LInterp voc α) (m c : ℕ) (a b : α) : ℕ :=
  bval (fun j => decide (J (.adr c j) [a, b])) m

@[simp] theorem holds_eqB_adr {c i n : ℕ} {a b : α} {l : List α} :
    (eqB (fun j => ra (.adr c j) 1) (rb .lab i) n).Holds J (a :: b :: l) ↔
      bval (fun j => decide (J (.adr c j) [a, b])) n = bval (bitsAt J .lab (a :: b :: l) i) n :=
  holds_eqB (fun _ => by simp) (fun _ => holds_rb J (fun _ => rfl)) n

@[simp] theorem holds_eqB_sadr {c i n : ℕ} {a b : α} {l : List α} :
    (eqB (fun j => rs (.adr c j) 1) (rb .lab i) n).Holds J (b :: a :: l) ↔
      bval (fun j => decide (J (.adr c j) [a, b])) n = bval (bitsAt J .lab (b :: a :: l) i) n :=
  holds_eqB (fun _ => by simp) (fun _ => holds_rb J (fun _ => rfl)) n

theorem vread_iff {c : ℕ} {Rd : Fm voc} {a b : α} :
    (vread m c Rd).Holds J [a, b] ↔
      ∃ p, J .I [p] ∧ Rd.Holds J [a, b, p] ∧ adrv J m c a b = lv J m p := by
  simp [vread, adrv, lv]

theorem vreadS_iff {c : ℕ} {Rd : Fm voc} {a b : α} :
    (vreadS m c Rd).Holds J [a, b] ↔
      ∃ p, J .I [p] ∧ Rd.Holds J [b, a, p] ∧ adrv J m c a b = lv J m p := by
  simp [vreadS, adrv, lv]

/-- **The inequality witness yields a differing address.** No property of `I` is needed. -/
theorem neq_sound {c : ℕ} {Ra Rb : Fm voc} {a b : α} (h : (neq m c Ra Rb).Holds J [a, b]) :
    ∃ p, J .I [p] ∧ (Ra.Holds J [a, b, p] ↔ ¬ Rb.Holds J [b, a, p]) := by
  simp only [neq, Fm.holds_xor, vread_iff, vreadS_iff] at h
  by_cases ha : ∃ p, J .I [p] ∧ Ra.Holds J [a, b, p] ∧ adrv J m c a b = lv J m p
  · obtain ⟨p, hp, hr, he⟩ := ha
    have hb : ¬ ∃ p, J .I [p] ∧ Rb.Holds J [b, a, p] ∧ adrv J m c a b = lv J m p := fun hb =>
      h ⟨fun _ => hb, fun _ => ⟨p, hp, hr, he⟩⟩
    exact ⟨p, hp, by
      constructor
      · intro _ hr'; exact hb ⟨p, hp, hr', he⟩
      · intro _; exact hr⟩
  · have hb : ∃ p, J .I [p] ∧ Rb.Holds J [b, a, p] ∧ adrv J m c a b = lv J m p := by
      by_contra hb; exact h ⟨fun h' => absurd h' ha, fun h' => absurd h' hb⟩
    obtain ⟨p, hp, hr, he⟩ := hb
    exact ⟨p, hp, by
      constructor
      · intro hr'; exact absurd ⟨p, hp, hr', he⟩ ha
      · intro hn; exact absurd hr hn⟩

/-- **A differing address yields the inequality witness**, when the labels of `I` are unique and
the address predicates name the address. -/
theorem neq_complete {c : ℕ} {Ra Rb : Fm voc} {a b p : α}
    (huniq : ∀ q, J .I [q] → lv J m q = lv J m p → q = p) (hp : J .I [p])
    (hadr : adrv J m c a b = lv J m p) (hR : Ra.Holds J [a, b, p] ↔ ¬ Rb.Holds J [b, a, p]) :
    (neq m c Ra Rb).Holds J [a, b] := by
  simp only [neq, Fm.holds_xor, vread_iff, vreadS_iff]
  have e1 : (∃ q, J .I [q] ∧ Ra.Holds J [a, b, q] ∧ adrv J m c a b = lv J m q) ↔
      Ra.Holds J [a, b, p] := by
    constructor
    · rintro ⟨q, hq, hr, he⟩
      rw [huniq q hq (he.symm.trans hadr)] at hr; exact hr
    · intro hr; exact ⟨p, hp, hr, hadr⟩
  have e2 : (∃ q, J .I [q] ∧ Rb.Holds J [b, a, q] ∧ adrv J m c a b = lv J m q) ↔
      Rb.Holds J [b, a, p] := by
    constructor
    · rintro ⟨q, hq, hr, he⟩
      rw [huniq q hq (he.symm.trans hadr)] at hr; exact hr
    · intro hr; exact ⟨p, hp, hr, hadr⟩
  rw [e1, e2]
  tauto

@[simp] theorem holds_rdB {x y p : α} : (rdB : Fm voc).Holds J [x, y, p] ↔ J .B [x, p] := by
  simp [rdB]

@[simp] theorem holds_rdBp {x y p : α} :
    (rdBp m).Holds J [x, y, p] ↔
      ¬ (J .B [x, p] ↔ ∀ q, J .I [q] → lv J m q < lv J m p → J .B [x, q]) := by
  simp [rdBp, lv]

theorem axWords_iff :
    (axWords m).Holds J [] ↔
      ∀ a b, J .Leaf [a] → J .Leaf [b] → b ≠ a → (neq m 0 rdB rdB).Holds J [a, b] := by
  simp [axWords]

theorem axHdom_iff {H : Sym} (hH : H.ar = 2) :
    (axHdom H).Holds J [] ↔ ∀ b j, J H [b, j] → J .D [b] ∧ J .Leaf [j] := by
  simp [axHdom, hH]

theorem axHfun_iff {H : Sym} (hH : H.ar = 2) :
    (axHfun H).Holds J [] ↔ ∀ b j j', J H [b, j] → J H [b, j'] → j' = j := by
  simp [axHfun, hH]

theorem axHwit_iff {H : Sym} (hH : H.ar = 2) {c : ℕ} {Rb : Fm voc} :
    (axHwit m H c Rb).Holds J [] ↔
      ∀ b j, J .D [b] → J .Leaf [j] → ¬ J H [b, j] → (neq m c rdB Rb).Holds J [b, j] := by
  simp [axHwit, hH]

theorem allB_true_iff {x : α} : (allB true).Holds J [x] ↔ ∀ p, J .I [p] → J .B [x, p] := by
  simp [allB]

theorem allB_false_iff {x : α} : (allB false).Holds J [x] ↔ ∀ p, J .I [p] → ¬ J .B [x, p] := by
  simp [allB]

theorem axZero_iff :
    (axZero : Fm voc).Holds J [] ↔
      ∀ j, J .Leaf [j] → (∀ p, J .I [p] → ¬ J .B [j, p]) →
        (two (σ := voc) 1 (.srel .H0)).Holds J [j] := by
  simp only [axZero, Fm.holds_all, Fm.holds_imp, Fm.holds_and, List.nil_append, allB_false_iff]
  simp

theorem axSquare_iff :
    (axSquare : Fm voc).Holds J [] ↔
      ∀ j, J .Leaf [j] → ¬ (∀ p, J .I [p] → J .B [j, p]) →
        ∀ φ ∈ prod (σ := voc) 1 (.srel .H1) (.srel .H0) (.srel .H0) (.pr 0 0 3) (.pr 0 1 4),
          φ.Holds J [j] := by
  simp only [axSquare, Fm.holds_all, Fm.holds_imp, Fm.holds_and, Fm.holds_neg, List.nil_append,
    allB_true_iff, Fm.holds_conj]
  simp

theorem axLast_iff :
    (axLast : Fm voc).Holds J [] ↔ ∀ x, J .Dl [x] ↔ J .D [x] ∧ ∀ p, J .I [p] → J .B [x, p] := by
  simp only [axLast, Fm.holds_all, Fm.holds_iff, Fm.holds_and, List.nil_append, allB_true_iff]
  simp

/-- A converse binary row at a one-element anchor. -/
theorem row_srel_bin {s : Sym} (hs : s.ar = 2) {j : α} :
    row J (.srel s) [j] = fun x => J s [x, j] := by
  funext x; simp [row, Base.Holds, Base.ar, hs]

/-- A unary row. -/
theorem row_rel_un {s : Sym} (hs : s.ar = 1) {ā : List α} :
    row J (.rel s) ā = fun x => J s [x] := by
  funext x; simp [row, Base.Holds, Base.ar, hs]

end Sem

end AlgLower

end OpenProblems
