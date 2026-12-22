import OpenProblems.GRA.Iso

/-!
# Lemmas 6.9 and 6.11 of the thesis: types of tuples

Section 6.2 of R. Jaakkola's Master's thesis (*Algebraic fragments of first-order logic*, Tampere
University) works with types of tuples. An *atomic* `k`-ary term is a `k`-ary term of `GRA(s, I)`
(Definition 6.7), and two tuples have the same type when they satisfy the same atomic terms of
their arity (Definition 6.8; `SameType`).

**Lemma 6.9** states, for `tp(a) = tp(b)` with `a, b` of length `k`:
1. `tp(a₁, …, a_k, a_{k-1}) = tp(b₁, …, b_k, b_{k-1})`;
2. `tp(a₁, …, a_k, a_k) = tp(b₁, …, b_k, b_k)`.

Item 2 holds (`SameType.dup`). Read literally, item 1 is about the `(k+1)`-tuples that repeat the
coordinate `a_{k-1}` at the end, and it is false (`lemma_6_9_literal_false`): with one ternary
relation, the pair `(0, 1)` can have the same type in two structures while `(0, 1, 0)` does not.
What the proofs use is the swap of the last two coordinates,
`tp(a₁, …, a_{k-2}, a_k, a_{k-1}) = tp(b₁, …, b_{k-2}, b_k, b_{k-1})`, and that holds
(`SameType.swap`). The MFCS 2021 paper *Ordered fragments of first-order logic* writes the swap
with the same notation `(a₁, …, a_k, a_{k-1})`, so the slip is in the notation.

**Lemma 6.11** states that similar tuples (Definition 6.10: the same type, and the same 1-types of
the last two coordinates) satisfy the same terms of `GRA(s, I, ¬, C, ∩)`. This needs one more
hypothesis when the vocabulary has nullary relation symbols: the two structures must agree on them
(`lemma_6_11`). Without it the lemma fails, since `C(R, P)` with `P` nullary depends on `P` alone
(`lemma_6_11_needs_nullary`). In the proof of Theorem 6.13 the two structures agree on nullary
symbols by construction.
-/

namespace OpenProblems

open Dissertation

namespace Ord

open GRA GRA.Term

variable {τ : Vocab}

/-- The operators of atomic terms, `GRA(s, I)` (thesis, Definition 6.7). -/
def atomicOps (o : Op) : Prop := o = .s ∨ o = .I

/-- `tp(a) = tp(b)` (thesis, Definition 6.8): `a` and `b` have the same length and satisfy the
same atomic terms of that arity. -/
def SameType {A B : Type} (I : τ.Interp A) (J : τ.Interp B) (a : List A) (b : List B) : Prop :=
  a.length = b.length ∧
    ∀ α : Term τ, α.Uses atomicOps → α.arity = a.length → (Holds I α a ↔ Holds J α b)

section Lemma69

variable {A B : Type} {I : τ.Interp A} {J : τ.Interp B}

/-- **Lemma 6.9, item 1, corrected**: types are preserved by swapping the last two coordinates. -/
theorem SameType.swap {a : List A} {b : List B} (h : SameType I J a b) :
    SameType I J (sw a) (sw b) := by
  refine ⟨by rw [length_sw, length_sw, h.1], fun α hα hk => ?_⟩
  rw [length_sw] at hk
  by_cases h2 : 2 ≤ α.arity
  · have ha : 2 ≤ a.length := by omega
    have hb : 2 ≤ b.length := by have := h.1; omega
    have := h.2 (Term.swap α) ⟨Or.inl rfl, hα⟩ hk
    simpa [holds_swap_iff, h2, ha, hb] using this
  · rw [sw_of_length_lt (l := a) (by omega), sw_of_length_lt (l := b) (by have := h.1; omega)]
    exact h.2 α hα hk

/-- **Lemma 6.9, item 2**: types are preserved by repeating the last coordinate. -/
theorem SameType.dup {a : List A} {b : List B} {x : A} {y : B}
    (h : SameType I J (a ++ [x]) (b ++ [y])) : SameType I J (a ++ [x, x]) (b ++ [y, y]) := by
  have hl : a.length = b.length := by
    have := h.1
    simp only [List.length_append, List.length_singleton] at this
    omega
  refine ⟨by simp [hl], fun α hα hk => ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hk
  have h2 : 2 ≤ α.arity := by omega
  have hk' : (Term.subst α).arity = (a ++ [x]).length := by
    simp only [arity, ite_eq_left h2, List.length_append, List.length_singleton]
    omega
  have := h.2 (Term.subst α) ⟨Or.inr rfl, hα⟩ hk'
  rw [holds_subst_iff, holds_subst_iff, ite_eq_left h2, ite_eq_left h2, exists_getLast?_snoc,
    exists_getLast?_snoc] at this
  simpa using this

end Lemma69

/-! ## Item 1 of Lemma 6.9, read literally, is false -/

section Counterexample

/-- One ternary relation symbol. -/
def tern : Vocab := ⟨Unit, fun _ => 3⟩

/-- The relation `{(0, 1, 0)}` on `Bool` (with `0 = false`, `1 = true`). -/
def tern₁ : tern.Interp Bool := fun _ v => List.ofFn v = [false, true, false]

/-- The empty relation. -/
def tern₂ : tern.Interp Bool := fun _ _ => False

theorem holds_tern₁ {l : List Bool} : Holds tern₁ (atom ()) l ↔ l = [false, true, false] := by
  constructor
  · rintro ⟨h, hv⟩
    change List.ofFn (fun i => l.get (i.cast h.symm)) = [false, true, false] at hv
    rwa [ofFn_get_cast h] at hv
  · rintro rfl
    refine ⟨rfl, ?_⟩
    change List.ofFn (fun i => [false, true, false].get (i.cast rfl)) = [false, true, false]
    exact ofFn_get_cast rfl

theorem not_holds_tern₂ {l : List Bool} : ¬ Holds tern₂ (atom ()) l :=
  fun ⟨_, h⟩ => h

/-- An atomic term over one ternary symbol agrees on `tern₁` and `tern₂` at every tuple of arity at
most two, and at every tuple whose last two coordinates are equal. -/
theorem tern_agree (α : Term tern) (hα : α.Uses atomicOps) :
    ∀ l : List Bool, l.length = α.arity → (α.arity ≤ 2 ∨ ∃ l' x, l = l' ++ [x, x]) →
      (Holds tern₁ α l ↔ Holds tern₂ α l) := by
  induction α with
  | atom R =>
    intro l hl hc
    cases R
    have hl3 : l.length = 3 := hl
    rcases hc with hc | ⟨l', x, rfl⟩
    · exact absurd hc (by show ¬ 3 ≤ 2; omega)
    · refine ⟨fun h => ?_, fun h => absurd h not_holds_tern₂⟩
      rw [holds_tern₁] at h
      have h' := congrArg List.reverse h
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.singleton_append] at h'
      cases h'
  | diag => intro l; simp [Uses, atomicOps] at hα
  | swap X ih =>
    intro l hl hc
    change l.length = X.arity at hl
    change X.arity ≤ 2 ∨ _ at hc
    rw [holds_swap_iff, holds_swap_iff]
    split_ifs with h2
    · apply and_congr_right
      intro hl2
      rcases hc with hc | ⟨l', x, rfl⟩
      · exact ih hα.2 (sw l) (by rw [length_sw]; exact hl) (Or.inl hc)
      · rw [sw_append_pair]
        exact ih hα.2 _ hl (Or.inr ⟨l', x, rfl⟩)
    · exact ih hα.2 l hl (Or.inl (by omega))
  | eq X _ => intro l; simp [Uses, atomicOps] at hα
  | subst X ih =>
    intro l hl hc
    change l.length = (if 2 ≤ X.arity then X.arity - 1 else X.arity) at hl
    rw [holds_subst_iff, holds_subst_iff]
    split_ifs at hl ⊢ with h2
    · rcases eq_nil_or_snoc l with rfl | ⟨l'', y, rfl⟩
      · simp at hl
        omega
      · rw [exists_getLast?_snoc, exists_getLast?_snoc,
          show l'' ++ [y] ++ [y] = l'' ++ [y, y] by simp]
        exact ih hα.2 _ (by simp at hl ⊢; omega) (Or.inr ⟨l'', y, rfl⟩)
    · exact ih hα.2 l hl (Or.inl (by omega))
  | neg X _ => intro l; simp [Uses, atomicOps] at hα
  | join S T _ _ => intro l; simp [Uses, atomicOps] at hα
  | proj X _ => intro l; simp [Uses, atomicOps] at hα
  | cyl T U _ _ => intro l; simp [Uses, atomicOps] at hα
  | inter S T _ _ => intro l; simp [Uses, atomicOps] at hα
  | test T P _ _ => intro l; simp [Uses, atomicOps] at hα

/-- **Lemma 6.9, item 1, read literally, is false.** In the structures `tern₁` and `tern₂` on
`Bool`, the pair `(0, 1)` has the same type in both, while `(0, 1, 0)`, which is
`(a₁, …, a_k, a_{k-1})` for `k = 2`, does not. -/
theorem lemma_6_9_literal_false :
    SameType tern₁ tern₂ [false, true] [false, true] ∧
      ¬ SameType tern₁ tern₂ [false, true, false] [false, true, false] := by
  constructor
  · refine ⟨rfl, fun α hα hk => ?_⟩
    exact tern_agree α hα _ hk.symm (Or.inl (by rw [hk]; simp))
  · rintro ⟨-, h⟩
    have := (h (atom ()) trivial rfl).mp (holds_tern₁.mpr rfl)
    exact not_holds_tern₂ this

end Counterexample

/-! ## Lemma 6.11 -/

section Lemma611

variable {A B : Type} {I : τ.Interp A} {J : τ.Interp B}

/-- The operators of `GRA(s, I, ¬, C, ∩)`, with the thesis's `C` split into `cyl` (unary second
argument) and `test` (nullary second argument). -/
def qfOps (o : Op) : Prop := o = .s ∨ o = .I ∨ o = .neg ∨ o = .C ∨ o = .inter ∨ o = .test

/-- Similar tuples (thesis, Definition 6.10): the same type, and the same 1-types of the last two
coordinates. -/
def Similar (I : τ.Interp A) (J : τ.Interp B) (a : List A) (b : List B) : Prop :=
  SameType I J a b ∧
    List.Forall₂ (fun x y => SameType I J [x] [y]) (a.drop (a.length - 2)) (b.drop (b.length - 2))

theorem Similar.snoc_last {a : List A} {b : List B} {x : A} {y : B}
    (h : Similar I J (a ++ [x]) (b ++ [y])) : SameType I J [x] [y] := by
  have hl : a.length = b.length := by
    have := h.1.1
    simp only [List.length_append, List.length_singleton] at this
    omega
  have h2 := h.2
  rcases eq_nil_or_snoc a with rfl | ⟨a', x', rfl⟩
  · have hb : b = [] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
    subst hb
    simpa using h2
  · rcases eq_nil_or_snoc b with rfl | ⟨b', y', rfl⟩
    · simp at hl
    · have e1 : (a' ++ [x'] ++ [x]).drop ((a' ++ [x'] ++ [x]).length - 2) = [x', x] := by simp
      have e2 : (b' ++ [y'] ++ [y]).drop ((b' ++ [y'] ++ [y]).length - 2) = [y', y] := by simp
      rw [e1, e2] at h2
      simp only [List.forall₂_cons] at h2
      exact h2.2.1

theorem Similar.swap {a : List A} {b : List B} (h : Similar I J a b) :
    Similar I J (sw a) (sw b) := by
  refine ⟨h.1.swap, ?_⟩
  have hl := h.1.1
  by_cases h2 : 2 ≤ a.length
  · obtain ⟨a', x1, x2, rfl⟩ := exists_append_pair h2
    obtain ⟨b', y1, y2, rfl⟩ := exists_append_pair (show 2 ≤ b.length by omega)
    have h2' := h.2
    have e1 : (a' ++ [x1, x2]).drop ((a' ++ [x1, x2]).length - 2) = [x1, x2] := by simp
    have e2 : (b' ++ [y1, y2]).drop ((b' ++ [y1, y2]).length - 2) = [y1, y2] := by simp
    rw [e1, e2] at h2'
    simp only [List.forall₂_cons] at h2'
    rw [sw_append_pair, sw_append_pair]
    have e3 : (a' ++ [x2, x1]).drop ((a' ++ [x2, x1]).length - 2) = [x2, x1] := by simp
    have e4 : (b' ++ [y2, y1]).drop ((b' ++ [y2, y1]).length - 2) = [y2, y1] := by simp
    rw [e3, e4]
    exact List.Forall₂.cons h2'.2.1 (List.Forall₂.cons h2'.1 List.Forall₂.nil)
  · rw [sw_of_length_lt (l := a) (by omega), sw_of_length_lt (l := b) (by omega)]
    exact h.2

theorem Similar.dup {a : List A} {b : List B} {x : A} {y : B}
    (h : Similar I J (a ++ [x]) (b ++ [y])) : Similar I J (a ++ [x, x]) (b ++ [y, y]) := by
  refine ⟨h.1.dup, ?_⟩
  have hxy := h.snoc_last
  have e1 : (a ++ [x, x]).drop ((a ++ [x, x]).length - 2) = [x, x] := by simp
  have e2 : (b ++ [y, y]).drop ((b ++ [y, y]).length - 2) = [y, y] := by simp
  rw [e1, e2]
  exact List.Forall₂.cons hxy (List.Forall₂.cons hxy List.Forall₂.nil)

theorem Similar.single {x : A} {y : B} (h : SameType I J [x] [y]) : Similar I J [x] [y] :=
  ⟨h, by simpa using h⟩

/-- **Lemma 6.11 of the thesis**, with the hypothesis that the structures agree on nullary
relation symbols (`h0`): similar tuples satisfy the same terms of `GRA(s, I, ¬, C, ∩)`. -/
theorem lemma_6_11 (h0 : SameType I J [] []) (T : Term τ) (hT : T.Uses qfOps) :
    ∀ (a : List A) (b : List B), Similar I J a b → a.length = T.arity →
      (Holds I T a ↔ Holds J T b) := by
  induction T with
  | atom R =>
    intro a b h ha
    exact h.1.2 (atom R) trivial ha.symm
  | diag => simp [Uses, qfOps] at hT
  | swap X ih =>
    intro a b h ha
    change a.length = X.arity at ha
    have hb : b.length = X.arity := h.1.1 ▸ ha
    rw [holds_swap_iff, holds_swap_iff]
    split_ifs
    · rw [ha, hb, ih hT.2 (sw a) (sw b) h.swap (by rw [length_sw]; exact ha)]
    · exact ih hT.2 a b h ha
  | eq X _ => simp [Uses, qfOps] at hT
  | subst X ih =>
    intro a b h ha
    change a.length = (if 2 ≤ X.arity then X.arity - 1 else X.arity) at ha
    rw [holds_subst_iff, holds_subst_iff]
    split_ifs at ha ⊢ with h2
    · rcases eq_nil_or_snoc a with rfl | ⟨a', x, rfl⟩
      · simp at ha
        omega
      · rcases eq_nil_or_snoc b with rfl | ⟨b', y, rfl⟩
        · have := h.1.1
          simp at this
        · rw [exists_getLast?_snoc, exists_getLast?_snoc,
            show a' ++ [x] ++ [x] = a' ++ [x, x] by simp,
            show b' ++ [y] ++ [y] = b' ++ [y, y] by simp]
          exact ih hT.2 _ _ h.dup (by simp at ha ⊢; omega)
    · exact ih hT.2 a b h ha
  | neg X ih =>
    intro a b h ha
    have hb : b.length = X.arity := h.1.1 ▸ ha
    show (a.length = X.arity ∧ ¬ Holds I X a) ↔ (b.length = X.arity ∧ ¬ Holds J X b)
    rw [ih hT.2 a b h ha]
    exact ⟨fun h' => ⟨hb, h'.2⟩, fun h' => ⟨ha, h'.2⟩⟩
  | join S T _ _ => simp [Uses, qfOps] at hT
  | proj X _ => simp [Uses, qfOps] at hT
  | cyl T U ihT ihU =>
    intro a b h ha
    have hl := h.1.1
    rw [holds_cyl_iff, holds_cyl_iff]
    change a.length = (if 1 ≤ T.arity ∧ U.arity = 1 then T.arity
      else if T.arity = 1 ∧ 1 ≤ U.arity then U.arity else 0) at ha
    split_ifs at ha ⊢ with h1 h2
    · rw [ihT hT.2.1 a b h ha]
      apply and_congr_right
      intro _
      rcases eq_nil_or_snoc a with rfl | ⟨a', x, rfl⟩
      · simp at ha
        omega
      · rcases eq_nil_or_snoc b with rfl | ⟨b', y, rfl⟩
        · simp at hl
        · rw [exists_getLast?_snoc, exists_getLast?_snoc]
          exact ihU hT.2.2 [x] [y] (Similar.single h.snoc_last) (by simp; omega)
    · rw [ihU hT.2.2 a b h ha]
      apply and_congr_right
      intro _
      rcases eq_nil_or_snoc a with rfl | ⟨a', x, rfl⟩
      · simp at ha
        omega
      · rcases eq_nil_or_snoc b with rfl | ⟨b', y, rfl⟩
        · simp at hl
        · rw [exists_getLast?_snoc, exists_getLast?_snoc]
          exact ihT hT.2.1 [x] [y] (Similar.single h.snoc_last) (by simp; omega)
    · exact Iff.rfl
  | inter S T ihS ihT =>
    intro a b h ha
    change a.length = (if S.arity = T.arity then S.arity else 0) at ha
    show (S.arity = T.arity ∧ Holds I S a ∧ Holds I T a) ↔
      (S.arity = T.arity ∧ Holds J S b ∧ Holds J T b)
    by_cases hST : S.arity = T.arity
    · rw [ite_eq_left hST] at ha
      rw [ihS hT.2.1 a b h ha, ihT hT.2.2 a b h (ha.trans hST)]
    · simp [hST]
  | test T P ihT ihP =>
    intro a b h ha
    show (Holds I T a ∧ P.arity = 0 ∧ Holds I P []) ↔ (Holds J T b ∧ P.arity = 0 ∧ Holds J P [])
    rw [ihT hT.2.1 a b h ha]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨hP0, hP⟩
      exact ⟨hP0, (ihP hT.2.2 [] [] ⟨h0, by simp⟩ hP0.symm).mp hP⟩
    · rintro ⟨hP0, hP⟩
      exact ⟨hP0, (ihP hT.2.2 [] [] ⟨h0, by simp⟩ hP0.symm).mpr hP⟩

end Lemma611

/-! ## Lemma 6.11 needs agreement on nullary symbols -/

section Nullary

/-- A unary symbol (`true`) and a nullary symbol (`false`). -/
def unNull : Vocab := ⟨Bool, fun b => if b then 1 else 0⟩

/-- Both symbols true. -/
def unNull₁ : unNull.Interp Unit := fun _ _ => True

/-- The unary symbol true, the nullary symbol false. -/
def unNull₂ : unNull.Interp Unit := fun b _ => b = true

theorem unNull_agree (α : Term unNull) (hα : α.Uses atomicOps) (hk : α.arity = 1) :
    ∀ l : List Unit, Holds unNull₁ α l ↔ Holds unNull₂ α l := by
  induction α with
  | atom R =>
    intro l
    cases R
    · exact absurd hk (by show ¬ (if false = true then 1 else 0) = 1; simp)
    · exact ⟨fun ⟨h, _⟩ => ⟨h, rfl⟩, fun ⟨h, _⟩ => ⟨h, trivial⟩⟩
  | diag => simp [Uses, atomicOps] at hα
  | swap X ih =>
    intro l
    have hX : X.arity = 1 := hk
    rw [holds_swap_iff, holds_swap_iff, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ih hα.2 hX l
  | eq X _ => simp [Uses, atomicOps] at hα
  | subst X ih =>
    intro l
    rw [holds_subst_iff, holds_subst_iff]
    change (if 2 ≤ X.arity then X.arity - 1 else X.arity) = 1 at hk
    split_ifs at hk ⊢ with h2
    · -- every atomic term over `unNull` has arity at most one
      exfalso
      have bound : ∀ β : Term unNull, β.Uses atomicOps → β.arity ≤ 1 := by
        intro β hβ
        induction β with
        | atom R => cases R <;> simp [arity, unNull]
        | swap Y ihY => exact ihY hβ.2
        | subst Y ihY =>
          show (if 2 ≤ Y.arity then Y.arity - 1 else Y.arity) ≤ 1
          have := ihY hβ.2
          split_ifs <;> omega
        | _ => simp [Uses, atomicOps] at hβ
      have := bound X hα.2
      omega
    · exact ih hα.2 hk l
  | neg X _ => simp [Uses, atomicOps] at hα
  | join S T _ _ => simp [Uses, atomicOps] at hα
  | proj X _ => simp [Uses, atomicOps] at hα
  | cyl T U _ _ => simp [Uses, atomicOps] at hα
  | inter S T _ _ => simp [Uses, atomicOps] at hα
  | test T P _ _ => simp [Uses, atomicOps] at hα

/-- **Lemma 6.11 needs agreement on nullary symbols.** The 1-tuples `(())` in `unNull₁` and
`unNull₂` are similar, yet `C(R, P)` (here `test (atom true) (atom false)`) holds at one and not
at the other. -/
theorem lemma_6_11_needs_nullary :
    Similar unNull₁ unNull₂ [()] [()] ∧
      Holds unNull₁ (test (atom true) (atom false)) [()] ∧
      ¬ Holds unNull₂ (test (atom true) (atom false)) [()] := by
  have hs : SameType unNull₁ unNull₂ [()] [()] :=
    ⟨rfl, fun α hα hk => unNull_agree α hα hk [()]⟩
  refine ⟨Similar.single hs, ⟨⟨rfl, trivial⟩, rfl, rfl, trivial⟩, ?_⟩
  exact fun ⟨_, _, _, h⟩ => Bool.false_ne_true h

end Nullary

end Ord

end OpenProblems
