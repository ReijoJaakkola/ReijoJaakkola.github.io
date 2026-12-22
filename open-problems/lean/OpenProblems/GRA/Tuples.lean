import OpenProblems.GRA.Basic

/-!
# Tuples: swapping and padding at the end

Operations on tuples (lists, last coordinate last) used with the operations of general relation
algebra that act on the last coordinates: `sw` swaps the last two coordinates and `pad` repeats
the last coordinate. The lemmas `holds_swap_iff`, `holds_subst_iff`, `holds_cyl_iff` and
`holds_eq_iff` restate the semantics of `s`, `I`, `C` and `E` with them.
-/

universe u v

namespace OpenProblems

open Dissertation

namespace GRA

section Tuples

variable {A : Type u}

theorem eq_nil_or_snoc (l : List A) : l = [] ∨ ∃ l' x, l = l' ++ [x] := by
  rcases List.eq_nil_or_concat l with h | ⟨l', x, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨l', x, by rw [h, List.concat_eq_append]⟩

/-- The tuple with its last two coordinates swapped; unchanged below length two. -/
def sw (l : List A) : List A :=
  match l.reverse with
  | b :: a :: r => (a :: b :: r).reverse
  | _ => l

@[simp] theorem sw_append_pair (l : List A) (a b : A) : sw (l ++ [a, b]) = l ++ [b, a] := by
  simp [sw]

theorem exists_append_pair {l : List A} (h : 2 ≤ l.length) : ∃ l' a b, l = l' ++ [a, b] := by
  rcases eq_nil_or_snoc l with rfl | ⟨l₁, b, rfl⟩
  · simp at h
  rcases eq_nil_or_snoc l₁ with rfl | ⟨l', a, rfl⟩
  · simp at h
  exact ⟨l', a, b, by simp⟩

theorem sw_of_length_lt {l : List A} (h : l.length < 2) : sw l = l := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · rfl
  · rfl
  · simp only [List.length_cons] at h
    omega

theorem length_sw (l : List A) : (sw l).length = l.length := by
  by_cases h : 2 ≤ l.length
  · obtain ⟨l', a, b, rfl⟩ := exists_append_pair h
    simp
  · rw [sw_of_length_lt (l := l) (by omega)]

theorem sw_sw (l : List A) : sw (sw l) = l := by
  by_cases h : 2 ≤ l.length
  · obtain ⟨l', a, b, rfl⟩ := exists_append_pair h
    simp
  · rw [sw_of_length_lt (l := l) (by omega), sw_of_length_lt (l := l) (by omega)]

theorem map_sw {B : Type v} (f : A → B) (l : List A) : (sw l).map f = sw (l.map f) := by
  by_cases h : 2 ≤ l.length
  · obtain ⟨l', a, b, rfl⟩ := exists_append_pair h
    simp
  · rw [sw_of_length_lt (l := l) (by omega),
      sw_of_length_lt (l := l.map f) (by rw [List.length_map]; omega)]

theorem getLast?_snoc (l : List A) (x : A) : (l ++ [x]).getLast? = some x := by
  simp

theorem exists_pair_iff {l : List A} {P : List A → Prop} :
    (∃ l' a b, l = l' ++ [a, b] ∧ P (l' ++ [b, a])) ↔ 2 ≤ l.length ∧ P (sw l) := by
  constructor
  · rintro ⟨l', a, b, rfl, h⟩
    exact ⟨by simp, by simpa using h⟩
  · rintro ⟨hl, h⟩
    obtain ⟨l', a, b, rfl⟩ := exists_append_pair hl
    exact ⟨l', a, b, rfl, by simpa using h⟩

theorem exists_snoc_dup_iff {l : List A} {P : List A → Prop} :
    (∃ l' a, l = l' ++ [a] ∧ P (l' ++ [a, a])) ↔ ∃ a, l.getLast? = some a ∧ P (l ++ [a]) := by
  constructor
  · rintro ⟨l', a, rfl, h⟩
    refine ⟨a, getLast?_snoc l' a, ?_⟩
    rw [List.append_assoc]
    exact h
  · rintro ⟨a, ha, h⟩
    rcases eq_nil_or_snoc l with rfl | ⟨l', b, rfl⟩
    · simp at ha
    · rw [getLast?_snoc, Option.some.injEq] at ha
      subst ha
      refine ⟨l', b, rfl, ?_⟩
      rw [List.append_assoc] at h
      exact h

theorem exists_snoc_iff {l : List A} {P : A → Prop} :
    (∃ l' a, l = l' ++ [a] ∧ P a) ↔ ∃ a, l.getLast? = some a ∧ P a := by
  constructor
  · rintro ⟨l', a, rfl, h⟩
    exact ⟨a, getLast?_snoc l' a, h⟩
  · rintro ⟨a, ha, h⟩
    rcases eq_nil_or_snoc l with rfl | ⟨l', b, rfl⟩
    · simp at ha
    · rw [getLast?_snoc, Option.some.injEq] at ha
      subst ha
      exact ⟨l', b, rfl, h⟩

theorem exists_dup_iff {l : List A} :
    (∃ l' a, l = l' ++ [a, a]) ↔ 2 ≤ l.length ∧ sw l = l := by
  constructor
  · rintro ⟨l', a, rfl⟩
    exact ⟨by simp, by simp⟩
  · rintro ⟨hl, h⟩
    obtain ⟨l', a, b, rfl⟩ := exists_append_pair hl
    simp only [sw_append_pair, List.append_cancel_left_eq, List.cons.injEq, and_true] at h
    exact ⟨l', a, by rw [h.1]⟩

/-- The tuple extended to length `M` by repeating its last coordinate. -/
def pad (l : List A) (M : ℕ) : List A :=
  match l.getLast? with
  | some x => l ++ List.replicate (M - l.length) x
  | none => l

@[simp] theorem pad_nil (M : ℕ) : pad ([] : List A) M = [] := rfl

theorem pad_snoc (l : List A) (x : A) (M : ℕ) :
    pad (l ++ [x]) M = l ++ x :: List.replicate (M - (l.length + 1)) x := by
  simp [pad]

theorem pad_of_length_eq {l : List A} {M : ℕ} (h : l.length = M) : pad l M = l := by
  rcases eq_nil_or_snoc l with rfl | ⟨l', x, rfl⟩
  · rfl
  · rw [pad_snoc]
    simp only [List.length_append, List.length_singleton] at h
    rw [show M - (l'.length + 1) = 0 by omega]
    simp

theorem length_le_length_pad (l : List A) (M : ℕ) : l.length ≤ (pad l M).length := by
  rcases eq_nil_or_snoc l with rfl | ⟨l', x, rfl⟩
  · simp
  · rw [pad_snoc]
    simp

theorem length_pad {l : List A} {M : ℕ} (h1 : 1 ≤ l.length) (h2 : l.length ≤ M) :
    (pad l M).length = M := by
  rcases eq_nil_or_snoc l with rfl | ⟨l', x, rfl⟩
  · simp at h1
  · rw [pad_snoc]
    simp only [List.length_append, List.length_singleton] at h2
    simp only [List.length_append, List.length_cons, List.length_replicate]
    omega

theorem pad_snoc_dup (l : List A) (x : A) (M : ℕ) (h : l.length + 2 ≤ M) :
    pad (l ++ [x, x]) M = pad (l ++ [x]) M := by
  have e1 : l ++ [x, x] = (l ++ [x]) ++ [x] := by simp
  have e2 : M - (l.length + 1) = (M - ((l ++ [x]).length + 1)) + 1 := by
    simp only [List.length_append, List.length_singleton]
    omega
  rw [e1, pad_snoc, pad_snoc, e2, List.replicate_succ]
  simp

/-- `List.ofFn` of the coordinates of a tuple of known length. -/
theorem ofFn_get_cast {l : List A} {K : ℕ} (h : l.length = K) :
    List.ofFn (fun i : Fin K => l.get (Fin.cast h.symm i)) = l := by
  apply List.ext_getElem (by simp [h])
  intro i h₁ h₂
  simp [List.getElem_ofFn]

end Tuples

variable {τ : Vocab} {A : Type u} {I : τ.Interp A}

namespace Term

theorem holds_swap_iff {T : Term τ} {l : List A} :
    Holds I (swap T) l ↔
      if 2 ≤ T.arity then 2 ≤ l.length ∧ Holds I T (sw l) else Holds I T l := by
  simp only [Holds]
  split_ifs
  · exact exists_pair_iff
  · exact Iff.rfl

theorem holds_subst_iff {T : Term τ} {l : List A} :
    Holds I (subst T) l ↔
      if 2 ≤ T.arity then ∃ a, l.getLast? = some a ∧ Holds I T (l ++ [a]) else Holds I T l := by
  simp only [Holds]
  split_ifs
  · exact exists_snoc_dup_iff
  · exact Iff.rfl

theorem holds_cyl_iff {T U : Term τ} {l : List A} :
    Holds I (cyl T U) l ↔
      if 1 ≤ T.arity ∧ U.arity = 1 then Holds I T l ∧ ∃ a, l.getLast? = some a ∧ Holds I U [a]
      else if T.arity = 1 ∧ 1 ≤ U.arity then
        Holds I U l ∧ ∃ a, l.getLast? = some a ∧ Holds I T [a]
      else False := by
  simp only [Holds]
  split_ifs
  · exact and_congr_right fun _ => exists_snoc_iff
  · exact and_congr_right fun _ => exists_snoc_iff
  · exact Iff.rfl

theorem holds_eq_iff {T : Term τ} {l : List A} :
    Holds I (eq T) l ↔ Holds I T l ∧ (2 ≤ T.arity → 2 ≤ l.length ∧ sw l = l) := by
  simp only [Holds]
  exact and_congr_right fun _ => imp_congr_right fun _ => exists_dup_iff

theorem holds_proj_iff {T : Term τ} {l : List A} :
    Holds I (proj T) l ↔ if 1 ≤ T.arity then ∃ a, Holds I T (l ++ [a]) else Holds I T l :=
  Iff.rfl

end Term

end GRA

end OpenProblems
