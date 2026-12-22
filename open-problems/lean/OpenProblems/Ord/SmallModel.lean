import OpenProblems.Ord.Construction
import OpenProblems.GRA.Iso
import Mathlib.Tactic.Linarith

/-!
# Theorem 6.13 of the thesis: small models for the ordered algebra

Theorem 6.13 of R. Jaakkola's Master's thesis (*Algebraic fragments of first-order logic*,
Tampere University) states: every satisfiable term `T` of `GRA(s, I, ¬, C, ∩, ∃)` has a model of
size bounded exponentially in `|T|`. `thesis_6_13` proves this with the bound
`2 ^ (9 (|T| + m + 1)²)`, where `|T|` is the number of nodes of `T` and `m` is the largest arity of a
subterm of `T`.

The proof in the thesis has a gap, explained in `OpenProblems.Ord.Construction`. The proof here
uses the construction `Ord.core` from that file. No normal form is needed. Each subterm `ψ` of `T`
gets a relation symbol of its own, interpreted as the relation that `ψ` denotes (`subInterp`).
`Ord.core` then gives a small structure `(B, J)` and a map `h` from tuples of `B` to tuples of `A`
with the similarity properties. `transfer` shows by induction on `ψ` that a tuple `e` of `B`
satisfies `ψ` in the `τ`-structure that `J` induces exactly when `h e` satisfies `ψ` in `A`.

The operator `C` of the thesis (Section 2.3) is `cyl` here when its second argument is unary and
`test` when that argument is nullary. `cyl` also allows the unary argument first, which the thesis
makes the false nullary relation. The fragment `ordOps` therefore contains the thesis's algebra.
The thesis's grammar (Section 2.4) also has the constants `⊥` and `⊤`. They are not terms here.
Each can be replaced by `X ∩ ¬X` or `¬(X ∩ ¬X)` for a fresh relation symbol `X` of the same arity.
-/

noncomputable section

namespace OpenProblems

open Dissertation

namespace Ord

open GRA GRA.Term

variable {τ : Vocab}

/-- The operators of the ordered algebra `GRA(s, I, ¬, C, ∩, ∃)` of Section 6.2 of the thesis,
with its `C` split into `cyl` and `test`. -/
def ordOps (o : Op) : Prop :=
  o = .s ∨ o = .I ∨ o = .neg ∨ o = .C ∨ o = .inter ∨ o = .ex ∨ o = .test

/-! ## Subterms and arities -/

/-- The subterm occurrences of a term, the term itself first. -/
def subterms : Term τ → List (Term τ)
  | atom R => [atom R]
  | diag => [diag]
  | swap T => swap T :: subterms T
  | eq T => eq T :: subterms T
  | subst T => subst T :: subterms T
  | neg T => neg T :: subterms T
  | join S T => join S T :: (subterms S ++ subterms T)
  | proj T => proj T :: subterms T
  | cyl T U => cyl T U :: (subterms T ++ subterms U)
  | inter S T => inter S T :: (subterms S ++ subterms T)
  | test T P => test T P :: (subterms T ++ subterms P)

theorem length_subterms (T : Term τ) : (subterms T).length = T.size := by
  induction T <;> simp [subterms, size, *]

theorem mem_subterms_self (T : Term τ) : T ∈ subterms T := by
  cases T <;> simp [subterms]

/-- The largest arity of a subterm. -/
def maxAr (T : Term τ) : ℕ := ((subterms T).map arity).foldr max 0

theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [List.mem_cons] at h
    simp only [List.foldr_cons]
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem arity_le_maxAr {T ψ : Term τ} (h : ψ ∈ subterms T) : ψ.arity ≤ maxAr T :=
  le_foldr_max (List.mem_map.mpr ⟨ψ, h, rfl⟩)

theorem arity_iterate_proj (T : Term τ) (j : ℕ) : (proj^[j] T).arity = T.arity - j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    show (proj^[j] T).arity - 1 = _
    rw [ih]
    omega

theorem size_iterate_proj (T : Term τ) (j : ℕ) : (proj^[j] T).size = T.size + j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    show (proj^[j] T).size + 1 = _
    rw [ih]
    omega

theorem uses_iterate_proj {ops : Op → Prop} (hex : ops .ex) {T : Term τ} (hT : T.Uses ops)
    (j : ℕ) : (proj^[j] T).Uses ops := by
  induction j with
  | zero => exact hT
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨hex, ih⟩

theorem arity_le_of_mem_subterms_iterate_proj (T : Term τ) (j : ℕ) {ψ : Term τ}
    (h : ψ ∈ subterms (proj^[j] T)) : ψ.arity ≤ maxAr T := by
  induction j generalizing ψ with
  | zero => exact arity_le_maxAr h
  | succ j ih =>
    rw [Function.iterate_succ_apply'] at h
    simp only [subterms, List.mem_cons] at h
    rcases h with rfl | h
    · show (proj^[j] T).arity - 1 ≤ maxAr T
      rw [arity_iterate_proj]
      have := arity_le_maxAr (mem_subterms_self T)
      omega
    · exact ih h

theorem holds_iterate_proj {A : Type} {I : τ.Interp A} (T : Term τ) :
    ∀ j ≤ T.arity, ∀ l : List A,
      Holds I (proj^[j] T) l ↔ ∃ m : List A, m.length = j ∧ Holds I T (l ++ m) := by
  intro j
  induction j with
  | zero =>
    intro _ l
    simp
  | succ j ih =>
    intro hj l
    have h1 : 1 ≤ (proj^[j] T).arity := by
      rw [arity_iterate_proj]
      omega
    rw [Function.iterate_succ_apply', holds_proj_iff, ite_eq_left h1]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨m, hm, hT⟩ := (ih (by omega) _).mp ha
      exact ⟨a :: m, by simp [hm], by simpa using hT⟩
    · rintro ⟨m, hm, hT⟩
      cases m with
      | nil => simp at hm
      | cons a m =>
        exact ⟨a, (ih (by omega) _).mpr ⟨m, by simpa using hm, by simpa using hT⟩⟩

/-! ## Naming the subterms -/

section Transfer

variable {A B : Type}

/-- The vocabulary with a relation symbol for each term over `τ`, of the arity of the term. -/
abbrev subVocab (τ : Vocab) : Vocab := ⟨Term τ, Term.arity⟩

/-- Each term names the relation it denotes. -/
def subInterp (I : τ.Interp A) : (subVocab τ).Interp A := fun ψ v => Holds I ψ (List.ofFn v)

/-- Back to `τ`: a relation symbol denotes what its name denotes. -/
def restrictI (J : (subVocab τ).Interp B) : τ.Interp B := fun R v => J (atom R) v

theorem holds_atom_sub {I : τ.Interp A} {ψ : Term τ} {a : List A} :
    Holds (subInterp I) (atom ψ) a ↔ Holds I ψ a := by
  constructor
  · rintro ⟨h, hv⟩
    change Holds I ψ (List.ofFn fun i => a.get (i.cast h.symm)) at hv
    rwa [ofFn_get_cast h] at hv
  · intro hv
    have h : a.length = (subVocab τ).arity ψ := holds_length ψ hv
    refine ⟨h, ?_⟩
    change Holds I ψ (List.ofFn fun i => a.get (i.cast h.symm))
    rw [ofFn_get_cast h]
    exact hv

theorem fact0_sub {I : τ.Interp A} {ψ : Term τ} {a : List A} (h : a.length = ψ.arity) :
    fact0 (subInterp I) ψ a ↔ Holds I ψ a := by
  unfold fact0
  rw [pad_of_length_eq (show a.length = (subVocab τ).arity ψ from h), holds_atom_sub]

theorem holds_restrict_atom {J : (subVocab τ).Interp B} {R : τ.Sym} {e : List B} :
    Holds (restrictI J) (atom R) e ↔ Holds J (atom (atom R)) e :=
  Iff.rfl

variable {I : τ.Interp A} {J : (subVocab τ).Interp B} {syms : List (Term τ)}

theorem link {e : List B} {a : List A} (hs : Sim (τ := subVocab τ) (· ∈ syms) J (subInterp I) e a) {ψ : Term τ}
    (hψ : ψ ∈ syms) (he : e.length = ψ.arity) : fact0 J ψ e ↔ Holds I ψ a := by
  rw [hs.zero ψ hψ, fact0_sub (by rw [← hs.length_eq]; exact he)]

/-- **Transfer.** If `h` has the properties given by `Ord.core` for the names of the subterms of
`ψ`, then a tuple `e` of `B` satisfies `ψ` in the structure induced by `J` exactly when `h e`
satisfies `ψ` in `A`. -/
theorem transfer {hm : List B → List A}
    (hP1 : ∀ e, Sim (τ := subVocab τ) (· ∈ syms) J (subInterp I) e (hm e))
    (hP2 : ∀ e c, ∃ d, Sim (τ := subVocab τ) (· ∈ syms) J (subInterp I) (e ++ [d]) (hm e ++ [c]))
    (hsnoc : ∀ e d, ∃ c, hm (e ++ [d]) = hm e ++ [c]) (hnil : hm [] = []) (ψ : Term τ) :
    ψ.Uses ordOps → (∀ χ ∈ subterms ψ, χ ∈ syms) →
      ∀ e : List B, e.length = ψ.arity → (Holds (restrictI J) ψ e ↔ Holds I ψ (hm e)) := by
  induction ψ with
  | atom R =>
    intro _ hsub e he
    rw [← link (hP1 e) (hsub _ (mem_subterms_self _)) he, holds_restrict_atom, holds_atom_iff]
    exact ⟨fun h => h.2, fun h => ⟨he, h⟩⟩
  | diag =>
    intro hu
    simp [Uses, ordOps] at hu
  | swap χ ih =>
    intro hu hsub e he
    have hχ : χ ∈ syms := hsub χ (by simp [subterms, mem_subterms_self])
    have ihχ := ih hu.2 (fun x hx => hsub x (by simp [subterms, hx]))
    have hl : (hm e).length = e.length := (hP1 e).length_eq.symm
    change e.length = χ.arity at he
    rw [holds_swap_iff, holds_swap_iff, hl]
    split_ifs with h2
    · have hsw : (sw e).length = χ.arity := by rw [length_sw]; exact he
      rw [ihχ (sw e) hsw, ← link (hP1 (sw e)) hχ hsw]
      exact and_congr_right fun _ => link (hP1 e).swap hχ hsw
    · exact ihχ e he
  | eq χ _ =>
    intro hu
    simp [Uses, ordOps] at hu
  | subst χ ih =>
    intro hu hsub e he
    have hχ : χ ∈ syms := hsub χ (by simp [subterms, mem_subterms_self])
    have ihχ := ih hu.2 (fun x hx => hsub x (by simp [subterms, hx]))
    rw [holds_subst_iff, holds_subst_iff]
    change e.length = (if 2 ≤ χ.arity then χ.arity - 1 else χ.arity) at he
    split_ifs at he ⊢ with h2
    · obtain ⟨e', x, rfl⟩ : ∃ e' x, e = e' ++ [x] := by
        rcases eq_nil_or_snoc e with rfl | h
        · simp at he
          omega
        · exact h
      obtain ⟨a', y, hay⟩ := (hP1 (e' ++ [x])).snoc_decomp
      have hs := hP1 (e' ++ [x])
      rw [hay] at hs ⊢
      have hlen : (e' ++ [x] ++ [x]).length = χ.arity := by
        simp only [List.length_append, List.length_singleton] at he ⊢
        omega
      rw [exists_getLast?_snoc, exists_getLast?_snoc, ihχ _ hlen, ← link (hP1 _) hχ hlen,
        show e' ++ [x] ++ [x] = e' ++ [x, x] by simp,
        show a' ++ [y] ++ [y] = a' ++ [y, y] by simp]
      exact link hs.dup hχ (by simpa using hlen)
    · exact ihχ e he
  | neg χ ih =>
    intro hu hsub e he
    have ihχ := ih hu.2 (fun x hx => hsub x (by simp [subterms, hx]))
    change e.length = χ.arity at he
    have hl : (hm e).length = χ.arity := by rw [← (hP1 e).length_eq]; exact he
    change (e.length = χ.arity ∧ ¬ Holds (restrictI J) χ e) ↔
      ((hm e).length = χ.arity ∧ ¬ Holds I χ (hm e))
    rw [ihχ e he]
    exact ⟨fun h => ⟨hl, h.2⟩, fun h => ⟨he, h.2⟩⟩
  | join S T _ _ =>
    intro hu
    simp [Uses, ordOps] at hu
  | proj χ ih =>
    intro hu hsub e he
    have hχ : χ ∈ syms := hsub χ (by simp [subterms, mem_subterms_self])
    have ihχ := ih hu.2 (fun x hx => hsub x (by simp [subterms, hx]))
    change e.length = χ.arity - 1 at he
    rw [holds_proj_iff, holds_proj_iff]
    split_ifs with h1
    · constructor
      · rintro ⟨d, hd⟩
        obtain ⟨c, hc⟩ := hsnoc e d
        have hlen : (e ++ [d]).length = χ.arity := by simp; omega
        exact ⟨c, by rw [← hc, ← ihχ _ hlen]; exact hd⟩
      · rintro ⟨c, hc⟩
        obtain ⟨d, hs⟩ := hP2 e c
        have hlen : (e ++ [d]).length = χ.arity := by simp; omega
        refine ⟨d, ?_⟩
        rw [ihχ _ hlen, ← link (hP1 _) hχ hlen, link hs hχ hlen]
        exact hc
    · exact ihχ e (by omega)
  | cyl χ U ihχ ihU =>
    intro hu hsub e he
    have hχ : χ ∈ syms := hsub χ (by simp [subterms, mem_subterms_self])
    have hU : U ∈ syms := hsub U (by simp [subterms, mem_subterms_self])
    have ihχ' := ihχ hu.2.1 (fun x hx => hsub x (by simp [subterms, hx]))
    have ihU' := ihU hu.2.2 (fun x hx => hsub x (by simp [subterms, hx]))
    change e.length = (if 1 ≤ χ.arity ∧ U.arity = 1 then χ.arity
      else if χ.arity = 1 ∧ 1 ≤ U.arity then U.arity else 0) at he
    rw [holds_cyl_iff, holds_cyl_iff]
    split_ifs at he ⊢ with h1 h2
    · rw [ihχ' e he]
      apply and_congr_right
      intro _
      obtain ⟨e', x, rfl⟩ : ∃ e' x, e = e' ++ [x] := by
        rcases eq_nil_or_snoc e with rfl | h
        · simp at he
          omega
        · exact h
      obtain ⟨a', y, hay⟩ := (hP1 (e' ++ [x])).snoc_decomp
      have hs := hP1 (e' ++ [x])
      rw [hay] at hs ⊢
      have hU1 : [x].length = U.arity := by simp; omega
      rw [exists_getLast?_snoc, exists_getLast?_snoc, ihU' [x] hU1, ← link (hP1 _) hU hU1,
        link hs.last hU hU1]
    · rw [ihU' e he]
      apply and_congr_right
      intro _
      obtain ⟨e', x, rfl⟩ : ∃ e' x, e = e' ++ [x] := by
        rcases eq_nil_or_snoc e with rfl | h
        · simp at he
          omega
        · exact h
      obtain ⟨a', y, hay⟩ := (hP1 (e' ++ [x])).snoc_decomp
      have hs := hP1 (e' ++ [x])
      rw [hay] at hs ⊢
      have hχ1 : [x].length = χ.arity := by simp; omega
      rw [exists_getLast?_snoc, exists_getLast?_snoc, ihχ' [x] hχ1, ← link (hP1 _) hχ hχ1,
        link hs.last hχ hχ1]
    · exact Iff.rfl
  | inter S T ihS ihT =>
    intro hu hsub e he
    have ihS' := ihS hu.2.1 (fun x hx => hsub x (by simp [subterms, hx]))
    have ihT' := ihT hu.2.2 (fun x hx => hsub x (by simp [subterms, hx]))
    change e.length = (if S.arity = T.arity then S.arity else 0) at he
    change (S.arity = T.arity ∧ Holds (restrictI J) S e ∧ Holds (restrictI J) T e) ↔
      (S.arity = T.arity ∧ Holds I S (hm e) ∧ Holds I T (hm e))
    by_cases hST : S.arity = T.arity
    · rw [ite_eq_left hST] at he
      rw [ihS' e he, ihT' e (he.trans hST)]
    · simp [hST]
  | test χ P ihχ ihP =>
    intro hu hsub e he
    have ihχ' := ihχ hu.2.1 (fun x hx => hsub x (by simp [subterms, hx]))
    have ihP' := ihP hu.2.2 (fun x hx => hsub x (by simp [subterms, hx]))
    change e.length = χ.arity at he
    change (Holds (restrictI J) χ e ∧ P.arity = 0 ∧ Holds (restrictI J) P []) ↔
      (Holds I χ (hm e) ∧ P.arity = 0 ∧ Holds I P [])
    rw [ihχ' e he]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨h0, hP⟩
      refine ⟨h0, ?_⟩
      have := (ihP' [] (by simp [h0])).mp hP
      rwa [hnil] at this
    · rintro ⟨h0, hP⟩
      refine ⟨h0, ?_⟩
      rw [ihP' [] (by simp [h0]), hnil]
      exact hP

end Transfer

theorem bound_arith (a b N : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
    a + 2 * b + 6 * a * b ≤ 9 * N ^ 2 := by
  have h1 : a * b ≤ N * N := Nat.mul_le_mul ha hb
  have h2 : N ≤ N * N := Nat.le_mul_self N
  nlinarith

/-- **Theorem 6.13 of the thesis.** Every satisfiable term of the ordered algebra
`GRA(s, I, ¬, C, ∩, ∃)` has a model with at most `2 ^ (9 (|T| + m + 1)²)` elements, where `|T|` is
the number of nodes of `T` and `m` is the largest arity of a subterm of `T`. -/
theorem thesis_6_13 (T : Term τ) (hT : T.Uses ordOps) (hsat : Sat T) :
    HasModelOfSize T (2 ^ (9 * (T.size + maxAr T + 1) ^ 2)) := by
  obtain ⟨A, hA, I, l, hl⟩ := hsat
  have hM : ∀ ψ ∈ subterms (proj^[T.arity] T), (subVocab τ).arity ψ ≤ maxAr T :=
    fun ψ h => arity_le_of_mem_subterms_iterate_proj T T.arity h
  obtain ⟨B, hBf, hBn, J, hm, hcard, hnil, hP1, hP2, hsnoc⟩ :=
    core (subInterp I) (subterms (proj^[T.arity] T)) (maxAr T) hM
  have htr := transfer hP1 hP2 hsnoc hnil (proj^[T.arity] T)
    (uses_iterate_proj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hT _)
    (fun _ h => h) [] (by rw [arity_iterate_proj]; simp)
  rw [hnil] at htr
  have hI : Holds I (proj^[T.arity] T) [] :=
    (holds_iterate_proj T T.arity le_rfl []).mpr ⟨l, holds_length T hl, by simpa using hl⟩
  obtain ⟨m, -, hm'⟩ := (holds_iterate_proj T T.arity le_rfl []).mp (htr.mpr hI)
  refine hasModelOfSize_of_fintype (restrictI J) m (by simpa using hm') (hcard.trans ?_)
  apply Nat.pow_le_pow_right (by norm_num)
  rw [length_subterms, size_iterate_proj]
  have h1 : T.arity ≤ maxAr T := arity_le_maxAr (mem_subterms_self T)
  exact bound_arith _ _ _ (by omega) (by omega)

end Ord

end OpenProblems
