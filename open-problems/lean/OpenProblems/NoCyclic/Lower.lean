import OpenProblems.GRA.Lemmas
import OpenProblems.Monadic.CNF
import Mathlib.Tactic.Linarith

/-!
# 002: the reduction of the lower bound

002 (`GRA-Without-Cyclic-Permutation`), Section "The lower bound". An equality-free monadic prenex
sentence is first put in prenex form with a CNF matrix (`Monadic.toCNF`). Write the result as
`Q₁x₁ ⋯ Q_Kx_K θ(x̄)`. A fresh `K`-ary relation `W` is required to satisfy

  `Q₁x₁ ⋯ Q_Kx_K W(x̄)`  and  `∀x̄ (W(x̄) → D(x̄))` for every clause `D` of `θ`.

A model of the sentence expands by taking `W` to be the satisfying assignments of `θ`. Conversely
`W ⊆ θ` and the quantifiers of the prefix are monotone. A clause requirement is a term: working
from right to left, restrict each coordinate to the complements of the literals of `D` on it
(`H|U = I J(H, U)`) and project it; then negate the final nullary relation. The join conjoins the
nullary requirements.

The result is a closed term of `GRA(I, ¬, J, ∃)` (`red_uses`) over a fixed vocabulary: a unary
symbol `U n` for each monadic predicate and a `K`-ary symbol `W K` for each `K`. It is satisfiable,
or finitely satisfiable, iff the monadic sentence is (`red_sat`, `red_finSat`), and its size is
quadratic (`red_size`). The NExpTime-hardness of the monadic class (Lewis), the source of the
reduction, is not stated.
-/

universe u

namespace OpenProblems

open Dissertation GRA Monadic

namespace NoCyclic

/-- The vocabulary of the reduction: a unary symbol `inl n` for each monadic predicate `n`, and a
`K`-ary symbol `inr K` for each `K`. -/
def voc : Vocab where
  Sym := ℕ ⊕ ℕ
  arity := Sum.elim (fun _ => 1) id

open Term

/-- The unary symbol of the predicate `n`. -/
def U (n : ℕ) : Term voc := atom (Sum.inl n)

/-- The `K`-ary symbol `W`. -/
def W (K : ℕ) : Term voc := atom (Sum.inr K)

theorem arity_U (n : ℕ) : (U n).arity = 1 := rfl

theorem arity_W (K : ℕ) : (W K).arity = K := rfl

variable {A : Type u}

/-- The value of the predicate `n` at `a`. -/
def uval (I : voc.Interp A) (n : ℕ) (a : A) : Prop := Holds I (U n) [a]

/-! ### Clause requirements -/

/-- The complement of the literal `L`: `¬U` for a positive literal, `U` for a negative one. -/
def compl (L : Lit) : Term voc := if L.pos then neg (U L.P) else U L.P

theorem arity_compl (L : Lit) : (compl L).arity = 1 := by
  unfold compl; split <;> rfl

theorem holds_compl {I : voc.Interp A} {L : Lit} {a : A} :
    Holds I (compl L) [a] ↔ ¬ (uval I L.P a ↔ L.pos = true) := by
  rcases L with ⟨pos, P, i⟩
  cases pos
  · simp [compl, uval]
  · simp only [compl, if_true]
    rw [holds_neg_iff (by rfl)]
    simp [uval]

/-- `H|Ū`: the last coordinate restricted to the complement of `L`. -/
def restrLit (L : Lit) (H : Term voc) : Term voc := subst (join H (compl L))

theorem arity_restrFold :
    ∀ (Ls : List Lit) {H : Term voc}, 1 ≤ H.arity → (Ls.foldr restrLit H).arity = H.arity
  | [], H, _ => rfl
  | L :: Ls, H, hH => by
      have har := arity_restrFold Ls hH
      have hH' : 1 ≤ (Ls.foldr restrLit H).arity := by rw [har]; exact hH
      simp only [List.foldr_cons, restrLit]
      rw [arity_restrict hH' (arity_compl L), har]

theorem holds_restrFold {I : voc.Interp A} :
    ∀ (Ls : List Lit) {H : Term voc}, 1 ≤ H.arity →
      ∀ {l : List A} {a : A}, Holds I (Ls.foldr restrLit H) (l ++ [a]) ↔
        Holds I H (l ++ [a]) ∧ ∀ L ∈ Ls, ¬ (uval I L.P a ↔ L.pos = true)
  | [], H, _ => by simp
  | L :: Ls, H, hH => by
      have hH' : 1 ≤ (Ls.foldr restrLit H).arity := by rw [arity_restrFold Ls hH]; exact hH
      simp only [List.foldr_cons, restrLit]
      rw [holds_restrict hH' (arity_compl L), holds_restrFold Ls hH, holds_compl]
      simp only [List.mem_cons, forall_eq_or_imp]
      tauto

/-- Restrict the last coordinate (the variable `j`) to the complements of the literals of `D` on
`j`. -/
def restrVar (D : List Lit) (j : ℕ) (H : Term voc) : Term voc :=
  (D.filter (fun L => L.i == j)).foldr restrLit H

/-- Process the coordinates `j - 1, …, 0` of `H`: restrict, then project. -/
def cterm (D : List Lit) : ℕ → Term voc → Term voc
  | 0, H => H
  | j + 1, H => cterm D j (proj (restrVar D j H))

theorem arity_cterm (D : List Lit) :
    ∀ (j : ℕ) {H : Term voc}, H.arity = j → (cterm D j H).arity = 0
  | 0, H, h => h
  | j + 1, H, h => by
      have h1 : 1 ≤ H.arity := by omega
      have har := arity_restrFold (D.filter (fun L => L.i == j)) h1
      exact arity_cterm D j (H := proj (restrVar D j H)) (by
        show (restrVar D j H).arity - 1 = j
        rw [restrVar, har, h]; rfl)

/-- The requirement of a clause: no tuple of `H` falsifies `D`. -/
theorem holds_cterm {I : voc.Interp A} (D : List Lit) :
    ∀ (j : ℕ) {H : Term voc}, H.arity = j →
      (Holds I (cterm D j H) [] ↔
        ∃ l, l.length = j ∧ Holds I H l ∧ ∀ L ∈ D, L.i < j → ¬ L.eval (uval I) l)
  | 0, H, h => by
      simp only [cterm, Nat.not_lt_zero, false_implies, implies_true, and_true]
      constructor
      · intro hH; exact ⟨[], rfl, hH⟩
      · rintro ⟨l, hl, hH⟩
        rwa [List.length_eq_zero_iff.mp hl] at hH
  | j + 1, H, h => by
      have h1 : 1 ≤ H.arity := by omega
      have har := arity_restrFold (D.filter (fun L => L.i == j)) h1
      have hp : (proj (restrVar D j H)).arity = j := by
        show (restrVar D j H).arity - 1 = j
        rw [restrVar, har, h]; rfl
      have hpos : 1 ≤ (restrVar D j H).arity := by rw [restrVar, har]; exact h1
      have key : ∀ l' : List A, Holds I (proj (restrVar D j H)) l' ↔
          ∃ a, Holds I H (l' ++ [a]) ∧ ∀ L ∈ D, L.i = j → ¬ (uval I L.P a ↔ L.pos = true) := by
        intro l'
        rw [holds_proj_of_pos hpos, restrVar]
        refine exists_congr fun a => ?_
        rw [holds_restrFold _ h1]
        simp only [List.mem_filter, beq_iff_eq, and_imp]
      simp only [cterm]
      rw [holds_cterm D j hp]
      simp only [key]
      constructor
      · rintro ⟨l', hl', ⟨a, hH, hlit⟩, hrest⟩
        refine ⟨l' ++ [a], by simp [hl'], hH, fun L hL hLj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hLj with hlt | heq
        · intro hev
          apply hrest L hL hlt
          obtain ⟨b, hb, hbv⟩ := hev
          rw [List.getElem?_append_left (by omega)] at hb
          exact ⟨b, hb, hbv⟩
        · intro hev
          obtain ⟨b, hb, hbv⟩ := hev
          rw [heq, show j = l'.length by omega, List.getElem?_concat_length] at hb
          cases hb
          exact hlit L hL heq hbv
      · rintro ⟨l, hl, hH, hlit⟩
        obtain ⟨l', a, rfl⟩ : ∃ l' a, l = l' ++ [a] := by
          rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
          · simp at hl
          · exact ⟨l', a, by simp⟩
        have hl' : l'.length = j := by simpa using hl
        refine ⟨l', hl', ⟨a, hH, fun L hL hLj hv => ?_⟩, fun L hL hLj hev => ?_⟩
        · apply hlit L hL (by omega)
          refine ⟨a, ?_, hv⟩
          rw [hLj, show j = l'.length by omega, List.getElem?_concat_length]
        · apply hlit L hL (by omega)
          obtain ⟨b, hb, hbv⟩ := hev
          exact ⟨b, by rw [List.getElem?_append_left (by omega)]; exact hb, hbv⟩

/-- The requirement `∀x̄ (W(x̄) → D(x̄))` as a closed term. -/
def req (D : List Lit) (K : ℕ) : Term voc := neg (cterm D K (W K))

theorem holds_req {I : voc.Interp A} {D : List Lit} {K : ℕ} (hD : ∀ L ∈ D, L.i < K) :
    Holds I (req D K) [] ↔ ∀ l, Holds I (W K) l → ∃ L ∈ D, L.eval (uval I) l := by
  rw [req, holds_neg_iff (by rw [arity_cterm D K (arity_W K)]; rfl), holds_cterm D K (arity_W K)]
  constructor
  · intro h l hW
    by_contra hno
    push_neg at hno
    exact h ⟨l, holds_length _ hW, hW, fun L hL _ => hno L hL⟩
  · rintro h ⟨l, -, hW, hno⟩
    obtain ⟨L, hL, hev⟩ := h l hW
    exact hno L hL (hD L hL) hev

/-! ### The prefix -/

/-- `Q₁ ⋯ Q_K T`: the quantifiers of `qs` applied to `T`, the first one outermost. -/
def qt : List Bool → Term voc → Term voc
  | [], T => T
  | true :: qs, T => proj (qt qs T)
  | false :: qs, T => all (qt qs T)

theorem arity_qt : ∀ (qs : List Bool) (T : Term voc), (qt qs T).arity = T.arity - qs.length
  | [], T => rfl
  | true :: qs, T => by
      show (qt qs T).arity - 1 = _
      rw [arity_qt qs T]; simp; omega
  | false :: qs, T => by
      show (qt qs T).arity - 1 = _
      rw [arity_qt qs T]; simp; omega

theorem holds_qt {I : voc.Interp A} :
    ∀ {qs : List Bool} {T : Term voc} {l : List A}, T.arity = l.length + qs.length →
      (Holds I (qt qs T) l ↔ evalPre qs (fun l' => Holds I T (l ++ l')))
  | [], T, l, _ => by simp [qt, evalPre]
  | true :: qs, T, l, h => by
      have hpos : 1 ≤ (qt qs T).arity := by rw [arity_qt]; simp at h; omega
      simp only [qt, evalPre]
      rw [holds_proj_of_pos hpos]
      refine exists_congr fun a => ?_
      rw [holds_qt (by simp at h ⊢; omega)]
      simp
  | false :: qs, T, l, h => by
      have hpos : 1 ≤ (qt qs T).arity := by rw [arity_qt]; simp at h; omega
      simp only [qt, evalPre]
      rw [holds_all hpos (by rw [arity_qt]; simp at h; omega)]
      refine forall_congr' fun a => ?_
      rw [holds_qt (by simp at h ⊢; omega)]
      simp

/-! ### Conjunction of closed terms -/

/-- `J(T, J(S₁, J(S₂, …)))`: on nullary terms, the conjunction. -/
def conjAll : Term voc → List (Term voc) → Term voc
  | T, [] => T
  | T, S :: Ss => join T (conjAll S Ss)

theorem holds_conjAll {I : voc.Interp A} :
    ∀ {T : Term voc} {Ss : List (Term voc)},
      Holds I (conjAll T Ss) [] ↔ Holds I T [] ∧ ∀ S ∈ Ss, Holds I S []
  | T, [] => by simp [conjAll]
  | T, S :: Ss => by
      simp only [conjAll]
      rw [holds_join_nil, holds_conjAll]
      simp

/-! ### The term of a CNF sentence -/

/-- The closed term of a prenex CNF sentence. -/
def cnfTerm (ψ : CSent) : Term voc :=
  conjAll (qt ψ.pre (W ψ.pre.length)) (ψ.cls.map fun D => req D ψ.pre.length)

theorem holds_cnfTerm {I : voc.Interp A} {ψ : CSent} (hψ : ψ.Scoped) :
    Holds I (cnfTerm ψ) [] ↔
      evalPre ψ.pre (fun l => Holds I (W ψ.pre.length) l) ∧
        ∀ D ∈ ψ.cls, ∀ l, Holds I (W ψ.pre.length) l → ∃ L ∈ D, L.eval (uval I) l := by
  rw [cnfTerm, holds_conjAll, holds_qt (by simp [arity_W])]
  simp only [List.nil_append, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine and_congr Iff.rfl (forall₂_congr fun D hD => ?_)
  exact holds_req (hψ D hD)

theorem arity_conjAll :
    ∀ {T : Term voc} {Ss : List (Term voc)}, T.arity = 0 → (∀ S ∈ Ss, S.arity = 0) →
      (conjAll T Ss).arity = 0
  | T, [], hT, _ => hT
  | T, S :: Ss, hT, hSs => by
      show T.arity + (conjAll S Ss).arity = 0
      rw [hT, arity_conjAll (hSs S (by simp)) (fun S' hS' => hSs S' (by simp [hS']))]

theorem arity_req (D : List Lit) (K : ℕ) : (req D K).arity = 0 :=
  arity_cterm D K (arity_W K)

theorem arity_cnfTerm (ψ : CSent) : (cnfTerm ψ).arity = 0 := by
  unfold cnfTerm
  refine arity_conjAll (by rw [arity_qt, arity_W]; simp) ?_
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact fun D _ => arity_req D _

/-! ### Correctness of the term of a CNF sentence -/

/-- The structure interpreting `U n` by `P n` and `W K` by `θ` (and the other `W`s as empty). -/
def interp (P : ℕ → A → Prop) (K : ℕ) (θ : List A → Prop) : voc.Interp A
  | .inl n => fun x => P n (x ⟨0, Nat.one_pos⟩)
  | .inr K' => fun x => K' = K ∧ θ (List.ofFn x)

theorem uval_interp {P : ℕ → A → Prop} {K : ℕ} {θ : List A → Prop} {n : ℕ} {a : A} :
    uval (interp P K θ) n a ↔ P n a := by
  simp only [uval, U, Holds]
  constructor
  · rintro ⟨_, h⟩
    simpa [interp] using h
  · intro h
    exact ⟨rfl, by simpa [interp] using h⟩

theorem ofFn_get_cast {l : List A} {K : ℕ} (h : l.length = K) :
    List.ofFn (fun i : Fin K => l.get (Fin.cast h.symm i)) = l := by
  apply List.ext_getElem (by simp [h])
  intro i h₁ h₂
  simp [List.getElem_ofFn]

theorem holds_W_interp {P : ℕ → A → Prop} {K : ℕ} {θ : List A → Prop} {l : List A} :
    Holds (interp P K θ) (W K) l ↔ l.length = K ∧ θ l := by
  simp only [W, Holds]
  constructor
  · rintro ⟨hl, -, hθ⟩
    refine ⟨hl, ?_⟩
    have := ofFn_get_cast (A := A) hl
    rw [this] at hθ
    exact hθ
  · rintro ⟨hl, hθ⟩
    refine ⟨hl, rfl, ?_⟩
    have := ofFn_get_cast (A := A) hl
    exact (congrArg θ this).mpr hθ

theorem cnfTerm_holds_iff {ψ : CSent} (hψ : ψ.Scoped) :
    (∃ (I : voc.Interp A) (l : List A), Holds I (cnfTerm ψ) l) ↔
      ∃ P : ℕ → A → Prop, ψ.Holds P := by
  constructor
  · rintro ⟨I, l, h⟩
    have hl : l = [] := by
      have := holds_length _ h
      rw [arity_cnfTerm] at this
      exact List.length_eq_zero_iff.mp this
    subst hl
    rw [holds_cnfTerm hψ] at h
    obtain ⟨hpre, hcl⟩ := h
    exact ⟨uval I, evalPre_mono (fun l _ hW D hD => hcl D hD l hW) hpre⟩
  · rintro ⟨P, hP⟩
    refine ⟨interp P ψ.pre.length (fun l => ∀ D ∈ ψ.cls, ∃ L ∈ D, L.eval P l), [], ?_⟩
    rw [holds_cnfTerm hψ]
    have huv : uval (interp P ψ.pre.length (fun l => ∀ D ∈ ψ.cls, ∃ L ∈ D, L.eval P l)) = P := by
      funext n a
      exact propext uval_interp
    refine ⟨?_, fun D hD l hW => ?_⟩
    · refine evalPre_mono (fun l hl hθ => ?_) hP
      rw [holds_W_interp]
      exact ⟨hl, hθ⟩
    · rw [holds_W_interp] at hW
      rw [huv]
      exact hW.2 D hD

theorem cnfTerm_sat {ψ : CSent} (hψ : ψ.Scoped) : Sat (cnfTerm ψ) ↔ ψ.Sat := by
  constructor
  · rintro ⟨A, hA, I, l, h⟩
    obtain ⟨P, hP⟩ := (cnfTerm_holds_iff hψ).1 ⟨I, l, h⟩
    exact ⟨A, hA, P, hP⟩
  · rintro ⟨A, hA, P, hP⟩
    obtain ⟨I, l, h⟩ := (cnfTerm_holds_iff hψ).2 ⟨P, hP⟩
    exact ⟨A, hA, I, l, h⟩

theorem cnfTerm_finSat {ψ : CSent} (hψ : ψ.Scoped) : FinSat (cnfTerm ψ) ↔ ψ.FinSat := by
  constructor
  · rintro ⟨A, hA, hfin, I, l, h⟩
    obtain ⟨P, hP⟩ := (cnfTerm_holds_iff hψ).1 ⟨I, l, h⟩
    exact ⟨A, hA, hfin, P, hP⟩
  · rintro ⟨A, hA, hfin, P, hP⟩
    obtain ⟨I, l, h⟩ := (cnfTerm_holds_iff hψ).2 ⟨P, hP⟩
    exact ⟨A, hA, hfin, I, l, h⟩

/-! ### The operators used -/

/-- The operators of `GRA(I, ¬, J, ∃)`. -/
def lowerOps (o : Op) : Prop := o = .I ∨ o = .neg ∨ o = .J ∨ o = .ex

theorem uses_compl (L : Lit) : (compl L).Uses lowerOps := by
  unfold compl; split <;> simp [U, Uses, lowerOps]

theorem uses_restrFold :
    ∀ (Ls : List Lit) {H : Term voc}, H.Uses lowerOps → (Ls.foldr restrLit H).Uses lowerOps
  | [], H, h => h
  | L :: Ls, H, h => by
      simp only [List.foldr_cons, restrLit, Uses]
      exact ⟨Or.inl rfl, Or.inr (Or.inr (Or.inl rfl)), uses_restrFold Ls h, uses_compl L⟩

theorem uses_cterm (D : List Lit) :
    ∀ (j : ℕ) {H : Term voc}, H.Uses lowerOps → (cterm D j H).Uses lowerOps
  | 0, H, h => h
  | j + 1, H, h => by
      simp only [cterm]
      exact uses_cterm D j ⟨Or.inr (Or.inr (Or.inr rfl)), uses_restrFold _ h⟩

theorem uses_req (D : List Lit) (K : ℕ) : (req D K).Uses lowerOps :=
  ⟨Or.inr (Or.inl rfl), uses_cterm D K trivial⟩

theorem uses_qt : ∀ (qs : List Bool) {T : Term voc}, T.Uses lowerOps → (qt qs T).Uses lowerOps
  | [], T, h => h
  | true :: qs, T, h => ⟨Or.inr (Or.inr (Or.inr rfl)), uses_qt qs h⟩
  | false :: qs, T, h =>
      ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inl rfl), uses_qt qs h⟩

theorem uses_conjAll :
    ∀ {T : Term voc} {Ss : List (Term voc)}, T.Uses lowerOps → (∀ S ∈ Ss, S.Uses lowerOps) →
      (conjAll T Ss).Uses lowerOps
  | T, [], hT, _ => hT
  | T, S :: Ss, hT, hSs =>
      ⟨Or.inr (Or.inr (Or.inl rfl)), hT,
        uses_conjAll (hSs S (by simp)) (fun S' hS' => hSs S' (by simp [hS']))⟩

theorem uses_cnfTerm (ψ : CSent) : (cnfTerm ψ).Uses lowerOps := by
  unfold cnfTerm
  refine uses_conjAll (uses_qt _ trivial) ?_
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact fun D _ => uses_req D _

/-! ### Size -/

theorem size_compl (L : Lit) : (compl L).size ≤ 2 := by
  unfold compl; split <;> simp [U, size]

theorem size_restrFold :
    ∀ (Ls : List Lit) (H : Term voc), (Ls.foldr restrLit H).size ≤ H.size + 4 * Ls.length
  | [], H => by simp
  | L :: Ls, H => by
      have h1 := size_restrFold Ls H
      have h2 := size_compl L
      simp only [List.foldr_cons, restrLit, size, List.length_cons]
      omega

theorem size_cterm (D : List Lit) :
    ∀ (j : ℕ) (H : Term voc), (cterm D j H).size ≤ H.size + j * (4 * D.length + 1)
  | 0, H => by simp [cterm]
  | j + 1, H => by
      have h1 := size_cterm D j (proj (restrVar D j H))
      have h2 := size_restrFold (D.filter (fun L => L.i == j)) H
      have h3 : (D.filter (fun L => L.i == j)).length ≤ D.length := List.length_filter_le _ _
      simp only [cterm, restrVar]
      simp only [restrVar, size] at h1
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem size_req (D : List Lit) (K : ℕ) : (req D K).size ≤ 2 + K * (4 * D.length + 1) := by
  have := size_cterm D K (W K)
  simp only [req, size, W] at this ⊢
  omega

theorem size_qt : ∀ (qs : List Bool) (T : Term voc), (qt qs T).size ≤ T.size + 3 * qs.length
  | [], T => by simp [qt]
  | true :: qs, T => by
      have := size_qt qs T
      simp only [qt, size, List.length_cons]; omega
  | false :: qs, T => by
      have := size_qt qs T
      simp only [qt, all, size, List.length_cons]; omega

theorem size_conjAll {c : ℕ} :
    ∀ (T : Term voc) (Ss : List (Term voc)), (∀ S ∈ Ss, S.size ≤ c) →
      (conjAll T Ss).size ≤ T.size + Ss.length * (c + 1)
  | T, [], _ => by simp [conjAll]
  | T, S :: Ss, h => by
      have h1 := size_conjAll S Ss (fun S' hS' => h S' (by simp [hS']))
      have h2 := h S (by simp)
      simp only [conjAll, size, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-! ### The reduction -/

/-- The reduction of 002's lower bound: an equality-free monadic prenex sentence to a closed term
of `GRA(I, ¬, J, ∃)`. -/
def red (φ : PSent) : Term voc := cnfTerm (toCNF φ)

/-- **002, lower bound: the reduction is correct.** -/
theorem red_sat {φ : PSent} (hφ : φ.Scoped) : Sat (red φ) ↔ φ.Sat :=
  (cnfTerm_sat (toCNF_scoped hφ)).trans (toCNF_sat hφ)

/-- **002, lower bound: the reduction is correct for finite satisfiability.** -/
theorem red_finSat {φ : PSent} (hφ : φ.Scoped) : FinSat (red φ) ↔ φ.FinSat :=
  (cnfTerm_finSat (toCNF_scoped hφ)).trans (toCNF_finSat hφ)

theorem red_arity (φ : PSent) : (red φ).arity = 0 := arity_cnfTerm _

theorem red_uses (φ : PSent) : (red φ).Uses lowerOps := uses_cnfTerm _

theorem red_size (φ : PSent) : (red φ).size ≤ 100 * (φ.size + 1) ^ 2 := by
  obtain ⟨hK, hcl, hD⟩ := toCNF_length φ
  have hreq : ∀ S ∈ (toCNF φ).cls.map (fun D => req D (toCNF φ).pre.length),
      S.size ≤ 2 + (toCNF φ).pre.length * 13 := by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro D hDm
    have h1 := size_req D (toCNF φ).pre.length
    have h2 := hD D hDm
    have : (toCNF φ).pre.length * (4 * D.length + 1) ≤ (toCNF φ).pre.length * 13 :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have h1 := size_conjAll (qt (toCNF φ).pre (W (toCNF φ).pre.length)) _ hreq
  have h2 := size_qt (toCNF φ).pre (W (toCNF φ).pre.length)
  simp only [List.length_map] at h1
  have h3 := Nat.mul_le_mul_right (2 + (toCNF φ).pre.length * 13 + 1) hcl
  have h4 : (3 * φ.mat.nodes + 3) * (2 + (toCNF φ).pre.length * 13 + 1) ≤
      (3 * (φ.pre.length + φ.mat.nodes) + 3) * (2 + (toCNF φ).pre.length * 13 + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  show (cnfTerm (toCNF φ)).size ≤ _
  unfold cnfTerm
  have hW : (W (toCNF φ).pre.length).size = 1 := rfl
  rw [hW] at h2
  rw [hK] at h1 h2 h3 h4 ⊢
  have hn : φ.size = φ.pre.length + φ.mat.nodes := rfl
  rw [hn]
  nlinarith
end NoCyclic

end OpenProblems