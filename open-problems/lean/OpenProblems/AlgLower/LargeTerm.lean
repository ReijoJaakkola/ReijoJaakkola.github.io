import OpenProblems.AlgLower.LargeModel
import OpenProblems.AlgLower.FmBounds

/-!
# Lemma `alg:lem:large` for terms of `GRA(s, E, ¬, C, ∩, ∃)`

The system `largeSys m` is compiled into the single term `largeTerm m = out (largeSys m)` of the
algebra (Subsection "Compilation into the algebra"). This file proves:

* `largeSys_scoped`: every formula of the system is a closed formula that uses at most five
  variables, so the compiled term has maximum arity five (`largeTerm_predArity`);
* `largeTerm_uses`: the term uses only the operations of `GRA(s, E, ¬, C, ∩, ∃)`;
* `largeTerm_size`: the size of the term is at most `240000 · (m + 2)² + 7`;
* `largeTerm_forces`: in every model, finite or infinite, the unary relation `A` has exactly
  `exp₄(m) = 2^2^2^2^m` elements;
* `largeTerm_finSat`: the term has a finite model.

Together these are the manuscript's Lemma `alg:lem:large`: a polynomial-size system of maximum
arity five forces a unary sort of size exactly `exp₄(m)` and has a finite model.
-/

namespace OpenProblems

open Dissertation

namespace AlgLower

open GRA GRA.Term

/-! ### Scoping -/

theorem rb_scoped {K : ℕ → Sym} (hK : ∀ j, (K j).ar = 1) {i k N : ℕ} (hi : i < k) (hk : k ≤ N) :
    ∀ j, (rb K i j).Scoped N k := fun j => by
  simp only [rb, scoped_atom, ok_rel, ar_rel, voc_arity, hK j]
  omega

theorem adr_scoped {c i k N : ℕ} (hi : 1 ≤ i) (hik : i < k) (hk : k ≤ N) :
    ∀ j, (ra (.adr c j) i).Scoped N k := fun j => by
  simp only [scoped_atom, ok_rel, ar_rel, voc_arity, Sym.ar]
  omega

theorem sadr_scoped {c i k N : ℕ} (hi : 1 ≤ i) (hik : i < k) (hk : k ≤ N) :
    ∀ j, (rs (.adr c j) i).Scoped N k := fun j => by
  simp only [scoped_atom, ok_srel, ar_srel, voc_arity, Sym.ar]
  omega

theorem neq_scoped {m c : ℕ} {Ra Rb : Fm voc} (ha : Ra.Scoped 5 3) (hb : Rb.Scoped 5 3) :
    (neq m c Ra Rb).Scoped 5 2 := by
  simp only [neq, vread, vreadS, scoped_xor, scoped_ex, scoped_and, scoped_swp]
  refine ⟨⟨by simp [Sym.ar], ha, eqB_scoped (by omega) (adr_scoped (by omega) (by omega) (by omega))
      (rb_scoped (fun _ => rfl) (by omega) (by omega)) m⟩,
    by omega, by simp [Sym.ar], hb, eqB_scoped (by omega) (sadr_scoped (by omega) (by omega) (by omega))
      (rb_scoped (fun _ => rfl) (by omega) (by omega)) m⟩

theorem rdBp_scoped {m : ℕ} : (rdBp m).Scoped 5 3 := by
  simp only [rdBp, scoped_xor, scoped_all, scoped_imp, scoped_and]
  exact ⟨by simp [Sym.ar], ⟨by simp [Sym.ar], ltB_scoped (by omega) (rb_scoped (fun _ => rfl) (by omega) (by omega))
    (rb_scoped (fun _ => rfl) (by omega) (by omega)) m⟩, by simp [Sym.ar]⟩

/-- Every formula of `largeSys m` is closed and uses at most five variables. -/
theorem largeSys_scoped (m : ℕ) : ∀ φ ∈ largeSys m, φ.Scoped 5 0 := by
  intro φ hφ
  rw [largeSys, List.mem_append] at hφ
  rcases hφ with hφ | hφ
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · simp only [axIuniq, scoped_all, scoped_imp, scoped_and]
      exact ⟨⟨by simp [Sym.ar], by simp [Sym.ar], eqB_scoped (by omega) (rb_scoped (fun _ => rfl) (by omega)
        (by omega)) (rb_scoped (fun _ => rfl) (by omega) (by omega)) m⟩, by simp [Sym.ar]⟩
    · simp only [axIzero, scoped_ex, scoped_and]
      exact ⟨by simp [Sym.ar], zeroB_scoped (by omega) (rb_scoped (fun _ => rfl) (by omega) (by omega)) m⟩
    · simp only [axIsucc, scoped_all, scoped_imp, scoped_and, scoped_neg, scoped_ex]
      exact ⟨⟨by simp [Sym.ar], oneB_scoped (by omega) (rb_scoped (fun _ => rfl) (by omega) (by omega)) m⟩,
        by simp [Sym.ar], succB_scoped (by omega) (rb_scoped (fun _ => rfl) (by omega) (by omega))
          (rb_scoped (fun _ => rfl) (by omega) (by omega)) m⟩
    · simp only [axRoot, scoped_ex, scoped_and]
      exact ⟨by simp [Sym.ar], zeroB_scoped (by omega) (rb_scoped (fun _ => rfl) (by omega) (by omega)) _⟩
    · simp only [axChildren, child, scoped_all, scoped_imp, scoped_and, scoped_neg, scoped_ex,
        Bool.false_eq_true, ite_false, ite_true]
      have hs := succB_scoped (N := 5) (k := 2) (by omega)
        (rb_scoped (K := Sym.dep) (i := 0) (fun _ => rfl) (by omega) (by omega))
        (rb_scoped (K := Sym.dep) (i := 1) (fun _ => rfl) (by omega) (by omega)) (m + 1)
      exact ⟨⟨by simp [Sym.ar], by simp [Sym.ar]⟩, ⟨by simp [Sym.ar], by simp [Sym.ar], by simp [Sym.ar], hs⟩, by simp [Sym.ar], by simp [Sym.ar], by simp [Sym.ar], hs⟩
    · simp [axParent, Sym.ar]
    · simp only [axLeaf, scoped_all, scoped_iff, scoped_and]
      exact ⟨by simp [Sym.ar], by simp [Sym.ar], by simp [Sym.ar],
        zeroB_scoped (by omega) (rb_scoped (fun _ => rfl) (by omega) (by omega)) m⟩
    · simp only [axWords, scoped_all, scoped_imp, scoped_and, scoped_neg]
      exact ⟨⟨by simp [Sym.ar], by simp [Sym.ar], by simp [Sym.ar]⟩, neq_scoped (by simp [rdB, Sym.ar]) (by simp [rdB, Sym.ar])⟩
    · simp [axHdom, Sym.ar]
    · simp [axHfun, Sym.ar]
    · simp only [axHwit, scoped_all, scoped_imp, scoped_and, scoped_neg]
      exact ⟨⟨by simp [Sym.ar], by simp [Sym.ar], by simp [Sym.ar]⟩, neq_scoped (by simp [rdB, Sym.ar]) (by simp [rdB, Sym.ar])⟩
    · simp [axHdom, Sym.ar]
    · simp [axHfun, Sym.ar]
    · simp only [axHwit, scoped_all, scoped_imp, scoped_and, scoped_neg]
      exact ⟨⟨by simp [Sym.ar], by simp [Sym.ar], by simp [Sym.ar]⟩, neq_scoped (by simp [rdB, Sym.ar]) rdBp_scoped⟩
    · simp only [axZero, allB, scoped_all, scoped_imp, scoped_and, Bool.false_eq_true, ite_false,
        scoped_neg]
      exact ⟨⟨by simp [Sym.ar], by simp [Sym.ar], by simp [Sym.ar]⟩,
        two_scoped ⟨show 2 ≤ Sym.ar .H0 from le_rfl, show Sym.ar .H0 ≤ 1 + 1 from le_rfl⟩
          (by omega)⟩
    · simp only [axSquare, allB, scoped_all, scoped_imp, scoped_and, ite_true, scoped_neg,
        scoped_conj]
      exact ⟨⟨by simp [Sym.ar], by simp [Sym.ar], by simp [Sym.ar]⟩, by omega,
        prod_scoped ⟨show 2 ≤ Sym.ar .H1 from le_rfl, show Sym.ar .H1 ≤ 1 + 1 from le_rfl⟩
          ⟨show 2 ≤ Sym.ar .H0 from le_rfl, show Sym.ar .H0 ≤ 1 + 1 from le_rfl⟩
          ⟨show 2 ≤ Sym.ar .H0 from le_rfl, show Sym.ar .H0 ≤ 1 + 1 from le_rfl⟩
          rfl rfl (by omega)⟩
    · simp only [axLast, allB, scoped_all, scoped_iff, scoped_and, ite_true, scoped_imp]
      exact ⟨by simp [Sym.ar], by simp [Sym.ar], by simp [Sym.ar], by simp [Sym.ar]⟩
  · have hA : RowOK 0 (Base.rel Sym.A : Base voc) :=
      ⟨show 1 ≤ Sym.ar .A from le_rfl, show Sym.ar .A ≤ 0 + 1 from le_rfl⟩
    have hD : RowOK 0 (Base.rel Sym.Dl : Base voc) :=
      ⟨show 1 ≤ Sym.ar .Dl from le_rfl, show Sym.ar .Dl ≤ 0 + 1 from le_rfl⟩
    exact prod_scoped (f := Sym.pr 1 0 2) (M := Sym.pr 1 1 3) hA hD hD rfl rfl (by omega) φ hφ

/-! ### Size -/

theorem size_eqB_rb (K K' : ℕ → Sym) (i i' n : ℕ) :
    (eqB (rb K i) (rb K' i') n).size = 12 * n + 1 := size_eqB (fun _ => rfl) (fun _ => rfl) n

theorem size_eqB_adr (c i : ℕ) (K' : ℕ → Sym) (i' n : ℕ) :
    (eqB (fun j => ra (.adr c j) i) (rb K' i') n).size = 12 * n + 1 :=
  size_eqB (fun _ => rfl) (fun _ => rfl) n

theorem size_eqB_sadr (c i : ℕ) (K' : ℕ → Sym) (i' n : ℕ) :
    (eqB (fun j => rs (.adr c j) i) (rb K' i') n).size = 12 * n + 1 :=
  size_eqB (fun _ => rfl) (fun _ => rfl) n

theorem size_ltB_rb (K K' : ℕ → Sym) (i i' n : ℕ) :
    (ltB (rb K i) (rb K' i') n).size = 20 * n + 2 := size_ltB (fun _ => rfl) (fun _ => rfl) n

theorem size_zeroB_rb (K : ℕ → Sym) (i n : ℕ) : (zeroB (rb K i) n).size = 3 * n + 1 :=
  size_zeroB (fun _ => rfl) n

theorem size_oneB_rb (K : ℕ → Sym) (i n : ℕ) : (oneB (rb K i) n).size = 2 * n + 1 :=
  size_oneB (fun _ => rfl) n

theorem size_succB_rb (K K' : ℕ → Sym) (i i' n : ℕ) :
    (succB (rb K i) (rb K' i') n).size ≤ 30 * (n + 1) ^ 2 :=
  size_succB (fun _ => rfl) (fun _ => rfl) n

theorem size_neq (m c : ℕ) (Ra Rb : Fm voc) :
    (neq m c Ra Rb).size = 2 * Ra.size + 2 * Rb.size + 48 * m + 30 := by
  simp only [neq, vread, vreadS, size_xor, Fm.size, size_eqB_adr, size_eqB_sadr]; omega

theorem size_rdBp (m : ℕ) : (rdBp m).size = 40 * m + 32 := by
  simp only [rdBp, size_xor, Fm.all, Fm.imp, Fm.size, size_ltB_rb]; omega

theorem length_prod {σ : Vocab} (p : ℕ) (W U V : Base σ) (f M : σ.Sym) :
    (prod p W U V f M).length = 4 := rfl

/-- The total size of `largeSys m` is quadratic in `m`. -/
theorem fsize_largeSys (m : ℕ) : fsize (largeSys m) ≤ 400 * (m + 2) ^ 2 := by
  have h1 := size_succB_rb .lab .lab 0 1 m
  have h2 : (succB (rb .dep 0) (rb .dep 1) (m + 1)).size ≤ 30 * (m + 2) ^ 2 :=
    size_succB_rb .dep .dep 0 1 (m + 1)
  simp only [largeSys, fsize_append, fsize_cons, fsize_nil, fsize_prod, axIuniq, axIzero, axIsucc,
    axRoot, axChildren, child, axParent, axLeaf, axWords, axHdom, axHfun, axHwit, axZero,
    axSquare, axLast, allB, size_neq, rdB, size_rdBp, Fm.size, Fm.all, Fm.imp, Fm.iff, size_two,
    size_conj, size_eqB_rb, size_zeroB_rb, size_oneB_rb, Bool.false_eq_true, ↓reduceIte,
    length_prod]
  have h3 : (m + 1) ^ 2 ≤ (m + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h4 : 2 * (m + 2) ≤ (m + 2) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  generalize (succB (rb .lab 0) (rb .lab 1) m).size = s1 at *
  generalize (succB (rb .dep 0) (rb .dep 1) (m + 1)).size = s2 at *
  generalize (m + 1) ^ 2 = P1 at *
  generalize (m + 2) ^ 2 = P at *
  omega

/-! ### The term -/

/-- The term of Lemma `alg:lem:large`. -/
def largeTerm (m : ℕ) : Term (ext voc) := out (largeSys m)

/-- `largeTerm m` uses only the operations of `GRA(s, E, ¬, C, ∩, ∃)`. -/
theorem largeTerm_uses (m : ℕ) : (largeTerm m).Uses Alg.algOps := uses_out _

/-- `largeTerm m` has maximum arity five. -/
theorem largeTerm_predArity (m : ℕ) : PredArityLe 5 (largeTerm m) :=
  predArityLe_out (largeSys_scoped m)

/-- The size of `largeTerm m` is polynomial (quadratic) in `m`. -/
theorem largeTerm_size (m : ℕ) : (largeTerm m).size ≤ 240000 * (m + 2) ^ 2 + 7 := by
  have := size_out (largeSys_scoped m)
  have h := fsize_largeSys m
  unfold largeTerm
  simp only [fsize] at h
  omega

/-- **Lemma `alg:lem:large`, forcing**: in every model of `largeTerm m`, finite or infinite, the
unary relation `A` has exactly `exp₄(m) = 2^2^2^2^m` elements. -/
theorem largeTerm_forces (m : ℕ) {β : Type} {I : (ext voc).Interp β} {l : List β}
    (h : Holds I (largeTerm m) l) :
    Finite {a // Holds I (atom (bs Sym.A)) [a]} ∧
      Nat.card {a // Holds I (atom (bs Sym.A)) [a]} = exp4 m := by
  have hl : l = [] := List.length_eq_zero_iff.mp ((holds_length _ h).trans (arity_out _))
  subst hl
  exact large_card (out_sound (largeSys_scoped m) h)

/-- **Lemma `alg:lem:large`, existence**: `largeTerm m` has a finite model. -/
theorem largeTerm_finSat (m : ℕ) : FinSat (largeTerm m) := by
  apply (finSat_out_iff (largeSys_scoped m)).mpr
  exact ⟨LE m, ⟨LE.ip 0 (Nat.two_pow_pos m)⟩, inferInstance, lmJ (ι := id) Function.injective_id,
    lm_model _⟩

end AlgLower

end OpenProblems
