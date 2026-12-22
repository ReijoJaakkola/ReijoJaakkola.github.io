import OpenProblems.CF.Encode

/-!
# 013: Proposition `exp:prop:dnf`

013 (`Counterfactual-Explanations-December-14-2026`), Proposition `exp:prop:dnf`: given a formula
`G` and a binary integer `K`, deciding whether `G` has an equivalent DNF with at most `K` literal
occurrences is `NExpTime`-complete. Here `dnf G` is the minimum number of literal occurrences in
an equivalent DNF over the variables of `G` (file `Basic`).

* Membership (`dnf_witness`, `dnfOf_iff_fin`): `dnf G ≤ K` exactly when some DNF `D` over the
  variables of `G` with `lits D ≤ min K (n 2ⁿ)`, `n` the number of variables of `G`, satisfies
  `DNFOf G D`; this condition is decided by evaluating `D` and `G` on the `2ⁿ` assignments to the
  variables of `G`. The witness can be chosen with at most `lits D + 1` terms
  (`dnf_witness_len`).
* Hardness: the map `Succ.dnfRed` from succinct 3-CNFs to pairs `(G, K)`, with
  `G = P ∧ (¬R ∨ diag_t)` (`Succ.Gf`), `t = d + 1`, and `K = L (3N + 1) - 1` (`Succ.Kb`),
  `L = 2ᵗ (r + 2t)`, `r = 2m`, `N = 2ᵐ`. Correctness: for `m ≥ 1`, `dnf G ≤ K` exactly when the
  succinct 3-CNF is satisfiable (`Succ.dnfRed_correct`), by inequality (1) (`gap_lower_dnf`,
  `gap_upper`, `gap_lt`) and the values of `τ` (`Succ.tau_eq_of_sat`, `Succ.tau_ge_of_not_sat`).
  Size: `G` has at most `1000 (m + a + g + 1)` nodes and `K < 2^(40 (m + a + g + 1))`, so `K` has
  at most `40 (m + a + g + 1)` binary digits (`Succ.dnfRed_size`).

`Succ.Gf_sentinel`: `G` is false when all six blocks hold the sentinel, used for the transfer to
the explanation problems.

Section "References and relation to earlier results": for an input already in DNF the input is
itself a witness, so the witness length is bounded by the input length (`dnf_dnfFml_le`).

The `NExpTime`-hardness of succinct 3-SAT is not stated.
-/

namespace OpenProblems

namespace CF

open Fml

/-! ### Membership -/

/-- `DNFOf G D` is checked on the assignments to the variables of `G`. -/
theorem dnfOf_iff_fin (G : Fml) (D : List (List Lit)) :
    DNFOf G D ↔ (∀ β : G.vars → Bool, DSat (ext β) D ↔ G.eval (ext β) = true) ∧
      ∀ T ∈ D, ∀ l ∈ T, l.1 ∈ G.vars := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun β => h1 _, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun a => ?_, h2⟩
    have hG : G.eval (ext fun w : G.vars => a w.1) = G.eval a :=
      eval_congr (fun v hv => ext_restrict a hv)
    have hD : DSat (ext fun w : G.vars => a w.1) D ↔ DSat a D := by
      unfold DSat TSat
      constructor
      · rintro ⟨T, hT, hTa⟩
        exact ⟨T, hT, fun l hl => by rw [← ext_restrict a (h2 T hT l hl)]; exact hTa l hl⟩
      · rintro ⟨T, hT, hTa⟩
        exact ⟨T, hT, fun l hl => by rw [ext_restrict a (h2 T hT l hl)]; exact hTa l hl⟩
    rw [← hG, ← hD]
    exact h1 _

/-- **Proposition `exp:prop:dnf`, membership.** `dnf G ≤ K` exactly when there is a DNF over the
variables of `G` with at most `min K (n 2ⁿ)` literal occurrences, `n` the number of variables. -/
theorem dnf_witness (G : Fml) (K : ℕ) :
    dnf G ≤ K ↔ ∃ D, DNFOf G D ∧ lits D ≤ min K (G.vars.card * 2 ^ G.vars.card) := by
  constructor
  · intro h
    obtain ⟨D, hD, he⟩ := dnf_spec G
    obtain ⟨D', hD', hle⟩ := exists_dnfOf G
    have : dnf G ≤ lits D' := dnf_le hD'.1
    exact ⟨D, hD, le_min (by rw [he]; exact h) (by rw [he]; exact this.trans hle)⟩
  · rintro ⟨D, hD, hle⟩
    exact dnf_le_iff.2 ⟨D, hD, hle.trans (min_le_left _ _)⟩

/-- The witness of `dnf_witness` can be chosen with at most `lits D + 1` terms, so the length of
the certificate is bounded by its literal count. -/
theorem dnf_witness_len (G : Fml) (K : ℕ) :
    dnf G ≤ K ↔ ∃ D, DNFOf G D ∧ lits D ≤ min K (G.vars.card * 2 ^ G.vars.card) ∧
      D.length ≤ lits D + 1 := by
  constructor
  · intro h
    obtain ⟨D, hD, hle⟩ := (dnf_witness G K).1 h
    by_cases hnil : [] ∈ D
    · refine ⟨[[]], ⟨fun a => ?_, by simp⟩, by simp, by simp⟩
      constructor
      · intro _
        exact (hD.1 a).1 ⟨[], hnil, by simp [TSat]⟩
      · intro _
        exact ⟨[], by simp, by simp [TSat]⟩
    · have hlen : ∀ D : List (List Lit), [] ∉ D → D.length ≤ lits D := by
        intro D
        induction D with
        | nil => intro _; simp
        | cons T D ih =>
          intro hn
          simp only [List.mem_cons, not_or] at hn
          have hT : 1 ≤ T.length := by
            rcases T with _ | ⟨l, T⟩
            · exact absurd rfl hn.1
            · simp
          simp only [List.length_cons, lits_cons]
          have := ih hn.2
          omega
      have := hlen D hnil
      exact ⟨D, hD, hle, by omega⟩
  · rintro ⟨D, hD, hle, -⟩
    exact (dnf_witness G K).2 ⟨D, hD, hle⟩

/-- An input already in DNF is itself a witness: `dnf (dnfFml D) ≤ lits D`. -/
theorem dnf_dnfFml_le (D : List (List Lit)) : dnf (dnfFml D) ≤ lits D :=
  dnf_le fun a => (eval_dnfFml a D).symm

/-! ### Lengths of the formulas -/

theorem nodes_eqBlk_le (m : ℕ) (p : Fin 3 × Bool) : (eqBlk m p).nodes ≤ 10 * m + 2 := by
  have h := nodes_conj_map_le (List.finRange m)
    (fun k : Fin m => iffFml (var (bitV p 0 k)) (var (bitV p 1 k))) 9
    (fun k _ => by rw [nodes_iffFml]; simp)
  rw [List.length_finRange] at h
  exact h.trans (by omega)

theorem nodes_Pf_le (m : ℕ) : (Pf m).nodes ≤ 60 * m + 19 := by
  have h := nodes_disj_map_le parts (eqBlk m) (10 * m + 2) (fun p _ => nodes_eqBlk_le m p)
  rw [parts_length] at h
  exact h.trans (by omega)

theorem nodes_sameIdx_le (m : ℕ) (p q : Fin 3 × Bool) : (sameIdx m p q).nodes ≤ 10 * m + 2 := by
  have h := nodes_conj_map_le (List.finRange m)
    (fun k : Fin m => iffFml (var (bitV p 0 k)) (var (bitV q 0 k))) 9
    (fun k _ => by rw [nodes_iffFml]; simp)
  rw [List.length_finRange] at h
  exact h.trans (by omega)

theorem nodes_sent_le (m : ℕ) (p : Fin 3 × Bool) : (termFml (sentT m p)).nodes ≤ 6 * m + 2 := by
  have := nodes_termFml_le (sentT m p)
  rw [sentT_length] at this
  omega

theorem nodes_sentOthers_le (m : ℕ) (p q : Fin 3 × Bool) :
    (sentOthers m p q).nodes ≤ 36 * m + 20 := by
  have h := nodes_conj_map_le (parts.filter fun r => r ≠ p ∧ r ≠ q)
    (fun r => termFml (sentT m r)) (6 * m + 2) (fun r _ => nodes_sent_le m r)
  have hl : (parts.filter fun r => r ≠ p ∧ r ≠ q).length ≤ 6 :=
    (List.length_filter_le _ _).trans (by rw [parts_length])
  have := Nat.mul_le_mul_right (6 * m + 2 + 1) hl
  exact h.trans (by omega)

theorem nodes_pat_le (m : ℕ) (p q : Fin 3 × Bool) : (pat m p q).nodes ≤ 66 * m + 29 := by
  have h1 := nodes_eqBlk_le m p
  have h2 := nodes_eqBlk_le m q
  have h3 := nodes_sameIdx_le m p q
  have h4 := nodes_sentOthers_le m p q
  simp only [pat, nodes_and]
  omega

theorem nodes_blkIs_le {m : ℕ} {p : Fin 3 × Bool} {F : Fin m → Fml} (hF : ∀ k, (F k).nodes ≤ 1) :
    (blkIs m p F).nodes ≤ 20 * m + 2 := by
  have h := nodes_conj_map_le (List.finRange m)
    (fun k : Fin m => and (iffFml (var (bitV p 0 k)) (F k)) (iffFml (var (bitV p 1 k)) (F k))) 19
    (fun k _ => by have := hF k; simp only [nodes_and, nodes_iffFml, nodes_var]; omega)
  rw [List.length_finRange] at h
  exact h.trans (by omega)

theorem nodes_diagFml_le (d t : ℕ) : (diagFml d t).nodes ≤ 10 * t + 2 := by
  have h := nodes_conj_map_le (List.range t) (fun k => iffFml (var (d + k)) (var (d + t + k))) 9
    (fun k _ => by rw [nodes_iffFml]; simp)
  rw [List.length_range] at h
  exact h.trans (by omega)

namespace Succ

variable (C : Succ)

theorem nodes_wireFml_le (w : ℕ) : (C.wireFml w).nodes ≤ 1 := by
  unfold wireFml; split_ifs <;> simp

theorem nodes_gateIn_le (k w : ℕ) : (C.gateIn k w).nodes ≤ 1 := by
  unfold gateIn; split_ifs <;> simp

theorem nodes_gateOK_le : C.gateOK.nodes ≤ 46 * C.gates.length + 2 := by
  have h := nodes_conj_map_le (List.finRange C.gates.length)
    (fun k : Fin C.gates.length => iffFml (var (12 * C.m + C.a + k))
      (opFml (C.gates.get k).op (C.gateIn k (C.gates.get k).i) (C.gateIn k (C.gates.get k).j))) 45
    (fun k _ => by
      rw [nodes_iffFml]
      have := nodes_opFml_le (C.gates.get k).op (C.nodes_gateIn_le k (C.gates.get k).i)
        (C.nodes_gateIn_le k (C.gates.get k).j)
      simp only [nodes_var]
      omega)
  rw [List.length_finRange] at h
  exact h.trans (by omega)

theorem nodes_matchFml_le (j : Fin 3) : (C.matchFml j).nodes ≤ 52 * C.m + 16 := by
  have h1 := C.nodes_wireFml_le (C.sgn j)
  have h2 := nodes_blkIs_le (m := C.m) (p := (j, true)) (F := C.outIdx j)
    (fun _ => C.nodes_wireFml_le _)
  have h3 := nodes_blkIs_le (m := C.m) (p := (j, false)) (F := C.outIdx j)
    (fun _ => C.nodes_wireFml_le _)
  have h4 := nodes_sent_le C.m (j, false)
  have h5 := nodes_sent_le C.m (j, true)
  simp only [matchFml, outSgn, nodes_or, nodes_and, nodes_neg]
  omega

theorem nodes_clauseR_le : C.clauseR.nodes ≤ 46 * C.gates.length + 156 * C.m + 56 := by
  have h1 := C.nodes_gateOK_le
  have h2 := nodes_conj_map_le (List.finRange 3) C.matchFml (52 * C.m + 16)
    (fun j _ => C.nodes_matchFml_le j)
  rw [List.length_finRange] at h2
  simp only [clauseR, nodes_and]
  omega

theorem nodes_Rf_le : C.Rf.nodes ≤ 618 * C.m + 46 * C.gates.length + 268 := by
  have h1 := nodes_disj_map_le pats (fun pq => pat C.m pq.1 pq.2) (66 * C.m + 29)
    (fun pq _ => nodes_pat_le C.m pq.1 pq.2)
  have hlen : pats.length = 7 := rfl
  rw [hlen] at h1
  have h2 := C.nodes_clauseR_le
  simp only [Rf, nodes_or]
  omega

/-! ### The reduction -/

/-- `G = P ∧ (¬R ∨ diag_t)` with `t = d + 1`. -/
def Gf : Fml := gFml (Pf C.m) C.Rf C.dd (C.dd + 1)

/-- `K = L (3N + 1) - 1` with `L = 2ᵗ (r + 2t)`, `r = 2m`, `t = d + 1` and `N = 2ᵐ`. -/
def Kb : ℕ := 2 ^ (C.dd + 1) * (2 * C.m + 2 * (C.dd + 1)) * (3 * 2 ^ C.m + 1) - 1

/-- The reduction of Proposition `exp:prop:dnf`: a succinct 3-CNF to the pair `(G, K)`. -/
def dnfRed : Fml × ℕ := (C.Gf, C.Kb)

/-- **Proposition `exp:prop:dnf`, hardness: correctness of the reduction.** For `m ≥ 1`,
`dnf G ≤ K` exactly when the succinct 3-CNF is satisfiable. -/
theorem dnfRed_correct (hm : 1 ≤ C.m) : dnf C.dnfRed.1 ≤ C.dnfRed.2 ↔ C.Sat := by
  have hg := C.gapHyp hm
  have hlo := gap_lower_dnf hg (C.dd + 1)
  have hup := gap_upper hg (C.dd + 1)
  have hlt := gap_lt C.dd (2 * C.m)
  simp only [dnfRed, Kb, Gf]
  set L := 2 ^ (C.dd + 1) * (2 * C.m + 2 * (C.dd + 1)) with hL
  have hLpos : 0 < L := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  constructor
  · intro h
    by_contra hs
    have ht := C.tau_ge_of_not_sat hs
    have h1 : L * (3 * 2 ^ C.m + 1) ≤ L * tau C.IsEdge := Nat.mul_le_mul_left _ ht
    have h2 : 0 < L * (3 * 2 ^ C.m + 1) := Nat.mul_pos hLpos (by omega)
    omega
  · intro hs
    rw [C.tau_eq_of_sat hs] at hup
    have : L * (3 * 2 ^ C.m + 1) = L * (3 * 2 ^ C.m) + L := by ring
    omega

theorem nodes_Gf_le : C.Gf.nodes ≤ 1000 * (C.m + C.a + C.gates.length + 1) := by
  have h1 := nodes_Pf_le C.m
  have h2 := C.nodes_Rf_le
  have h3 := nodes_diagFml_le C.dd (C.dd + 1)
  simp only [Gf, gFml, nodes_and, nodes_or, nodes_neg]
  simp only [dd] at h3 ⊢
  omega

theorem Kb_lt : C.Kb < 2 ^ (40 * (C.m + C.a + C.gates.length + 1)) := by
  have hL1 : 2 * C.m + 2 * (C.dd + 1) < 2 ^ (2 * C.m + 2 * (C.dd + 1)) := Nat.lt_two_pow_self
  have hN : 3 * 2 ^ C.m + 1 ≤ 2 ^ (C.m + 2) := by
    have h4 : 2 ^ (C.m + 2) = 4 * 2 ^ C.m := by rw [pow_add]; ring
    have := Nat.two_pow_pos C.m
    omega
  have hprod : 2 ^ (C.dd + 1) * (2 * C.m + 2 * (C.dd + 1)) * (3 * 2 ^ C.m + 1) ≤
      2 ^ (C.dd + 1) * 2 ^ (2 * C.m + 2 * (C.dd + 1)) * 2 ^ (C.m + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hL1.le) hN
  rw [← pow_add, ← pow_add] at hprod
  have hexp : C.dd + 1 + (2 * C.m + 2 * (C.dd + 1)) + (C.m + 2) ≤
      40 * (C.m + C.a + C.gates.length + 1) := by
    simp only [dd]; omega
  have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2) hexp
  have hpos : 0 < 2 ^ (C.dd + 1) * (2 * C.m + 2 * (C.dd + 1)) * (3 * 2 ^ C.m + 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) (by omega)
  unfold Kb
  omega

/-- **Proposition `exp:prop:dnf`, hardness: size of the reduction.** `G` has at most
`1000 (m + a + g + 1)` nodes and `K < 2^(40 (m + a + g + 1))`. -/
theorem dnfRed_size : C.dnfRed.1.nodes ≤ 1000 * (C.m + C.a + C.gates.length + 1) ∧
    C.dnfRed.2 < 2 ^ (40 * (C.m + C.a + C.gates.length + 1)) :=
  ⟨C.nodes_Gf_le, C.Kb_lt⟩

/-- The point with the sentinel in all six blocks. -/
def sentX (m : ℕ) : ℕ → Bool := repX m (fun _ => none) (fun _ => false)

/-- `G` is false when all six blocks hold the sentinel. -/
theorem Gf_sentinel (hm : 1 ≤ C.m) : C.Gf.eval (sentX C.m) = false := by
  have hP : (Pf C.m).eval (sentX C.m) = false := by
    by_contra h
    simp only [Bool.not_eq_false] at h
    obtain ⟨u, hu⟩ := vcode_of_pf h
    exact not_tsat_vcode_sent hm (tsat_repX_sentT _ _ rfl) hu
  simp only [Gf, gFml, eval_and, hP, Bool.false_and]

end Succ

end CF

end OpenProblems
