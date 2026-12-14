import CQC.Binary5

/-!
# Section 9, part 6: the binary-relation reduction

* `bin_neg`: if `#Q₂(D) < #Q₁(D)` on a finite set database, then `F_{Q₁} ⊄ F_{Q₂}` on a finite
  set database over the single binary relation (assuming Lemma 6);
* `machine_spec_bin`: for every machine, `M` halts iff `F_{Q₁(M)} ⊄ F_{Q₂(M)}` (bag and bag-set
  semantics), assuming Lemmas 3 and 6.
-/

open Finset

namespace CQC

/-! ### Amplification -/

/-- If `b < a`, then `C bⁿ < aⁿ` for some `n`. -/
theorem amplify {a b : ℕ} (C : ℕ) (hab : b < a) : ∃ m, C * b ^ m < a ^ m := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · refine ⟨1, ?_⟩
    subst hb
    simp
    omega
  · refine ⟨C * b, ?_⟩
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb
    have hx : (0 : ℝ) ≤ 1 / b := by positivity
    have key := one_add_mul_le_pow (a := (1 : ℝ) / b) (by linarith) (C * b)
    have h2 : ((C * b : ℕ) : ℝ) * (1 / b) = C := by push_cast; field_simp
    rw [h2] at key
    have h3 : (1 : ℝ) + 1 / b ≤ a / b := by
      have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hab
      rw [one_add_div hbR.ne']
      exact div_le_div_of_nonneg_right this hbR.le
    have h4 : ((1 : ℝ) + 1 / b) ^ (C * b) ≤ ((a : ℝ) / b) ^ (C * b) :=
      pow_le_pow_left₀ (by linarith) h3 _
    have hbm : (0 : ℝ) < (b : ℝ) ^ (C * b) := by positivity
    have h5 : (C : ℝ) * (b : ℝ) ^ (C * b) < (a : ℝ) ^ (C * b) := by
      have : (C : ℝ) < ((a : ℝ) / b) ^ (C * b) := by linarith
      rw [div_pow, lt_div_iff₀ hbm] at this
      exact this
    exact_mod_cast h5

/-! ### The queries of Proposition 5: relations and arities -/

namespace Prop5

variable {n : ℕ} (S T : List (Finset (Fin n)))

/-- The arities of the relations of `Q₁` and `Q₂`: `R` (named `0`) has arity `n`, `P_ℓ` (named
`ℓ + 1`) has arity `|S_ℓ|`. -/
def arP (r : ℕ) : ℕ :=
  if r = 0 then n else if h : r - 1 < S.length then (S.get ⟨r - 1, h⟩).card else 0

theorem arP_zero : arP S 0 = n := by simp [arP]

theorem arP_succ (ℓ : Fin S.length) : arP S (ℓ.1 + 1) = (S.get ℓ).card := by
  have h : ℓ.1 + 1 - 1 < S.length := by simp
  simp only [arP, Nat.add_one_ne_zero, ite_false, dite_eq_left h]
  congr 2

theorem atoms_block {W : Type} (x : Fin n → W) :
    ∀ a ∈ block S x, a.1 < S.length + 1 ∧ a.2.length = arP S a.1 := by
  intro a ha
  simp only [block, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at ha
  rcases ha with rfl | ⟨ℓ, rfl⟩
  · simp [arP_zero]
  · refine ⟨by omega, ?_⟩
    rw [arP_succ, length_proj]

theorem atoms_Q1 : ∀ a ∈ Q1 S T, a.1 < S.length + 1 ∧ a.2.length = arP S a.1 := by
  intro a ha
  obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp ha
  exact atoms_block S _ a hc

theorem atoms_Q2 : ∀ a ∈ Q2 S T, a.1 < S.length + 1 ∧ a.2.length = arP S a.1 := by
  intro a ha
  unfold Q2 at ha
  rw [List.mem_append] at ha
  rcases ha with ha | ha
  · obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp ha'
    have := atoms_block S _ a' hc
    simpa using this
  · obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    unfold extrasQ at ha'
    obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp ha'
    refine ⟨by simp, ?_⟩
    simp [arP_succ]

/-- An upper bound for the arities. -/
def arBound : ℕ := n + (S.map Finset.card).sum + 1

theorem arP_lt (r : ℕ) : arP S r < arBound S := by
  unfold arP arBound
  split_ifs with h0 h1
  · omega
  · have : (S.get ⟨r - 1, h1⟩).card ≤ (S.map Finset.card).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩)
    omega
  · omega

/-- **The number of tags** used for the queries of Proposition 5. -/
def sP : ℕ := 2 * Nat.pair (S.length + 1) (arBound S) + 3

theorem tyTup_lt {r : ℕ} (hr : r < S.length + 1) : tyTup r < sP S := by
  have := Nat.left_le_pair (S.length + 1) (arBound S)
  unfold tyTup sP; omega

theorem tyPos_lt {r j : ℕ} (hr : r < S.length + 1) (hj : j < arP S r) : tyPos r j < sP S := by
  have h1 := Nat.pair_lt_pair_left j hr
  have h2 := Nat.pair_lt_pair_right (S.length + 1) (lt_trans hj (arP_lt S r))
  unfold tyPos sP; omega

theorem tyVal_lt : tyVal < sP S := by unfold tyVal sP; omega

theorem tagIdx_ty_lt {r : ℕ} (hr : r < S.length + 1) (τ : TagIdx (arP S r)) : τ.ty r < sP S := by
  rcases τ with ⟨⟩ | j | j
  · exact tyTup_lt S hr
  · exact tyPos_lt S hr j.2
  · exact tyVal_lt S

theorem svx_ty_lt {Dom : Type} [Fintype Dom] [DecidableEq Dom] (D : DB ℕ Dom)
    (v : SVx (S.length + 1) (arP S) D) : v.ty < sP S := by
  rcases v with d | f | ⟨f, j⟩
  · exact tyVal_lt S
  · exact tyTup_lt S f.1.2
  · exact tyPos_lt S f.1.2 j.2

theorem maxSz_pos : 0 < maxSz (sP S) := by
  have := tagSz_le_maxSz (show 0 < sP S by unfold sP; omega)
  have := tagSz_pos (sP S) 0
  omega

end Prop5

open Prop5

/-! ### The negative direction -/

section Neg

variable {n : ℕ} (S T : List (Finset (Fin n)))

/-- The value embedding of a domain into the host. -/
def ιV {Dom : Type} [Fintype Dom] [DecidableEq Dom] (D : DB ℕ Dom) (d : Dom) :
    HV (sP S) (S.length + 1) (arP S) D := (Sum.inl d, ⟨0, maxSz_pos S⟩)

theorem ιV_injective {Dom : Type} [Fintype Dom] [DecidableEq Dom] (D : DB ℕ Dom) :
    Function.Injective (ιV S D) := by
  intro d d' h
  simpa [ιV] using h

variable (hL6 : Lemma6 (sP S))
include hL6

theorem fragDB_upper {Dom : Type} [Fintype Dom] [DecidableEq Dom] (D : DB ℕ Dom)
    (hpos : ∀ A ∈ S, A.Nonempty) (hn : 0 < n) {r : ℕ} (hr : r < S.length + 1)
    (l : List (HV (sP S) (S.length + 1) (arP S) D)) (hl : l.length = arP S r) :
    fragDB (frag (sP S)) (hostDB (sP S) (S.length + 1) (arP S) D) r l ≤
      maxSz (sP S) ^ Fintype.card (TP (sP S) r (arP S r)) * push (ιV S D) D r l := by
  have hk : 0 < arP S r := by
    unfold arP
    split_ifs with h0 h1
    · exact hn
    · exact Finset.card_pos.mpr (hpos _ (List.get_mem _ _))
    · exfalso; omega
  rw [fragDB_eq (frag (sP S)) _ r (arP S r) l hl]
  obtain ⟨hup, hne⟩ := frag_upper hL6 (svx_ty_lt S D) hr hk (maxSz_pos S)
    (tagIdx_ty_lt S hr) (fun j => l.get (Fin.cast hl.symm j))
  by_cases h0 : ∑ g : FPriv (sP S) r (arP S r) → HV (sP S) (S.length + 1) (arP S) D,
      (frag (sP S) r (arP S r)).weight (hostDB (sP S) (S.length + 1) (arP S) D)
        (Sum.elim (fun j => l.get (Fin.cast hl.symm j)) g) = 0
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨d, hd, hld⟩ := hne h0
    have hl' : l = (List.ofFn d).map (ιV S D) := by
      apply List.ext_get
      · simp [hl]
      · intro i h1 h2
        have := hld ⟨i, by omega⟩
        simp only [Fin.cast_mk, List.get_eq_getElem] at this
        simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
        rw [this]
        rfl
    have hpush : push (ιV S D) D r l = 1 := by
      rw [hl', push_map (ιV_injective S D), hd]
    rw [hpush, mul_one]
    exact hup

theorem fragDB_lower {Dom : Type} [Fintype Dom] [DecidableEq Dom] (D : DB ℕ Dom)
    (hset : D.IsSet) {r : ℕ} (hr : r < S.length + 1) (l : List Dom) (hl : l.length = arP S r) :
    push (ιV S D) D r (l.map (ιV S D)) ≤
      fragDB (frag (sP S)) (hostDB (sP S) (S.length + 1) (arP S) D) r (l.map (ιV S D)) := by
  rw [push_map (ιV_injective S D)]
  rcases Nat.eq_zero_or_pos (D r l) with h0 | h0
  · rw [h0]; exact Nat.zero_le _
  · have h1 : D r l = 1 := le_antisymm (hset r l) h0
    let d : Fin (arP S r) → Dom := fun j => l.get (Fin.cast hl.symm j)
    have hdl : List.ofFn d = l := (List.ofFn_congr hl l.get).symm.trans (List.ofFn_get l)
    have hd : D r (List.ofFn d) = 1 := by rw [hdl]; exact h1
    have hlen : (l.map (ιV S D)).length = arP S r := by simp [hl]
    rw [h1, fragDB_eq (frag (sP S)) _ r (arP S r) _ hlen]
    have := frag_lower hL6 (svx_ty_lt S D) hr (maxSz_pos S) (tagIdx_ty_lt S hr) d hd
    have hfun : (fun j : Fin (arP S r) => (l.map (ιV S D)).get (Fin.cast hlen.symm j)) =
        fun j => ((Sum.inl (d j) : SVx (S.length + 1) (arP S) D),
          (⟨0, maxSz_pos S⟩ : Fin (maxSz (sP S)))) := by
      funext j
      simp [ιV, d, List.get_eq_getElem]
    rw [hfun]
    exact this

/-- **Section 9, negative direction.** If `#Q₂(D) < #Q₁(D)` for a set database `D`, then
`F_{Q₁} ⊄ F_{Q₂}` on a finite set database over the binary relation (given Lemma 6 for the tags,
proved as `lemma6`). -/
theorem bin_neg (hpos : ∀ A ∈ S, A.Nonempty) (hn : 0 < n) {Dom : Type} [Fintype Dom]
    [DecidableEq Dom] (D : DB ℕ Dom) (hset : D.IsSet)
    (hlt : (Q2 S T).count D < (Q1 S T).count D) :
    ¬ SetContained (binQ1 (sP S) S T) (binQ2 (sP S) S T) := by
  classical
  set C := ∏ i : Fin (Q2 S T).length,
    maxSz (sP S) ^ Fintype.card (TP (sP S) ((Q2 S T).get i).1 (arP S ((Q2 S T).get i).1))
  obtain ⟨m, hm⟩ := amplify C hlt
  set Dm := dpow D m
  have hDm : Dm.IsSet := by
    intro r l
    exact Finset.prod_le_one (fun i _ => hset _ _)
  set G := hostDB (sP S) (S.length + 1) (arP S) Dm
  have hG1 : (binQ1 (sP S) S T).count G = (Q1 S T).count (fragDB (frag (sP S)) G) :=
    count_subst (frag (sP S)) (Q1 S T) id (fun w => Q1_vars S T w) (fun _ _ => rfl)
      (fun _ _ v => frag_vars _ _ _ v) G
  have hG2 : (binQ2 (sP S) S T).count G = (Q2 S T).count (fragDB (frag (sP S)) G) :=
    count_subst (frag (sP S)) (Q2 S T) (σ2 S T) (σ2_mem S T) (σ2_fix S T)
      (fun _ _ v => frag_vars _ _ _ v) G
  -- lower bound for `Q₁`
  have hlow : (Q1 S T).count Dm ≤ (Q1 S T).count (fragDB (frag (sP S)) G) := by
    rw [← count_push (Q1 S T) id (Q1_vars S T) (fun _ _ => rfl) (ιV_injective S Dm) Dm]
    apply count_mono (Q1 S T) id (Q1_vars S T) (fun _ _ => rfl)
    intro a ha l hl
    obtain ⟨har, hlen⟩ := atoms_Q1 S T a ha
    by_cases hex : ∃ l' : List (Fin m → Dom), l'.map (ιV S Dm) = l
    · obtain ⟨l', rfl⟩ := hex
      have hl' : l'.length = arP S a.1 := by rw [← hlen, ← hl]; simp
      exact fragDB_lower S hL6 Dm hDm har l' hl'
    · have : push (ιV S Dm) Dm a.1 l = 0 := by
        by_contra hne; exact hex (push_ne_zero hne)
      rw [this]; exact Nat.zero_le _
  -- upper bound for `Q₂`
  have hup : (Q2 S T).count (fragDB (frag (sP S)) G) ≤ C * (Q2 S T).count Dm := by
    rw [← count_push (Q2 S T) (σ2 S T) (σ2_mem S T) (σ2_fix S T) (ιV_injective S Dm) Dm]
    refine le_trans (count_mono (Q2 S T) (σ2 S T) (σ2_mem S T) (σ2_fix S T) _
      (fun r l => maxSz (sP S) ^ Fintype.card (TP (sP S) r (arP S r)) *
        push (ιV S Dm) Dm r l) ?_) ?_
    · intro a ha l hl
      obtain ⟨har, hlen⟩ := atoms_Q2 S T a ha
      exact fragDB_upper S hL6 Dm hpos hn har l (hl.trans hlen)
    · rw [count_scale (Q2 S T) (σ2 S T) (σ2_mem S T) (σ2_fix S T)]
  have hpow1 : (Q1 S T).count Dm = (Q1 S T).count D ^ m :=
    count_pow (Q1 S T) id (Q1_vars S T) (fun _ _ => rfl) D m
  have hpow2 : (Q2 S T).count Dm = (Q2 S T).count D ^ m :=
    count_pow (Q2 S T) (σ2 S T) (σ2_mem S T) (σ2_fix S T) D m
  intro hcont
  have h := hcont _ G (hostDB_finite (sP S)) (hostDB_isSet (sP S))
  rw [hG1, hG2] at h
  rw [hpow1] at hlow
  rw [hpow2] at hup
  omega

end Neg

end CQC
