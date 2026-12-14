import CQC.Binary1

/-!
# Section 9, part 2: counting tools

For a query on a finite variable type with a representative map `σ` (as for the queries of
Proposition 5):

* `count_mono`, `count_scale`: monotonicity and scaling of `#Q(D)` in the database;
* `count_push`: `#Q` is unchanged when the domain is embedded injectively in a larger one;
* `count_pow`: `#Q(Dⁿ) = #Q(D)ⁿ` for the direct power (relations interpreted coordinatewise).
-/

open Finset

namespace CQC

section Tools

variable {R W : Type} [Fintype W] [DecidableEq W] (Q : CQ R W) (σ : W → W)
  (hσ : ∀ w, σ w ∈ Q.vars) (hσv : ∀ v ∈ Q.vars, σ v = v)

include hσ hσv in
theorem count_mono {Dom : Type} [Fintype Dom] (D D' : DB R Dom)
    (h : ∀ a ∈ Q, ∀ l : List Dom, l.length = a.2.length → D a.1 l ≤ D' a.1 l) :
    Q.count D ≤ Q.count D' := by
  classical
  rw [CQ.count_eq_sigma Q D σ hσ hσv, CQ.count_eq_sigma Q D' σ hσ hσv]
  apply Finset.sum_le_sum
  intro F _
  split_ifs
  · rw [weight_eq_prod, weight_eq_prod]
    exact Finset.prod_le_prod (fun i _ => h _ (List.get_mem Q i) _ (List.length_map _))
  · exact le_rfl

include hσ hσv in
theorem count_scale {Dom : Type} [Fintype Dom] (D : DB R Dom) (c : R → ℕ) :
    Q.count (fun r l => c r * D r l) = (∏ i : Fin Q.length, c (Q.get i).1) * Q.count D := by
  classical
  rw [CQ.count_eq_sigma Q _ σ hσ hσv, CQ.count_eq_sigma Q D σ hσ hσv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F _
  split_ifs
  · rw [weight_eq_prod, weight_eq_prod, ← Finset.prod_mul_distrib]
  · simp

/-- The database `D` transported along an injection `ι` of domains. -/
noncomputable def push {Dom Dom' : Type} (ι : Dom → Dom') (D : DB R Dom) : DB R Dom' :=
  fun r (l' : List Dom') =>
    by classical exact if h : ∃ l : List Dom, l.map ι = l' then D r (Classical.choose h) else 0

theorem push_map {Dom Dom' : Type} {ι : Dom → Dom'} (hι : Function.Injective ι) (D : DB R Dom)
    (r : R) (l : List Dom) : push ι D r (l.map ι) = D r l := by
  unfold push
  have h : ∃ l' : List Dom, l'.map ι = l.map ι := ⟨l, rfl⟩
  simp only [dite_eq_left h]
  congr 1
  exact (List.map_injective_iff.mpr hι) (Classical.choose_spec h)

theorem push_ne_zero {Dom Dom' : Type} {ι : Dom → Dom'} {D : DB R Dom} {r : R} {l' : List Dom'}
    (h : push ι D r l' ≠ 0) : ∃ l : List Dom, l.map ι = l' := by
  unfold push at h
  by_contra hc
  simp only [dite_eq_right hc] at h
  exact h rfl

include hσ hσv in
/-- **`#Q` does not see an injective enlargement of the domain.** -/
theorem count_push {Dom Dom' : Type} [Fintype Dom] [DecidableEq Dom] [Fintype Dom']
    [DecidableEq Dom'] {ι : Dom → Dom'} (hι : Function.Injective ι) (D : DB R Dom) :
    Q.count (push ι D) = Q.count D := by
  classical
  rw [CQ.count_eq_sigma Q _ σ hσ hσv, CQ.count_eq_sigma Q D σ hσ hσv]
  have hinj : Function.Injective fun F : W → Dom => ι ∘ F := fun F G h =>
    funext fun w => hι (congrFun h w)
  rw [← Finset.sum_subset (Finset.subset_univ (univ.image fun F : W → Dom => ι ∘ F)) ?_,
    Finset.sum_image (fun F _ G _ h => hinj h)]
  · apply Finset.sum_congr rfl
    intro F _
    have hc : (∀ w, (ι ∘ F) w = (ι ∘ F) (σ w)) ↔ ∀ w, F w = F (σ w) :=
      ⟨fun h w => hι (h w), fun h w => by simp [h w]⟩
    by_cases h : ∀ w, F w = F (σ w)
    · rw [ite_eq_left (hc.mpr h), ite_eq_left h, weight_eq_prod, weight_eq_prod]
      apply Finset.prod_congr rfl
      intro i _
      rw [← List.map_map, push_map hι]
    · rw [ite_eq_right (fun h' => h (hc.mp h')), ite_eq_right h]
  · intro F' _ hF'
    split_ifs with hc
    · by_contra hw
      apply hF'
      -- every value of `F'` is in the range of `ι`
      have hr : ∀ w, ∃ d, ι d = F' w := by
        intro w
        obtain ⟨a, ha, hwa⟩ := CQ.mem_vars.mp (hσ w)
        rw [weight_eq_prod] at hw
        obtain ⟨i, rfl⟩ := List.get_of_mem ha
        have hne := (Finset.prod_ne_zero_iff.mp hw) i (mem_univ _)
        obtain ⟨l, hl⟩ := push_ne_zero hne
        have hmem : F' (σ w) ∈ (Q.get i).2.map F' := List.mem_map.mpr ⟨_, hwa, rfl⟩
        rw [← hl] at hmem
        obtain ⟨d, -, hd⟩ := List.mem_map.mp hmem
        exact ⟨d, by rw [hd, ← hc w]⟩
      choose G hG using hr
      exact mem_image.mpr ⟨G, mem_univ _, funext hG⟩
    · rfl

/-- The direct power `Dⁿ` of a database: tuples of `n`-tuples, multiplicities multiplied. -/
def dpow {Dom : Type} (D : DB R Dom) (m : ℕ) : DB R (Fin m → Dom) := fun r l =>
  ∏ i : Fin m, D r (l.map fun x => x i)

include hσ hσv in
/-- **`#Q(Dⁿ) = #Q(D)ⁿ`.** -/
theorem count_pow {Dom : Type} [Fintype Dom] [DecidableEq Dom] (D : DB R Dom) (m : ℕ) :
    Q.count (dpow D m) = Q.count D ^ m := by
  classical
  rw [CQ.count_eq_sigma Q _ σ hσ hσv, CQ.count_eq_sigma Q D σ hσ hσv, ← Fin.prod_const,
    Fintype.prod_sum]
  apply Fintype.sum_equiv (Equiv.piComm fun (_ : W) (_ : Fin m) => Dom)
  intro F
  show _ = ∏ i : Fin m, (if ∀ w, F w i = F (σ w) i then Q.weight D (fun w => F w i) else 0)
  by_cases h : ∀ w, F w = F (σ w)
  · rw [ite_eq_left h, Finset.prod_congr rfl (fun i _ => ite_eq_left fun w => congrFun (h w) i),
      weight_eq_prod]
    simp only [dpow, List.map_map, Function.comp_def]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i _
    rw [weight_eq_prod]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨w, hw⟩ := h
    obtain ⟨i, hi⟩ : ∃ i, F w i ≠ F (σ w) i := by
      by_contra hcon
      push Not at hcon
      exact hw (funext hcon)
    symm
    apply Finset.prod_eq_zero (mem_univ i)
    rw [ite_eq_right]
    intro h''
    exact hi (h'' w)

end Tools

end CQC
