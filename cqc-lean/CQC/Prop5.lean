import CQC.Query
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Proposition 5: from a linear information inequality to two conjunctive queries (Section 8)

The inequality has the form (14), `∑_ℓ H(S_ℓ) ≥ ∑_j H(T_j)`, where the `S_ℓ` and `T_j` are lists of
subsets of a finite coordinate set `V = Fin n` (in the application `V = U ∪ {⋆}`, every `S_ℓ`
contains `⋆` and no `T_j` does). Put `q = b + 1` where `b = |T|`.

* `Q₁` is `q` copies of `A(x) = R(x) ∧ ⋀_ℓ P_ℓ(x_{S_ℓ})` on disjoint variables.
* `Q₂` is a path of `q` copies of `A`; copy `j` reuses the variables of copy `j - 1` in the
  coordinates `T_j`; plus one atom `P_ℓ` on fresh variables for each `ℓ`.

We prove the counting formulas `#Q₁(D) = Z^q` and `#Q₂(D) = (∑_y G(y)) ∏_ℓ E_ℓ` and then

* `prop5_pos`: if (14) holds for the (Shannon) entropies of the coordinates of every random
  tuple with finitely many values, then `#Q₁(D) ≤ #Q₂(D)` on every bag database (Gibbs'
  inequality applied along the path);
* `prop5_neg`: a finite set of tuples whose projections have uniform fibres and for which the
  product form of (14) fails gives a finite set database with `#Q₂(D) < #Q₁(D)`.
-/

open Finset

namespace CQC

namespace Prop5

variable {n : ℕ} {Dom : Type}

/-- Agreement of two tuples on a set of coordinates. -/
def Agree (A : Finset (Fin n)) (x y : Fin n → Dom) : Prop := ∀ k ∈ A, x k = y k

instance [DecidableEq Dom] (A : Finset (Fin n)) (x y : Fin n → Dom) : Decidable (Agree A x y) := by
  unfold Agree; infer_instance

theorem Agree.refl (A : Finset (Fin n)) (x : Fin n → Dom) : Agree A x x := fun _ _ => rfl

theorem Agree.symm {A : Finset (Fin n)} {x y : Fin n → Dom} (h : Agree A x y) : Agree A y x :=
  fun k hk => (h k hk).symm

theorem Agree.trans {A : Finset (Fin n)} {x y z : Fin n → Dom} (h : Agree A x y)
    (h' : Agree A y z) : Agree A x z :=
  fun k hk => (h k hk).trans (h' k hk)

theorem Agree.mono {A B : Finset (Fin n)} {x y : Fin n → Dom} (hAB : A ⊆ B) (h : Agree B x y) :
    Agree A x y :=
  fun k hk => h k (hAB hk)

/-- The values at the coordinates of `A`, in increasing order of coordinates. -/
def proj (A : Finset (Fin n)) (x : Fin n → Dom) : List Dom := (A.sort).map x

theorem proj_eq_iff {A : Finset (Fin n)} {x y : Fin n → Dom} :
    proj A x = proj A y ↔ Agree A x y := by
  unfold proj Agree
  rw [List.map_inj_left]
  simp [Finset.mem_sort]

theorem length_proj (A : Finset (Fin n)) (x : Fin n → Dom) : (proj A x).length = A.card := by
  simp [proj, Finset.length_sort]

theorem proj_comp {W : Type} (A : Finset (Fin n)) (x : Fin n → W) (F : W → Dom) :
    (proj A x).map F = proj A (F ∘ x) := by
  simp [proj, List.map_map]

theorem finRange_map_injective : Function.Injective fun x : Fin n → Dom => (List.finRange n).map x :=
  by
  intro x y h
  funext k
  have := List.map_inj_left.mp h
  exact this k (List.mem_finRange k)

/-! ### The queries -/

section Queries

variable (S T : List (Finset (Fin n)))

/-- One block `A(x) = R(x) ∧ ⋀_ℓ P_ℓ(x_{S_ℓ})` on the coordinate variables `x`. The relation `R`
is named `0` and `P_ℓ` is named `ℓ + 1`. -/
def block {W : Type} (x : Fin n → W) : CQ ℕ W :=
  (0, (List.finRange n).map x) :: (List.finRange S.length).map fun ℓ => (ℓ.1 + 1, proj (S.get ℓ) x)

/-- `Q₁`: `q = |T| + 1` copies of `A` on the disjoint variables `(c, k)`. -/
def Q1 : CQ ℕ (Fin (T.length + 1) × Fin n) :=
  (List.finRange (T.length + 1)).flatMap fun c => block S fun k => (c, k)

/-- The copy in which the variable at coordinate `k` of copy `j` of the path is created. -/
def pv : ℕ → Fin n → ℕ
  | 0, _ => 0
  | j + 1, k => if k ∈ T.getD j ∅ then pv j k else j + 1

theorem pv_le (j : ℕ) (k : Fin n) : pv T j k ≤ j := by
  induction j with
  | zero => simp [pv]
  | succ j ih => unfold pv; split_ifs <;> omega

theorem pv_idem (j : ℕ) (k : Fin n) : pv T (pv T j k) k = pv T j k := by
  induction j with
  | zero => simp [pv]
  | succ j ih =>
    by_cases h : k ∈ T.getD j ∅
    · have e : pv T (j + 1) k = pv T j k := by rw [pv, ite_eq_left h]
      rw [e, ih]
    · have e : pv T (j + 1) k = j + 1 := by rw [pv, ite_eq_right h]
      rw [e, e]

/-- The variable at coordinate `k` of copy `j` of the path. -/
def pvar (j : Fin (T.length + 1)) (k : Fin n) : Fin (T.length + 1) × Fin n :=
  (⟨pv T j k, lt_of_le_of_lt (pv_le T j k) j.2⟩, k)

/-- The path part of `Q₂`: copies `0, …, b` of `A`, copy `j` using the variables of copy `j - 1`
in the coordinates `T_j` and fresh variables elsewhere. -/
def pathQ : CQ ℕ (Fin (T.length + 1) × Fin n) :=
  (List.finRange (T.length + 1)).flatMap fun j => block S (pvar T j)

/-- One atom `P_ℓ` on fresh variables for each `ℓ`. -/
def extrasQ : CQ ℕ (Σ ℓ : Fin S.length, Fin (S.get ℓ).card) :=
  (List.finRange S.length).map fun ℓ =>
    (ℓ.1 + 1, (List.finRange (S.get ℓ).card).map fun i => ⟨ℓ, i⟩)

/-- The variables of `Q₂`. -/
abbrev W2 : Type := (Fin (T.length + 1) × Fin n) ⊕ (Σ ℓ : Fin S.length, Fin (S.get ℓ).card)

/-- `Q₂`: the path of copies of `A`, then the extra atoms. -/
def Q2 : CQ ℕ (W2 S T) := (pathQ S T).rename Sum.inl ++ (extrasQ S).rename Sum.inr

end Queries

/-! ### Weights and counting formulas -/

section Counting

variable (S T : List (Finset (Fin n)))

/-- The weight `w(x) = m_R(x) ∏_ℓ m_{P_ℓ}(x_{S_ℓ})` of a tuple. -/
def wt (D : DB ℕ Dom) (x : Fin n → Dom) : ℕ :=
  D 0 ((List.finRange n).map x) * ∏ ℓ : Fin S.length, D (ℓ.1 + 1) (proj (S.get ℓ) x)

theorem weight_append {R V : Type} [DecidableEq V] (Q Q' : CQ R V) (D : DB R Dom) (F : V → Dom) :
    CQ.weight (Q ++ Q') D F = Q.weight D F * Q'.weight D F := by
  simp [CQ.weight, List.map_append, List.prod_append]

theorem weight_rename {R V V' : Type} [DecidableEq V] (Q : CQ R V) (e : V → V') (D : DB R Dom)
    (F : V' → Dom) [DecidableEq V'] : (Q.rename e).weight D F = Q.weight D (F ∘ e) := by
  simp [CQ.weight, CQ.rename, List.map_map, Function.comp_def]

theorem weight_flatMap {R V α : Type} [DecidableEq V] (L : List α) (g : α → CQ R V) (D : DB R Dom)
    (F : V → Dom) : CQ.weight (L.flatMap g) D F = (L.map fun c => (g c).weight D F).prod := by
  induction L with
  | nil => simp [CQ.weight]
  | cons c L ih =>
    rw [List.flatMap_cons, weight_append, ih, List.map_cons, List.prod_cons]

theorem weight_block {W : Type} [DecidableEq W] (D : DB ℕ Dom) (x : Fin n → W) (F : W → Dom) :
    (block S x).weight D F = wt S D (F ∘ x) := by
  simp only [CQ.weight, block, List.map_cons, List.prod_cons, List.map_map, wt]
  congr 1
  rw [Fin.prod_univ_def]
  congr 1
  apply List.map_congr_left
  intro ℓ _
  simp [proj_comp]

theorem mem_block_R {W : Type} (x : Fin n → W) : (0, (List.finRange n).map x) ∈ block S x :=
  List.mem_cons_self

theorem vars_block {W : Type} [DecidableEq W] (x : Fin n → W) {v : W} :
    (∃ a ∈ block S x, v ∈ a.2) ↔ ∃ k, x k = v := by
  constructor
  · rintro ⟨a, ha, hv⟩
    simp only [block, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at ha
    rcases ha with rfl | ⟨ℓ, rfl⟩
    · obtain ⟨k, -, hk⟩ := List.mem_map.mp hv
      exact ⟨k, hk⟩
    · obtain ⟨k, -, hk⟩ := List.mem_map.mp hv
      exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, mem_block_R S x, List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩⟩

variable [Fintype Dom] [DecidableEq Dom]

/-- **`#Q₁(D) = Z^q`** with `Z = ∑_x w(x)`. -/
theorem count_Q1 (D : DB ℕ Dom) :
    (Q1 S T).count D = (∑ x : Fin n → Dom, wt S D x) ^ (T.length + 1) := by
  rw [CQ.count_eq_sigma (Q1 S T) D id (fun w => ?_) (fun _ _ => rfl)]
  · rw [Finset.sum_congr rfl (fun F _ => ite_eq_left (fun w => rfl :
      ∀ w : Fin (T.length + 1) × Fin n, F w = F (id w)))]
    have hw : ∀ F : Fin (T.length + 1) × Fin n → Dom,
        (Q1 S T).weight D F = ∏ c : Fin (T.length + 1), wt S D (fun k => F (c, k)) := by
      intro F
      rw [Q1, weight_flatMap, Fin.prod_univ_def]
      congr 1
      apply List.map_congr_left
      intro c _
      rw [weight_block]
      rfl
    simp only [hw]
    rw [← Fintype.sum_equiv (Equiv.curry _ _ _).symm (fun G : Fin (T.length + 1) → Fin n → Dom =>
      ∏ c, wt S D (G c)) _ (fun G => rfl)]
    rw [← Fintype.prod_sum (fun (_ : Fin (T.length + 1)) (x : Fin n → Dom) => wt S D x)]
    simp
  · obtain ⟨c, k⟩ := w
    show (c, k) ∈ (Q1 S T).vars
    rw [CQ.mem_vars]
    refine ⟨(0, (List.finRange n).map fun k => (c, k)), ?_,
      List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩⟩
    exact List.mem_flatMap.mpr ⟨c, List.mem_finRange c, mem_block_R S _⟩

/-- Consecutive copies of the path agree on the coordinates `T_j`. -/
def ChainAll (Ts : List (Finset (Fin n))) (x : Fin (Ts.length + 1) → Fin n → Dom) : Prop :=
  ∀ j : Fin Ts.length, Agree (Ts.get j) (x j.succ) (x j.castSucc)

instance (Ts : List (Finset (Fin n))) (x : Fin (Ts.length + 1) → Fin n → Dom) :
    Decidable (ChainAll Ts x) := by
  unfold ChainAll; infer_instance

theorem chainAll_cons (T₀ : Finset (Fin n)) (Ts : List (Finset (Fin n))) (y : Fin n → Dom)
    (x : Fin (Ts.length + 1) → Fin n → Dom) :
    ChainAll (T₀ :: Ts) (Fin.cons y x : Fin (Ts.length + 1 + 1) → Fin n → Dom) ↔
      Agree T₀ (x 0) y ∧ ChainAll Ts x := by
  unfold ChainAll
  constructor
  · intro h
    refine ⟨?_, fun j => ?_⟩
    · simpa using h 0
    · have := h j.succ
      rw [Fin.castSucc_succ] at this
      simpa using this
  · rintro ⟨h0, h⟩ j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using h0
    · rw [Fin.castSucc_succ]
      simpa using h j

/-- Path weights: `G [] y = w y` and `G (T₀ :: Ts) y = w y ∑_{y' ~_{T₀} y} G Ts y'`. -/
def G (w : (Fin n → Dom) → ℕ) : List (Finset (Fin n)) → (Fin n → Dom) → ℕ
  | [], y => w y
  | T₀ :: Ts, y => w y * ∑ y' ∈ univ.filter (fun y' => Agree T₀ y' y), G w Ts y'

theorem sum_fin_succ {m : ℕ} (f : (Fin (m + 1) → Fin n → Dom) → ℕ) :
    ∑ x, f x = ∑ y, ∑ x' : Fin m → Fin n → Dom, f (Fin.cons y x') := by
  rw [← (Fin.consEquiv fun _ => Fin n → Dom).sum_comp, Fintype.sum_prod_type]
  rfl

/-- **The path sum.** -/
theorem chainSum (w : (Fin n → Dom) → ℕ) (Ts : List (Finset (Fin n))) (φ : (Fin n → Dom) → ℕ) :
    ∑ x : Fin (Ts.length + 1) → Fin n → Dom,
        (if ChainAll Ts x then φ (x 0) * ∏ j, w (x j) else 0) = ∑ y, φ y * G w Ts y := by
  induction Ts generalizing φ with
  | nil =>
    rw [sum_fin_succ]
    apply Finset.sum_congr rfl
    intro y _
    change ∑ x' : Fin 0 → Fin n → Dom, _ = _
    rw [Fintype.sum_unique]
    have : ChainAll [] (Fin.cons y default : Fin 1 → Fin n → Dom) := fun j => Fin.elim0 j
    rw [ite_eq_left this]
    simp [G]
  | cons T₀ Ts ih =>
    rw [sum_fin_succ]
    apply Finset.sum_congr rfl
    intro y _
    have e : ∀ x' : Fin (Ts.length + 1) → Fin n → Dom,
        (if ChainAll (T₀ :: Ts) (Fin.cons y x' : Fin (Ts.length + 1 + 1) → Fin n → Dom) then
            φ ((Fin.cons y x' : Fin (Ts.length + 1 + 1) → Fin n → Dom) 0) *
              ∏ j, w ((Fin.cons y x' : Fin (Ts.length + 1 + 1) → Fin n → Dom) j) else 0) =
          φ y * w y * (if ChainAll Ts x' then
            (if Agree T₀ (x' 0) y then 1 else 0) * ∏ j, w (x' j) else 0) := by
      intro x'
      simp only [chainAll_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      by_cases h1 : Agree T₀ (x' 0) y <;> by_cases h2 : ChainAll Ts x' <;> simp [h1, h2] <;> ring
    refine (Finset.sum_congr rfl (fun x' _ => e x')).trans ?_
    rw [← Finset.mul_sum]
    refine (congrArg (fun t => φ y * w y * t)
      (ih fun y' => if Agree T₀ y' y then 1 else 0)).trans ?_
    simp only [G]
    rw [Finset.sum_filter, mul_assoc]
    congr 2
    apply Finset.sum_congr rfl
    intro y' _
    split_ifs <;> simp

theorem getD_eq_get (j : Fin T.length) : T.getD j ∅ = T.get j := by
  simp [List.getD_eq_getElem?_getD]

/-- The constraint "constant along `pvar`" is the chain condition. -/
theorem cons_iff (x : Fin (T.length + 1) → Fin n → Dom) :
    (∀ (j : Fin (T.length + 1)) (k : Fin n), x j k = x (pvar T j k).1 k) ↔ ChainAll T x := by
  constructor
  · intro h j k hk
    have hk' : k ∈ T.getD j ∅ := by rw [getD_eq_get]; exact hk
    have e : pv T (j + 1) k = pv T j k := by rw [pv, ite_eq_left hk']
    have hp : (pvar T j.succ k).1 = (pvar T j.castSucc k).1 := by
      apply Fin.ext
      simp only [pvar, Fin.val_succ, Fin.val_castSucc]
      exact e
    rw [h j.succ k, h j.castSucc k, hp]
  · intro h j k
    obtain ⟨j, hj⟩ := j
    induction j with
    | zero => rfl
    | succ j ih =>
      by_cases hk : k ∈ T.getD j ∅
      · have hjT : j < T.length := by
          by_contra hcon
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hk
          simp at hk
        have e : pv T (j + 1) k = pv T j k := by rw [pv, ite_eq_left hk]
        have hk2 : k ∈ T.get ⟨j, hjT⟩ := by rw [← getD_eq_get]; exact hk
        have hc := h ⟨j, hjT⟩ k hk2
        simp only [Fin.succ_mk, Fin.castSucc_mk] at hc
        have hp : (pvar T ⟨j + 1, hj⟩ k).1 = (pvar T ⟨j, by omega⟩ k).1 := Fin.ext e
        rw [hp, ← ih (by omega)]
        exact hc
      · have e : pv T (j + 1) k = j + 1 := by rw [pv, ite_eq_right hk]
        have hp : (pvar T ⟨j + 1, hj⟩ k).1 = ⟨j + 1, hj⟩ := Fin.ext e
        rw [hp]

theorem pvar_mem (j : Fin (T.length + 1)) (k : Fin n) : pvar T j k ∈ (pathQ S T).vars := by
  rw [CQ.mem_vars]
  refine ⟨(0, (List.finRange n).map (pvar T j)), ?_, List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩⟩
  exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, mem_block_R S _⟩

theorem pvar_pvar (j : Fin (T.length + 1)) (k : Fin n) :
    pvar T (pvar T j k).1 (pvar T j k).2 = pvar T j k := by
  simp only [pvar]
  congr 1
  exact Fin.ext (pv_idem T j k)

theorem mem_vars_pathQ {v : Fin (T.length + 1) × Fin n} (hv : v ∈ (pathQ S T).vars) :
    ∃ j k, pvar T j k = v := by
  obtain ⟨a, ha, hva⟩ := CQ.mem_vars.mp hv
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp ha
  obtain ⟨k, hk⟩ := (vars_block S (pvar T j)).mp ⟨a, hj, hva⟩
  exact ⟨j, k, hk⟩

/-- The path sum of `Q₂`. -/
theorem pathSum (D : DB ℕ Dom) :
    ∑ F : Fin (T.length + 1) × Fin n → Dom,
        (if ∀ w, F w = F (pvar T w.1 w.2) then (pathQ S T).weight D F else 0) =
      ∑ y, G (wt S D) T y := by
  have hw : ∀ F : Fin (T.length + 1) × Fin n → Dom,
      (pathQ S T).weight D F = ∏ j : Fin (T.length + 1), wt S D (F ∘ pvar T j) := by
    intro F
    rw [pathQ, weight_flatMap, Fin.prod_univ_def]
    congr 1
    apply List.map_congr_left
    intro c _
    rw [weight_block]
  rw [← Fintype.sum_equiv (Equiv.curry _ _ _).symm (fun x : Fin (T.length + 1) → Fin n → Dom =>
    if ChainAll T x then 1 * ∏ j, wt S D (x j) else 0) _ (fun x => ?_)]
  · rw [chainSum (wt S D) T (fun _ => 1)]
    simp
  · simp only [Equiv.curry_symm_apply, hw]
    have hc := cons_iff T x
    by_cases h : ChainAll T x
    · have h' : ∀ w : Fin (T.length + 1) × Fin n, Function.uncurry x w =
          Function.uncurry x (pvar T w.1 w.2) := fun w => (hc.mpr h) w.1 w.2
      rw [ite_eq_left h, ite_eq_left h', one_mul]
      congr 1
      funext j
      congr 1
      funext k
      show x j k = x (pvar T j k).1 k
      exact (hc.mpr h) j k
    · have h' : ¬ ∀ w : Fin (T.length + 1) × Fin n, Function.uncurry x w =
          Function.uncurry x (pvar T w.1 w.2) := fun h' => h (hc.mp fun j k => h' (j, k))
      rw [ite_eq_right h, ite_eq_right h']

/-- The sum over the extra atoms. -/
def E (D : DB ℕ Dom) (ℓ : Fin S.length) : ℕ :=
  ∑ z : Fin (S.get ℓ).card → Dom, D (ℓ.1 + 1) (List.ofFn z)

theorem extrasSum (D : DB ℕ Dom) :
    ∑ F : (Σ ℓ : Fin S.length, Fin (S.get ℓ).card) → Dom, (extrasQ S).weight D F =
      ∏ ℓ, E S D ℓ := by
  have hw : ∀ F : (Σ ℓ : Fin S.length, Fin (S.get ℓ).card) → Dom,
      (extrasQ S).weight D F = ∏ ℓ, D (ℓ.1 + 1) (List.ofFn fun i => F ⟨ℓ, i⟩) := by
    intro F
    simp [CQ.weight, extrasQ, List.map_map, Fin.prod_univ_def, List.ofFn_eq_map,
      Function.comp_def]
  simp only [hw, E]
  rw [Finset.prod_univ_sum]
  exact Fintype.sum_equiv (Equiv.piCurry fun _ _ => Dom) _ _ (fun F => rfl)

/-- **`#Q₂(D) = (∑_y G(y)) ∏_ℓ E_ℓ`.** -/
theorem count_Q2 (D : DB ℕ Dom) :
    (Q2 S T).count D = (∑ y, G (wt S D) T y) * ∏ ℓ, E S D ℓ := by
  let σ : W2 S T → W2 S T := fun w => match w with
    | Sum.inl v => Sum.inl (pvar T v.1 v.2)
    | Sum.inr e => Sum.inr e
  have hvars : ∀ w, w ∈ (Q2 S T).vars ↔ (∃ v, w = Sum.inl v ∧ v ∈ (pathQ S T).vars) ∨
      (∃ e, w = Sum.inr e) := by
    intro w
    rw [CQ.mem_vars]
    simp only [Q2, CQ.rename, List.mem_append]
    constructor
    · rintro ⟨a, ha | ha, hw⟩
      · left
        obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
        exact ⟨v, rfl, CQ.mem_vars.mpr ⟨a', ha', hv⟩⟩
      · right
        obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
        exact ⟨v, rfl⟩
    · rintro (⟨v, rfl, hv⟩ | ⟨⟨ℓ, i⟩, rfl⟩)
      · obtain ⟨a', ha', hv'⟩ := CQ.mem_vars.mp hv
        exact ⟨_, Or.inl (List.mem_map.mpr ⟨a', ha', rfl⟩), List.mem_map.mpr ⟨v, hv', rfl⟩⟩
      · refine ⟨_, Or.inr (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨ℓ, List.mem_finRange ℓ, rfl⟩,
          rfl⟩), ?_⟩
        exact List.mem_map.mpr ⟨⟨ℓ, i⟩, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, rfl⟩
  have hσ : ∀ w, σ w ∈ (Q2 S T).vars := by
    intro w
    rw [hvars]
    rcases w with v | e
    · exact Or.inl ⟨_, rfl, pvar_mem S T v.1 v.2⟩
    · exact Or.inr ⟨e, rfl⟩
  have hσv : ∀ w ∈ (Q2 S T).vars, σ w = w := by
    intro w hw
    rcases (hvars w).mp hw with ⟨v, rfl, hv⟩ | ⟨e, rfl⟩
    · obtain ⟨j, k, rfl⟩ := mem_vars_pathQ S T hv
      simp only [σ]
      rw [pvar_pvar]
    · rfl
  rw [CQ.count_eq_sigma (Q2 S T) D σ hσ hσv]
  have hwt : ∀ F : W2 S T → Dom, (Q2 S T).weight D F =
      (pathQ S T).weight D (F ∘ Sum.inl) * (extrasQ S).weight D (F ∘ Sum.inr) := by
    intro F
    rw [Q2, weight_append, weight_rename, weight_rename]
  have hcons : ∀ F : W2 S T → Dom, (∀ w, F w = F (σ w)) ↔
      ∀ v : Fin (T.length + 1) × Fin n, (F ∘ Sum.inl) v = (F ∘ Sum.inl) (pvar T v.1 v.2) := by
    intro F
    constructor
    · intro h v; exact h (Sum.inl v)
    · intro h w
      rcases w with v | e
      · exact h v
      · rfl
  simp only [hwt, hcons]
  rw [← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ Dom).symm
    (fun p => if ∀ v : Fin (T.length + 1) × Fin n, p.1 v = p.1 (pvar T v.1 v.2) then
      (pathQ S T).weight D p.1 * (extrasQ S).weight D p.2 else 0) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ x : Fin (T.length + 1) × Fin n → Dom,
      (∑ y : (Σ ℓ : Fin S.length, Fin (S.get ℓ).card) → Dom,
        if (∀ v : Fin (T.length + 1) × Fin n, x v = x (pvar T v.1 v.2)) then
          (pathQ S T).weight D x * (extrasQ S).weight D y else 0) =
      (if (∀ v : Fin (T.length + 1) × Fin n, x v = x (pvar T v.1 v.2)) then
          (pathQ S T).weight D x else 0) * ∑ y, (extrasQ S).weight D y := by
    intro x
    split_ifs
    · rw [Finset.mul_sum]
    · simp
  refine (Finset.sum_congr rfl fun x _ => hsplit x).trans ?_
  rw [← Finset.sum_mul, pathSum, extrasSum]

end Counting

/-! ### Gibbs' inequality and entropies of coordinates -/

/-- **Gibbs' inequality** (Jensen for `log`): for a probability vector `π` on `s` and weights
`F ≥ 0` positive where `π` is, `∑ π log (F / π) ≤ log ∑ F`. -/
theorem gibbs {α : Type*} (s : Finset α) (π F : α → ℝ) (hπ : ∀ a ∈ s, 0 ≤ π a)
    (hs : ∑ a ∈ s, π a = 1) (hF : ∀ a ∈ s, 0 ≤ F a) (hpos : ∀ a ∈ s, 0 < π a → 0 < F a) :
    ∑ a ∈ s, π a * Real.log (F a / π a) ≤ Real.log (∑ a ∈ s, F a) := by
  have hT : 0 < ∑ a ∈ s, F a := by
    obtain ⟨a, ha, hπa⟩ : ∃ a ∈ s, 0 < π a := by
      by_contra hcon
      push Not at hcon
      have : ∑ a ∈ s, π a ≤ 0 := Finset.sum_nonpos hcon
      linarith
    exact lt_of_lt_of_le (hpos a ha hπa) (Finset.single_le_sum hF ha)
  set T := ∑ a ∈ s, F a with hTdef
  have key : ∀ a ∈ s, π a * Real.log (F a / π a) ≤ π a * Real.log T + (F a / T - π a) := by
    intro a ha
    rcases (hπ a ha).eq_or_lt with h0 | hp
    · rw [← h0]
      simp only [zero_mul, zero_add, sub_zero]
      exact div_nonneg (hF a ha) hT.le
    · have hFa := hpos a ha hp
      have h1 : Real.log (F a / (π a * T)) ≤ F a / (π a * T) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : Real.log (F a / π a) = Real.log (F a / (π a * T)) + Real.log T := by
        rw [← Real.log_mul (by positivity) hT.ne']
        congr 1
        field_simp
      have h3 : π a * (F a / (π a * T) - 1) = F a / T - π a := by
        field_simp
      have h4 := mul_le_mul_of_nonneg_left h1 hp.le
      rw [h2, mul_add]
      linarith
  calc ∑ a ∈ s, π a * Real.log (F a / π a)
      ≤ ∑ a ∈ s, (π a * Real.log T + (F a / T - π a)) := Finset.sum_le_sum key
    _ = Real.log T := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs, Finset.sum_sub_distrib, ← Finset.sum_div,
        div_self hT.ne', hs]
      ring

section Entropy

variable [Fintype Dom] [DecidableEq Dom]

/-- The mass of the `A`-class of `y` under the law `p`. -/
noncomputable def cls (p : (Fin n → Dom) → ℝ) (A : Finset (Fin n)) (y : Fin n → Dom) : ℝ :=
  ∑ y' ∈ univ.filter (fun y' => Agree A y' y), p y'

/-- The Shannon entropy (in nats) of the coordinates `A` of a random tuple with law `p`. -/
noncomputable def ent (p : (Fin n → Dom) → ℝ) (A : Finset (Fin n)) : ℝ :=
  -∑ y, p y * Real.log (cls p A y)

variable {p : (Fin n → Dom) → ℝ}

theorem cls_nonneg (hp : ∀ y, 0 ≤ p y) (A : Finset (Fin n)) (y : Fin n → Dom) :
    0 ≤ cls p A y :=
  Finset.sum_nonneg fun _ _ => hp _

theorem le_cls (hp : ∀ y, 0 ≤ p y) (A : Finset (Fin n)) (y : Fin n → Dom) : p y ≤ cls p A y :=
  Finset.single_le_sum (f := p) (fun _ _ => hp _) (by simp [Agree.refl])

theorem cls_congr {A : Finset (Fin n)} {y y' : Fin n → Dom} (h : Agree A y y') :
    cls p A y = cls p A y' := by
  unfold cls
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun hz => hz.trans h, fun hz => hz.trans h.symm⟩

/-- Averaging over the class of `y` and then over `y` is averaging over `y'`. -/
theorem swap (hp : ∀ y, 0 ≤ p y) (A : Finset (Fin n)) (g : (Fin n → Dom) → ℝ) :
    ∑ y, p y * ∑ y' ∈ univ.filter (fun y' => Agree A y' y), (p y' / cls p A y) * g y' =
      ∑ y', p y' * g y' := by
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y' _
  rcases (hp y').eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have hc : 0 < cls p A y' := lt_of_lt_of_le hpos (le_cls hp A y')
    have e : ∀ y, (if Agree A y' y then p y * (p y' / cls p A y * g y') else 0) =
        (if Agree A y y' then p y else 0) * (p y' * g y' / cls p A y') := by
      intro y
      by_cases h : Agree A y' y
      · rw [ite_eq_left h, ite_eq_left h.symm, cls_congr h.symm]
        ring
      · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
        ring
    rw [Finset.sum_congr rfl (fun y _ => e y), ← Finset.sum_mul, ← Finset.sum_filter]
    change cls p A y' * _ = _
    field_simp

/-- Entropy is monotone in the set of coordinates. -/
theorem ent_mono (hp : ∀ y, 0 ≤ p y) {A B : Finset (Fin n)} (hAB : A ⊆ B) : ent p A ≤ ent p B := by
  unfold ent
  rw [neg_le_neg_iff]
  apply Finset.sum_le_sum
  intro y _
  rcases (hp y).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · apply mul_le_mul_of_nonneg_left _ hpos.le
    apply Real.log_le_log (lt_of_lt_of_le hpos (le_cls hp B y))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      exact hz.mono hAB
    · intro _ _ _; exact hp _

/-- Entropy is at most the logarithm of the size of the support of the projection. -/
theorem ent_le_log_card (hp : ∀ y, 0 ≤ p y) (hs : ∑ y, p y = 1) (A : Finset (Fin n)) :
    ent p A ≤ Real.log (((univ.filter fun y => 0 < p y).image (proj A)).card) := by
  set supp := univ.filter fun y => 0 < p y with hsupp
  let F : (Fin n → Dom) → ℝ := fun y => if 0 < p y then p y / cls p A y else 0
  have hG := gibbs univ p F (fun y _ => hp y) hs
    (fun y _ => by
      simp only [F]
      split_ifs
      · exact div_nonneg (hp y) (cls_nonneg hp A y)
      · exact le_rfl)
    (fun y _ hy => by
      simp only [F, ite_eq_left hy]
      exact div_pos hy (lt_of_lt_of_le hy (le_cls hp A y)))
  have hL : ∑ y, p y * Real.log (F y / p y) = ent p A := by
    unfold ent
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rcases (hp y).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hc := lt_of_lt_of_le hpos (le_cls hp A y)
      simp only [F, ite_eq_left hpos]
      have : p y / cls p A y / p y = (cls p A y)⁻¹ := by field_simp
      rw [this, Real.log_inv]
      ring
  have hR : ∑ y, F y = (supp.image (proj A)).card := by
    have h1 : ∑ y, F y = ∑ y ∈ supp, p y / cls p A y := by
      rw [hsupp, Finset.sum_filter]
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := proj A) (t := supp.image (proj A))
      (fun y hy => mem_image_of_mem _ hy)]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    apply Finset.sum_congr rfl
    intro l hl
    obtain ⟨y0, hy0, rfl⟩ := mem_image.mp hl
    have hc : ∀ y ∈ supp.filter (fun y => proj A y = proj A y0), cls p A y = cls p A y0 :=
      fun y hy => cls_congr (proj_eq_iff.mp (mem_filter.mp hy).2)
    rw [Finset.sum_congr rfl (fun y hy => by rw [hc y hy]), ← Finset.sum_div]
    have hsum : ∑ y ∈ supp.filter (fun y => proj A y = proj A y0), p y = cls p A y0 := by
      unfold cls
      rw [hsupp, Finset.filter_filter, Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : Agree A y y0
      · rw [ite_eq_left h]
        by_cases hpy : 0 < p y
        · rw [ite_eq_left ⟨hpy, proj_eq_iff.mpr h⟩]
        · rw [ite_eq_right (fun h' => hpy h'.1)]
          exact (le_antisymm (not_lt.mp hpy) (hp y)).symm
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (proj_eq_iff.mp h'.2))]
    have hy0' : 0 < p y0 := (mem_filter.mp hy0).2
    rw [hsum, div_self (lt_of_lt_of_le hy0' (le_cls hp A y0)).ne']
  rw [← hL, ← hR]
  exact hG

end Entropy

/-- **The inequality (14)** for the Shannon entropies of the coordinates of every random tuple
with finitely many values: `∑_j H(X_{T_j}) ≤ ∑_ℓ H(X_{S_ℓ})`. -/
def Valid14 (S T : List (Finset (Fin n))) : Prop :=
  ∀ (Dom : Type) [Fintype Dom] [DecidableEq Dom] (p : (Fin n → Dom) → ℝ), (∀ x, 0 ≤ p x) →
    ∑ x, p x = 1 → (T.map (ent p)).sum ≤ (S.map (ent p)).sum

/-! ### The positive direction -/

section Pos

variable [Fintype Dom] [DecidableEq Dom]

theorem G_pos (w : (Fin n → Dom) → ℕ) :
    ∀ (Ts : List (Finset (Fin n))) (y : Fin n → Dom), 0 < w y → 0 < G w Ts y
  | [], _, h => h
  | T₀ :: Ts, y, h => by
    simp only [G]
    apply Nat.mul_pos h
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨y, by simp [Agree.refl], G_pos w Ts y h⟩

/-- The inductive estimate along the path:
`∑ p log G_Ts ≥ (|Ts| + 1) ∑ p log w + |Ts| H(p) - ∑_{T ∈ Ts} H(X_T)`. -/
theorem path_ineq (w : (Fin n → Dom) → ℕ) (p : (Fin n → Dom) → ℝ) (hp : ∀ y, 0 ≤ p y)
    (hpw : ∀ y, 0 < p y → 0 < w y) : ∀ Ts : List (Finset (Fin n)),
    ((Ts.length : ℝ) + 1) * ∑ y, p y * Real.log (w y) +
        Ts.length * (-∑ y, p y * Real.log (p y)) - (Ts.map (ent p)).sum ≤
      ∑ y, p y * Real.log (G w Ts y)
  | [] => by simp [G]
  | T₀ :: Ts => by
    have ih := path_ineq w p hp hpw Ts
    set g : (Fin n → Dom) → ℝ := fun y' =>
      Real.log (G w Ts y') - Real.log (p y') + Real.log (cls p T₀ y') with hg
    have hterm : ∀ y, p y * (Real.log (w y) + ∑ y' ∈ univ.filter (fun y' => Agree T₀ y' y),
        (p y' / cls p T₀ y) * g y') ≤ p y * Real.log (G w (T₀ :: Ts) y) := by
      intro y
      rcases (hp y).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · apply mul_le_mul_of_nonneg_left _ hpos.le
        have hwy := hpw y hpos
        have hc : 0 < cls p T₀ y := lt_of_lt_of_le hpos (le_cls hp T₀ y)
        have hsumpos : (0 : ℝ) < ∑ y' ∈ univ.filter (fun y' => Agree T₀ y' y), (G w Ts y' : ℝ) := by
          have : 0 < ∑ y' ∈ univ.filter (fun y' => Agree T₀ y' y), G w Ts y' :=
            Finset.sum_pos' (fun _ _ => Nat.zero_le _)
              ⟨y, by simp [Agree.refl], G_pos w Ts y hwy⟩
          exact_mod_cast this
        have hG : (G w (T₀ :: Ts) y : ℝ) =
            (w y : ℝ) * ∑ y' ∈ univ.filter (fun y' => Agree T₀ y' y), (G w Ts y' : ℝ) := by
          simp [G]
        rw [hG, Real.log_mul (by exact_mod_cast hwy.ne') hsumpos.ne']
        have hgibbs := gibbs (univ.filter (fun y' => Agree T₀ y' y))
          (fun y' => p y' / cls p T₀ y) (fun y' => (G w Ts y' : ℝ))
          (fun y' _ => div_nonneg (hp y') hc.le)
          (by
            rw [← Finset.sum_div]
            exact div_self hc.ne')
          (fun y' _ => Nat.cast_nonneg _)
          (fun y' _ hy' => by
            have : 0 < p y' := by
              rcases (hp y').eq_or_lt with h0' | h'
              · rw [← h0'] at hy'; simp at hy'
              · exact h'
            exact_mod_cast G_pos w Ts y' (hpw y' this))
        have heq : ∑ y' ∈ univ.filter (fun y' => Agree T₀ y' y), (p y' / cls p T₀ y) * g y' =
            ∑ y' ∈ univ.filter (fun y' => Agree T₀ y' y),
              (p y' / cls p T₀ y) * Real.log ((G w Ts y' : ℝ) / (p y' / cls p T₀ y)) := by
          apply Finset.sum_congr rfl
          intro y' hy'
          have hag : Agree T₀ y' y := (mem_filter.mp hy').2
          rcases (hp y').eq_or_lt with h0' | hpos'
          · rw [← h0']; simp
          · have hG' : (0 : ℝ) < G w Ts y' := by exact_mod_cast G_pos w Ts y' (hpw y' hpos')
            rw [hg]
            simp only
            rw [Real.log_div hG'.ne' (div_pos hpos' hc).ne', Real.log_div hpos'.ne' hc.ne',
              cls_congr hag]
            ring
        linarith
    have hsum := Finset.sum_le_sum (fun y (_ : y ∈ (univ : Finset (Fin n → Dom))) => hterm y)
    have e1 : ∑ y, p y * (Real.log (w y) + ∑ y' ∈ univ.filter (fun y' => Agree T₀ y' y),
        (p y' / cls p T₀ y) * g y') = ∑ y, p y * Real.log (w y) + ∑ y', p y' * g y' := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, swap hp T₀ g]
    have e2 : ∑ y', p y' * g y' = ∑ y, p y * Real.log (G w Ts y) +
        (-∑ y, p y * Real.log (p y)) - ent p T₀ := by
      simp only [hg, ent]
      simp_rw [mul_add, mul_sub]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- `log ∑_y G(y) ≥ q log Z - ∑_j H(X_{T_j})` for the law `p = w / Z`. -/
theorem log_pathSum (w : (Fin n → Dom) → ℕ) (hZ : 0 < ∑ y, w y) (Ts : List (Finset (Fin n))) :
    ((Ts.length : ℝ) + 1) * Real.log (∑ y, (w y : ℝ)) -
        (Ts.map (ent (fun y => (w y : ℝ) / ∑ y, (w y : ℝ)))).sum ≤
      Real.log (∑ y, (G w Ts y : ℝ)) := by
  set Z : ℝ := ∑ y, (w y : ℝ) with hZdef
  have hZr : 0 < Z := by rw [hZdef]; exact_mod_cast hZ
  set p : (Fin n → Dom) → ℝ := fun y => (w y : ℝ) / Z with hpdef
  have hp : ∀ y, 0 ≤ p y := fun y => div_nonneg (Nat.cast_nonneg _) hZr.le
  have hpw : ∀ y, 0 < p y → 0 < w y := by
    intro y hy
    by_contra h
    have : w y = 0 := by omega
    simp [p, this] at hy
  have hs : ∑ y, p y = 1 := by
    rw [hpdef, ← Finset.sum_div, div_self hZr.ne']
  have hpath := path_ineq w p hp hpw Ts
  have hgibbs := gibbs univ p (fun y => (G w Ts y : ℝ)) (fun y _ => hp y) hs
    (fun _ _ => Nat.cast_nonneg _)
    (fun y _ hy => by exact_mod_cast G_pos w Ts y (hpw y hy))
  have e1 : ∑ y, p y * Real.log ((G w Ts y : ℝ) / p y) =
      ∑ y, p y * Real.log (G w Ts y) + (-∑ y, p y * Real.log (p y)) := by
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rcases (hp y).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hG : (0 : ℝ) < G w Ts y := by exact_mod_cast G_pos w Ts y (hpw y hpos)
      rw [Real.log_div hG.ne' hpos.ne']
      ring
  have e2 : ∑ y, p y * Real.log (w y) + (-∑ y, p y * Real.log (p y)) = Real.log Z := by
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    have : ∀ y, p y * Real.log (w y) - p y * Real.log (p y) = p y * Real.log Z := by
      intro y
      rcases (hp y).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have hw : (0 : ℝ) < w y := by exact_mod_cast hpw y hpos
        rw [hpdef]
        simp only
        rw [Real.log_div hw.ne' hZr.ne']
        ring
    rw [Finset.sum_congr rfl (fun y _ => this y), ← Finset.sum_mul, hs, one_mul]
  have hb : (0 : ℝ) ≤ Ts.length := Nat.cast_nonneg _
  nlinarith [hpath, hgibbs, e1, e2]

variable (S T : List (Finset (Fin n)))

theorem E_ge (D : DB ℕ Dom) (ℓ : Fin S.length) (I : Finset (List Dom))
    (hI : ∀ l ∈ I, l.length = (S.get ℓ).card ∧ 1 ≤ D (ℓ.1 + 1) l) : I.card ≤ E S D ℓ := by
  have h1 : I.card ≤ (univ.filter fun z : Fin (S.get ℓ).card → Dom => List.ofFn z ∈ I).card := by
    apply Finset.card_le_card_of_surjOn List.ofFn
    intro l hl
    have hlen := (hI l hl).1
    refine ⟨fun i => l.get (Fin.cast hlen.symm i), ?_, ?_⟩
    · have : List.ofFn (fun i : Fin (S.get ℓ).card => l.get (Fin.cast hlen.symm i)) = l :=
        (List.ofFn_congr hlen l.get).symm.trans (List.ofFn_get l)
      rw [Finset.coe_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [this]
      exact Finset.mem_coe.mp hl
    · exact (List.ofFn_congr hlen l.get).symm.trans (List.ofFn_get l)
  refine le_trans h1 ?_
  rw [Finset.card_filter]
  unfold E
  apply Finset.sum_le_sum
  intro z _
  split_ifs with h
  · exact (hI _ h).2
  · exact Nat.zero_le _

/-- **Proposition 5, positive direction.** If (14) holds for the entropies of all random
tuples, then `#Q₁(D) ≤ #Q₂(D)` on every bag database. -/
theorem prop5_pos_count (hV : Valid14 S T) {Dom : Type} [Fintype Dom] (D : DB ℕ Dom) :
    (Q1 S T).count D ≤ (Q2 S T).count D := by
  classical
  rw [count_Q1, count_Q2]
  set w := wt S D with hw
  rcases Nat.eq_zero_or_pos (∑ x, w x) with hZ | hZ
  · rw [hZ, zero_pow (Nat.succ_ne_zero _)]
    exact Nat.zero_le _
  set Z : ℝ := ∑ y, (w y : ℝ) with hZdef
  have hZr : 0 < Z := by rw [hZdef]; exact_mod_cast hZ
  set p : (Fin n → Dom) → ℝ := fun y => (w y : ℝ) / Z with hpdef
  have hp : ∀ y, 0 ≤ p y := fun y => div_nonneg (Nat.cast_nonneg _) hZr.le
  have hpw : ∀ y, 0 < p y → 0 < w y := by
    intro y hy
    by_contra h
    have : w y = 0 := by omega
    simp [p, this] at hy
  have hs : ∑ y, p y = 1 := by
    rw [hpdef, ← Finset.sum_div, div_self hZr.ne']
  have hpath := log_pathSum w hZ T
  have h14 := hV Dom p hp hs
  -- the extra atoms
  have hsupp : (univ.filter fun y => 0 < p y).Nonempty := by
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hZ.ne'
    refine ⟨y, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hy) hZr
  have hEge : ∀ ℓ : Fin S.length,
      ((univ.filter fun y => 0 < p y).image (proj (S.get ℓ))).card ≤ E S D ℓ := by
    intro ℓ
    apply E_ge
    intro l hl
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hl
    refine ⟨length_proj _ _, ?_⟩
    have hwy : 0 < w y := hpw y (mem_filter.mp hy).2
    rw [hw, wt] at hwy
    have h2 : 0 < ∏ ℓ' : Fin S.length, D (ℓ'.1 + 1) (proj (S.get ℓ') y) :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hwy; exact lt_irrefl _ hwy
    exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mp h2.ne' ℓ (mem_univ _))
  have hcardpos : ∀ ℓ : Fin S.length,
      0 < ((univ.filter fun y => 0 < p y).image (proj (S.get ℓ))).card :=
    fun ℓ => Finset.card_pos.mpr (hsupp.image _)
  have hEpos : ∀ ℓ, 0 < E S D ℓ := fun ℓ => lt_of_lt_of_le (hcardpos ℓ) (hEge ℓ)
  have hentE : ∀ ℓ : Fin S.length, ent p (S.get ℓ) ≤ Real.log (E S D ℓ) := by
    intro ℓ
    refine le_trans (ent_le_log_card hp hs _) ?_
    apply Real.log_le_log (by exact_mod_cast hcardpos ℓ)
    exact_mod_cast hEge ℓ
  have hGpos : 0 < ∑ y, G w T y := by
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hZ.ne'
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y, mem_univ _, G_pos w T y (Nat.pos_of_ne_zero hy)⟩
  have hSsum : ∑ ℓ : Fin S.length, ent p (S.get ℓ) = (S.map (ent p)).sum := by
    rw [← Fin.sum_univ_fun_getElem]
    rfl
  have hSE : ∑ ℓ : Fin S.length, ent p (S.get ℓ) ≤ ∑ ℓ : Fin S.length, Real.log (E S D ℓ) :=
    Finset.sum_le_sum fun ℓ _ => hentE ℓ
  have hpath' : ((T.length : ℝ) + 1) * Real.log Z - (T.map (ent p)).sum ≤
      Real.log (∑ y, (G w T y : ℝ)) := hpath
  have hGr : (0 : ℝ) < ∑ y, (G w T y : ℝ) := by exact_mod_cast hGpos
  have hEr : ∀ ℓ, (0 : ℝ) < E S D ℓ := fun ℓ => by exact_mod_cast hEpos ℓ
  have hPr : (0 : ℝ) < ∏ ℓ, (E S D ℓ : ℝ) := Finset.prod_pos fun ℓ _ => hEr ℓ
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  rw [← hZdef, ← Real.log_le_log_iff (pow_pos hZr _) (mul_pos hGr hPr), Real.log_pow,
    Real.log_mul hGr.ne' hPr.ne', Real.log_prod (fun ℓ _ => (hEr ℓ).ne')]
  push_cast
  linarith

/-- **Proposition 5, positive direction.** -/
theorem prop5_pos (hV : Valid14 S T) : BagContained (Q1 S T) (Q2 S T) :=
  fun _ _ D _ => prop5_pos_count S T hV D

end Pos

/-! ### The negative direction -/

section Neg

variable [Fintype Dom] [DecidableEq Dom] (S T : List (Finset (Fin n)))

/-- The set database of a finite set of tuples `Rs`: `R` is `Rs` and `P_ℓ` is the projection of
`Rs` to `S_ℓ`, all with multiplicity one. -/
def setDB (Rs : Finset (Fin n → Dom)) : DB ℕ Dom := fun r l =>
  if r = 0 then (if l ∈ Rs.image (fun y => (List.finRange n).map y) then 1 else 0)
  else if h : r - 1 < S.length then
    (if l ∈ Rs.image (proj (S.get ⟨r - 1, h⟩)) then 1 else 0)
  else 0

variable (Rs : Finset (Fin n → Dom))

theorem setDB_isSet : (setDB S Rs).IsSet := by
  intro r l
  unfold setDB
  split_ifs <;> simp

theorem setDB_finite : (setDB S Rs).Finite := by
  refine ⟨Rs.image (fun y => (0, (List.finRange n).map y)) ∪
    (univ : Finset (Fin S.length)).biUnion (fun ℓ => Rs.image (fun y => (ℓ.1 + 1, proj (S.get ℓ) y))),
    ?_⟩
  intro r l h
  unfold setDB at h
  by_cases h0 : r = 0
  · rw [ite_eq_left h0] at h
    by_cases h1 : l ∈ Rs.image (fun y => (List.finRange n).map y)
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h1
      subst h0
      exact mem_union_left _ (mem_image.mpr ⟨y, hy, rfl⟩)
    · rw [ite_eq_right h1] at h; exact absurd rfl h
  · rw [ite_eq_right h0] at h
    by_cases h1 : r - 1 < S.length
    · rw [dite_eq_left h1] at h
      by_cases h2 : l ∈ Rs.image (proj (S.get ⟨r - 1, h1⟩))
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp h2
        apply mem_union_right
        rw [mem_biUnion]
        refine ⟨⟨r - 1, h1⟩, mem_univ _, mem_image.mpr ⟨y, hy, ?_⟩⟩
        simp only [Prod.mk.injEq, and_true]
        omega
      · rw [ite_eq_right h2] at h; exact absurd rfl h
    · rw [dite_eq_right h1] at h; exact absurd rfl h

theorem wt_setDB (y : Fin n → Dom) : wt S (setDB S Rs) y = if y ∈ Rs then 1 else 0 := by
  unfold wt
  by_cases hy : y ∈ Rs
  · rw [ite_eq_left hy]
    have h0 : setDB S Rs 0 ((List.finRange n).map y) = 1 := by
      simp only [setDB, ite_true]
      rw [ite_eq_left (mem_image_of_mem _ hy)]
    have h1 : ∀ ℓ : Fin S.length, setDB S Rs (ℓ.1 + 1) (proj (S.get ℓ) y) = 1 := by
      intro ℓ
      have hℓ : ℓ.1 + 1 - 1 < S.length := by simp
      simp only [setDB, Nat.add_one_ne_zero, ite_false]
      rw [dite_eq_left hℓ]
      have e : (⟨ℓ.1 + 1 - 1, hℓ⟩ : Fin S.length) = ℓ := Fin.ext (by simp)
      rw [e, ite_eq_left (mem_image_of_mem _ hy)]
    rw [h0, Finset.prod_congr rfl (fun ℓ _ => h1 ℓ)]
    simp
  · rw [ite_eq_right hy]
    have h0 : setDB S Rs 0 ((List.finRange n).map y) = 0 := by
      simp only [setDB, ite_true]
      apply ite_eq_right
      intro hm
      obtain ⟨y', hy', he⟩ := mem_image.mp hm
      exact hy (finRange_map_injective he ▸ hy')
    rw [h0, zero_mul]

theorem E_setDB (ℓ : Fin S.length) :
    E S (setDB S Rs) ℓ = (Rs.image (proj (S.get ℓ))).card := by
  have hD : ∀ l, setDB S Rs (ℓ.1 + 1) l = if l ∈ Rs.image (proj (S.get ℓ)) then 1 else 0 := by
    intro l
    have hℓ : ℓ.1 + 1 - 1 < S.length := by simp
    simp only [setDB, Nat.add_one_ne_zero, ite_false]
    rw [dite_eq_left hℓ]
    have e : (⟨ℓ.1 + 1 - 1, hℓ⟩ : Fin S.length) = ℓ := Fin.ext (by simp)
    rw [e]
  unfold E
  simp only [hD]
  rw [← Finset.card_filter]
  apply le_antisymm
  · apply Finset.card_le_card_of_injOn List.ofFn
    · intro z hz
      exact (mem_filter.mp (Finset.mem_coe.mp hz)).2
    · intro a _ b _ h
      exact List.ofFn_injective h
  · apply Finset.card_le_card_of_surjOn List.ofFn
    intro l hl
    obtain ⟨y, -, rfl⟩ := mem_image.mp (Finset.mem_coe.mp hl)
    have hlen : (proj (S.get ℓ) y).length = (S.get ℓ).card := length_proj _ _
    refine ⟨fun i => (proj (S.get ℓ) y).get (Fin.cast hlen.symm i), ?_, ?_⟩
    · have : List.ofFn (fun i : Fin (S.get ℓ).card => (proj (S.get ℓ) y).get (Fin.cast hlen.symm i)) =
          proj (S.get ℓ) y :=
        (List.ofFn_congr hlen _).symm.trans (List.ofFn_get _)
      rw [Finset.coe_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [this]
      exact Finset.mem_coe.mp hl
    · exact (List.ofFn_congr hlen _).symm.trans (List.ofFn_get _)

/-- Path weights for a set of tuples with uniform fibres. -/
theorem G_setDB (Ts : List (Finset (Fin n)))
    (hfib : ∀ A ∈ Ts, ∀ y ∈ Rs,
      (Rs.filter fun y' => Agree A y' y).card * (Rs.image (proj A)).card = Rs.card)
    (y : Fin n → Dom) :
    G (wt S (setDB S Rs)) Ts y = (if y ∈ Rs then 1 else 0) *
      (Ts.map fun A => Rs.card / (Rs.image (proj A)).card).prod := by
  induction Ts generalizing y with
  | nil => simp [G, wt_setDB]
  | cons T₀ Ts ih =>
    have ih' := ih (fun A hA => hfib A (List.mem_cons_of_mem _ hA))
    simp only [G, wt_setDB, ih', List.map_cons, List.prod_cons]
    rw [← Finset.sum_mul]
    have hsum : ∑ y' ∈ univ.filter (fun y' => Agree T₀ y' y), (if y' ∈ Rs then 1 else 0) =
        (Rs.filter fun y' => Agree T₀ y' y).card := by
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
      congr 1
      ext z
      simp only [mem_filter, mem_univ, true_and]
      tauto
    rw [hsum]
    by_cases hy : y ∈ Rs
    · rw [ite_eq_left hy]
      have hf := hfib T₀ List.mem_cons_self y hy
      have hpos : 0 < (Rs.image (proj T₀)).card := Finset.card_pos.mpr ⟨_, mem_image_of_mem _ hy⟩
      have : (Rs.filter fun y' => Agree T₀ y' y).card = Rs.card / (Rs.image (proj T₀)).card := by
        rw [← hf, Nat.mul_div_cancel _ hpos]
      rw [this]
    · rw [ite_eq_right hy]
      ring

/-- **Proposition 5, negative direction.** If the projections of a nonempty finite set of
tuples `Rs` to the sets `T_j` have uniform fibres and `∏_ℓ |Rs_{S_ℓ}| < ∏_j |Rs_{T_j}|` (the
product form of a violation of (14) by the uniform distribution on `Rs`), then the set database
of `Rs` has `#Q₂ < #Q₁`. -/
theorem prop5_neg_count (hR : Rs.Nonempty)
    (hfib : ∀ A ∈ T, ∀ y ∈ Rs,
      (Rs.filter fun y' => Agree A y' y).card * (Rs.image (proj A)).card = Rs.card)
    (hlt : (S.map fun A => (Rs.image (proj A)).card).prod <
      (T.map fun A => (Rs.image (proj A)).card).prod) :
    (Q2 S T).count (setDB S Rs) < (Q1 S T).count (setDB S Rs) := by
  rw [count_Q1, count_Q2]
  simp only [wt_setDB, G_setDB S Rs T hfib, Finset.sum_boole, E_setDB]
  rw [← Finset.sum_mul, Finset.sum_boole]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
  have hSprod : ∏ ℓ : Fin S.length, (Rs.image (proj (S.get ℓ))).card =
      (S.map fun A => (Rs.image (proj A)).card).prod := by
    rw [← Fin.prod_univ_fun_getElem]
    rfl
  rw [hSprod]
  set PT := (T.map fun A => (Rs.image (proj A)).card).prod with hPT
  set PS := (S.map fun A => (Rs.image (proj A)).card).prod with hPS
  have hcard : 0 < Rs.card := Finset.card_pos.mpr hR
  have hPTpos : 0 < PT := lt_of_le_of_lt (Nat.zero_le _) hlt
  have hfT : (T.map fun A => Rs.card / (Rs.image (proj A)).card).prod * PT = Rs.card ^ T.length := by
    rw [hPT, ← List.prod_map_mul]
    have : ∀ A ∈ T, Rs.card / (Rs.image (proj A)).card * (Rs.image (proj A)).card = Rs.card := by
      intro A hA
      obtain ⟨y, hy⟩ := hR
      have hf := hfib A hA y hy
      have hpos : 0 < (Rs.image (proj A)).card := Finset.card_pos.mpr ⟨_, mem_image_of_mem _ hy⟩
      rw [← hf, Nat.mul_div_cancel _ hpos]
    rw [List.map_congr_left this, List.map_const', List.prod_replicate]
  apply Nat.lt_of_mul_lt_mul_right (a := PT)
  calc Rs.card * (T.map fun A => Rs.card / (Rs.image (proj A)).card).prod * PS * PT
      = Rs.card ^ (T.length + 1) * PS := by
        rw [mul_assoc, mul_comm PS, ← mul_assoc, mul_assoc (Rs.card), hfT, pow_succ]
        ring
    _ < Rs.card ^ (T.length + 1) * PT := Nat.mul_lt_mul_of_pos_left hlt (pow_pos hcard _)

/-- **Proposition 5, negative direction**: containment fails on a finite set database. -/
theorem prop5_neg (hR : Rs.Nonempty)
    (hfib : ∀ A ∈ T, ∀ y ∈ Rs,
      (Rs.filter fun y' => Agree A y' y).card * (Rs.image (proj A)).card = Rs.card)
    (hlt : (S.map fun A => (Rs.image (proj A)).card).prod <
      (T.map fun A => (Rs.image (proj A)).card).prod) :
    ¬ SetContained (Q1 S T) (Q2 S T) := by
  intro h
  have := h Dom (setDB S Rs) (setDB_finite S Rs) (setDB_isSet S Rs)
  exact absurd this (not_le.mpr (prop5_neg_count S T Rs hR hfib hlt))

end Neg

end Prop5

end CQC
