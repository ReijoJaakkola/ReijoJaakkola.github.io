import OpenProblems.PBML.Graded
import OpenProblems.PBML.Marginal
import OpenProblems.PBML.Polar

/-!
# Normal form of graded diamonds and counting by cells

Manuscript 003 (`Polyadic-Boolean-Modal-Logics`), proof of Theorem `mod:th:count`, §"Partition
into products": "Normalize every graded modality to a sign of one relation, a source position in
its native order, and a unary argument test at every other position."

* `gsubs φ` lists the subformulas of a graded formula; a *Boolean type* (`GType φ`) assigns truth
  values to them, and `GConsistent` requires the Boolean truth tables.
* A word `ws` over `p, s, ¬` acts on a relation `R` as a permutation `wperm ws` of the positions
  and a sign `wneg ws` (`mem_termSem`): `b ∈ ⟦ws R⟧` iff `(b ∘ wperm ws ∈ R) ↔ wneg ws = false`.
  The graded diamond `⟨≥ h ws R⟩(ψ₀, …, ψ_m)` therefore counts the tuples `c` of `R` (or of its
  complement) whose source position `wperm⁻¹ 0` carries the current element and whose position
  `wperm⁻¹ (j + 1)` satisfies `ψⱼ`.
* `count_cells`: if the elements are distributed into finitely many parts, each part with a
  type that decides the arguments, then the count is the sum, over the *cells* (products of parts)
  that match the arguments, of the number of tuples of the right sign in the cell with the current
  element at the source position.
-/

universe u v

namespace OpenProblems

open Dissertation

namespace PBML

open PML (Sig Model swapLast)

namespace CountUp

variable {σ : Sig}

/-! ### Subformulas and Boolean types -/

/-- The subformulas of a graded formula, as a list. -/
def gsubs : GFml σ → List (GFml σ)
  | .prop P => [.prop P]
  | .neg φ => .neg φ :: gsubs φ
  | .conj φ ψ => .conj φ ψ :: (gsubs φ ++ gsubs ψ)
  | .gdia h R ws args => .gdia h R ws args :: (List.finRange _).flatMap fun j => gsubs (args j)

theorem self_mem_gsubs (φ : GFml σ) : φ ∈ gsubs φ := by
  cases φ <;> simp [gsubs]

theorem gsubs_trans (φ : GFml σ) : ∀ {ψ : GFml σ}, ψ ∈ gsubs φ → ∀ χ ∈ gsubs ψ, χ ∈ gsubs φ := by
  induction φ with
  | prop P =>
    intro ψ h χ hχ
    simp only [gsubs, List.mem_singleton] at h
    subst h
    exact hχ
  | neg φ ih =>
    intro ψ h χ hχ
    simp only [gsubs, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · simpa [gsubs] using hχ
    · exact Or.inr (ih h χ hχ)
  | conj φ ψ' ih1 ih2 =>
    intro ψ h χ hχ
    simp only [gsubs, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | h | h
    · simpa [gsubs] using hχ
    · exact Or.inr (Or.inl (ih1 h χ hχ))
    · exact Or.inr (Or.inr (ih2 h χ hχ))
  | gdia h R ws args ih =>
    intro ψ hψ χ hχ
    simp only [gsubs, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at hψ ⊢
    rcases hψ with rfl | ⟨j, hψ⟩
    · simpa [gsubs] using hχ
    · exact Or.inr ⟨j, ih j hψ χ hχ⟩

theorem mem_gsubs_neg {φ χ : GFml σ} (h : .neg χ ∈ gsubs φ) : χ ∈ gsubs φ :=
  gsubs_trans φ h χ (by simp [gsubs, self_mem_gsubs])

theorem mem_gsubs_conj_left {φ χ χ' : GFml σ} (h : .conj χ χ' ∈ gsubs φ) : χ ∈ gsubs φ :=
  gsubs_trans φ h χ (by simp [gsubs, self_mem_gsubs])

theorem mem_gsubs_conj_right {φ χ χ' : GFml σ} (h : .conj χ χ' ∈ gsubs φ) : χ' ∈ gsubs φ :=
  gsubs_trans φ h χ' (by simp [gsubs, self_mem_gsubs])

theorem mem_gsubs_arg {φ : GFml σ} {h : ℕ} {R : σ.Sym} {ws : List PML.Op}
    {args : Fin (σ.nargs R + 1) → GFml σ} (hm : .gdia h R ws args ∈ gsubs φ)
    (j : Fin (σ.nargs R + 1)) : args j ∈ gsubs φ := by
  refine gsubs_trans φ hm (args j) ?_
  simp only [gsubs, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and]
  exact Or.inr ⟨j, self_mem_gsubs _⟩

theorem length_gsubs_le (φ : GFml σ) : (gsubs φ).length ≤ φ.size := by
  induction φ with
  | prop P => simp [gsubs, GFml.size]
  | neg φ ih => simp only [gsubs, GFml.size, List.length_cons]; omega
  | conj φ ψ ih1 ih2 =>
    simp only [gsubs, GFml.size, List.length_cons, List.length_append]; omega
  | gdia h R ws args ih =>
    simp only [gsubs, GFml.size, List.length_cons, List.length_flatMap]
    have h1 : ((List.finRange _).map fun j => (gsubs (args j)).length).sum ≤
        ∑ j, (args j).size := by
      rw [← Fin.sum_univ_def]
      exact Finset.sum_le_sum fun j _ => ih j
    omega

section Types

variable (φ : GFml σ)

/-- The number of listed subformulas. -/
abbrev gnL : ℕ := (gsubs φ).length

/-- Boolean types: truth values of the listed subformulas. -/
abbrev GType := Fin (gnL φ) → Prop

/-- A listed subformula is true in a Boolean type. -/
def holds (τ : GType φ) (ψ : GFml σ) : Prop := ∃ i, (gsubs φ).get i = ψ ∧ τ i

/-- A Boolean type satisfies the Boolean truth tables. -/
structure GConsistent (τ : GType φ) : Prop where
  eq : ∀ i j, (gsubs φ).get i = (gsubs φ).get j → (τ i ↔ τ j)
  neg : ∀ i j, (gsubs φ).get i = .neg ((gsubs φ).get j) → (τ i ↔ ¬ τ j)
  conj : ∀ i j k, (gsubs φ).get i = .conj ((gsubs φ).get j) ((gsubs φ).get k) →
    (τ i ↔ τ j ∧ τ k)

/-- The type of an element of a model. -/
def gtp {W : Type u} (M : Model σ W) (x : W) : GType φ := fun i => ((gsubs φ).get i).Sat M x

variable {φ}

theorem holds_iff {τ : GType φ} (hc : GConsistent φ τ) {i : Fin (gnL φ)} {ψ : GFml σ}
    (hi : (gsubs φ).get i = ψ) : holds φ τ ψ ↔ τ i := by
  constructor
  · rintro ⟨j, hj, hτ⟩
    exact (hc.eq j i (hj.trans hi.symm)).1 hτ
  · exact fun h => ⟨i, hi, h⟩

theorem holds_neg {τ : GType φ} (hc : GConsistent φ τ) {ψ : GFml σ} (h : GFml.neg ψ ∈ gsubs φ) :
    holds φ τ (.neg ψ) ↔ ¬ holds φ τ ψ := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 h
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 (mem_gsubs_neg h)
  rw [holds_iff hc hi, holds_iff hc hj]
  exact hc.neg i j (hi.trans (by rw [hj]))

theorem holds_conj {τ : GType φ} (hc : GConsistent φ τ) {ψ χ : GFml σ}
    (h : GFml.conj ψ χ ∈ gsubs φ) : holds φ τ (.conj ψ χ) ↔ holds φ τ ψ ∧ holds φ τ χ := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 h
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 (mem_gsubs_conj_left h)
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 (mem_gsubs_conj_right h)
  rw [holds_iff hc hi, holds_iff hc hj, holds_iff hc hk]
  exact hc.conj i j k (hi.trans (by rw [hj, hk]))

theorem consistent_gtp {W : Type u} (M : Model σ W) (x : W) : GConsistent φ (gtp φ M x) where
  eq i j h := by simp only [gtp, h]
  neg i j h := by simp only [gtp, h, GFml.Sat]
  conj i j k h := by simp only [gtp, h, GFml.Sat]

theorem holds_gtp {W : Type u} (M : Model σ W) (x : W) {ψ : GFml σ} (hψ : ψ ∈ gsubs φ) :
    holds φ (gtp φ M x) ψ ↔ ψ.Sat M x := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hψ
  rw [holds_iff (consistent_gtp M x) hi]
  simp only [gtp, hi]

end Types

/-! ### Normal form of words -/

/-- The permutation of the positions performed by a word over `p, s, ¬`. -/
def wperm (m : ℕ) : List PML.Op → Equiv.Perm (Fin (m + 2))
  | [] => 1
  | .p :: ws => finRotate (m + 2) * wperm m ws
  | .s :: ws => swapLast m * wperm m ws
  | .neg :: ws => wperm m ws

/-- The sign of a word: whether it complements the relation. -/
def wneg : List PML.Op → Bool
  | [] => false
  | .p :: ws => wneg ws
  | .s :: ws => wneg ws
  | .neg :: ws => !wneg ws

theorem mem_termSem {W : Type u} (M : Model σ W) (R : σ.Sym) (ws : List PML.Op)
    (b : Fin (σ.nargs R + 2) → W) :
    b ∈ PML.termSem M R ws ↔ (b ∘ wperm (σ.nargs R) ws ∈ M.rel R ↔ wneg ws = false) := by
  induction ws generalizing b with
  | nil => simp [PML.termSem, wperm, wneg]
  | cons o ws ih =>
    cases o with
    | p =>
      simp only [PML.termSem, Set.mem_setOf_eq, wperm, wneg, Equiv.Perm.coe_mul]
      rw [ih]
      rfl
    | s =>
      simp only [PML.termSem, Set.mem_setOf_eq, wperm, wneg, Equiv.Perm.coe_mul]
      rw [ih]
      rfl
    | neg =>
      simp only [PML.termSem, Set.mem_compl_iff, wperm, wneg, ih]
      cases wneg ws <;> simp

/-! ### Finite disjoint unions -/

theorem encard_biUnion_finset {ι α : Type*} (s : Finset ι) (A : ι → Set α)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j)) :
    (⋃ i ∈ s, A i).encard = ∑ i ∈ s, (A i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.encard_union_eq,
      ih fun i hi j hj hij => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij]
    rw [Set.disjoint_iUnion₂_right]
    intro i hi
    exact hd a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
      (fun h => ha (h ▸ hi))

/-- The size of a set is the sum of the sizes of its pieces in a finite partition. -/
theorem encard_eq_sum_fibers {α P : Type*} [Fintype P] (f : α → P) (S : Set α) :
    S.encard = ∑ p : P, (S ∩ {x | f x = p}).encard := by
  have h := encard_biUnion_finset Finset.univ (fun p => S ∩ {x | f x = p})
    (fun i _ j _ hij => by
      rw [Set.disjoint_left]
      rintro x ⟨_, hx⟩ ⟨_, hx'⟩
      exact hij (hx.symm.trans hx'))
  rw [← h]
  congr 1
  ext x
  simp

/-! ### Counting by cells -/

section Cells

variable {φ : GFml σ} {W : Type u} (M : Model σ W) {P : Type v} [Fintype P] (part : W → P)
  (ty : P → GType φ)

/-- The tuples of the cell `Q` with `w` at position `i` and membership `s` in `R`. -/
def cellDeg (R : σ.Sym) (Q : Fin (σ.nargs R + 2) → P) (i : Fin (σ.nargs R + 2)) (s : Bool)
    (w : W) : Set (Fin (σ.nargs R + 2) → W) :=
  {c | part ∘ c = Q ∧ c i = w ∧ (c ∈ M.rel R ↔ s = true)}

/-- The cells matching a graded diamond at a source of part `p`: the source position carries
`p` and every argument position a part whose type satisfies the argument. -/
noncomputable def matching (R : σ.Sym) (ws : List PML.Op)
    (args : Fin (σ.nargs R + 1) → GFml σ) (p : P) : Finset (Fin (σ.nargs R + 2) → P) := by
  classical
  exact Finset.univ.filter fun Q => Q ((wperm (σ.nargs R) ws).symm 0) = p ∧
    ∀ j, holds φ (ty (Q ((wperm (σ.nargs R) ws).symm j.succ))) (args j)

theorem iff_not_wneg (P : Prop) (b : Bool) : (P ↔ b = false) ↔ (P ↔ (!b) = true) := by
  cases b <;> simp

/-- **Counting by cells.** If the types of the parts decide the arguments, then the number of
successor tuples counted by `⟨≥ h ws R⟩(args)` at `w` is the sum over the matching cells of the
number of tuples of the right sign in the cell with `w` at the source position. -/
theorem count_cells (R : σ.Sym) (ws : List PML.Op) (args : Fin (σ.nargs R + 1) → GFml σ) (w : W)
    (hargs : ∀ j x, (args j).Sat M x ↔ holds φ (ty (part x)) (args j)) :
    {b : Fin (σ.nargs R + 2) → W | b ∈ PML.termSem M R ws ∧ b 0 = w ∧
        ∀ j, (args j).Sat M (b j.succ)}.encard =
      ∑ Q ∈ matching ty R ws args (part w),
        (cellDeg M part R Q ((wperm (σ.nargs R) ws).symm 0) (!wneg ws) w).encard := by
  classical
  set π := wperm (σ.nargs R) ws with hπ
  have hinj : Function.Injective (fun b : Fin (σ.nargs R + 2) → W => b ∘ π) := by
    intro b₁ b₂ h
    funext x
    have := congrFun h (π.symm x)
    simpa using this
  rw [← hinj.encard_image, ← encard_biUnion_finset]
  · congr 1
    ext c
    simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_iUnion, cellDeg, matching,
      Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨b, ⟨hb, h0, hl⟩, rfl⟩
      rw [mem_termSem, iff_not_wneg] at hb
      refine ⟨part ∘ (b ∘ π), ⟨?_, fun j => ?_⟩, rfl, ?_, hb⟩
      · simp [hπ, h0]
      · simpa [hπ] using (hargs j (b j.succ)).1 (hl j)
      · simpa using h0
    · rintro ⟨Q, ⟨hQ0, hQ⟩, hcQ, hc0, hcm⟩
      have hb : (c ∘ π.symm) ∘ π = c := by
        funext x
        simp
      refine ⟨c ∘ π.symm, ⟨?_, by simpa using hc0, fun j => ?_⟩, hb⟩
      · rw [mem_termSem, iff_not_wneg, hb]
        exact hcm
      · rw [hargs j]
        have : part ((c ∘ π.symm) j.succ) = Q (π.symm j.succ) := by
          rw [← hcQ]
          rfl
        rw [this]
        exact hQ j
  · intro Q _ Q' _ hQQ'
    rw [Set.disjoint_left]
    rintro c ⟨hc, -⟩ ⟨hc', -⟩
    exact hQQ' (hc.symm.trans hc')

/-- **Truth from counts.** If the types of the parts satisfy the Boolean truth tables, decide the
proposition symbols, and decide every listed graded diamond through the cell counts, then they
are the actual types of the elements. -/
theorem truth_of_counts (hcons : ∀ x, GConsistent φ (ty (part x)))
    (hval : ∀ (P' : ℕ) (x : W), GFml.prop P' ∈ gsubs φ →
      (x ∈ M.val P' ↔ holds φ (ty (part x)) (.prop P')))
    (hdia : ∀ (h : ℕ) (R : σ.Sym) (ws : List PML.Op) (args : Fin (σ.nargs R + 1) → GFml σ),
      GFml.gdia h R ws args ∈ gsubs φ → ∀ x : W,
        (holds φ (ty (part x)) (.gdia h R ws args) ↔ (h : ℕ∞) ≤
          ∑ Q ∈ matching ty R ws args (part x),
            (cellDeg M part R Q ((wperm (σ.nargs R) ws).symm 0) (!wneg ws) x).encard)) :
    ∀ ψ ∈ gsubs φ, ∀ x, ψ.Sat M x ↔ holds φ (ty (part x)) ψ := by
  intro ψ
  induction ψ with
  | prop P' => exact fun hψ x => hval P' x hψ
  | neg ψ ih =>
    intro hψ x
    rw [holds_neg (hcons x) hψ, ← ih (mem_gsubs_neg hψ) x]
    rfl
  | conj ψ χ ih1 ih2 =>
    intro hψ x
    rw [holds_conj (hcons x) hψ, ← ih1 (mem_gsubs_conj_left hψ) x,
      ← ih2 (mem_gsubs_conj_right hψ) x]
    rfl
  | gdia h R ws args ih =>
    intro hψ x
    rw [hdia h R ws args hψ x, ← count_cells M part ty R ws args x
      (fun j y => ih j (mem_gsubs_arg hψ j) y)]
    rfl

end Cells

/-! ### Transport along bijections -/

/-- The image of a model under a bijection of domains. -/
def mapModel {W : Type u} {W' : Type v} (e : W ≃ W') (M : Model σ W) : Model σ W' where
  rel R := {b | e.symm ∘ b ∈ M.rel R}
  val P := {x | e.symm x ∈ M.val P}

theorem mem_termSem_map {W : Type u} {W' : Type v} (e : W ≃ W') (M : Model σ W) (R : σ.Sym)
    (ws : List PML.Op) (b : Fin (σ.nargs R + 2) → W') :
    b ∈ PML.termSem (mapModel e M) R ws ↔ e.symm ∘ b ∈ PML.termSem M R ws := by
  rw [mem_termSem, mem_termSem]
  rfl

theorem sat_map {W : Type u} {W' : Type v} (e : W ≃ W') (M : Model σ W) :
    ∀ (ψ : GFml σ) (x : W), ψ.Sat (mapModel e M) (e x) ↔ ψ.Sat M x := by
  intro ψ
  induction ψ with
  | prop P => intro x; simp [GFml.Sat, mapModel]
  | neg ψ ih => intro x; simp only [GFml.Sat, ih]
  | conj ψ χ ih1 ih2 => intro x; simp only [GFml.Sat, ih1, ih2]
  | gdia h R ws args ih =>
    intro x
    simp only [GFml.Sat]
    have hinj : Function.Injective (fun b : Fin (σ.nargs R + 2) → W => e ∘ b) := by
      intro b₁ b₂ hb
      funext i
      exact e.injective (congrFun hb i)
    rw [← hinj.encard_image]
    have hset : (fun b : Fin (σ.nargs R + 2) → W => e ∘ b) ''
        {b | b ∈ PML.termSem M R ws ∧ b 0 = x ∧ ∀ j, (args j).Sat M (b j.succ)} =
        {b' | b' ∈ PML.termSem (mapModel e M) R ws ∧ b' 0 = e x ∧
          ∀ j, (args j).Sat (mapModel e M) (b' j.succ)} := by
      ext b'
      simp only [Set.mem_image, Set.mem_setOf_eq, mem_termSem_map]
      constructor
      · rintro ⟨b, ⟨hb, h0, hl⟩, rfl⟩
        refine ⟨?_, by simp [h0], fun j => ?_⟩
        · have : e.symm ∘ (e ∘ b) = b := by funext i; simp
          rw [this]
          exact hb
        · simpa [ih j] using hl j
      · rintro ⟨hb, h0, hl⟩
        refine ⟨e.symm ∘ b', ⟨hb, by simp [h0], fun j => ?_⟩, by funext i; simp⟩
        have := (ih j (e.symm (b' j.succ))).1 (by simpa using hl j)
        simpa using this
    rw [hset]

/-- Graded satisfiability does not depend on the universe of the domain. -/
theorem gsat_ulift {W : Type} [Nonempty W] (M : Model σ W) (ψ : GFml σ) (x : W)
    (h : ψ.Sat M x) : GSatisfiable.{u} ψ :=
  ⟨ULift.{u} W, inferInstance, mapModel Equiv.ulift.symm M, Equiv.ulift.symm x,
    (sat_map Equiv.ulift.symm M ψ x).2 h⟩

/-! ### Sizes -/

theorem gsize_le_of_mem (φ : GFml σ) : ∀ {ψ : GFml σ}, ψ ∈ gsubs φ → ψ.size ≤ φ.size := by
  induction φ with
  | prop P =>
    intro ψ h
    simp only [gsubs, List.mem_singleton] at h
    subst h
    exact le_rfl
  | neg φ ih =>
    intro ψ h
    simp only [gsubs, List.mem_cons] at h
    rcases h with rfl | h
    · exact le_rfl
    · have := ih h
      simp only [GFml.size]; omega
  | conj φ ψ' ih1 ih2 =>
    intro ψ h
    simp only [gsubs, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact le_rfl
    · have := ih1 h
      simp only [GFml.size]; omega
    · have := ih2 h
      simp only [GFml.size]; omega
  | gdia h R ws args ih =>
    intro ψ hψ
    simp only [gsubs, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at hψ
    rcases hψ with rfl | ⟨j, hψ⟩
    · exact le_rfl
    · refine (ih j hψ).trans ?_
      simp only [GFml.size]
      have := Finset.single_le_sum (f := fun j => (args j).size) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
      omega

theorem one_le_gsize (ψ : GFml σ) : 1 ≤ ψ.size := by
  cases ψ <;> simp only [GFml.size] <;> omega

/-- The arity of a relation used in `φ` is at most `|φ|`. -/
theorem arity_le_size {φ : GFml σ} {h : ℕ} {R : σ.Sym} {ws : List PML.Op}
    {args : Fin (σ.nargs R + 1) → GFml σ} (hm : GFml.gdia h R ws args ∈ gsubs φ) :
    σ.nargs R + 2 ≤ φ.size := by
  refine le_trans ?_ (gsize_le_of_mem φ hm)
  simp only [GFml.size]
  have : ∑ j, (1 : ℕ) ≤ ∑ j, (args j).size := Finset.sum_le_sum fun j _ => one_le_gsize _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
  omega

/-- A threshold used in `φ` is below `2 ^ |φ|`. -/
theorem thr_lt {φ : GFml σ} {h : ℕ} {R : σ.Sym} {ws : List PML.Op}
    {args : Fin (σ.nargs R + 1) → GFml σ} (hm : GFml.gdia h R ws args ∈ gsubs φ) :
    h < 2 ^ φ.size := by
  have h1 := gsize_le_of_mem φ hm
  simp only [GFml.size] at h1
  calc h < 2 ^ Nat.size h := Nat.lt_size_self h
    _ ≤ 2 ^ φ.size := Nat.pow_le_pow_right (by norm_num) (by omega)

end CountUp

end PBML

end OpenProblems