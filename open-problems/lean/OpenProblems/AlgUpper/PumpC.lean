import OpenProblems.AlgUpper.PumpB

/-!
# 001, upper bound: the node of a final state

Lemma `alg:quant:pump`, paragraphs "Choosing vertices to copy", "Filling the tail" and "Completion
and bounds", and Subsection `alg:quant:cert`: from a final state of the pump we read off one node
of a certificate.

* The core is the union `H` of the small classes, with its full diagram.
* The tail classes are the large realized keys (`Lk`).
* The tail records are the marked tail vertices `X` (individual records) and, for a finite set
  `Sel` of unmarked tail vertices, copies of infinite multiplicity; a copy may exchange two core
  vertices of the same key (`perm`), which realizes the unbounded coordinates of the core that
  Test 1 provides at another member of the class (paragraph "Choosing vertices to copy").
* The slot counts of a record are the numbers of its neighbours of each fixed type in each tail
  class; the edge diagram lists the edges between marked vertices in small edge classes.

The data that are chosen (the sets and the selections) are collected in `Pre`; the node is
`Pre.node`.
-/

noncomputable section

open Classical

namespace OpenProblems

namespace AlgUpper

section Large

variable (S : Sys) {A : Type} (M : ℕ → List A → Prop)

/-- The large realized keys: the tail classes. -/
def Lk (u : A → ℕ) (t : ℕ) : Finset (Key S) :=
  Finset.univ.filter (fun κ => (∃ a, key S M u a = κ) ∧ ¬ cs S M u κ ≤ t)

/-- The tail class with index `q`. -/
def kc (u : A → ℕ) (t : ℕ) (q : Fin (Lk S M u t).card) : Key S :=
  ((Lk S M u t).equivFin.symm q).1

/-- The index of a tail class. -/
def kidx (u : A → ℕ) (t : ℕ) (κ : Key S) (h : κ ∈ Lk S M u t) : Fin (Lk S M u t).card :=
  (Lk S M u t).equivFin ⟨κ, h⟩

end Large

variable {S : Sys} {A : Type} {M : ℕ → List A → Prop}

theorem mem_Lk {u : A → ℕ} {t : ℕ} {κ : Key S} :
    κ ∈ Lk S M u t ↔ (∃ a, key S M u a = κ) ∧ ¬ cs S M u κ ≤ t := by
  simp [Lk]

theorem key_mem_Lk {u : A → ℕ} {t : ℕ} {a : A} (h : ¬ cs S M u (key S M u a) ≤ t) :
    key S M u a ∈ Lk S M u t :=
  mem_Lk.mpr ⟨⟨a, rfl⟩, h⟩

theorem kc_mem {u : A → ℕ} {t : ℕ} (q : Fin (Lk S M u t).card) : kc S M u t q ∈ Lk S M u t :=
  ((Lk S M u t).equivFin.symm q).2

@[simp] theorem kc_kidx {u : A → ℕ} {t : ℕ} (κ : Key S) (h : κ ∈ Lk S M u t) :
    kc S M u t (kidx S M u t κ h) = κ := by
  simp [kc, kidx]

@[simp] theorem kidx_kc {u : A → ℕ} {t : ℕ} (q : Fin (Lk S M u t).card) (h) :
    kidx S M u t (kc S M u t q) h = q := by
  simp [kc, kidx]

theorem kc_inj {u : A → ℕ} {t : ℕ} : Function.Injective (kc S M u t) := fun q r h =>
  (Lk S M u t).equivFin.symm.injective (Subtype.ext h)

theorem kidx_eq_iff {u : A → ℕ} {t : ℕ} (κ : Key S) (h : κ ∈ Lk S M u t)
    (q : Fin (Lk S M u t).card) : kidx S M u t κ h = q ↔ κ = kc S M u t q := by
  constructor
  · rintro rfl
    simp
  · rintro rfl
    simp

/-- The cut of a class index: the class is realized by a large vertex. -/
theorem exists_of_kc {u : A → ℕ} {t : ℕ} (q : Fin (Lk S M u t).card) :
    ∃ a, key S M u a = kc S M u t q ∧ ¬ cs S M u (key S M u a) ≤ t := by
  obtain ⟨⟨a, ha⟩, hl⟩ := mem_Lk.mp (kc_mem (M := M) (u := u) q)
  exact ⟨a, ha, by rw [ha]; exact hl⟩

/-- The finite choices made from a final state: the core `H`, the marked set `X`, the selected
unmarked vertices `Sel` (a representative of every tail class, a witness of every large edge class
with a fixed type, and the vertices provided by Test 1), the destinations and the default types. -/
structure Pre (S : Sys) (A : Type) (M : ℕ → List A → Prop) (u : A → ℕ) (t : ℕ) where
  H : Finset A
  X : Finset A
  Sel : Finset A
  memH : ∀ a, a ∈ H ↔ cs S M u (key S M u a) ≤ t
  memX : ∀ a, a ∈ X ↔ a ∈ Xs S M u t
  selO : ∀ a ∈ Sel, a ∈ Os S M u t
  rep : ∀ κ ∈ Lk S M u t, ∃ a ∈ Sel, key S M u a = κ
  wit : ∀ κ ∈ Lk S M u t, ∀ τ κ', τ ∈ κ.2.2 → ¬ EC S M u κ τ κ' ≤ t →
    ∃ a ∈ Sel, ∃ b, key S M u a = κ ∧ key S M u b = κ' ∧ tpOf S M a b = τ
  t1 : ∀ h ∈ H, ∀ τ, τ ∉ mask S M u h →
    ∃ h0 ∈ H, ∃ a ∈ Sel, key S M u h0 = key S M u h ∧ tpOf S M h0 a = τ
  dest : Key S → Ty S → Key S
  dest_ok : ∀ κ ∈ Lk S M u t, ∀ τ, τ ∉ κ.2.2 → dest κ τ ∈ Lk S M u t ∧
    compatK S κ τ (dest κ τ) ∧
      (τ.rev ∉ (dest κ τ).2.2 ∨ ((t ^ 8 : ℕ) : ℕ∞) ≤ EC S M u κ τ (dest κ τ))
  dflt : Key S → Key S → Ty S
  dflt_ok : ∀ κ ∈ Lk S M u t, ∀ κ' ∈ Lk S M u t,
    compatK S κ (dflt κ κ') κ' ∧ dflt κ κ' ∉ κ.2.2 ∧ (dflt κ κ').rev ∉ κ'.2.2

namespace Pre

variable {u : A → ℕ} {t : ℕ} (P : Pre S A M u t)

/-! ### The core -/

/-- The number of core vertices. -/
def nH : ℕ := P.H.card

/-- The core vertex with index `i`. -/
def hv (i : Fin P.nH) : A := (P.H.equivFin.symm i).1

theorem hv_mem (i : Fin P.nH) : P.hv i ∈ P.H := (P.H.equivFin.symm i).2

theorem hv_small (i : Fin P.nH) : cs S M u (key S M u (P.hv i)) ≤ t :=
  (P.memH _).mp (P.hv_mem i)

theorem hv_inj : Function.Injective P.hv := fun i j h =>
  P.H.equivFin.symm.injective (Subtype.ext h)

theorem exists_hv {a : A} (ha : a ∈ P.H) : ∃ i, P.hv i = a :=
  ⟨P.H.equivFin ⟨a, ha⟩, by simp [hv]⟩

/-! ### The records -/

/-- The exchanges of two core vertices with the same key (and the identity, `none`). -/
def V : Finset (Option (Fin P.nH × Fin P.nH)) :=
  insert none ((Finset.univ.filter (fun ij : Fin P.nH × Fin P.nH =>
    key S M u (P.hv ij.1) = key S M u (P.hv ij.2))).image some)

/-- The permutation of the core given by an element of `V`. -/
def perm {n : ℕ} : Option (Fin n × Fin n) → Equiv.Perm (Fin n)
  | none => 1
  | some ij => Equiv.swap ij.1 ij.2

/-- The record descriptors: individual records `(a, false, none)` for `a ∈ X`, and copies
`(a, true, v)` of infinite multiplicity for `a ∈ Sel` and `v ∈ V`. -/
def R : Finset (A × Bool × Option (Fin P.nH × Fin P.nH)) :=
  P.X ×ˢ ({false} ×ˢ {none}) ∪ P.Sel ×ˢ ({true} ×ˢ P.V)

/-- The number of records. -/
def nR : ℕ := P.R.card

/-- The record with index `ρ`. -/
def rd (ρ : Fin P.nR) : A × Bool × Option (Fin P.nH × Fin P.nH) := (P.R.equivFin.symm ρ).1

/-- The vertex of a record. -/
def rv (ρ : Fin P.nR) : A := (P.rd ρ).1

/-- Whether a record has infinite multiplicity. -/
def ri (ρ : Fin P.nR) : Bool := (P.rd ρ).2.1

/-- The exchange of a record. -/
def rvar (ρ : Fin P.nR) : Option (Fin P.nH × Fin P.nH) := (P.rd ρ).2.2

theorem rd_mem (ρ : Fin P.nR) : P.rd ρ ∈ P.R := (P.R.equivFin.symm ρ).2

theorem rd_inj : Function.Injective P.rd := fun i j h =>
  P.R.equivFin.symm.injective (Subtype.ext h)

theorem exists_rd {z : A × Bool × Option (Fin P.nH × Fin P.nH)} (hz : z ∈ P.R) :
    ∃ ρ, P.rd ρ = z :=
  ⟨P.R.equivFin ⟨z, hz⟩, by simp [rd]⟩

theorem mem_R {z : A × Bool × Option (Fin P.nH × Fin P.nH)} :
    z ∈ P.R ↔ (z.1 ∈ P.X ∧ z.2.1 = false ∧ z.2.2 = none) ∨
      (z.1 ∈ P.Sel ∧ z.2.1 = true ∧ z.2.2 ∈ P.V) := by
  obtain ⟨a, b, v⟩ := z
  simp only [R, Finset.mem_union, Finset.mem_product, Finset.mem_singleton]

theorem rd_cases (ρ : Fin P.nR) :
    (P.rv ρ ∈ P.X ∧ P.ri ρ = false ∧ P.rvar ρ = none) ∨
      (P.rv ρ ∈ P.Sel ∧ P.ri ρ = true ∧ P.rvar ρ ∈ P.V) :=
  P.mem_R.mp (P.rd_mem ρ)

theorem ind_X {ρ : Fin P.nR} (h : P.ri ρ = false) : P.rv ρ ∈ P.X ∧ P.rvar ρ = none := by
  rcases P.rd_cases ρ with h1 | h1
  · exact ⟨h1.1, h1.2.2⟩
  · rw [h] at h1
    exact absurd h1.2.1 (by simp)

theorem inf_Sel {ρ : Fin P.nR} (h : P.ri ρ = true) : P.rv ρ ∈ P.Sel ∧ P.rvar ρ ∈ P.V := by
  rcases P.rd_cases ρ with h1 | h1
  · rw [h] at h1
    exact absurd h1.2.1 (by simp)
  · exact ⟨h1.1, h1.2.2⟩

theorem rvar_mem (ρ : Fin P.nR) : P.rvar ρ ∈ P.V := by
  rcases P.rd_cases ρ with h1 | h1
  · rw [h1.2.2]
    exact Finset.mem_insert_self _ _
  · exact h1.2.2

theorem ind_inj {ρ ρ' : Fin P.nR} (h : P.ri ρ = false) (h' : P.ri ρ' = false)
    (he : P.rv ρ = P.rv ρ') : ρ = ρ' := by
  apply P.rd_inj
  have e1 := (P.ind_X h).2
  have e2 := (P.ind_X h').2
  change (P.rv ρ, P.ri ρ, P.rvar ρ) = (P.rv ρ', P.ri ρ', P.rvar ρ')
  rw [he, h, h', e1, e2]

theorem exists_ind {a : A} (ha : a ∈ P.X) : ∃ ρ, P.ri ρ = false ∧ P.rv ρ = a := by
  obtain ⟨ρ, hρ⟩ := P.exists_rd (z := (a, false, none)) (P.mem_R.mpr (Or.inl ⟨ha, rfl, rfl⟩))
  exact ⟨ρ, by simp [ri, hρ], by simp [rv, hρ]⟩

theorem exists_inf {a : A} (ha : a ∈ P.Sel) {v : Option (Fin P.nH × Fin P.nH)} (hv : v ∈ P.V) :
    ∃ ρ, P.ri ρ = true ∧ P.rv ρ = a ∧ P.rvar ρ = v := by
  obtain ⟨ρ, hρ⟩ := P.exists_rd (z := (a, true, v)) (P.mem_R.mpr (Or.inr ⟨ha, rfl, hv⟩))
  exact ⟨ρ, by simp [ri, hρ], by simp [rv, hρ], by simp [rvar, hρ]⟩

theorem rv_large (ρ : Fin P.nR) : ¬ cs S M u (key S M u (P.rv ρ)) ≤ t := by
  rcases P.rd_cases ρ with h1 | h1
  · exact ((P.memX _).mp h1.1).1
  · exact (P.selO _ h1.1).1

theorem rv_ne_hv (ρ : Fin P.nR) (i : Fin P.nH) : P.rv ρ ≠ P.hv i := by
  intro h
  exact P.rv_large ρ (h ▸ P.hv_small i)

/-- The class of a record. -/
def rcl (ρ : Fin P.nR) : Fin (Lk S M u t).card :=
  kidx S M u t (key S M u (P.rv ρ)) (key_mem_Lk (P.rv_large ρ))

@[simp] theorem kc_rcl (ρ : Fin P.nR) : kc S M u t (P.rcl ρ) = key S M u (P.rv ρ) := by
  simp [rcl]

theorem perm_key {v : Option (Fin P.nH × Fin P.nH)} (hv : v ∈ P.V) (i : Fin P.nH) :
    key S M u (P.hv (perm v i)) = key S M u (P.hv i) := by
  simp only [V, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at hv
  rcases hv with rfl | ⟨⟨i0, j0⟩, hk, rfl⟩
  · rfl
  · simp only [perm, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]
      exact hk.symm
    · rw [h2]
      exact hk
    · rfl

theorem card_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (Q : Fin n → Prop) :
    {i | Q (π i)}.encard = {i | Q i}.encard := by
  have : {i | Q (π i)} = π.symm '' {i | Q i} := by
    ext i
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro h
      exact ⟨π i, h, by simp⟩
    · rintro ⟨j, hj, rfl⟩
      simpa using hj
  rw [this, π.symm.injective.encard_image]

/-! ### Slots and the edge diagram -/

/-- The slot count of a record: its neighbours of a fixed off-diagonal type in a tail class. -/
def slot (ρ : Fin P.nR) (τ : Ty S) (r : Fin (Lk S M u t).card) : ℕ :=
  if τ ∈ mask S M u (P.rv ρ) ∧ τ.dia = false then
    ({b | key S M u b = kc S M u t r ∧ tpOf S M (P.rv ρ) b = τ}.encard).toNat
  else 0

/-- The condition for an entry of the edge diagram. -/
def EdC (i j : Fin P.nR) : Prop :=
  P.ri i = false ∧ P.ri j = false ∧ P.rv i ≠ P.rv j ∧
    EC S M u (key S M u (P.rv i)) (tpOf S M (P.rv i) (P.rv j)) (key S M u (P.rv j)) ≤ t ∧
    (tpOf S M (P.rv i) (P.rv j) ∈ mask S M u (P.rv i) ∨
      tpOf S M (P.rv j) (P.rv i) ∈ mask S M u (P.rv j))

/-- The edge diagram on the individual records. -/
def ed (i j : Fin P.nR) : Option (Ty S) :=
  if P.EdC i j then some (tpOf S M (P.rv i) (P.rv j)) else none

/-- The destination class of an unbounded type. -/
def destI (q : Fin (Lk S M u t).card) (τ : Ty S) : Fin (Lk S M u t).card :=
  if h : τ ∈ (kc S M u t q).2.2 then q
  else kidx S M u t (P.dest (kc S M u t q) τ) (P.dest_ok _ (kc_mem q) τ h).1

/-- **The node** read off from the final state. -/
@[reducible] def node : Node S where
  nH := P.nH
  nC := (Lk S M u t).card
  nR := P.nR
  nul := fun p => decide (M p.1 [])
  hd := fun i j => tpOf S M (P.hv i) (P.hv j)
  cut := fun q => (kc S M u t q).1
  csupp := fun q => (kc S M u t q).2.1
  cmask := fun q => (kc S M u t q).2.2
  rcl := P.rcl
  rinf := P.ri
  rpat := fun ρ i => tpOf S M (P.rv ρ) (P.hv (perm (P.rvar ρ) i))
  rslot := P.slot
  ediag := P.ed
  dest := P.destI
  dflt := fun q r => P.dflt (kc S M u t q) (kc S M u t r)

/-! ### Counting through the enumerations -/

theorem card_filter_enc {ι : Type*} (f : ι → A) (D : ι → Prop)
    (hinj : ∀ i j, D i → D j → f i = f j → i = j) (s : Set A)
    (hs : ∀ a, a ∈ s ↔ ∃ i, D i ∧ f i = a) (Q : A → Prop) :
    {i | D i ∧ Q (f i)}.encard = {a | a ∈ s ∧ Q a}.encard := by
  have hinj' : Set.InjOn f {i | D i ∧ Q (f i)} := by
    intro i hi j hj h
    exact hinj i j hi.1 hj.1 h
  rw [← hinj'.encard_image]
  congr 1
  ext a
  simp only [Set.mem_image, Set.mem_setOf_eq, hs]
  constructor
  · rintro ⟨i, ⟨hD, hQ⟩, rfl⟩
    exact ⟨⟨i, hD, rfl⟩, hQ⟩
  · rintro ⟨⟨i, hD, rfl⟩, hQ⟩
    exact ⟨i, ⟨hD, hQ⟩, rfl⟩

theorem card_core (Q : A → Prop) :
    {i | Q (P.hv i)}.encard = {a | cs S M u (key S M u a) ≤ t ∧ Q a}.encard := by
  have h := card_filter_enc P.hv (fun _ => True) (fun i j _ _ h => P.hv_inj h)
    {a | cs S M u (key S M u a) ≤ t} (fun a => by
      simp only [Set.mem_setOf_eq, true_and]
      rw [← P.memH]
      exact ⟨fun h => P.exists_hv h, fun ⟨i, hi⟩ => hi ▸ P.hv_mem i⟩) Q
  simp only [true_and, Set.mem_setOf_eq] at h
  exact h

theorem card_ind (Q : A → Prop) :
    {ρ | P.ri ρ = false ∧ Q (P.rv ρ)}.encard = {a | a ∈ Xs S M u t ∧ Q a}.encard :=
  card_filter_enc P.rv (fun ρ => P.ri ρ = false) (fun _ _ hi hj h => P.ind_inj hi hj h)
    (Xs S M u t) (fun a => ⟨fun ha => P.exists_ind ((P.memX a).mpr ha),
      fun ⟨_, hρ, he⟩ => he ▸ (P.memX _).mp (P.ind_X hρ).1⟩) Q

end Pre

/-- A Finset count as an `encard`, for any decidability instance. -/
theorem fcard {ι : Type*} [Fintype ι] (p : ι → Prop) (inst : DecidablePred p) :
    ((@Finset.filter ι p inst Finset.univ).card : ℕ∞) = {i | p i}.encard := by
  rw [← Set.encard_coe_eq_coe_finsetCard]
  congr 1
  ext i
  simp

theorem sum_kc {u : A → ℕ} {t : ℕ} {β : Type*} [AddCommMonoid β] (g : Key S → β) :
    ∑ r, g (kc S M u t r) = ∑ κ ∈ Lk S M u t, g κ := by
  rw [← Finset.sum_coe_sort (Lk S M u t)]
  exact Equiv.sum_comp (Lk S M u t).equivFin.symm (fun x => g x.1)

/-- Summing over the tail classes counts the vertices of the large classes. -/
theorem sum_cls {u : A → ℕ} {t : ℕ} (Q : A → Prop) :
    ∑ r, {b | key S M u b = kc S M u t r ∧ Q b}.encard =
      {b | ¬ cs S M u (key S M u b) ≤ t ∧ Q b}.encard := by
  rw [sum_kc (fun κ => {b | key S M u b = κ ∧ Q b}.encard),
    encard_eq_sum_fibers (key S M u) {b | ¬ cs S M u (key S M u b) ≤ t ∧ Q b}]
  have h1 : ∑ κ, {b | b ∈ {b | ¬ cs S M u (key S M u b) ≤ t ∧ Q b} ∧ key S M u b = κ}.encard
      = ∑ κ ∈ Lk S M u t,
          {b | b ∈ {b | ¬ cs S M u (key S M u b) ≤ t ∧ Q b} ∧ key S M u b = κ}.encard := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro κ _ hκ
    rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    rintro b ⟨⟨hl, -⟩, rfl⟩
    exact hκ (key_mem_Lk hl)
  rw [h1]
  apply Finset.sum_congr rfl
  intro κ hκ
  congr 1
  ext b
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨rfl, hQ⟩
    exact ⟨⟨(mem_Lk.mp hκ).2, hQ⟩, rfl⟩
  · rintro ⟨⟨-, hQ⟩, rfl⟩
    exact ⟨rfl, hQ⟩

theorem encard_split (G : A → Prop) (Q : A → Prop) :
    {b | Q b}.encard = {b | G b ∧ Q b}.encard + {b | ¬ G b ∧ Q b}.encard := by
  rw [← Set.encard_union_eq]
  · congr 1
    ext b
    simp only [Set.mem_setOf_eq, Set.mem_union]
    tauto
  · rw [Set.disjoint_left]
    rintro b ⟨h1, -⟩ ⟨h2, -⟩
    exact h2 h1

theorem fixed_finite {u : A → ℕ} {a : A} {τ : Ty S} (h : τ ∈ mask S M u a) (Q : A → Prop) :
    {b | Q b ∧ tpOf S M a b = τ}.encard ≠ ⊤ := by
  have h1 : {b | Q b ∧ tpOf S M a b = τ}.encard ≤ prof S M a τ :=
    Set.encard_le_encard (fun b hb => hb.2)
  exact ne_top_of_le_ne_top (ENat.coe_ne_top _) (h1.trans (mem_mask.mp h))

namespace Pre

variable {u : A → ℕ} {t : ℕ} (P : Pre S A M u t)

/-! ### The computed profiles -/

/-- **The profile of a core vertex** is its rounded profile. -/
theorem profH_eq (i : Fin P.nH) (τ : Ty S) : P.node.profH i τ = rprof S M u (P.hv i) τ := by
  show ((Finset.univ.filter (fun j => tpOf S M (P.hv i) (P.hv j) = τ)).card : ℕ∞) +
      ∑ ρ, (if (tpOf S M (P.rv ρ) (P.hv (perm (P.rvar ρ) i))).rev = τ then
        (if P.ri ρ then ⊤ else 1) else 0) = _
  simp only [tpOf_rev]
  rw [fcard]
  by_cases hτ : τ ∈ mask S M u (P.hv i)
  · rw [rprof_of_mem hτ]
    have hsum : (∑ ρ, (if tpOf S M (P.hv (perm (P.rvar ρ) i)) (P.rv ρ) = τ then
        (if P.ri ρ then (⊤ : ℕ∞) else 1) else 0)) =
        ∑ ρ, if (P.ri ρ = false ∧ tpOf S M (P.hv i) (P.rv ρ) = τ) then (1 : ℕ∞) else 0 := by
      apply Finset.sum_congr rfl
      intro ρ _
      cases hr : P.ri ρ
      · have hv0 := (P.ind_X hr).2
        simp [hv0, perm]
      · have hO := P.selO _ (P.inf_Sel hr).1
        have hk := P.perm_key (P.rvar_mem ρ) i
        have hne : tpOf S M (P.hv (perm (P.rvar ρ) i)) (P.rv ρ) ≠ τ := by
          intro heq
          apply hO.2
          refine ⟨hO.1, Or.inl ⟨P.hv (perm (P.rvar ρ) i), ?_, ?_⟩⟩
          · rw [hk]
            exact P.hv_small i
          · rw [heq, key_mask hk]
            exact hτ
        simp [hne]
    rw [hsum, Finset.sum_boole, fcard, P.card_core (fun a => tpOf S M (P.hv i) a = τ),
      P.card_ind (fun a => tpOf S M (P.hv i) a = τ), prof,
      encard_split (fun a => cs S M u (key S M u a) ≤ t) (fun a => tpOf S M (P.hv i) a = τ)]
    congr 1
    congr 1
    ext a
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hX, rfl⟩
      exact ⟨hX.1, rfl⟩
    · rintro ⟨hl, rfl⟩
      exact ⟨⟨hl, Or.inl ⟨P.hv i, P.hv_small i, hτ⟩⟩, rfl⟩
  · rw [rprof_of_not_mem hτ]
    obtain ⟨h0, hh0, a, ha, hk, hta⟩ := P.t1 (P.hv i) (P.hv_mem i) τ hτ
    obtain ⟨j0, rfl⟩ := P.exists_hv hh0
    have hv : (some (i, j0) : Option (Fin P.nH × Fin P.nH)) ∈ P.V := by
      simp only [V, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact Or.inr ⟨(i, j0), hk.symm, rfl⟩
    obtain ⟨ρ, hri, hrv, hrvar⟩ := P.exists_inf ha hv
    apply top_le_iff.mp
    refine le_trans ?_ le_add_self
    refine le_trans ?_ (Finset.single_le_sum (f := fun ρ => (if tpOf S M (P.hv (perm (P.rvar ρ) i))
      (P.rv ρ) = τ then (if P.ri ρ then (⊤ : ℕ∞) else 1) else 0)) (fun _ _ => zero_le)
      (Finset.mem_univ ρ))
    simp only [hrvar, hrv, hri, perm, Equiv.swap_apply_left, hta, if_true, le_refl]

/-- **The profile of a tail record** is the rounded profile of its vertex. -/
theorem profR_eq (ρ : Fin P.nR) (τ : Ty S) : P.node.profR ρ τ = rprof S M u (P.rv ρ) τ := by
  show (if τ ∈ (kc S M u t (P.rcl ρ)).2.2 then
      (((if τ = Ty.diag (kc S M u t (P.rcl ρ)).1 then 1 else 0) +
        (Finset.univ.filter (fun i => tpOf S M (P.rv ρ) (P.hv (perm (P.rvar ρ) i)) = τ)).card +
          ∑ r, P.slot ρ τ r : ℕ) : ℕ∞) else ⊤) = _
  rw [P.kc_rcl]
  change (if τ ∈ mask S M u (P.rv ρ) then
      (((if τ = Ty.diag (utOf S M (P.rv ρ)) then 1 else 0) +
        (Finset.univ.filter (fun i => tpOf S M (P.rv ρ) (P.hv (perm (P.rvar ρ) i)) = τ)).card +
          ∑ r, P.slot ρ τ r : ℕ) : ℕ∞) else ⊤) = _
  by_cases hτ : τ ∈ mask S M u (P.rv ρ)
  · rw [if_pos hτ, rprof_of_mem hτ]
    push_cast
    rw [fcard, card_perm (perm (P.rvar ρ)) (fun i => tpOf S M (P.rv ρ) (P.hv i) = τ)]
    cases hdia : τ.dia
    · -- off-diagonal
      have hnd : τ ≠ Ty.diag (utOf S M (P.rv ρ)) := by
        intro h
        rw [h] at hdia
        exact absurd hdia (by simp [Ty.diag_dia])
      have hslot : ∀ r, ((P.slot ρ τ r : ℕ) : ℕ∞) =
          {b | key S M u b = kc S M u t r ∧ tpOf S M (P.rv ρ) b = τ}.encard := by
        intro r
        unfold slot
        rw [if_pos ⟨hτ, hdia⟩]
        exact ENat.natCast_toNat (fixed_finite hτ _)
      simp only [hslot, hnd, if_false, Nat.cast_zero, zero_add]
      rw [sum_cls (fun b => tpOf S M (P.rv ρ) b = τ),
        P.card_core (fun a => tpOf S M (P.rv ρ) a = τ), prof,
        encard_split (fun a => cs S M u (key S M u a) ≤ t) (fun a => tpOf S M (P.rv ρ) a = τ)]
    · -- diagonal
      have hzero : {i | tpOf S M (P.rv ρ) (P.hv i) = τ}.encard = 0 := by
        rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
        intro i h
        have := tpOf_dia_false (S := S) M (P.rv_ne_hv ρ i)
        rw [show tpOf S M (P.rv ρ) (P.hv i) = τ from h, hdia] at this
        exact absurd this (by simp)
      have hslot : ∀ r, P.slot ρ τ r = 0 := by
        intro r
        unfold slot
        rw [if_neg]
        rintro ⟨-, h⟩
        rw [hdia] at h
        exact absurd h (by simp)
      simp only [hzero, hslot, Nat.cast_zero, Finset.sum_const_zero, add_zero]
      split_ifs with hd
      · rw [hd, prof_diag]
      · symm
        rw [prof_eq_zero_iff]
        intro b hb
        have : P.rv ρ = b := (tpOf_dia_true_iff M).mp (by rw [hb, hdia])
        subst this
        rw [tpOf_self] at hb
        exact hd hb.symm
  · rw [if_neg hτ, rprof_of_not_mem hτ]
end Pre

end AlgUpper

end OpenProblems
