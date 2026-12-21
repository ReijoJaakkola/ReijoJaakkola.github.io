import Dissertation.UGF1.NF
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Pi

/-!
# UGF₁ (manuscript 005): tables

**005, Definition `int:def:table`.** A table on `k` positions over `σ` is represented by the set
of its true atoms `⟨R, f⟩`, where `R ∈ σ` and `f : Fin (arity R) → Fin k` is constant (a diagonal
atom, recorded by the 1-type at that position) or onto (a full-support atom, recorded by `ρ`).
Equalities are not recorded: the positions are distinct. A 1-type over `σ` is the set of the
`R ∈ σ` with `R(x,…,x)` true.

* `tI t`: the table read as a structure on its positions; tuples that are neither constant nor
  onto are false.
* `realTable J σ b`: the table realized in `J` by the tuple `b` (005 writes `tp1^σ[b₁,…,b_k]`).
* `sat_local`: **Lemma `int:lem:locality`**. A quantifier-free matrix whose relational atoms use
  one variable or all variables of `X` is evaluated on the table, under an assignment of `X` onto
  the positions.
* `Adm n t`: **Definition `int:def:admissible`**: no universal requirement of `n` is violated by
  an assignment onto the positions. Realized tables are admissible (`adm_realTable`).
* `exists_enum`: an assignment, restricted to a finite set of variables, factors through an
  injective tuple on positions `0, …, k`, with a chosen variable at position `0`.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace UGF

open Fml

open scoped Classical

variable {ν : Vocab}

/-- A table on `k` positions: the set of its true atoms. -/
abbrev Tab (ν : Vocab) (k : ℕ) := Finset (Σ R : ν.Sym, Fin (ν.arity R) → Fin k)

/-- The tuples of positions that a table records: constant (diagonal) or onto (full support). -/
def AtomOK {a k : ℕ} (f : Fin a → Fin k) : Prop := (∃ j, f = fun _ => j) ∨ Function.Surjective f

theorem atomOK_const {a k : ℕ} (j : Fin k) : AtomOK (fun _ : Fin a => j) := Or.inl ⟨j, rfl⟩

/-- The possible atoms of a table on `k` positions over `σ`. -/
noncomputable def atoms (σ : Finset ν.Sym) (k : ℕ) : Tab ν k :=
  σ.sigma fun _ => Finset.univ.filter AtomOK

theorem mem_atoms {σ : Finset ν.Sym} {k : ℕ} {p : Σ R : ν.Sym, Fin (ν.arity R) → Fin k} :
    p ∈ atoms σ k ↔ p.1 ∈ σ ∧ AtomOK p.2 := by
  simp [atoms]

/-- A table read as a structure on its positions. -/
def tI {k : ℕ} (t : Tab ν k) : ν.Interp (Fin k) := fun R f => ⟨R, f⟩ ∈ t

/-- The table realized by the tuple `b`. -/
noncomputable def realTable {A : Type u} (J : ν.Interp A) (σ : Finset ν.Sym) {k : ℕ}
    (b : Fin k → A) : Tab ν k :=
  (atoms σ k).filter fun p => J p.1 (b ∘ p.2)

theorem mem_realTable {A : Type u} {J : ν.Interp A} {σ : Finset ν.Sym} {k : ℕ} {b : Fin k → A}
    {p : Σ R : ν.Sym, Fin (ν.arity R) → Fin k} :
    p ∈ realTable J σ b ↔ (p.1 ∈ σ ∧ AtomOK p.2) ∧ J p.1 (b ∘ p.2) := by
  simp only [realTable, Finset.mem_filter, mem_atoms]

theorem realTable_subset {A : Type u} {J : ν.Interp A} {σ : Finset ν.Sym} {k : ℕ}
    (b : Fin k → A) : realTable J σ b ⊆ atoms σ k := Finset.filter_subset _ _

/-- The 1-type at position `j` of a table. -/
noncomputable def typ (σ : Finset ν.Sym) {k : ℕ} (t : Tab ν k) (j : Fin k) : Finset ν.Sym :=
  σ.filter fun R => (⟨R, fun _ => j⟩ : Σ R : ν.Sym, Fin (ν.arity R) → Fin k) ∈ t

theorem typ_subset (σ : Finset ν.Sym) {k : ℕ} (t : Tab ν k) (j : Fin k) : typ σ t j ⊆ σ :=
  Finset.filter_subset _ _

theorem mem_typ {σ : Finset ν.Sym} {k : ℕ} {t : Tab ν k} {j : Fin k} {R : ν.Sym} :
    R ∈ typ σ t j ↔ R ∈ σ ∧ (⟨R, fun _ => j⟩ : Σ R : ν.Sym, Fin (ν.arity R) → Fin k) ∈ t := by
  simp only [typ, Finset.mem_filter]

/-- The 1-type realized by an element. -/
noncomputable def tp1 {A : Type u} (J : ν.Interp A) (σ : Finset ν.Sym) (a : A) : Finset ν.Sym :=
  σ.filter fun R => J R fun _ => a

theorem tp_subset {A : Type u} (J : ν.Interp A) (σ : Finset ν.Sym) (a : A) : tp1 J σ a ⊆ σ :=
  Finset.filter_subset _ _

theorem mem_tp {A : Type u} {J : ν.Interp A} {σ : Finset ν.Sym} {a : A} {R : ν.Sym} :
    R ∈ tp1 J σ a ↔ R ∈ σ ∧ J R fun _ => a := by
  simp only [tp1, Finset.mem_filter]

/-- A 1-type as a table on one position. -/
noncomputable def oneT (π : Finset ν.Sym) : Tab ν 1 := π.image fun R => ⟨R, fun _ => 0⟩

theorem fin_one_fun {a : ℕ} (f : Fin a → Fin 1) : f = fun _ => 0 :=
  funext fun _ => Subsingleton.elim _ _

theorem mem_oneT {π : Finset ν.Sym} {p : Σ R : ν.Sym, Fin (ν.arity R) → Fin 1} :
    p ∈ oneT π ↔ p.1 ∈ π := by
  obtain ⟨R, f⟩ := p
  obtain rfl := fin_one_fun f
  simp only [oneT, Finset.mem_image]
  constructor
  · rintro ⟨R', hR', h⟩
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 h
    exact hR'
  · intro h
    exact ⟨R, h, rfl⟩

theorem typ_realTable {A : Type u} {J : ν.Interp A} {σ : Finset ν.Sym} {k : ℕ} (b : Fin k → A)
    (j : Fin k) : typ σ (realTable J σ b) j = tp1 J σ (b j) := by
  ext R
  rw [mem_typ, mem_realTable, mem_tp]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨h.1, atomOK_const j⟩, h.2⟩⟩

theorem typ_oneT {σ π : Finset ν.Sym} (h : π ⊆ σ) : typ σ (oneT π) 0 = π := by
  ext R
  rw [mem_typ, mem_oneT]
  exact ⟨fun h' => h'.2, fun h' => ⟨h h', h'⟩⟩

theorem oneT_subset_atoms {σ π : Finset ν.Sym} (h : π ⊆ σ) : oneT π ⊆ atoms σ 1 := by
  intro p hp
  rw [mem_oneT] at hp
  rw [mem_atoms]
  exact ⟨h hp, Or.inl ⟨0, fin_one_fun _⟩⟩

/-- A table on one position is determined by its 1-type. -/
theorem eq_oneT {σ : Finset ν.Sym} {t : Tab ν 1} (ht : t ⊆ atoms σ 1) :
    t = oneT (typ σ t 0) := by
  ext ⟨R, f⟩
  obtain rfl := fin_one_fun f
  rw [mem_oneT, mem_typ]
  exact ⟨fun h => ⟨(mem_atoms.1 (ht h)).1, h⟩, fun h => h.2⟩

theorem realTable_one {A : Type u} {J : ν.Interp A} {σ : Finset ν.Sym} (a : A) :
    realTable J σ (fun _ : Fin 1 => a) = oneT (tp1 J σ a) := by
  rw [eq_oneT (realTable_subset _), typ_realTable]

/-! ### Locality -/

/-- `s` maps `X` onto the positions. -/
def Onto {V : Type} {k : ℕ} (s : V → Fin k) (X : Finset V) : Prop := ∀ j, ∃ v ∈ X, s v = j

variable {V : Type} [DecidableEq V]

theorem atomOK_of_wAtom {k : ℕ} {X : Finset V} {s : V → Fin k} (hs : Onto s X) {R : ν.Sym}
    {xs : Fin (ν.arity R) → V} (hw : WAtom X (rel R xs : Fml ν V)) : AtomOK (s ∘ xs) := by
  rcases hw with ⟨x, hx⟩ | hx
  · refine Or.inl ⟨s x, funext fun i => ?_⟩
    have : xs i ∈ Finset.univ.image xs := Finset.mem_image_of_mem xs (Finset.mem_univ i)
    rw [hx, Finset.mem_singleton] at this
    simp [this]
  · refine Or.inr fun j => ?_
    obtain ⟨v, hv, rfl⟩ := hs j
    rw [← hx, Finset.mem_image] at hv
    obtain ⟨i, -, rfl⟩ := hv
    exact ⟨i, rfl⟩

/-- **005, Lemma `int:lem:locality`.** Under an assignment of `X` onto the positions of an
injective tuple, a quantifier-free formula whose relational atoms use one variable or exactly
the variables `X` has the same truth value in the structure and on the realized table. -/
theorem sat_local {A : Type u} {J : ν.Interp A} {σ : Finset ν.Sym} {k : ℕ} {b : Fin k → A}
    (hb : Function.Injective b) {X : Finset V} {s : V → Fin k} (hs : Onto s X) :
    ∀ {χ : Fml ν V}, χ.IsQF → χ.AtomsSat (WAtom X) → χ.syms ⊆ ↑σ →
      (Sat J χ (b ∘ s) ↔ Sat (tI (realTable J σ b)) χ s)
  | rel R xs, _, hw, hσ => by
    simp only [sat_rel, tI, mem_realTable]
    have hR : R ∈ σ := hσ (Set.mem_singleton R)
    exact ⟨fun h => ⟨⟨hR, atomOK_of_wAtom hs hw⟩, h⟩, fun h => h.2⟩
  | eq x y, _, _, _ => by
    simp only [sat_eq, Function.comp_apply]
    exact hb.eq_iff
  | neg χ, h1, h2, h3 => by
    simp only [sat_neg]
    rw [sat_local (χ := χ) hb hs h1 h2 h3]
  | conj χ ψ, h1, h2, h3 => by
    simp only [sat_conj]
    rw [sat_local (χ := χ) hb hs h1.1 h2.1 (fun R hR => h3 (Set.mem_union_left _ hR)),
      sat_local (χ := ψ) hb hs h1.2 h2.2 (fun R hR => h3 (Set.mem_union_right _ hR))]
  | ex _ _, h1, _, _ => absurd h1 (by simp [IsQF])

/-- Locality at one element. -/
theorem sat_local_one {A : Type u} {J : ν.Interp A} {σ : Finset ν.Sym} {χ : Fml ν V}
    {X : Finset V} (hX : X.Nonempty) (hq : χ.IsQF) (hw : χ.AtomsSat (WAtom X))
    (hσ : χ.syms ⊆ ↑σ) (a : A) :
    Sat J χ (fun _ => a) ↔ Sat (tI (oneT (tp1 J σ a))) χ (fun _ => 0) := by
  rw [← realTable_one]
  exact sat_local (b := fun _ : Fin 1 => a) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => ⟨hX.choose, hX.choose_spec, Subsingleton.elim _ _⟩) hq hw hσ

/-! ### The matrices of the requirements -/

theorem atomsSat_wAtom_of_card_one {X Y : Finset V} (hX : X.card = 1) :
    ∀ {χ : Fml ν V}, χ.AtomsSat (WAtom X) → χ.AtomsSat (WAtom Y)
  | rel _ _, h => by
    rcases h with h | h
    · exact Or.inl h
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hX
      exact Or.inl ⟨x, h⟩
  | eq _ _, _ => trivial
  | neg χ, h => atomsSat_wAtom_of_card_one (χ := χ) hX h
  | conj χ ψ, h => ⟨atomsSat_wAtom_of_card_one (χ := χ) hX h.1,
      atomsSat_wAtom_of_card_one (χ := ψ) hX h.2⟩
  | ex _ χ, h => atomsSat_wAtom_of_card_one (χ := χ) hX h

/-- A quantifier-free matrix over the variables `X` whose relational atoms use one variable or
all of `X`. -/
structure MatOK (χ : Fml ν V) (X : Finset V) : Prop where
  qf : χ.IsQF
  atoms : χ.AtomsSat (WAtom X)
  fv : χ.freeVars ⊆ X

theorem matOK_atom {α : Fml ν V} (hα : α.IsAtomic) : MatOK α α.freeVars :=
  ⟨hα.isQF, atomsSat_wAtom_of_atomic hα, le_rfl⟩

theorem UnReq.matOK {r : UnReq ν V} (hr : r.Good) (h1 : r.xs.card = 1) :
    MatOK r.mat r.γ.freeVars := by
  obtain ⟨-, -, hκa, hκf, hθq, hθf, hθw, hγa, hγf, hχq, hχf, hχw⟩ := hr
  have hxs : r.xs ⊆ r.γ.freeVars := hγf ▸ Finset.subset_union_left
  refine ⟨⟨hκa.isQF, hθq, hγa.isQF, hχq⟩, ⟨?_, ?_, atomsSat_wAtom_of_atomic hγa, ?_⟩, ?_⟩
  · have := atomsSat_wAtom_of_atomic hκa
    rw [hκf] at this
    exact atomsSat_wAtom_of_card_one h1 this
  · exact atomsSat_wAtom_of_card_one h1 hθw
  · show r.χ.AtomsSat (WAtom r.γ.freeVars)
    rw [hγf]
    exact hχw
  · simp only [UnReq.mat, freeVars]
    refine Finset.union_subset (hκf ▸ hxs) (Finset.union_subset (hθf.trans hxs)
      (Finset.union_subset le_rfl (hγf ▸ hχf)))

theorem UnReq.mat_syms {r : UnReq ν V} {S : Set ν.Sym}
    (h : r.κ.syms ⊆ S ∧ r.θ.syms ⊆ S ∧ r.γ.syms ⊆ S ∧ r.χ.syms ⊆ S) : r.mat.syms ⊆ S :=
  Set.union_subset h.1 (Set.union_subset h.2.1 (Set.union_subset h.2.2.1 h.2.2.2))

theorem ExReq.matOK {r : ExReq ν V} (hr : r.Good) : MatOK (conj r.β r.ψ) r.β.freeVars := by
  obtain ⟨-, -, -, -, hβa, hβf, hψq, hψf, hw⟩ := hr
  refine ⟨⟨hβa.isQF, hψq⟩, ?_, ?_⟩
  · rw [hβf]
    exact hw
  · exact Finset.union_subset le_rfl (hβf ▸ hψf)

theorem ExReq.mat_syms {r : ExReq ν V} {S : Set ν.Sym} (h : r.β.syms ⊆ S ∧ r.ψ.syms ⊆ S) :
    (conj r.β r.ψ).syms ⊆ S :=
  Set.union_subset h.1 h.2

/-! ### Admissibility -/

/-- **005, Definition `int:def:admissible`.** No universal requirement is violated by an
assignment of its variables onto the positions of the table. -/
def Adm (n : NF ν V) {k : ℕ} (t : Tab ν k) : Prop :=
  ∀ r ∈ n.J, ∀ s : V → Fin k, Onto s r.γ.freeVars → ¬ Sat (tI t) r.mat s

/-- Tables realized in a model of the universal requirements are admissible. -/
theorem adm_realTable {n : NF ν V} {σ : Finset ν.Sym} (hn : NFok n σ) {A : Type u}
    {J : ν.Interp A} (hJ : n.HoldsAll J) {k : ℕ} {b : Fin k → A} (hb : Function.Injective b) :
    Adm n (realTable J σ b) := by
  intro r hr s hs hm
  have hgood := hn.good.2.2 r hr
  have hok := UnReq.matOK hgood (hn.J1 r hr)
  obtain ⟨-, hd, -, hκf, -, hθf, -⟩ := hgood
  rw [← sat_local hb hs hok.qf hok.atoms (UnReq.mat_syms (hn.symsJ hr))] at hm
  exact (holds_unReq_iff hd hκf.subset hθf).1 (hJ.2.2 r hr) _ hm

theorem adm_tp {n : NF ν V} {σ : Finset ν.Sym} (hn : NFok n σ) {A : Type u} {J : ν.Interp A}
    (hJ : n.HoldsAll J) (a : A) : Adm n (oneT (tp1 J σ a)) := by
  rw [← realTable_one]
  exact adm_realTable hn hJ fun _ _ _ => Subsingleton.elim _ _

/-! ### Enumerating the support of an assignment -/

/-- The values of `s` on `X` are enumerated without repetition as `b 0, …, b k`, with `s x`
first. -/
theorem exists_enum {A : Type u} (s : V → A) {X : Finset V} {x : V} (hx : x ∈ X) :
    ∃ (k : ℕ) (b : Fin (k + 1) → A) (e : V → Fin (k + 1)), Function.Injective b ∧ Onto e X ∧
      e x = 0 ∧ (∀ v ∈ X, b (e v) = s v) ∧ k + 1 ≤ X.card := by
  set Y := X.image s with hY
  have hsx : s x ∈ Y := Finset.mem_image_of_mem s hx
  obtain ⟨k, hk⟩ : ∃ k, Y.card = k + 1 :=
    ⟨Y.card - 1, by have := Finset.card_pos.2 ⟨_, hsx⟩; omega⟩
  let e1 : Y ≃ Fin (k + 1) := Y.equivFin.trans (finCongr hk)
  let e2 : Y ≃ Fin (k + 1) := e1.trans (Equiv.swap (e1 ⟨s x, hsx⟩) 0)
  have he2 : e2 ⟨s x, hsx⟩ = 0 := by simp [e2, Equiv.swap_apply_left]
  refine ⟨k, fun j => (e2.symm j).1,
    fun v => if h : v ∈ X then e2 ⟨s v, Finset.mem_image_of_mem s h⟩ else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact e2.symm.injective (Subtype.ext h)
  · intro j
    have ha := (e2.symm j).2
    obtain ⟨v, hv, hsv⟩ := Finset.mem_image.1 ha
    refine ⟨v, hv, ?_⟩
    simp only [dif_pos hv]
    have : (⟨s v, Finset.mem_image_of_mem s hv⟩ : Y) = e2.symm j := Subtype.ext hsv
    rw [this, Equiv.apply_symm_apply]
  · simp only [dif_pos hx]
    exact he2
  · intro v hv
    simp only [dif_pos hv, Equiv.symm_apply_apply]
  · rw [← hk]
    exact Finset.card_image_le

end UGF

end Dissertation
