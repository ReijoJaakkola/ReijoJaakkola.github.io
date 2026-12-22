import OpenProblems.Ord.Sim
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring

/-!
# The model construction behind Theorem 6.13 of the thesis

Let `(A, I)` be a structure and `syms` a list of `n` relation symbols, all of arity at most `M`.
`core` builds a structure `(B, J)` with at most `2 ^ (n + 2M + 6nM)` elements, together with a
map `h` from tuples of `B` to tuples of `A` of the same length, such that, with respect to `syms`,
* every tuple `e` of `B` is similar to `h e`;
* for every tuple `e` of `B` and every `c ∈ A`, some `d ∈ B` makes `e ++ [d]` similar to
  `h e ++ [c]`;
* for every tuple `e` of `B` and every `d ∈ B`, `h (e ++ [d]) = h e ++ [c]` for some `c ∈ A`.

## Why the construction differs from the thesis

The proof of Theorem 6.13 in the thesis gives a witness `d` to a tuple `b`. It then copies the type
of `(a₁, …, a_{k-1}, c, a_k)` to the swapped tuple `(b₁, …, b_{k-1}, d, b_k)`. But the prefix
`(a₁, …, a_{k-1}, c)` need not be similar to `(b₁, …, b_{k-1}, d)`, so the universal conjuncts of
the normal form can fail. The construction here avoids this as follows.

**Rows.** The tuples of `B` that extend a fixed tuple `q` form the *row* of `q`. Each row `q` is
assigned one tuple `h q` of `A`. The labels occurring in the row of `q` are exactly those occurring
in the row of `h q` in `A`, each of them many times. A label is the facts of a tuple together with
the 1-type of its new coordinate.

**Elements of `B`.** An element is a realized 1-type together with one coordinate for each row
length below `M`. A coordinate is a colour modulo three and two labels.

**Partners.** In the row of `q`, an element `x` takes as *partners* the elements `y` whose colour
is one more than its own. The labels of `y` say which label `y` provides to `x`, and which label `x`
then has in the row of `q ++ [y]`. The colours of `x` and `y` cannot each be one more than the
other, so at most one of the two takes the other as a partner.
-/

noncomputable section

open Classical

namespace OpenProblems

open Dissertation

namespace Ord

open GRA GRA.Term

variable {σ : Vocab} {A : Type} (I : σ.Interp A) (syms : List σ.Sym)

/-- The facts of a tuple at its own length, one pair for each symbol of `syms`. -/
def fv {X : Type} (J : σ.Interp X) (l : List X) : Fin syms.length → Bool × Bool :=
  fun i => (decide (fact0 J (syms.get i) l), decide (fact1 J (syms.get i) l))

/-- The 1-type of an element, one bit for each symbol of `syms`. -/
def ov {X : Type} (J : σ.Interp X) (x : X) : Fin syms.length → Bool :=
  fun i => decide (fact0 J (syms.get i) [x])

/-- Labels: the facts of a tuple and the 1-type of its last coordinate. -/
abbrev Lab : Type := (Fin syms.length → Bool × Bool) × (Fin syms.length → Bool)

/-- The label of `r ++ [c]` in `(A, I)`. -/
def labA (r : List A) (c : A) : Lab syms := (fv syms I (r ++ [c]), ov syms I c)

/-- The label `μ` occurs in the row of `r` in `(A, I)`. -/
def Out (r : List A) (μ : Lab syms) : Prop := ∃ c, labA I syms r c = μ

/-- Coordinates: a colour modulo three and two labels. -/
abbrev Coord : Type := Fin 3 × Lab syms × Lab syms

/-- The 1-types realized in `(A, I)`. -/
abbrev OneT : Type := {o : Fin syms.length → Bool // ∃ a : A, ov syms I a = o}

/-- The domain of the small structure: a realized 1-type and a coordinate for each row length
below `M`. -/
abbrev Elt (M : ℕ) : Type := OneT I syms × (Fin M → Coord syms)

section Labels

variable {syms}
variable {X Y : Type} {J : σ.Interp X} {K : σ.Interp Y}

theorem fv_eq_iff {e : List X} {a : List Y} :
    fv syms J e = fv syms K a ↔
      ∀ R ∈ syms, (fact0 J R e ↔ fact0 K R a) ∧ (fact1 J R e ↔ fact1 K R a) := by
  constructor
  · intro h R hR
    obtain ⟨i, rfl⟩ := List.get_of_mem hR
    have := congrFun h i
    simpa only [fv, Prod.mk.injEq, decide_eq_decide] using this
  · intro h
    funext i
    have := h (syms.get i) (by simp)
    simpa only [fv, Prod.mk.injEq, decide_eq_decide] using this

theorem ov_eq_iff {x : X} {y : Y} :
    ov syms J x = ov syms K y ↔ SameOne (· ∈ syms) J K x y := by
  constructor
  · intro h R hR
    obtain ⟨i, rfl⟩ := List.get_of_mem hR
    have := congrFun h i
    simpa only [ov, decide_eq_decide] using this
  · intro h
    funext i
    simpa only [ov, decide_eq_decide] using h (syms.get i) (by simp)

theorem fv_single (x : X) : fv syms J [x] = fun i => (ov syms J x i, ov syms J x i) := by
  funext i
  simp only [fv, ov, fact1_singleton]

theorem fv_long {l : List X} (h : ∀ R ∈ syms, σ.arity R < l.length) :
    fv syms J l = fun _ => (false, false) := by
  funext i
  have hi := h (syms.get i) (by simp)
  simp only [fv, Prod.mk.injEq, decide_eq_false_iff_not]
  exact ⟨fun h' => by have := fact0_length h'; omega,
    fun h' => by have := fact1_length h'; omega⟩

end Labels

section Construction

variable [Nonempty A] (M : ℕ)

local notation "Bt" => Elt I syms M

/-- The coordinate of `x` used in rows of length `k`. -/
def coord (x : Bt) (k : ℕ) : Coord syms :=
  if hk : k < M then x.2 ⟨k, hk⟩ else (0, default, default)

/-- An element with label `μ` in the row of `r ++ [a]`, if there is one. -/
def wit (r : List A) (a : A) (μ : Lab syms) : A :=
  if h : Out I syms (r ++ [a]) μ then h.choose else a

/-- The label, in the row of `r`, of `wit r a μ`. -/
def lamF (r : List A) (a : A) (μ : Lab syms) : Lab syms := labA I syms r (wit I syms r a μ)

/-- The label of `a` in the row of `r ++ [wit r a μ]`. -/
def nuF (r : List A) (a : A) (μ : Lab syms) : Lab syms :=
  labA I syms (r ++ [wit I syms r a μ]) a

/-- An element with label `lam` in the row of `r`, chosen if possible so that the label `nu`
occurs in its own row. -/
def real (r : List A) (lam nu : Lab syms) : A :=
  if h : ∃ c, labA I syms r c = lam ∧ Out I syms (r ++ [c]) nu then h.choose
  else if h' : ∃ c, labA I syms r c = lam then h'.choose else Classical.arbitrary A

/-- A row of the construction: the tuple of `A` assigned to it, and the label of each element. -/
structure Row where
  /-- The tuple of `A` assigned to the row. -/
  r : List A
  /-- The label of each element in the row. -/
  lam : Bt → Lab syms

variable {I syms M}

/-- The element of `A` that realizes the label of `x` in the row. -/
def Row.rz (ρ : Row I syms M) (x : Bt) : A :=
  real I syms ρ.r (ρ.lam x) (coord I syms M x ρ.r.length).2.2

/-- `y` is a partner of `x` in the row. -/
def Row.Des (ρ : Row I syms M) (x y : Bt) : Prop :=
  (coord I syms M y ρ.r.length).1 = (coord I syms M x ρ.r.length).1 + 1 ∧
    Out I syms (ρ.r ++ [ρ.rz x]) (coord I syms M y ρ.r.length).2.1 ∧
    (coord I syms M y ρ.r.length).2.2 =
      nuF I syms ρ.r (ρ.rz x) (coord I syms M y ρ.r.length).2.1 ∧
    ρ.lam y = lamF I syms ρ.r (ρ.rz x) (coord I syms M y ρ.r.length).2.1

/-- The pair of elements of `A` whose facts the pair `x, y` of the row receives. -/
def Row.edge (ρ : Row I syms M) (x y : Bt) : A × A :=
  if x = y then (ρ.rz x, ρ.rz x)
  else if ρ.Des x y then (ρ.rz x, wit I syms ρ.r (ρ.rz x) (coord I syms M y ρ.r.length).2.1)
  else if ρ.Des y x then (wit I syms ρ.r (ρ.rz y) (coord I syms M x ρ.r.length).2.1, ρ.rz y)
  else (ρ.rz x, ρ.rz y)

/-- The row of `q ++ [x]`, from the row of `q`. -/
def Row.child (ρ : Row I syms M) (x : Bt) : Row I syms M where
  r := ρ.r ++ [ρ.rz x]
  lam y := labA I syms (ρ.r ++ [(ρ.edge x y).1]) (ρ.edge x y).2

variable (I syms M)

/-- The row of the empty tuple. -/
def root : Row I syms M where
  r := []
  lam x := labA I syms [] x.1.2.choose

/-- The row of a tuple of `B`. -/
def rowOf (q : List Bt) : Row I syms M := q.foldl Row.child (root I syms M)

/-- Auxiliary for `G`: `Gd z l` for `l` the reversal of a tuple without its final block of
copies of `z`. -/
def Gd (z : Bt) : List Bt → List A
  | [] => [(root I syms M).rz z]
  | x :: urev => (rowOf I syms M urev.reverse).r ++
      [((rowOf I syms M urev.reverse).edge x z).1, ((rowOf I syms M urev.reverse).edge x z).2]

/-- Auxiliary for `G`. -/
def Gr : List Bt → List A
  | [] => []
  | z :: rest => Gd I syms M z (rest.dropWhile (fun x => decide (x = z)))

/-- The tuple of `A` whose facts a tuple of `B` receives. For a tuple
`q ++ [x] ++ [z, …, z]` with `x ≠ z` it is `h q ++ [a, c]`, where `(a, c)` is the pair assigned
to `x, z` in the row of `q`. -/
def G (e : List Bt) : List A := Gr I syms M e.reverse

/-- The interpretation of the small structure. -/
def Jb : σ.Interp Bt := fun R v => Holds I (atom R) (pad (G I syms M (List.ofFn v)) (σ.arity R))

/-- The label of `y` in the row of `q` in `(B, Jb)`. -/
def labB (q : List Bt) (y : Bt) : Lab syms :=
  (fv syms (Jb I syms M) (q ++ [y]), ov syms (Jb I syms M) y)

variable {I syms M}

theorem fin3_succ_ne (a : Fin 3) : a + 1 ≠ a := by
  revert a
  decide

theorem fin3_succ_succ_ne (a : Fin 3) : a + 1 + 1 ≠ a := by
  revert a
  decide

theorem coord_of_lt (x : Bt) {k : ℕ} (hk : k < M) : coord I syms M x k = x.2 ⟨k, hk⟩ := by
  simp [coord, hk]

theorem wit_spec {r : List A} {a : A} {μ : Lab syms} (h : Out I syms (r ++ [a]) μ) :
    labA I syms (r ++ [a]) (wit I syms r a μ) = μ := by
  have e : wit I syms r a μ = h.choose := dif_pos h
  rw [e]
  exact h.choose_spec

theorem real_lab {r : List A} {lam nu : Lab syms} (h : Out I syms r lam) :
    labA I syms r (real I syms r lam nu) = lam := by
  unfold real
  split_ifs with h1 h2
  · exact h1.choose_spec.1
  · exact h2.choose_spec
  · exact absurd h h2

theorem real_out {r : List A} {lam nu : Lab syms}
    (h : ∃ c, labA I syms r c = lam ∧ Out I syms (r ++ [c]) nu) :
    Out I syms (r ++ [real I syms r lam nu]) nu := by
  have e : real I syms r lam nu = h.choose := dif_pos h
  rw [e]
  exact h.choose_spec.2

theorem Row.not_des_both (ρ : Row I syms M) {x y : Bt} (h1 : ρ.Des x y) (h2 : ρ.Des y x) :
    False := by
  have e1 := h1.1
  have e2 := h2.1
  rw [e1] at e2
  exact fin3_succ_succ_ne _ e2.symm

theorem Row.edge_self (ρ : Row I syms M) (x : Bt) : ρ.edge x x = (ρ.rz x, ρ.rz x) := by
  simp [Row.edge]

theorem Row.edge_des (ρ : Row I syms M) {x y : Bt} (hxy : x ≠ y) (h : ρ.Des x y) :
    ρ.edge x y = (ρ.rz x, wit I syms ρ.r (ρ.rz x) (coord I syms M y ρ.r.length).2.1) := by
  simp [Row.edge, hxy, h]

theorem Row.edge_des' (ρ : Row I syms M) {x y : Bt} (hxy : x ≠ y) (h : ¬ ρ.Des x y)
    (h' : ρ.Des y x) :
    ρ.edge x y = (wit I syms ρ.r (ρ.rz y) (coord I syms M x ρ.r.length).2.1, ρ.rz y) := by
  simp [Row.edge, hxy, h, h']

theorem Row.edge_none (ρ : Row I syms M) {x y : Bt} (hxy : x ≠ y) (h : ¬ ρ.Des x y)
    (h' : ¬ ρ.Des y x) : ρ.edge x y = (ρ.rz x, ρ.rz y) := by
  simp [Row.edge, hxy, h, h']

theorem Row.edge_swap (ρ : Row I syms M) {x y : Bt} (hxy : x ≠ y) :
    ρ.edge y x = ((ρ.edge x y).2, (ρ.edge x y).1) := by
  have hyx : y ≠ x := Ne.symm hxy
  by_cases h1 : ρ.Des x y
  · have h2 : ¬ ρ.Des y x := fun h2 => ρ.not_des_both h1 h2
    rw [ρ.edge_des hxy h1, ρ.edge_des' hyx h2 h1]
  · by_cases h2 : ρ.Des y x
    · rw [ρ.edge_des hyx h2, ρ.edge_des' hxy h1 h2]
    · rw [ρ.edge_none hxy h1 h2, ρ.edge_none hyx h2 h1]

theorem rowOf_snoc (q : List Bt) (x : Bt) :
    rowOf I syms M (q ++ [x]) = (rowOf I syms M q).child x := by
  simp only [rowOf, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_rowOf (q : List Bt) : (rowOf I syms M q).r.length = q.length := by
  induction q using List.reverseRecOn with
  | nil => rfl
  | append_singleton q x ih =>
    rw [rowOf_snoc]
    simp only [Row.child, List.length_append, List.length_singleton, ih]

theorem G_rep (y : Bt) (k : ℕ) :
    G I syms M (y :: List.replicate k y) = [(root I syms M).rz y] := by
  have h2 : (List.replicate k y).dropWhile (fun x => decide (x = y)) = [] := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.dropWhile_cons_of_pos (by simp)]
      exact ih
  have h1 : (y :: List.replicate k y).reverse = y :: List.replicate k y := by
    rw [← List.replicate_succ, List.reverse_replicate]
  simp only [G, h1, Gr, h2, Gd]

theorem G_edge (q : List Bt) (x y : Bt) (k : ℕ) (hxy : x ≠ y) :
    G I syms M ((q ++ [x]) ++ y :: List.replicate k y) =
      (rowOf I syms M q).r ++
        [((rowOf I syms M q).edge x y).1, ((rowOf I syms M q).edge x y).2] := by
  have h2 : (List.replicate k y ++ x :: q.reverse).dropWhile (fun z => decide (z = y)) =
      x :: q.reverse := by
    induction k with
    | zero =>
      simp only [List.replicate_zero, List.nil_append]
      exact List.dropWhile_cons_of_neg (by simpa using hxy)
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, List.dropWhile_cons_of_pos (by simp)]
      exact ih
  have h1 : ((q ++ [x]) ++ y :: List.replicate k y).reverse =
      y :: (List.replicate k y ++ x :: q.reverse) := by
    rw [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.reverse_append,
      List.reverse_singleton, ← List.replicate_succ', List.replicate_succ]
    simp
  simp only [G, h1, Gr, h2, Gd, List.reverse_reverse]

theorem holds_atom_Jb {R : σ.Sym} {L : List Bt} :
    Holds (Jb I syms M) (atom R) L ↔
      L.length = σ.arity R ∧ Holds I (atom R) (pad (G I syms M L) (σ.arity R)) := by
  constructor
  · rintro ⟨h, hv⟩
    refine ⟨h, ?_⟩
    have e := ofFn_get_cast h
    simp only [Jb] at hv
    rwa [e] at hv
  · rintro ⟨h, hv⟩
    refine ⟨h, ?_⟩
    simp only [Jb]
    rw [ofFn_get_cast h]
    exact hv

theorem fact0_Jb_nil (R : σ.Sym) : fact0 (Jb I syms M) R [] ↔ fact0 I R [] := by
  unfold fact0
  rw [pad_nil, pad_nil, holds_atom_Jb]
  have hG : G I syms M [] = [] := rfl
  rw [hG, pad_nil]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨Term.holds_length _ h, h⟩

theorem fact0_Jb_single (R : σ.Sym) (y : Bt) :
    fact0 (Jb I syms M) R [y] ↔ fact0 I R [(root I syms M).rz y] := by
  rcases Nat.eq_zero_or_pos (σ.arity R) with h0 | hpos
  · constructor
    · intro h
      have := fact0_length h
      simp only [List.length_singleton] at this
      omega
    · intro h
      have := fact0_length h
      simp only [List.length_singleton] at this
      omega
  · have hp : pad [y] (σ.arity R) = y :: List.replicate (σ.arity R - 1) y := by
      have := pad_snoc ([] : List Bt) y (σ.arity R)
      simpa using this
    unfold fact0
    rw [hp, holds_atom_Jb, G_rep]
    simp only [List.length_cons, List.length_replicate]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      exact ⟨by omega, h⟩

theorem fact0_Jb_edge (R : σ.Sym) (q : List Bt) (x y : Bt) (hxy : x ≠ y) :
    fact0 (Jb I syms M) R (q ++ [x, y]) ↔
      fact0 I R ((rowOf I syms M q).r ++
        [((rowOf I syms M q).edge x y).1, ((rowOf I syms M q).edge x y).2]) := by
  by_cases hlen : q.length + 2 ≤ σ.arity R
  · unfold fact0
    rw [show q ++ [x, y] = (q ++ [x]) ++ [y] by simp, pad_snoc, holds_atom_Jb,
      G_edge q x y _ hxy]
    have hl : ((q ++ [x]) ++ y :: List.replicate (σ.arity R - ((q ++ [x]).length + 1)) y).length
        = σ.arity R := by
      simp only [List.length_append, List.length_singleton, List.length_cons,
        List.length_replicate, List.length_nil]
      omega
    exact ⟨fun h => h.2, fun h => ⟨hl, h⟩⟩
  · constructor
    · intro h
      have := fact0_length h
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    · intro h
      have := fact0_length h
      simp only [List.length_append, List.length_cons, List.length_nil, length_rowOf] at this
      omega

theorem fact1_Jb_edge (R : σ.Sym) (q : List Bt) (x y : Bt) (hxy : x ≠ y) :
    fact1 (Jb I syms M) R (q ++ [x, y]) ↔
      fact1 I R ((rowOf I syms M q).r ++
        [((rowOf I syms M q).edge x y).1, ((rowOf I syms M q).edge x y).2]) := by
  have h := fact0_Jb_edge (I := I) (syms := syms) (M := M) R q y x (Ne.symm hxy)
  rw [(rowOf I syms M q).edge_swap hxy] at h
  rw [← fact0_append_pair_swap, h, fact0_append_pair_swap]

theorem root_rz_lab (y : Bt) :
    labA I syms [] ((root I syms M).rz y) = labA I syms [] y.1.2.choose := by
  unfold Row.rz
  exact real_lab ⟨_, rfl⟩

theorem ov_Jb (y : Bt) : ov syms (Jb I syms M) y = y.1.val := by
  have h1 : ov syms (Jb I syms M) y = ov syms I ((root I syms M).rz y) := by
    funext i
    simp only [ov, fact0_Jb_single]
  rw [h1]
  have h2 := congrArg Prod.snd (root_rz_lab (I := I) (syms := syms) (M := M) y)
  simp only [labA] at h2
  rw [h2]
  exact y.1.2.choose_spec

theorem sim_snoc_of_lab {e : List Bt} {a : List A}
    (hs : Sim (· ∈ syms) (Jb I syms M) I e a) {y : Bt} {c : A}
    (hl : labB I syms M e y = labA I syms a c) :
    Sim (· ∈ syms) (Jb I syms M) I (e ++ [y]) (a ++ [c]) := by
  have h1 := congrArg Prod.fst hl
  have h2 := congrArg Prod.snd hl
  simp only [labB, labA] at h1 h2
  rw [fv_eq_iff] at h1
  rw [ov_eq_iff] at h2
  exact ⟨forall₂_snoc hs.one h2, fun R hR => (h1 R hR).1, fun R hR => (h1 R hR).2⟩

variable (I syms M) in
/-- The invariant of the row of `q`: its labels are the labels in `(B, Jb)`; they occur in the
row of the assigned tuple of `A`; and every label of that row occurs in the row of `q`, with every
choice of the coordinates from the length of `q` on. -/
structure RowInv (q : List Bt) : Prop where
  lam_eq : ∀ y, (rowOf I syms M q).lam y = labB I syms M q y
  out : ∀ y, Out I syms (rowOf I syms M q).r ((rowOf I syms M q).lam y)
  rich : ∀ μ, Out I syms (rowOf I syms M q).r μ → ∀ g : Fin M → Coord syms,
    ∃ y : Bt, (rowOf I syms M q).lam y = μ ∧ ∀ j : Fin M, q.length ≤ j.val → y.2 j = g j

theorem labA_nil_congr {c d : A} (h : ov syms I c = ov syms I d) :
    labA I syms [] c = labA I syms [] d := by
  simp only [labA, List.nil_append, fv_single, h]

theorem inv_nil :
    Sim (· ∈ syms) (Jb I syms M) I [] (rowOf I syms M []).r ∧ RowInv I syms M [] := by
  refine ⟨Sim.nil fun R _ => fact0_Jb_nil R, ⟨?_, ?_, ?_⟩⟩
  · intro y
    show labA I syms [] y.1.2.choose = labB I syms M [] y
    simp only [labB, labA, List.nil_append, fv_single, ov_Jb, y.1.2.choose_spec]
  · intro y
    exact ⟨_, rfl⟩
  · rintro μ ⟨c, rfl⟩ g
    refine ⟨(⟨ov syms I c, c, rfl⟩, g), ?_, fun j _ => rfl⟩
    exact labA_nil_congr (Exists.choose_spec (⟨c, rfl⟩ : ∃ a, ov syms I a = ov syms I c))

theorem inv_snoc (hM : ∀ R ∈ syms, σ.arity R ≤ M) {q : List Bt}
    (hs : Sim (· ∈ syms) (Jb I syms M) I q (rowOf I syms M q).r) (hq : RowInv I syms M q)
    (z : Bt) :
    Sim (· ∈ syms) (Jb I syms M) I (q ++ [z]) (rowOf I syms M (q ++ [z])).r ∧
      RowInv I syms M (q ++ [z]) := by
  obtain ⟨hlam, hout, hrich⟩ := hq
  have hk : (rowOf I syms M q).r.length = q.length := length_rowOf q
  set ρ := rowOf I syms M q with hρ
  have hreal : ∀ y, labA I syms ρ.r (ρ.rz y) = ρ.lam y := fun y => real_lab (hout y)
  have hsimy : ∀ y, Sim (· ∈ syms) (Jb I syms M) I (q ++ [y]) (ρ.r ++ [ρ.rz y]) := fun y =>
    sim_snoc_of_lab hs ((hlam y).symm.trans (hreal y).symm)
  have hovrz : ∀ y, ov syms I (ρ.rz y) = ov syms (Jb I syms M) y := fun y =>
    congrArg Prod.snd ((hreal y).trans (hlam y))
  have hov2 : ∀ y, ov syms I (ρ.edge z y).2 = ov syms (Jb I syms M) y := by
    intro y
    by_cases hzy : z = y
    · subst hzy
      rw [ρ.edge_self]
      exact hovrz z
    · by_cases hd : ρ.Des z y
      · rw [ρ.edge_des hzy hd]
        have h4 := congrArg Prod.snd hd.2.2.2
        rw [hlam y] at h4
        exact h4.symm
      · by_cases hd' : ρ.Des y z
        · rw [ρ.edge_des' hzy hd hd']
          exact hovrz y
        · rw [ρ.edge_none hzy hd hd']
          exact hovrz y
  have hlam' : ∀ y, (ρ.child z).lam y = labB I syms M (q ++ [z]) y := by
    intro y
    show labA I syms (ρ.r ++ [(ρ.edge z y).1]) (ρ.edge z y).2 = labB I syms M (q ++ [z]) y
    refine Prod.ext ?_ (hov2 y)
    show fv syms I ((ρ.r ++ [(ρ.edge z y).1]) ++ [(ρ.edge z y).2]) =
      fv syms (Jb I syms M) ((q ++ [z]) ++ [y])
    rw [eq_comm, fv_eq_iff]
    intro R hR
    rw [show (q ++ [z]) ++ [y] = q ++ [z, y] by simp,
      show (ρ.r ++ [(ρ.edge z y).1]) ++ [(ρ.edge z y).2] =
        ρ.r ++ [(ρ.edge z y).1, (ρ.edge z y).2] by simp]
    by_cases hzy : z = y
    · subst hzy
      rw [ρ.edge_self]
      have hd := (hsimy z).dup
      exact ⟨hd.zero R hR, hd.first R hR⟩
    · exact ⟨fact0_Jb_edge R q z y hzy, fact1_Jb_edge R q z y hzy⟩
  have hout' : ∀ y, Out I syms (ρ.child z).r ((ρ.child z).lam y) := by
    intro y
    show Out I syms (ρ.r ++ [ρ.rz z]) (labA I syms (ρ.r ++ [(ρ.edge z y).1]) (ρ.edge z y).2)
    by_cases hzy : z = y
    · subst hzy
      rw [ρ.edge_self]
      exact ⟨_, rfl⟩
    · by_cases hd : ρ.Des z y
      · rw [ρ.edge_des hzy hd]
        exact ⟨_, rfl⟩
      · by_cases hd' : ρ.Des y z
        · rw [ρ.edge_des' hzy hd hd']
          have hnu : labA I syms
              (ρ.r ++ [wit I syms ρ.r (ρ.rz y) (coord I syms M z ρ.r.length).2.1]) (ρ.rz y) =
                (coord I syms M z ρ.r.length).2.2 := hd'.2.2.1.symm
          rw [hnu]
          show Out I syms (ρ.r ++ [real I syms ρ.r (ρ.lam z) (coord I syms M z ρ.r.length).2.2])
            (coord I syms M z ρ.r.length).2.2
          apply real_out
          exact ⟨wit I syms ρ.r (ρ.rz y) (coord I syms M z ρ.r.length).2.1, hd'.2.2.2.symm,
            ρ.rz y, hd'.2.2.1.symm⟩
        · rw [ρ.edge_none hzy hd hd']
          exact ⟨_, rfl⟩
  have hrich' : ∀ μ, Out I syms (ρ.child z).r μ → ∀ g : Fin M → Coord syms,
      ∃ y : Bt, (ρ.child z).lam y = μ ∧ ∀ j : Fin M, (q ++ [z]).length ≤ j.val → y.2 j = g j := by
    intro μ hμ g
    have hμ' : Out I syms (ρ.r ++ [ρ.rz z]) μ := hμ
    by_cases hkM : q.length < M
    · set kk : Fin M := ⟨q.length, hkM⟩ with hkk
      set g' : Fin M → Coord syms :=
        Function.update g kk ((coord I syms M z q.length).1 + 1, μ, nuF I syms ρ.r (ρ.rz z) μ)
        with hg'
      obtain ⟨y, hy1, hy2⟩ := hrich (lamF I syms ρ.r (ρ.rz z) μ) ⟨_, rfl⟩ g'
      have hcy : coord I syms M y q.length =
          ((coord I syms M z q.length).1 + 1, μ, nuF I syms ρ.r (ρ.rz z) μ) := by
        rw [coord_of_lt y hkM]
        have := hy2 kk le_rfl
        rw [hg', Function.update_self] at this
        exact this
      have hD : ρ.Des z y := by
        unfold Row.Des
        rw [hk, hcy]
        exact ⟨rfl, hμ', rfl, hy1⟩
      have hzy : z ≠ y := by
        rintro rfl
        have := hD.1
        exact fin3_succ_ne _ this.symm
      refine ⟨y, ?_, ?_⟩
      · show labA I syms (ρ.r ++ [(ρ.edge z y).1]) (ρ.edge z y).2 = μ
        rw [ρ.edge_des hzy hD, hk, hcy]
        exact wit_spec hμ'
      · intro j hj
        have hj' : q.length + 1 ≤ j.val := by simpa using hj
        rw [hy2 j (by omega), hg']
        apply Function.update_of_ne
        intro hjk
        have := congrArg Fin.val hjk
        simp only [hkk] at this
        omega
    · obtain ⟨c, rfl⟩ := hμ'
      refine ⟨(⟨ov syms I c, c, rfl⟩, g), ?_, fun j _ => rfl⟩
      show labA I syms (ρ.r ++ [(ρ.edge z _).1]) (ρ.edge z _).2 =
        labA I syms (ρ.r ++ [ρ.rz z]) c
      have hlong : ∀ l : List A, l.length = q.length + 2 → ∀ R ∈ syms, σ.arity R < l.length := by
        intro l hl R hR
        have := hM R hR
        omega
      refine Prod.ext ?_ ?_
      · show fv syms I ((ρ.r ++ [(ρ.edge z _).1]) ++ [(ρ.edge z _).2]) =
          fv syms I ((ρ.r ++ [ρ.rz z]) ++ [c])
        rw [fv_long (hlong _ (by simp only [List.length_append, List.length_singleton]; omega)),
          fv_long (hlong _ (by simp only [List.length_append, List.length_singleton]; omega))]
      · show ov syms I (ρ.edge z _).2 = ov syms I c
        rw [hov2, ov_Jb]
  refine ⟨?_, ⟨?_, ?_, ?_⟩⟩
  · rw [rowOf_snoc]
    exact hsimy z
  · intro y
    rw [rowOf_snoc]
    exact hlam' y
  · intro y
    rw [rowOf_snoc]
    exact hout' y
  · intro μ hμ g
    rw [rowOf_snoc] at hμ ⊢
    exact hrich' μ hμ g

theorem inv_all (hM : ∀ R ∈ syms, σ.arity R ≤ M) (q : List Bt) :
    Sim (· ∈ syms) (Jb I syms M) I q (rowOf I syms M q).r ∧ RowInv I syms M q := by
  induction q using List.reverseRecOn with
  | nil => exact inv_nil
  | append_singleton q z ih => exact inv_snoc hM ih.1 ih.2 z

variable (I syms M) in
theorem card_Elt :
    Fintype.card (Elt I syms M) ≤ 2 ^ (syms.length + 2 * M + 6 * syms.length * M) := by
  have h1 : Fintype.card (OneT I syms) ≤ 2 ^ syms.length := by
    calc Fintype.card (OneT I syms) ≤ Fintype.card (Fin syms.length → Bool) :=
          Fintype.card_subtype_le _
      _ = 2 ^ syms.length := by simp
  have hLab : Fintype.card (Lab syms) = 2 ^ (3 * syms.length) := by
    simp only [Lab, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [show 3 * syms.length = 2 * syms.length + syms.length by ring, pow_add, pow_mul]
    norm_num
  have h2 : Fintype.card (Coord syms) ≤ 2 ^ (6 * syms.length + 2) := by
    rw [show Fintype.card (Coord syms) = 3 * (Fintype.card (Lab syms) * Fintype.card (Lab syms))
      by simp only [Coord, Fintype.card_prod, Fintype.card_fin]]
    rw [hLab, show 6 * syms.length + 2 = (3 * syms.length + 3 * syms.length) + 2 by ring,
      pow_add, pow_add]
    have : (3 : ℕ) ≤ 2 ^ 2 := by norm_num
    calc 3 * (2 ^ (3 * syms.length) * 2 ^ (3 * syms.length))
        ≤ 2 ^ 2 * (2 ^ (3 * syms.length) * 2 ^ (3 * syms.length)) := Nat.mul_le_mul_right _ this
      _ = 2 ^ (3 * syms.length) * 2 ^ (3 * syms.length) * 2 ^ 2 := by ring
  calc Fintype.card (Elt I syms M)
      = Fintype.card (OneT I syms) * Fintype.card (Coord syms) ^ M := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    _ ≤ 2 ^ syms.length * (2 ^ (6 * syms.length + 2)) ^ M :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 M)
    _ = 2 ^ (syms.length + 2 * M + 6 * syms.length * M) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring

variable (I syms M) in
/-- **The construction.** For every structure `(A, I)` and list `syms` of relation symbols of
arity at most `M`, there is a structure `(B, J)` with at most `2 ^ (n + 2M + 6nM)` elements (`n`
the length of `syms`) and a map `h` from tuples of `B` to tuples of `A` such that, with respect to
`syms`, every tuple `e` of `B` is similar to `h e`; every one-element extension of `h e` is similar
to some one-element extension of `e`; and `h` maps one-element extensions of `e` to one-element
extensions of `h e`. -/
theorem core (hM : ∀ R ∈ syms, σ.arity R ≤ M) :
    ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (J : σ.Interp B) (h : List B → List A),
      Fintype.card B ≤ 2 ^ (syms.length + 2 * M + 6 * syms.length * M) ∧
      h [] = [] ∧
      (∀ e, Sim (· ∈ syms) J I e (h e)) ∧
      (∀ e c, ∃ d, Sim (· ∈ syms) J I (e ++ [d]) (h e ++ [c])) ∧
      (∀ e d, ∃ c, h (e ++ [d]) = h e ++ [c]) := by
  refine ⟨Bt, inferInstance, ?_, Jb I syms M, fun q => (rowOf I syms M q).r, card_Elt I syms M,
    rfl, fun e => (inv_all hM e).1, ?_, ?_⟩
  · obtain ⟨a⟩ := ‹Nonempty A›
    exact ⟨(⟨ov syms I a, a, rfl⟩, fun _ => (0, default, default))⟩
  · intro e c
    obtain ⟨hs, hinv⟩ := inv_all hM e
    obtain ⟨y, hy, -⟩ :=
      hinv.rich (labA I syms (rowOf I syms M e).r c) ⟨c, rfl⟩ (fun _ => (0, default, default))
    exact ⟨y, sim_snoc_of_lab hs (by rw [← hinv.lam_eq y, hy])⟩
  · intro e d
    exact ⟨(rowOf I syms M e).rz d, congrArg Row.r (rowOf_snoc e d)⟩

end Construction

end Ord

end OpenProblems
