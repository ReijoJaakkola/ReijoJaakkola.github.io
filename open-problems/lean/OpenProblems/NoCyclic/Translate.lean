import OpenProblems.NoCyclic.Compile
import OpenProblems.Alg.Basic

/-!
# 002: the translation of chain definitions into the ordered fragment

002 (`GRA-Without-Cyclic-Permutation`), Section "The upper bound". The chain definitions `d` and the
assertion of the final bit are translated into one closed term `transl d` of the ordered fragment
`Ord = GRA(s, I, ¬, C, ∩, ∃)` (with conjunction with a nullary test), over the vocabulary `xvoc τ`
with the following fresh symbols:
* `nm i j k`: the `j`-th intermediate relation of chain `i`, of arity `k`. Every chain, also a
  chain starting at `e`, has its own names (paragraphs "The chains without `e`" and "The chains
  starting at `e`"); the output of chain `i` is its last intermediate relation;
* `pl i j k`: the relation `H⁺(x̄, y) = H(x̄)` for the `j`-th intermediate relation `H` of chain `i`,
  of arity `k + 1`, used by append steps and, as `R⁺`, in the witness condition `rot:eq:witness`;
* `lab c`: the colour labels `L_c`, `c < q`;
* `top r`: the fresh `r`-ary symbols `V_r` giving `⊤_r = V_r ∨ ¬V_r`.

The conjuncts of `transl d` are:
* the partition condition for the colours (`partT`);
* the final bit (the output of the last chain);
* for every chain `i`: the equation of its initial relation (`startT`; a chain starting at `e`
  starts with `y ∼ z`, same type and colour), and for every step the step equation (`stepT`,
  an append is selected by `C` from `H⁺`), the definition of `H⁺` by the closed term
  `∀ᵏ[(H → ∀H⁺) ∩ (¬H → ∀¬H⁺)]` (`plAx`), and for a projection of a positive-arity operand the
  witness condition `rot:eq:witness` (`witT`).

The type of an element records the unary chain outputs; the full-type test `F` is `fullT`. Unary
tests on the last coordinate are `C(⊤_r, U)` (`lastT`), on the penultimate one `sC(⊤_r, U)`
(`penT`). The witness condition is imposed for projections in all chains; for chains starting at
`e` it holds in the models built from original models and is not used in the converse.

`holds_transl` reads off the truth of `transl d` in a structure for the extended vocabulary as the
list of conditions `Good`.
-/

namespace OpenProblems

open Dissertation GRA

namespace NoCyclic

open Term

variable {τ : Vocab}

/-! ### The extended vocabulary -/

/-- The symbols of the translation. -/
inductive XSym (τ : Vocab) : Type
  /-- An input symbol. -/
  | inp (R : τ.Sym)
  /-- The intermediate relation `j` of chain `i`, of arity `k`. -/
  | nm (i j k : ℕ)
  /-- The relation `H⁺` for the intermediate relation `j` of chain `i`, of arity `k + 1`. -/
  | pl (i j k : ℕ)
  /-- The colour label `L_c`. -/
  | lab (c : ℕ)
  /-- The fresh symbol `V_r` of arity `r`. -/
  | top (r : ℕ)

/-- The arities of the symbols of the translation. -/
def XSym.ar : XSym τ → ℕ
  | .inp R => τ.arity R
  | .nm _ _ k => k
  | .pl _ _ k => k + 1
  | .lab _ => 1
  | .top r => r

/-- The vocabulary of the translation. -/
def xvoc (τ : Vocab) : Vocab := ⟨XSym τ, XSym.ar⟩

/-- Terms over the vocabulary of the translation. -/
abbrev XT (τ : Vocab) := Term (xvoc τ)

/-! ### Reading chain definitions -/

section Defs

variable (d : List (Chain τ)) (q : ℕ)

/-- The chain `i`. -/
def ch (i : ℕ) : Chain τ := d.getD i default

/-- The number of steps of chain `i`. -/
def len (i : ℕ) : ℕ := (ch d i).steps.length

/-- The arity of the `j`-th intermediate relation of chain `i`. -/
def arr (i j : ℕ) : ℕ := (ch d i).arAt j

/-- The `j`-th step of chain `i`. -/
def stp (i j : ℕ) : Step := (ch d i).steps.getD j .s

theorem ch_eq {i : ℕ} (h : i < d.length) : ch d i = d[i] := List.getD_eq_getElem _ _ h

theorem stp_eq {i j : ℕ} (hj : j < len d i) : stp d i j = (ch d i).steps[j] :=
  List.getD_eq_getElem _ _ hj

theorem arr_zero (i : ℕ) : arr d i 0 = (ch d i).start.ar := rfl

theorem arr_succ {i j : ℕ} (hj : j < len d i) : arr d i (j + 1) = (stp d i j).ar (arr d i j) := by
  rw [stp_eq d hj]
  exact Chain.arAt_succ _ hj

theorem arr_len (i : ℕ) : arr d i (len d i) = outAr d i := Chain.arAt_length _

theorem stp_mem {i j : ℕ} (hj : j < len d i) : stp d i j ∈ (ch d i).steps := by
  rw [stp_eq d hj]
  exact List.getElem_mem hj

/-! ### The terms -/

/-- The `j`-th intermediate relation of chain `i`. -/
def nmT (i j : ℕ) : XT τ := atom (XSym.nm i j (arr d i j))

/-- The output of chain `u`. -/
def outT (u : ℕ) : XT τ := nmT d u (len d u)

/-- `H⁺` for the `j`-th intermediate relation `H` of chain `i`. -/
def plT (i j : ℕ) : XT τ := atom (XSym.pl i j (arr d i j))

/-- The colour label `L_c`. -/
def labT (c : ℕ) : XT τ := atom (XSym.lab c)

/-- `⊤_r = V_r ∨ ¬V_r`. -/
def topT (r : ℕ) : XT τ := Alg.top (atom (XSym.top r))

/-- `C(⊤_r, U)`: the unary test `U` on the last coordinate, at arity `r`. -/
def lastT (r : ℕ) (U : XT τ) : XT τ := cyl (topT r) U

/-- `sC(⊤_r, U)`: the unary test `U` on the penultimate coordinate, at arity `r`. -/
def penT (r : ℕ) (U : XT τ) : XT τ := swap (lastT r U)

/-- `X ↔ Y`, as `(X ∩ Y) ∪ (¬X ∩ ¬Y)`. -/
def iffT {σ : Vocab} (X Y : Term σ) : Term σ := Alg.union (inter X Y) (inter (neg X) (neg Y))

/-- At arity `r`, the last two coordinates agree on the unary test `U`. -/
def agreeT (r : ℕ) (U : XT τ) : XT τ := iffT (penT r U) (lastT r U)

/-- The conjunction of a list of `r`-ary terms. -/
def bigAnd (r : ℕ) (ts : List (XT τ)) : XT τ := ts.foldr inter (topT r)

/-- The unary names: the chains with unary output. -/
def unames : List ℕ := (List.range d.length).filter (fun u => outAr d u = 1)

/-- At arity `r`, the last two coordinates have the same type. -/
def tyT (r : ℕ) : XT τ := bigAnd r ((unames d).map (fun u => agreeT r (outT d u)))

/-- At arity `r`, the last two coordinates have the same colour. -/
def colT (r : ℕ) : XT τ := bigAnd r ((List.range q).map (fun c => agreeT r (labT c)))

/-- At arity `r`, the last two coordinates are related by `∼`: same type and same colour. -/
def simT (r : ℕ) : XT τ := inter (tyT d r) (colT q r)

/-- The full-type test `F(y) = ⋀_c ∃z (L_c(z) ∧ τ(z) = τ(y))`. -/
def fullT : XT τ := bigAnd 1 ((List.range q).map (fun c => proj (cyl (tyT d 2) (labT c))))

/-- The pairs `(c', c)` with `c' < c < q`. -/
def pairsBelow : List (ℕ × ℕ) :=
  (List.range q).flatMap (fun c => (List.range c).map (fun c' => (c', c)))

/-- The unary terms `¬L_c`, `c < q`. -/
def negLabs : List (XT τ) := (List.range q).map (fun c => neg (labT c))

/-- The unary terms `¬L_{c'} ∨ ¬L_c`, `c' < c < q`. -/
def pairLabs : List (XT τ) :=
  (pairsBelow q).map (fun p => Alg.union (neg (labT p.1)) (neg (labT p.2)))

/-- `(⋁_c L_c(y)) ∧ ⋀_{c' < c} ¬(L_{c'}(y) ∧ L_c(y))`. -/
def partIn : XT τ := inter (neg (bigAnd 1 (negLabs q))) (bigAnd 1 (pairLabs q))

/-- The partition condition `∀y [(⋁_c L_c(y)) ∧ ⋀_{c' < c} ¬(L_{c'}(y) ∧ L_c(y))]`. -/
def partT : XT τ := all (partIn q)

/-- The initial relation of a chain. -/
def startT : Start τ → XT τ
  | .sym R => atom (XSym.inp R)
  | .diag => simT d q 2
  | .empty k => Alg.bot (atom (XSym.top k))
  | .full k => topT k

/-- A step applied to the `j`-th intermediate relation of chain `i`. -/
def stepT (i j : ℕ) : Step → XT τ
  | .s => swap (nmT d i j)
  | .I => subst (nmT d i j)
  | .neg => neg (nmT d i j)
  | .ex => proj (nmT d i j)
  | .conj P => test (nmT d i j) (outT d P)
  | .ap U₀ U₁ => Alg.union (cyl (plT d i j) (outT d U₁)) (cyl (neg (plT d i j)) (outT d U₀))

/-- `(H → ∀H⁺) ∩ (¬H → ∀¬H⁺)`. -/
def plIn {σ : Vocab} (H Hp : Term σ) : Term σ :=
  inter (Alg.union (neg H) (all Hp)) (Alg.union H (all (neg Hp)))

/-- The definition of `H⁺`: `∀ᵏ[(H → ∀H⁺) ∩ (¬H → ∀¬H⁺)]`. -/
def plAx (i j : ℕ) : XT τ := Alg.allN (arr d i j) (plIn (nmT d i j) (plT d i j))

/-- At arity `k + 1`: `y ∼ z ∧ ¬F(y)` for the last two coordinates `y, z`. -/
def witGuard (k : ℕ) : XT τ := inter (simT d q (k + 1)) (neg (penT (k + 1) (fullT d q)))

/-- `(y ∼ z ∧ ¬F(y)) → (R⁺(x̄, y, z) ↔ sR⁺(x̄, y, z))`. -/
def witIn (k : ℕ) (Hp : XT τ) : XT τ := Alg.union (neg (witGuard d q k)) (iffT Hp (swap Hp))

/-- The witness condition `rot:eq:witness` for the operand `R` of a projection:
`∀x̄ ∀y ∀z [(y ∼ z ∧ ¬F(y)) → (R⁺(x̄, y, z) ↔ sR⁺(x̄, y, z))]`. -/
def witT (i j : ℕ) : XT τ := Alg.allN (arr d i j + 1) (witIn d q (arr d i j) (plT d i j))

/-- The conjuncts for step `j` of chain `i`. -/
def stepAx (i j : ℕ) : List (XT τ) :=
  Alg.eqn (nmT d i (j + 1)) (stepT d i j (stp d i j)) :: plAx d i j ::
    (if stp d i j = .ex ∧ 1 ≤ arr d i j then [witT d q i j] else [])

/-- The conjuncts for chain `i`. -/
def chainT (i : ℕ) : List (XT τ) :=
  Alg.eqn (nmT d i 0) (startT d q (ch d i).start) :: (List.range (len d i)).flatMap (stepAx d q i)

/-- The maximal length of a chain. -/
def maxLen : ℕ := (d.map (fun c => c.steps.length)).foldr max 0

/-- The number of colours: one more than the maximal length of a chain. -/
def qOf : ℕ := maxLen d + 1

/-- The conjuncts of the translation. -/
def conjs : List (XT τ) :=
  partT (qOf d) :: outT d (d.length - 1) :: (List.range d.length).flatMap (chainT d (qOf d))

/-- **The translation** of the chain definitions and the assertion of the final bit. -/
def transl : XT τ := bigAnd 0 (conjs d)

end Defs

/-! ### Arities -/

section Arity

variable (d : List (Chain τ)) (q : ℕ)

@[simp] theorem arity_nmT (i j : ℕ) : (nmT d i j).arity = arr d i j := rfl

@[simp] theorem arity_outT (u : ℕ) : (outT d u).arity = outAr d u := arr_len d u

@[simp] theorem arity_plT (i j : ℕ) : (plT d i j).arity = arr d i j + 1 := rfl

@[simp] theorem arity_labT (c : ℕ) : (labT (τ := τ) c).arity = 1 := rfl

@[simp] theorem arity_topT (r : ℕ) : (topT (τ := τ) r).arity = r := Alg.arity_top _

theorem arity_lastT {r : ℕ} (hr : 1 ≤ r) {U : XT τ} (hU : U.arity = 1) :
    (lastT r U).arity = r := by
  show (if 1 ≤ (topT r).arity ∧ U.arity = 1 then (topT r).arity
    else if (topT r).arity = 1 ∧ 1 ≤ U.arity then U.arity else 0) = r
  rw [arity_topT]
  simp [hr, hU]

theorem arity_penT {r : ℕ} (hr : 1 ≤ r) {U : XT τ} (hU : U.arity = 1) :
    (penT r U).arity = r :=
  arity_lastT hr hU

theorem arity_inter_self {σ : Vocab} {X Y : Term σ} (h : X.arity = Y.arity) :
    (inter X Y).arity = X.arity := by
  simp [Term.arity, h]

theorem arity_iffT {σ : Vocab} {X Y : Term σ} (h : X.arity = Y.arity) :
    (iffT X Y).arity = X.arity := by
  have e1 : (inter X Y).arity = X.arity := arity_inter_self h
  have e2 : (inter (neg X) (neg Y)).arity = X.arity := arity_inter_self (X := neg X) h
  rw [iffT, Alg.arity_union (e1.trans e2.symm), e1]

theorem arity_agreeT {r : ℕ} (hr : 1 ≤ r) {U : XT τ} (hU : U.arity = 1) :
    (agreeT r U).arity = r := by
  rw [agreeT, arity_iffT (by rw [arity_penT hr hU, arity_lastT hr hU]), arity_penT hr hU]

theorem arity_bigAnd {r : ℕ} {ts : List (XT τ)} (h : ∀ t ∈ ts, t.arity = r) :
    (bigAnd r ts).arity = r := by
  induction ts with
  | nil => exact arity_topT r
  | cons t ts ih =>
    have ht := h t (by simp)
    have ih' := ih (fun t' h' => h t' (by simp [h']))
    show (inter t (bigAnd r ts)).arity = r
    rw [arity_inter_self (ht.trans ih'.symm), ht]

theorem mem_unames {u : ℕ} : u ∈ unames d ↔ u < d.length ∧ outAr d u = 1 := by
  simp [unames]

theorem arity_tyT {r : ℕ} (hr : 1 ≤ r) : (tyT d r).arity = r := by
  apply arity_bigAnd
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact arity_agreeT hr (by rw [arity_outT]; exact ((mem_unames d).mp hu).2)

theorem arity_colT {r : ℕ} (hr : 1 ≤ r) : (colT (τ := τ) q r).arity = r := by
  apply arity_bigAnd
  intro t ht
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp ht
  exact arity_agreeT hr rfl

theorem arity_simT {r : ℕ} (hr : 1 ≤ r) : (simT d q r).arity = r := by
  rw [simT, arity_inter_self (by rw [arity_tyT d hr, arity_colT q hr]), arity_tyT d hr]

theorem arity_cyl_tyT (c : ℕ) : (cyl (tyT d 2) (labT c)).arity = 2 := by
  show (if 1 ≤ (tyT d 2).arity ∧ (labT (τ := τ) c).arity = 1 then (tyT d 2).arity
    else if (tyT d 2).arity = 1 ∧ 1 ≤ (labT (τ := τ) c).arity then (labT (τ := τ) c).arity
    else 0) = 2
  rw [arity_tyT d (by norm_num), arity_labT]
  simp

theorem arity_fullT : (fullT d q).arity = 1 := by
  apply arity_bigAnd
  intro t ht
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp ht
  show (cyl (tyT d 2) (labT c)).arity - 1 = 1
  rw [arity_cyl_tyT]

theorem arity_negLabs : ∀ t ∈ negLabs (τ := τ) q, t.arity = 1 := by
  intro t ht
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp ht
  rfl

theorem arity_pairLabs : ∀ t ∈ pairLabs (τ := τ) q, t.arity = 1 := by
  intro t ht
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp ht
  exact Alg.arity_union rfl

theorem arity_partIn : (partIn (τ := τ) q).arity = 1 := by
  have h1 : (neg (bigAnd 1 (negLabs (τ := τ) q))).arity = 1 := arity_bigAnd (arity_negLabs q)
  have h2 : (bigAnd 1 (pairLabs (τ := τ) q)).arity = 1 := arity_bigAnd (arity_pairLabs q)
  rw [partIn, arity_inter_self (h1.trans h2.symm), h1]

theorem arity_partT : (partT (τ := τ) q).arity = 0 := by
  rw [partT, arity_all, arity_partIn]

theorem arity_startT (st : Start τ) : (startT d q st).arity = st.ar := by
  cases st with
  | sym R => rfl
  | diag => exact arity_simT d q (by norm_num)
  | empty k => exact Alg.arity_bot _
  | full k => exact arity_topT k

theorem arity_cyl_pl {X U : XT τ} {k : ℕ} (hX : X.arity = k + 1) (hU : U.arity = 1) :
    (cyl X U).arity = k + 1 := by
  show (if 1 ≤ X.arity ∧ U.arity = 1 then X.arity
    else if X.arity = 1 ∧ 1 ≤ U.arity then U.arity else 0) = k + 1
  rw [hX, hU]
  simp

theorem arity_stepT {i j : ℕ} {st : Step} (hst : StepOK d i st) :
    (stepT d i j st).arity = st.ar (arr d i j) := by
  cases st with
  | s => rfl
  | I => rfl
  | neg => rfl
  | ex => rfl
  | conj P => rfl
  | ap U₀ U₁ =>
    obtain ⟨-, -, h0, h1⟩ := hst
    have e1 : (cyl (plT d i j) (outT d U₁)).arity = arr d i j + 1 :=
      arity_cyl_pl (arity_plT d i j) (by rw [arity_outT]; exact h1)
    have e0 : (cyl (neg (plT d i j)) (outT d U₀)).arity = arr d i j + 1 :=
      arity_cyl_pl (X := neg (plT d i j)) (arity_plT d i j) (by rw [arity_outT]; exact h0)
    show (Alg.union _ _).arity = _
    rw [Alg.arity_union (e1.trans e0.symm), e1]
    rfl

theorem arity_plIn {σ : Vocab} {H Hp : Term σ} {k : ℕ} (hH : H.arity = k)
    (hHp : Hp.arity = k + 1) : (plIn H Hp).arity = k := by
  have hall : (all Hp).arity = k := by rw [arity_all, hHp, Nat.add_sub_cancel]
  have halln : (all (neg Hp)).arity = k := by
    rw [arity_all]
    show Hp.arity - 1 = k
    rw [hHp, Nat.add_sub_cancel]
  have hn : (neg H).arity = k := hH
  have hu1 : (Alg.union (neg H) (all Hp)).arity = k := by
    rw [Alg.arity_union (hn.trans hall.symm)]; exact hn
  have hu2 : (Alg.union H (all (neg Hp))).arity = k := by
    rw [Alg.arity_union (hH.trans halln.symm)]; exact hH
  rw [plIn, arity_inter_self (hu1.trans hu2.symm), hu1]

theorem arity_plAx (i j : ℕ) : (plAx d i j).arity = 0 := by
  rw [plAx, Alg.arity_allN, arity_plIn (k := arr d i j) rfl rfl, Nat.sub_self]

theorem arity_witGuard (k : ℕ) : (witGuard d q k).arity = k + 1 := by
  have hS : (simT d q (k + 1)).arity = k + 1 := arity_simT d q (by omega)
  have hP : (neg (penT (k + 1) (fullT d q))).arity = k + 1 :=
    arity_penT (by omega) (arity_fullT d q)
  rw [witGuard, arity_inter_self (hS.trans hP.symm), hS]

theorem arity_witIn (k : ℕ) {Hp : XT τ} (hHp : Hp.arity = k + 1) :
    (witIn d q k Hp).arity = k + 1 := by
  have hG : (neg (witGuard d q k)).arity = k + 1 := arity_witGuard d q k
  have hsw : (swap Hp).arity = k + 1 := hHp
  have hF : (iffT Hp (swap Hp)).arity = k + 1 := by rw [arity_iffT (hHp.trans hsw.symm), hHp]
  rw [witIn, Alg.arity_union (hG.trans hF.symm), hG]

theorem arity_witT (i j : ℕ) : (witT d q i j).arity = 0 := by
  rw [witT, Alg.arity_allN, arity_witIn d q (arr d i j) rfl, Nat.sub_self]

end Arity

/-! ### Truth in a structure for the extended vocabulary -/

section Holds

variable (d : List (Chain τ)) (q : ℕ) {A : Type} (J : (xvoc τ).Interp A)

/-- The names, read in `J`: the outputs of the chains. -/
def nuJ (u : ℕ) (l : List A) : Prop := Holds J (outT d u) l

/-- The input symbols, read in `J`. -/
def inpJ : τ.Interp A := fun R v => J (XSym.inp R) v

/-- The colour labels, read in `J`. -/
def labJ (c : ℕ) (a : A) : Prop := Holds J (labT c) [a]

/-- The type of an element: the unary names it satisfies. -/
def tpJ (a : A) : ℕ → Prop := fun u => u ∈ unames d ∧ nuJ d J u [a]

/-- `a ∼ b`: the same type and the same colour. -/
def simJ (a b : A) : Prop := tpJ d J a = tpJ d J b ∧ ∀ c < q, (labJ J c a ↔ labJ J c b)

/-- The type of `a` is full: it occurs in all `q` colours. -/
def fullJ (a : A) : Prop := ∀ c < q, ∃ b, tpJ d J b = tpJ d J a ∧ labJ J c b

/-- The conditions expressed by the translation. -/
structure Good : Prop where
  /-- Every element has exactly one colour. -/
  part : ∀ a : A, ∃ c < q, labJ J c a ∧ ∀ c' < q, labJ J c' a → c' = c
  /-- The final bit. -/
  final : nuJ d J (d.length - 1) []
  /-- The initial relations; `e` is read as `∼`. -/
  start : ∀ i < d.length, Holds J (nmT d i 0) = (ch d i).start.rel (inpJ J) (simJ d q J)
  /-- The step equations. -/
  step : ∀ i < d.length, ∀ j < len d i,
    Holds J (nmT d i (j + 1)) = (stp d i j).rel (nuJ d J) (arr d i j) (Holds J (nmT d i j))
  /-- `H⁺(x̄, y) = H(x̄)`. -/
  plus : ∀ i < d.length, ∀ j < len d i,
    ∀ l, Holds J (plT d i j) l ↔ ∃ x a, l = x ++ [a] ∧ Holds J (nmT d i j) x
  /-- The witness condition `rot:eq:witness`. -/
  wit : ∀ i < d.length, ∀ j < len d i, stp d i j = .ex → 1 ≤ arr d i j →
    ∀ x y z, x.length + 1 = arr d i j → simJ d q J y z → ¬ fullJ d q J y →
      (Holds J (nmT d i j) (x ++ [y]) ↔ Holds J (nmT d i j) (x ++ [z]))

theorem holds_topT {r : ℕ} {l : List A} : Holds J (topT r) l ↔ l.length = r := by
  constructor
  · intro h
    have := holds_length _ h
    rwa [arity_topT] at this
  · intro h
    exact Alg.holds_top _ h

theorem holds_lastT {r : ℕ} (hr : 1 ≤ r) {U : XT τ} (hU : U.arity = 1) {l : List A} {a : A} :
    Holds J (lastT r U) (l ++ [a]) ↔ l.length + 1 = r ∧ Holds J U [a] := by
  rw [lastT, holds_cyl_snoc (by rw [arity_topT]; exact hr) hU, holds_topT]
  simp

theorem holds_penT {r : ℕ} (hr : 2 ≤ r) {U : XT τ} (hU : U.arity = 1) {l : List A} {a b : A} :
    Holds J (penT r U) (l ++ [a, b]) ↔ l.length + 2 = r ∧ Holds J U [a] := by
  rw [penT, holds_swap_snoc (by rw [arity_lastT (by omega) hU]; exact hr),
    show l ++ [b, a] = (l ++ [b]) ++ [a] by simp, holds_lastT J (by omega) hU]
  have e : (l ++ [b]).length + 1 = l.length + 2 := by simp
  rw [e]

theorem holds_iffT {σ : Vocab} {I : σ.Interp A} {X Y : Term σ} (h : X.arity = Y.arity)
    {l : List A} (hl : l.length = X.arity) :
    Holds I (iffT X Y) l ↔ (Holds I X l ↔ Holds I Y l) := by
  have e1 : (inter X Y).arity = X.arity := arity_inter_self h
  have e2 : (inter (neg X) (neg Y)).arity = X.arity := arity_inter_self (X := neg X) h
  rw [iffT, Alg.holds_union (e1.trans e2.symm) (hl.trans e1.symm)]
  have hY : l.length = Y.arity := hl.trans h
  simp only [Holds]
  have hn : (neg X).arity = (neg Y).arity := h
  constructor
  · rintro (⟨-, h1, h2⟩ | ⟨-, ⟨-, h1⟩, ⟨-, h2⟩⟩)
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · exact ⟨fun h' => absurd h' h1, fun h' => absurd h' h2⟩
  · intro hiff
    by_cases hX : Holds I X l
    · exact Or.inl ⟨h, hX, hiff.mp hX⟩
    · exact Or.inr ⟨hn, ⟨hl, hX⟩, ⟨hY, fun hY' => hX (hiff.mpr hY')⟩⟩

theorem holds_agreeT {r : ℕ} (hr : 2 ≤ r) {U : XT τ} (hU : U.arity = 1) {l : List A} {a b : A}
    (hl : l.length + 2 = r) :
    Holds J (agreeT r U) (l ++ [a, b]) ↔ (Holds J U [a] ↔ Holds J U [b]) := by
  rw [agreeT, holds_iffT (by rw [arity_penT (by omega) hU, arity_lastT (by omega) hU])
    (by rw [arity_penT (by omega) hU]; simp; omega), holds_penT J hr hU,
    show l ++ [a, b] = (l ++ [a]) ++ [b] by simp, holds_lastT J (by omega) hU]
  have h1 : (l ++ [a]).length + 1 = r := by simp; omega
  simp only [hl, h1, true_and]

theorem holds_bigAnd {r : ℕ} {ts : List (XT τ)} (h : ∀ t ∈ ts, t.arity = r) {l : List A}
    (hl : l.length = r) : Holds J (bigAnd r ts) l ↔ ∀ t ∈ ts, Holds J t l := by
  induction ts with
  | nil =>
    constructor
    · intro _ t ht
      simp at ht
    · intro _
      exact (holds_topT J).mpr hl
  | cons t ts ih =>
    have ht := h t (by simp)
    have h' : ∀ t' ∈ ts, t'.arity = r := fun t' h'' => h t' (by simp [h''])
    show Holds J (inter t (bigAnd r ts)) l ↔ _
    simp only [Holds, ht, arity_bigAnd h', ih h', List.mem_cons, forall_eq_or_imp, true_and]

theorem tpJ_eq_iff {a b : A} :
    tpJ d J a = tpJ d J b ↔ ∀ u ∈ unames d, (nuJ d J u [a] ↔ nuJ d J u [b]) := by
  constructor
  · intro h u hu
    have := Iff.of_eq (congrFun h u)
    simp only [tpJ, hu, true_and] at this
    exact this
  · intro h
    funext u
    apply propext
    simp only [tpJ]
    constructor
    · rintro ⟨hu, h'⟩; exact ⟨hu, (h u hu).mp h'⟩
    · rintro ⟨hu, h'⟩; exact ⟨hu, (h u hu).mpr h'⟩

theorem holds_tyT {r : ℕ} (hr : 2 ≤ r) {l : List A} {a b : A} (hl : l.length + 2 = r) :
    Holds J (tyT d r) (l ++ [a, b]) ↔ tpJ d J a = tpJ d J b := by
  rw [tyT, holds_bigAnd J (by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact arity_agreeT (by omega) (by rw [arity_outT]; exact ((mem_unames d).mp hu).2))
    (by simp; omega), tpJ_eq_iff, List.forall_mem_map]
  apply forall₂_congr
  intro u hu
  exact holds_agreeT J hr (by rw [arity_outT]; exact ((mem_unames d).mp hu).2) hl

theorem holds_colT {r : ℕ} (hr : 2 ≤ r) {l : List A} {a b : A} (hl : l.length + 2 = r) :
    Holds J (colT q r) (l ++ [a, b]) ↔ ∀ c < q, (labJ J c a ↔ labJ J c b) := by
  rw [colT, holds_bigAnd J (by
      intro t ht
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp ht
      exact arity_agreeT (by omega) rfl)
    (by simp; omega), List.forall_mem_map]
  simp only [List.mem_range]
  apply forall₂_congr
  intro c _
  exact holds_agreeT J hr rfl hl

theorem holds_simT {r : ℕ} (hr : 2 ≤ r) {l : List A} {a b : A} (hl : l.length + 2 = r) :
    Holds J (simT d q r) (l ++ [a, b]) ↔ simJ d q J a b := by
  show (tyT d r).arity = (colT q r).arity ∧ Holds J (tyT d r) (l ++ [a, b]) ∧
    Holds J (colT q r) (l ++ [a, b]) ↔ _
  rw [arity_tyT d (by omega), arity_colT q (by omega), holds_tyT d J hr hl,
    holds_colT q J hr hl]
  simp only [true_and]
  rfl

theorem holds_simT_two {l : List A} :
    Holds J (simT d q 2) l ↔ ∃ a b, l = [a, b] ∧ simJ d q J a b := by
  constructor
  · intro h
    have hl := holds_length _ h
    rw [arity_simT d q (by norm_num)] at hl
    obtain ⟨l', a, b, rfl⟩ := exists_append_pair (show 2 ≤ l.length by omega)
    have hl' : l'.length = 0 := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      omega
    rw [List.length_eq_zero_iff] at hl'
    subst hl'
    exact ⟨a, b, rfl, (holds_simT d q J le_rfl rfl).mp h⟩
  · rintro ⟨a, b, rfl, h⟩
    exact (holds_simT d q J (l := []) le_rfl rfl).mpr h

theorem holds_fullT {a : A} : Holds J (fullT d q) [a] ↔ fullJ d q J a := by
  rw [fullT, holds_bigAnd J (r := 1) (l := [a]) (by
      intro t ht
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp ht
      show (cyl (tyT d 2) (labT c)).arity - 1 = 1
      rw [arity_cyl_tyT]) rfl, List.forall_mem_map]
  simp only [List.mem_range]
  apply forall₂_congr
  intro c _
  rw [holds_proj_of_pos (by rw [arity_cyl_tyT]; norm_num)]
  apply exists_congr
  intro b
  rw [holds_cyl_snoc (by rw [arity_tyT d (by norm_num)]; norm_num) rfl,
    show ([a] ++ [b] : List A) = [] ++ [a, b] from rfl, holds_tyT d J le_rfl rfl]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩

theorem mem_pairsBelow {p : ℕ × ℕ} : p ∈ pairsBelow q ↔ p.1 < p.2 ∧ p.2 < q := by
  obtain ⟨a, b⟩ := p
  simp only [pairsBelow, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨c, hc, c', hc', rfl, rfl⟩; exact ⟨hc', hc⟩
  · rintro ⟨h1, h2⟩; exact ⟨b, h2, a, h1, rfl, rfl⟩

theorem holds_partT :
    Holds J (partT q) [] ↔ ∀ a : A, ∃ c < q, labJ J c a ∧ ∀ c' < q, labJ J c' a → c' = c := by
  have hX : (partIn (τ := τ) q).arity = 1 := arity_partIn q
  rw [partT, holds_all (by rw [hX]) (by rw [hX]; rfl)]
  apply forall_congr'
  intro a
  have h1 : (neg (bigAnd 1 (negLabs (τ := τ) q))).arity = 1 := arity_bigAnd (arity_negLabs q)
  have h2 : (bigAnd 1 (pairLabs (τ := τ) q)).arity = 1 := arity_bigAnd (arity_pairLabs q)
  have hneg : ∀ c, Holds J (neg (labT (τ := τ) c)) [a] ↔ ¬ labJ J c a :=
    fun c => holds_neg_iff rfl
  have hunion : ∀ p : ℕ × ℕ,
      Holds J (Alg.union (neg (labT (τ := τ) p.1)) (neg (labT p.2))) [a] ↔
        ¬ labJ J p.1 a ∨ ¬ labJ J p.2 a := by
    intro p
    rw [Alg.holds_union (T := neg (labT (τ := τ) p.1)) (P := neg (labT p.2)) rfl rfl, hneg,
      hneg]
  have e : Holds J (partIn q) ([] ++ [a]) ↔
      (¬ ∀ c < q, ¬ labJ J c a) ∧ ∀ p ∈ pairsBelow q, ¬ labJ J p.1 a ∨ ¬ labJ J p.2 a := by
    show (neg (bigAnd 1 (negLabs q))).arity = (bigAnd 1 (pairLabs q)).arity ∧
      Holds J (neg (bigAnd 1 (negLabs q))) [a] ∧ Holds J (bigAnd 1 (pairLabs q)) [a] ↔ _
    rw [h1, h2, holds_neg_iff (T := bigAnd 1 (negLabs q)) (l := [a])
        (by simp [arity_bigAnd (arity_negLabs q)]),
      holds_bigAnd J (arity_negLabs q) rfl, holds_bigAnd J (arity_pairLabs q) rfl,
      negLabs, pairLabs, List.forall_mem_map, List.forall_mem_map]
    simp only [hneg, hunion, List.mem_range, true_and]
  rw [e]
  constructor
  · rintro ⟨h1, h2⟩
    push Not at h1
    obtain ⟨c, hc, hca⟩ := h1
    refine ⟨c, hc, hca, fun c' hc' hc'a => ?_⟩
    rcases lt_trichotomy c' c with hlt | heq | hgt
    · have := h2 (c', c) ((mem_pairsBelow q).mpr ⟨hlt, hc⟩)
      simp only at this
      tauto
    · exact heq
    · have := h2 (c, c') ((mem_pairsBelow q).mpr ⟨hgt, hc'⟩)
      simp only at this
      tauto
  · rintro ⟨c, hc, hca, huniq⟩
    refine ⟨fun h => h c hc hca, fun p hp => ?_⟩
    obtain ⟨h1, h2⟩ := (mem_pairsBelow q).mp hp
    by_contra hcon
    push Not at hcon
    have e1 := huniq p.1 (by omega) hcon.1
    have e2 := huniq p.2 h2 hcon.2
    omega

theorem holds_startT (st : Start τ) :
    Holds J (startT d q st) = st.rel (inpJ J) (simJ d q J) := by
  funext l
  apply propext
  cases st with
  | sym R => exact Iff.rfl
  | diag => exact holds_simT_two d q J
  | empty k =>
    simp only [startT, Start.rel, iff_false]
    exact Alg.not_holds_bot _ _
  | full k => exact holds_topT J

theorem nuJ_length {u : ℕ} {l : List A} (h : nuJ d J u l) : l.length = outAr d u := by
  have := holds_length _ h
  rwa [arity_outT] at this

theorem holds_stepT {i j : ℕ} (st : Step) (hst : StepOK d i st)
    (hpl : ∀ l, Holds J (plT d i j) l ↔ ∃ x a, l = x ++ [a] ∧ Holds J (nmT d i j) x) :
    Holds J (stepT d i j st) = st.rel (nuJ d J) (arr d i j) (Holds J (nmT d i j)) := by
  funext l
  apply propext
  cases st with
  | s => exact Iff.rfl
  | I => exact Iff.rfl
  | neg => exact Iff.rfl
  | ex => exact Iff.rfl
  | conj P =>
    have h0 : (outT d P).arity = 0 := by rw [arity_outT]; exact hst.2
    show Holds J (nmT d i j) l ∧ (outT d P).arity = 0 ∧ Holds J (outT d P) [] ↔
      Holds J (nmT d i j) l ∧ nuJ d J P []
    simp only [h0, true_and]
    rfl
  | ap U₀ U₁ =>
    obtain ⟨-, -, h0, h1⟩ := hst
    have e1 : (cyl (plT d i j) (outT d U₁)).arity = arr d i j + 1 :=
      arity_cyl_pl (arity_plT d i j) (by rw [arity_outT]; exact h1)
    have e0 : (cyl (neg (plT d i j)) (outT d U₀)).arity = arr d i j + 1 :=
      arity_cyl_pl (X := neg (plT d i j)) (arity_plT d i j) (by rw [arity_outT]; exact h0)
    have hU1 : (outT d U₁).arity = 1 := by rw [arity_outT]; exact h1
    have hU0 : (outT d U₀).arity = 1 := by rw [arity_outT]; exact h0
    show Holds J (Alg.union (cyl (plT d i j) (outT d U₁)) (cyl (neg (plT d i j)) (outT d U₀))) l ↔
      ∃ l' a, l = l' ++ [a] ∧ l'.length = arr d i j ∧
        (Holds J (nmT d i j) l' ∧ nuJ d J U₁ [a] ∨ ¬ Holds J (nmT d i j) l' ∧ nuJ d J U₀ [a])
    by_cases hl : l.length = arr d i j + 1
    · rw [Alg.holds_union (e1.trans e0.symm) (hl.trans e1.symm)]
      obtain ⟨x, a, rfl⟩ : ∃ x a, l = x ++ [a] := by
        rcases eq_nil_or_snoc l with rfl | h
        · simp at hl
        · exact h
      have hx : x.length = arr d i j := by simp at hl; omega
      rw [holds_cyl_snoc (by rw [arity_plT]; omega) hU1,
        holds_cyl_snoc (by show 1 ≤ (plT d i j).arity; rw [arity_plT]; omega) hU0,
        holds_neg_iff (by rw [arity_plT]; simp [hx]), hpl]
      have key : (∃ x' a', x ++ [a] = x' ++ [a'] ∧ Holds J (nmT d i j) x') ↔
          Holds J (nmT d i j) x := by
        constructor
        · rintro ⟨x', a', he, h⟩
          obtain ⟨rfl, -⟩ := List.append_inj' he rfl
          exact h
        · intro h; exact ⟨x, a, rfl, h⟩
      rw [key]
      constructor
      · intro h
        exact ⟨x, a, rfl, hx, h⟩
      · rintro ⟨x', a', he, -, h⟩
        obtain ⟨rfl, h2⟩ := List.append_inj' he rfl
        simp only [List.cons.injEq, and_true] at h2
        subst h2
        exact h
    · constructor
      · intro h
        have := holds_length _ h
        rw [Alg.arity_union (e1.trans e0.symm), e1] at this
        exact absurd this hl
      · rintro ⟨x, a, rfl, hx, -⟩
        simp [hx] at hl

theorem holds_plIn {H Hp : XT τ} {k : ℕ} (hH : H.arity = k) (hHp : Hp.arity = k + 1)
    {m : List A} (hm : m.length = k) :
    Holds J (plIn H Hp) m ↔
      ((Holds J H m → ∀ a, Holds J Hp (m ++ [a])) ∧
        (¬ Holds J H m → ∀ a, ¬ Holds J Hp (m ++ [a]))) := by
  have hall : (all Hp).arity = k := by rw [arity_all, hHp, Nat.add_sub_cancel]
  have halln : (all (neg Hp)).arity = k := by
    rw [arity_all]
    show Hp.arity - 1 = k
    rw [hHp, Nat.add_sub_cancel]
  have hn : (neg H).arity = k := hH
  have hu1 : (Alg.union (neg H) (all Hp)).arity = k := by
    rw [Alg.arity_union (hn.trans hall.symm)]; exact hn
  have hu2 : (Alg.union H (all (neg Hp))).arity = k := by
    rw [Alg.arity_union (hH.trans halln.symm)]; exact hH
  have e1 : Holds J (neg H) m ↔ ¬ Holds J H m := holds_neg_iff (hm.trans hH.symm)
  have e2 : Holds J (all Hp) m ↔ ∀ a, Holds J Hp (m ++ [a]) :=
    holds_all (by rw [hHp]; omega) (by rw [hHp, hm])
  have e3 : Holds J (all (neg Hp)) m ↔ ∀ a, ¬ Holds J Hp (m ++ [a]) := by
    have e3' : Holds J (all (neg Hp)) m ↔ ∀ a, Holds J (neg Hp) (m ++ [a]) :=
      holds_all (T := neg Hp) (by show 1 ≤ Hp.arity; rw [hHp]; omega)
        (by show m.length + 1 = Hp.arity; rw [hHp, hm])
    rw [e3']
    exact forall_congr' fun a => holds_neg_iff (by rw [hHp]; simp [hm])
  have e4 : Holds J (Alg.union (neg H) (all Hp)) m ↔
      ¬ Holds J H m ∨ ∀ a, Holds J Hp (m ++ [a]) := by
    rw [Alg.holds_union (T := neg H) (P := all Hp) (hn.trans hall.symm) (hm.trans hn.symm), e1,
      e2]
  have e5 : Holds J (Alg.union H (all (neg Hp))) m ↔
      Holds J H m ∨ ∀ a, ¬ Holds J Hp (m ++ [a]) := by
    rw [Alg.holds_union (T := H) (P := all (neg Hp)) (hH.trans halln.symm) (hm.trans hH.symm),
      e3]
  show (Alg.union (neg H) (all Hp)).arity = (Alg.union H (all (neg Hp))).arity ∧
    Holds J (Alg.union (neg H) (all Hp)) m ∧ Holds J (Alg.union H (all (neg Hp))) m ↔ _
  rw [e4, e5]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨fun hH' => h1.resolve_left (not_not_intro hH'), fun hH' => h2.resolve_left hH'⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hu1.trans hu2.symm, ?_, ?_⟩
    · by_cases hH' : Holds J H m
      · exact Or.inr (h1 hH')
      · exact Or.inl hH'
    · by_cases hH' : Holds J H m
      · exact Or.inl hH'
      · exact Or.inr (h2 hH')

/-- The closed term `∀ᵏ[(H → ∀H⁺) ∩ (¬H → ∀¬H⁺)]` forces `H⁺(x̄, y) = H(x̄)`. -/
theorem holds_allN_plIn {H Hp : XT τ} {k : ℕ} (hH : H.arity = k) (hHp : Hp.arity = k + 1) :
    Holds J (Alg.allN k (plIn H Hp)) [] ↔
      ∀ l, Holds J Hp l ↔ ∃ x a, l = x ++ [a] ∧ Holds J H x := by
  have hX : (plIn H Hp).arity = k := arity_plIn hH hHp
  rw [Alg.holds_allN (plIn H Hp) k (le_of_eq hX.symm) [] (by rw [hX]; simp)]
  simp only [List.nil_append]
  constructor
  · intro h l
    constructor
    · intro hl
      have hlen := holds_length _ hl
      rw [hHp] at hlen
      obtain ⟨x, a, rfl⟩ : ∃ x a, l = x ++ [a] := by
        rcases eq_nil_or_snoc l with rfl | h'
        · simp at hlen
        · exact h'
      have hx : x.length = k := by
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      refine ⟨x, a, rfl, ?_⟩
      by_contra hn
      exact ((holds_plIn J hH hHp hx).mp (h x hx)).2 hn a hl
    · rintro ⟨x, a, rfl, hx⟩
      have hxl : x.length = k := (holds_length _ hx).trans hH
      exact ((holds_plIn J hH hHp hxl).mp (h x hxl)).1 hx a
  · intro h m hml
    rw [holds_plIn J hH hHp hml]
    constructor
    · intro hH' a
      exact (h _).mpr ⟨m, a, rfl, hH'⟩
    · intro hH' a hp
      obtain ⟨x, a', he, hx⟩ := (h _).mp hp
      obtain ⟨rfl, -⟩ := List.append_inj' he rfl
      exact hH' hx

theorem holds_plAx (i j : ℕ) :
    Holds J (plAx d i j) [] ↔
      ∀ l, Holds J (plT d i j) l ↔ ∃ x a, l = x ++ [a] ∧ Holds J (nmT d i j) x :=
  holds_allN_plIn J rfl rfl

theorem holds_cut {H : XT τ} {x : List A} {w b : A} :
    (∃ x' a, (x ++ [w]) ++ [b] = x' ++ [a] ∧ Holds J H x') ↔ Holds J H (x ++ [w]) := by
  constructor
  · rintro ⟨x', a, he, h⟩
    obtain ⟨rfl, -⟩ := List.append_inj' he rfl
    exact h
  · intro h
    exact ⟨_, b, rfl, h⟩

/-- The body of the witness condition at a tuple `(x̄, y, z)`. -/
theorem holds_witIn {k : ℕ} (hk : 1 ≤ k) {H Hp : XT τ} (hHp : Hp.arity = k + 1)
    (hpl : ∀ l, Holds J Hp l ↔ ∃ x a, l = x ++ [a] ∧ Holds J H x) {x : List A} {y z : A}
    (hx : x.length + 1 = k) :
    Holds J (witIn d q k Hp) (x ++ [y, z]) ↔
      (simJ d q J y z ∧ ¬ fullJ d q J y → (Holds J H (x ++ [y]) ↔ Holds J H (x ++ [z]))) := by
  have hK : 2 ≤ k + 1 := by omega
  have hlen : (x ++ [y, z]).length = k + 1 := by simp; omega
  have hS : (simT d q (k + 1)).arity = k + 1 := arity_simT d q (by omega)
  have hP : (penT (k + 1) (fullT d q)).arity = k + 1 := arity_penT (by omega) (arity_fullT d q)
  have hG : (witGuard d q k).arity = k + 1 := arity_witGuard d q k
  have hsw : (swap Hp).arity = k + 1 := hHp
  have hF : (iffT Hp (swap Hp)).arity = k + 1 := by rw [arity_iffT (hHp.trans hsw.symm), hHp]
  have hNG : (neg (witGuard d q k)).arity = k + 1 := hG
  have eS : Holds J (simT d q (k + 1)) (x ++ [y, z]) ↔ simJ d q J y z :=
    holds_simT d q J hK (by omega)
  have eP : Holds J (penT (k + 1) (fullT d q)) (x ++ [y, z]) ↔ fullJ d q J y := by
    rw [holds_penT J hK (arity_fullT d q), holds_fullT]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨by omega, h⟩
  have eNP : Holds J (neg (penT (k + 1) (fullT d q))) (x ++ [y, z]) ↔ ¬ fullJ d q J y := by
    rw [holds_neg_iff (hlen.trans hP.symm), eP]
  have eG : Holds J (witGuard d q k) (x ++ [y, z]) ↔ simJ d q J y z ∧ ¬ fullJ d q J y := by
    show (simT d q (k + 1)).arity = (neg (penT (k + 1) (fullT d q))).arity ∧
      Holds J (simT d q (k + 1)) (x ++ [y, z]) ∧
      Holds J (neg (penT (k + 1) (fullT d q))) (x ++ [y, z]) ↔ _
    rw [eS, eNP]
    exact ⟨fun h => h.2, fun h => ⟨hS.trans hP.symm, h⟩⟩
  have eN : Holds J (neg (witGuard d q k)) (x ++ [y, z]) ↔
      ¬ (simJ d q J y z ∧ ¬ fullJ d q J y) := by
    rw [holds_neg_iff (hlen.trans hG.symm), eG]
  have e1 : Holds J Hp (x ++ [y, z]) ↔ Holds J H (x ++ [y]) := by
    rw [show x ++ [y, z] = (x ++ [y]) ++ [z] by simp, hpl, holds_cut]
  have e2 : Holds J (swap Hp) (x ++ [y, z]) ↔ Holds J H (x ++ [z]) := by
    rw [holds_swap_snoc (T := Hp) (by rw [hHp]; omega),
      show x ++ [z, y] = (x ++ [z]) ++ [y] by simp, hpl, holds_cut]
  have eF : Holds J (iffT Hp (swap Hp)) (x ++ [y, z]) ↔
      (Holds J H (x ++ [y]) ↔ Holds J H (x ++ [z])) := by
    rw [holds_iffT (X := Hp) (Y := swap Hp) (hHp.trans hsw.symm) (hlen.trans hHp.symm), e1, e2]
  rw [witIn, Alg.holds_union (T := neg (witGuard d q k)) (P := iffT Hp (swap Hp))
    (hNG.trans hF.symm) (hlen.trans hNG.symm), eN, eF]
  constructor
  · rintro (h | h) hc
    · exact absurd hc h
    · exact h
  · intro h
    by_cases hc : simJ d q J y z ∧ ¬ fullJ d q J y
    · exact Or.inr (h hc)
    · exact Or.inl hc

theorem holds_witT {i j : ℕ} (hk1 : 1 ≤ arr d i j)
    (hpl : ∀ l, Holds J (plT d i j) l ↔ ∃ x a, l = x ++ [a] ∧ Holds J (nmT d i j) x) :
    Holds J (witT d q i j) [] ↔
      ∀ x y z, x.length + 1 = arr d i j → simJ d q J y z → ¬ fullJ d q J y →
        (Holds J (nmT d i j) (x ++ [y]) ↔ Holds J (nmT d i j) (x ++ [z])) := by
  have hk : 1 ≤ arr d i j := hk1
  have hHp : (plT d i j).arity = arr d i j + 1 := rfl
  have hU : (witIn d q (arr d i j) (plT d i j)).arity = arr d i j + 1 :=
    arity_witIn d q (arr d i j) hHp
  rw [witT, Alg.holds_allN (witIn d q (arr d i j) (plT d i j)) (arr d i j + 1) (le_of_eq hU.symm)
    [] (by rw [hU]; simp)]
  simp only [List.nil_append]
  constructor
  · intro h x y z hx hyz hfy
    exact (holds_witIn d q J hk hHp hpl hx).mp (h _ (by simp; omega)) ⟨hyz, hfy⟩
  · intro h m hm
    obtain ⟨x, y, z, rfl⟩ := exists_append_pair (show 2 ≤ m.length by omega)
    have hx : x.length + 1 = arr d i j := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hm
      omega
    exact (holds_witIn d q J hk hHp hpl hx).mpr (fun hc => h x y z hx hc.1 hc.2)

theorem holds_eqn_iff {σ : Vocab} {I : σ.Interp A} {T S : Term σ} (h : T.arity = S.arity) :
    Holds I (Alg.eqn T S) [] ↔ Holds I T = Holds I S := by
  rw [Alg.holds_eqn h]
  constructor
  · intro H
    funext l
    apply propext
    by_cases hl : l.length = T.arity
    · exact H l hl
    · constructor
      · intro h'; exact absurd (holds_length T h') hl
      · intro h'; exact absurd ((holds_length S h').trans h.symm) hl
  · intro H l _
    rw [H]

end Holds

/-! ### Reading off the translation -/

section Main

variable (d : List (Chain τ)) {A : Type} (J : (xvoc τ).Interp A)

theorem stepOK_stp (hwf : WF d) {i j : ℕ} (hi : i < d.length) (hj : j < len d i) :
    StepOK d i (stp d i j) := by
  obtain ⟨_, _, hst⟩ := hwf i hi
  have := stp_mem d hj
  rw [ch_eq d hi] at this
  exact hst _ this

theorem arity_conjs (h0 : outAr d (d.length - 1) = 0) :
    ∀ t ∈ conjs d, t.arity = 0 := by
  intro t ht
  simp only [conjs, List.mem_cons, List.mem_flatMap, List.mem_range] at ht
  rcases ht with rfl | rfl | ⟨i, hi, ht⟩
  · exact arity_partT _
  · rw [arity_outT]; exact h0
  · simp only [chainT, List.mem_cons, List.mem_flatMap, List.mem_range] at ht
    rcases ht with rfl | ⟨j, hj, ht⟩
    · exact Alg.arity_eqn _ _
    · simp only [stepAx, List.mem_cons] at ht
      rcases ht with rfl | rfl | ht
      · exact Alg.arity_eqn _ _
      · exact arity_plAx d i j
      · split_ifs at ht
        · simp only [List.mem_singleton] at ht
          subst ht
          exact arity_witT d _ i j
        · simp at ht

/-- **Reading off the translation.** `transl d` is true in `J` exactly when the conditions `Good`
hold. -/
theorem holds_transl (hwf : WF d) (h0 : outAr d (d.length - 1) = 0) :
    Holds J (transl d) [] ↔ Good d (qOf d) J := by
  rw [transl, holds_bigAnd J (arity_conjs d h0) rfl]
  have hstartEq : ∀ i < d.length,
      (Holds J (Alg.eqn (nmT d i 0) (startT d (qOf d) (ch d i).start)) [] ↔
        Holds J (nmT d i 0) = (ch d i).start.rel (inpJ J) (simJ d (qOf d) J)) := by
    intro i _
    rw [holds_eqn_iff (T := nmT d i 0) (S := startT d (qOf d) (ch d i).start)
      (arity_startT d (qOf d) (ch d i).start).symm, holds_startT]
  have hstepEq : ∀ i < d.length, ∀ j < len d i,
      (∀ l, Holds J (plT d i j) l ↔ ∃ x a, l = x ++ [a] ∧ Holds J (nmT d i j) x) →
      (Holds J (Alg.eqn (nmT d i (j + 1)) (stepT d i j (stp d i j))) [] ↔
        Holds J (nmT d i (j + 1)) =
          (stp d i j).rel (nuJ d J) (arr d i j) (Holds J (nmT d i j))) := by
    intro i hi j hj hpl
    have hok := stepOK_stp d hwf hi hj
    have ha : (nmT d i (j + 1)).arity = (stepT d i j (stp d i j)).arity := by
      rw [arity_stepT d hok, arity_nmT, arr_succ d hj]
    rw [holds_eqn_iff ha, holds_stepT d J _ hok hpl]
  constructor
  · intro h
    have hc : ∀ i < d.length, ∀ t ∈ chainT d (qOf d) i, Holds J t [] := by
      intro i hi t ht
      exact h t (by
        simp only [conjs, List.mem_cons, List.mem_flatMap, List.mem_range]
        exact Or.inr (Or.inr ⟨i, hi, ht⟩))
    have hs : ∀ i < d.length, ∀ j < len d i, ∀ t ∈ stepAx d (qOf d) i j, Holds J t [] := by
      intro i hi j hj t ht
      exact hc i hi t (by
        simp only [chainT, List.mem_cons, List.mem_flatMap, List.mem_range]
        exact Or.inr ⟨j, hj, ht⟩)
    have hplus : ∀ i < d.length, ∀ j < len d i,
        ∀ l, Holds J (plT d i j) l ↔ ∃ x a, l = x ++ [a] ∧ Holds J (nmT d i j) x := by
      intro i hi j hj
      exact (holds_plAx d J i j).mp (hs i hi j hj _ (by simp [stepAx]))
    refine ⟨(holds_partT (qOf d) J).mp (h _ (by simp [conjs])), h _ (by simp [conjs]), ?_, ?_,
      hplus, ?_⟩
    · intro i hi
      exact (hstartEq i hi).mp (hc i hi _ (by simp [chainT]))
    · intro i hi j hj
      exact (hstepEq i hi j hj (hplus i hi j hj)).mp (hs i hi j hj _ (by simp [stepAx]))
    · intro i hi j hj hex hk1
      have hw := hs i hi j hj (witT d (qOf d) i j) (by simp [stepAx, hex, hk1])
      exact (holds_witT d (qOf d) J hk1 (hplus i hi j hj)).mp hw
  · intro hg t ht
    simp only [conjs, List.mem_cons, List.mem_flatMap, List.mem_range] at ht
    rcases ht with rfl | rfl | ⟨i, hi, ht⟩
    · exact (holds_partT (qOf d) J).mpr hg.part
    · exact hg.final
    · simp only [chainT, List.mem_cons, List.mem_flatMap, List.mem_range] at ht
      rcases ht with rfl | ⟨j, hj, ht⟩
      · exact (hstartEq i hi).mpr (hg.start i hi)
      · simp only [stepAx, List.mem_cons] at ht
        rcases ht with rfl | rfl | ht
        · exact (hstepEq i hi j hj (hg.plus i hi j hj)).mpr (hg.step i hi j hj)
        · exact (holds_plAx d J i j).mpr (hg.plus i hi j hj)
        · split_ifs at ht with hc
          · simp only [List.mem_singleton] at ht
            subst ht
            exact (holds_witT d (qOf d) J hc.2 (hg.plus i hi j hj)).mpr
              (hg.wit i hi j hj hc.1 hc.2)
          · simp at ht

end Main

end NoCyclic

end OpenProblems
