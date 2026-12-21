import Dissertation.UGF1.Elim

/-!
# UGF₁ (manuscript 005): Lemma `int:lem:fixed`, (⇐): the tree model

If the fixed point passes the test, a joint model is built in stages (005, proof of Lemma
`int:lem:fixed`). Its elements are the nodes of a tree. There is a root for each pair. For each node
and each chase requirement of either side, fresh children fill the non-first positions of the
chosen compatible witness table. Each node carries a label in `Z*`.

The verification is done once, for an abstract *attachment system* (`AttSys`): a family of
injectively placed tables whose placements share at most one element. Its structure `AttSys.J`
makes a tuple true iff it is the image of a true atom of an attached table, so "all remaining
relational tuples are false". `AttSys.holdsAll` shows that it satisfies the normal form, given:

* admissible tables;
* labels that agree with the tables;
* witnesses for the active chase requirements;
* roots for the existential requirements.

The left and right structures of the tree are two attachment systems with the same placements.
They agree on `σ₀` because compatible tables do.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace UGF

open Fml

open scoped Classical

variable {τ : Vocab}

/-- A system of tables attached to positions in a domain `N`. -/
structure AttSys (τ : Vocab) (N : Type) where
  ι : Type
  k : ι → ℕ
  pos : (a : ι) → Fin (k a + 1) → N
  tab : (a : ι) → Tab (extV τ ℕ) (k a + 1)

namespace AttSys

variable {N : Type} (D : AttSys τ N)

/-- The structure of an attachment system: a tuple is true iff it is the image of a true atom of
an attached table. -/
def J : (extV τ ℕ).Interp N := fun R t =>
  ∃ a f, t = D.pos a ∘ f ∧
    (⟨R, f⟩ : Σ R : (extV τ ℕ).Sym, Fin ((extV τ ℕ).arity R) → Fin (D.k a + 1)) ∈ D.tab a

/-- The conditions under which `D.J` satisfies the normal form `n` over `σ`, with 1-types
`lab`. -/
structure Good (σ : Finset (extV τ ℕ).Sym) (n : NF (extV τ ℕ) ℕ)
    (lab : N → Finset (extV τ ℕ).Sym) : Prop where
  inj : ∀ a, Function.Injective (D.pos a)
  sub : ∀ a, D.tab a ⊆ atoms σ (D.k a + 1)
  typ : ∀ a j, typ σ (D.tab a) j = lab (D.pos a j)
  share : ∀ a a' (i j : Fin (D.k a + 1)) (i' j' : Fin (D.k a' + 1)), i ≠ j →
    D.pos a i = D.pos a' i' → D.pos a j = D.pos a' j' → a = a'
  adm : ∀ a, Adm n (D.tab a)
  self : ∀ m, ∃ a, ∀ j, D.pos a j = m
  chase : ∀ r ∈ n.I, ∀ m, Setup.Active r (lab m) → ∃ a, D.pos a 0 = m ∧ Setup.Wit r (D.tab a)
  ex : ∀ t ∈ n.T, ∃ m, Sat (tI (oneT (lab m))) t.lam fun _ => 0

variable {D} {σ : Finset (extV τ ℕ).Sym} {n : NF (extV τ ℕ) ℕ} {lab : N → Finset (extV τ ℕ).Sym}

/-- The table realized at an attachment is the attached table: placements share at most one
element, so there is no conflicting full-support information, and the labels agree with the
tables on the diagonal. -/
theorem realTable_eq (hD : D.Good σ n lab) (har : ∀ R, 0 < (extV τ ℕ).arity R) (a : D.ι) :
    realTable D.J σ (D.pos a) = D.tab a := by
  ext ⟨R, f⟩
  rw [mem_realTable]
  constructor
  · rintro ⟨⟨hR, hf⟩, a', f', heq, hmem⟩
    by_cases hc : ∃ j, f = fun _ => j
    · obtain ⟨j, rfl⟩ := hc
      have h0 : 0 < (extV τ ℕ).arity R := har R
      have hpj : D.pos a' (f' ⟨0, h0⟩) = D.pos a j := (congrFun heq ⟨0, h0⟩).symm
      have hf' : f' = fun _ => f' ⟨0, h0⟩ :=
        funext fun i => hD.inj a' ((congrFun heq i).symm.trans (congrFun heq ⟨0, h0⟩))
      have h1 : R ∈ typ σ (D.tab a') (f' ⟨0, h0⟩) := by
        rw [mem_typ]
        refine ⟨hR, ?_⟩
        rw [← hf']
        exact hmem
      rw [hD.typ, hpj, ← hD.typ, mem_typ] at h1
      exact h1.2
    · have hnc : ∃ i i', f i ≠ f i' := by
        by_contra hno
        push Not at hno
        exact hc ⟨f ⟨0, har R⟩, funext fun i => hno i _⟩
      obtain ⟨i, i', hii⟩ := hnc
      obtain rfl := hD.share a a' (f i) (f i') (f' i) (f' i') hii (congrFun heq i)
        (congrFun heq i')
      obtain rfl : f = f' := funext fun l => hD.inj a (congrFun heq l)
      exact hmem
  · intro h
    exact ⟨mem_atoms.1 (hD.sub a h), a, f, rfl, h⟩

/-- The 1-type of an element is its label. -/
theorem tp_eq_lab (hD : D.Good σ n lab) (har : ∀ R, 0 < (extV τ ℕ).arity R) (m : N) :
    tp1 D.J σ m = lab m := by
  obtain ⟨a, ha⟩ := hD.self m
  have h := typ_realTable (J := D.J) (σ := σ) (D.pos a) 0
  rw [realTable_eq hD har a, hD.typ, ha] at h
  exact h.symm

/-- An assignment whose values on `X` are all `m` factors through the attachment of `m`
alone. -/
theorem cover_const (hD : D.Good σ n lab) (m : N) {X : Finset ℕ} (hX : X.Nonempty) :
    ∃ a, ∃ s' : ℕ → Fin (D.k a + 1), Onto s' X ∧ ∀ v, D.pos a (s' v) = m := by
  obtain ⟨a, ha⟩ := hD.self m
  have hk : D.k a = 0 := by
    by_contra h
    have := hD.inj a (show D.pos a 0 = D.pos a ⟨1, by omega⟩ by rw [ha, ha])
    exact absurd (congrArg Fin.val this) (by simp)
  refine ⟨a, fun _ => 0, fun j => ⟨hX.choose, hX.choose_spec, Fin.ext ?_⟩, fun _ => ha 0⟩
  have := j.2
  simp only [Fin.val_zero]
  omega

/-- A true guard is covered by an attached table: its variables are assigned onto the positions
of the table. -/
theorem cover_atom (hD : D.Good σ n lab) (har : ∀ R, 0 < (extV τ ℕ).arity R)
    {γ : Fml (extV τ ℕ) ℕ} (hγ : γ.IsAtomic) {s : ℕ → N} (h : Sat D.J γ s) :
    ∃ a, ∃ s' : ℕ → Fin (D.k a + 1), Onto s' γ.freeVars ∧
      ∀ v ∈ γ.freeVars, D.pos a (s' v) = s v := by
  cases γ with
  | eq x y =>
    obtain ⟨a, s', hon, hp⟩ :=
      cover_const hD (s x) (X := (eq x y : Fml (extV τ ℕ) ℕ).freeVars) ⟨x, by simp [freeVars]⟩
    refine ⟨a, s', hon, fun v hv => ?_⟩
    simp only [freeVars, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hp _
    · rw [hp]
      exact h
  | rel R xs =>
    obtain ⟨a, f, heq, hmem⟩ := h
    have hok := (mem_atoms.1 (hD.sub a hmem)).2
    by_cases hc : ∃ j, f = fun _ => j
    · obtain ⟨j, rfl⟩ := hc
      obtain ⟨a', s', hon, hp⟩ := cover_const hD (D.pos a j)
        (X := (rel R xs : Fml (extV τ ℕ) ℕ).freeVars)
        ⟨xs ⟨0, har R⟩, Finset.mem_image_of_mem xs (Finset.mem_univ _)⟩
      refine ⟨a', s', hon, fun v hv => ?_⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      rw [hp]
      exact (congrFun heq i).symm
    · have hs : Function.Surjective f := hok.resolve_left hc
      refine ⟨a, fun v => if h : ∃ i, xs i = v then f h.choose else 0, ?_, ?_⟩
      · intro j
        obtain ⟨i, rfl⟩ := hs j
        refine ⟨xs i, Finset.mem_image_of_mem xs (Finset.mem_univ _), ?_⟩
        have h' : ∃ i', xs i' = xs i := ⟨i, rfl⟩
        dsimp only
        rw [dif_pos h']
        apply hD.inj a
        have e1 := congrFun heq h'.choose
        have e2 := congrFun heq i
        simp only [Function.comp_apply] at e1 e2
        rw [← e1, ← e2, h'.choose_spec]
      · intro v hv
        have h' : ∃ i, xs i = v := by
          obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hv
          exact ⟨i, hi⟩
        dsimp only
        rw [dif_pos h']
        have e1 := congrFun heq h'.choose
        simp only [Function.comp_apply] at e1
        rw [← e1, h'.choose_spec]
  | neg _ => exact absurd hγ (by simp [IsAtomic])
  | conj _ _ => exact absurd hγ (by simp [IsAtomic])
  | ex _ _ => exact absurd hγ (by simp [IsAtomic])

/-- The universal requirements hold: a violation would be supported on an attached table, which
is admissible. -/
theorem holds_un (hD : D.Good σ n lab) (har : ∀ R, 0 < (extV τ ℕ).arity R) (hn : NFok n σ)
    {r : UnReq (extV τ ℕ) ℕ} (hr : r ∈ n.J) (s : ℕ → N) : ¬ Sat D.J r.mat s := by
  intro hm
  have hgood := hn.good.2.2 r hr
  have hok := UnReq.matOK hgood (hn.J1 r hr)
  obtain ⟨-, -, -, -, -, -, -, hγa, -⟩ := hgood
  have hγ : Sat D.J r.γ s := (sat_unReq_mat.1 hm).2.2.1
  obtain ⟨a, s', hon, hp⟩ := cover_atom hD har hγa hγ
  have h1 : Sat D.J r.mat (D.pos a ∘ s') :=
    (sat_congr _ fun v hv => (hp v (hok.fv hv)).symm).1 hm
  rw [sat_local (hD.inj a) hon hok.qf hok.atoms (UnReq.mat_syms (hn.symsJ hr)),
    realTable_eq hD har a] at h1
  exact hD.adm a r hr s' hon h1

/-- The chase requirements hold: an active requirement has its chosen witness. -/
theorem holds_ex (hD : D.Good σ n lab) (har : ∀ R, 0 < (extV τ ℕ).arity R) (hn : NFok n σ)
    {r : ExReq (extV τ ℕ) ℕ} (hr : r ∈ n.I) (s : ℕ → N) (hα : Sat D.J r.α s) :
    ∃ t, Sat D.J (conj r.β r.ψ) (upd r.ys t s) := by
  have hgood := hn.good.2.1 r hr
  have hok := ExReq.matOK hgood
  obtain ⟨-, hd, hαa, hαf, -, hβf, -⟩ := hgood
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (hn.I1 r hr)
  have hα' : Sat D.J r.α fun _ => s x :=
    (sat_congr _ fun v hv => by rw [hαf, hx, Finset.mem_singleton] at hv; rw [hv]).1 hα
  have hact : Setup.Active r (lab (s x)) := by
    rw [← tp_eq_lab hD har (s x)]
    exact (sat_local_one ⟨x, by rw [hαf, hx]; exact Finset.mem_singleton_self x⟩ hαa.isQF
      (atomsSat_wAtom_of_atomic hαa) (hn.symsI hr).1 _).1 hα'
  obtain ⟨a, ha0, s0, hs0x, hon, hsat⟩ := hD.chase r hr (s x) hact
  refine ⟨D.pos a ∘ s0, ?_⟩
  have h1 : Sat D.J (conj r.β r.ψ) (D.pos a ∘ s0) := by
    rw [sat_local (hD.inj a) hon hok.qf hok.atoms
      (ExReq.mat_syms ⟨(hn.symsI hr).2.1, (hn.symsI hr).2.2⟩), realTable_eq hD har a]
    exact hsat
  refine (sat_congr _ fun v hv => ?_).1 h1
  by_cases hvy : v ∈ r.ys
  · rw [upd_of_mem hvy]
  · have hv' := hok.fv hv
    rw [hβf, Finset.mem_union, hx, Finset.mem_singleton] at hv'
    have hvx : v = x := hv'.resolve_right hvy
    subst hvx
    rw [upd_of_not_mem hvy, Function.comp_apply,
      hs0x v (by rw [hx]; exact Finset.mem_singleton_self v), ha0]

/-- **The attachment system satisfies the normal form.** -/
theorem holdsAll (hn : NFok n σ) (har : ∀ R, 0 < (extV τ ℕ).arity R) (hD : D.Good σ n lab) :
    n.HoldsAll D.J := by
  refine ⟨fun t ht => ?_, fun r hr => holds_exReq_iff.2 (holds_ex hD har hn hr), fun r hr => ?_⟩
  · obtain ⟨hla, hlf⟩ := hn.good.1 t ht
    obtain ⟨m, hm⟩ := hD.ex t ht
    have h1 : Sat D.J t.lam fun _ => m := by
      rw [sat_local_one ⟨t.z, by rw [hlf]; exact Finset.mem_singleton_self _⟩ hla.isQF
        (atomsSat_wAtom_of_atomic hla) (hn.symsT ht) m, tp_eq_lab hD har m]
      exact hm
    exact (holds_tReq_iff hlf.subset fun _ => m).2 ⟨_, h1⟩
  · obtain ⟨-, hd, -, hκf, -, hθf, -⟩ := hn.good.2.2 r hr
    exact (holds_unReq_iff hd hκf.subset hθf).2 (holds_un hD har hn hr)

end AttSys

/-! ### The tree -/

/-- A pair table: a left and a right table on the same positions. -/
structure PT (τ : Vocab) where
  k : ℕ
  L : Tab (extV τ ℕ) (k + 1)
  R : Tab (extV τ ℕ) (k + 1)

/-- The nodes of the tree. `child n b i j` is position `j` of the witness table attached at `n`
for the chase requirement `i` of side `b` (`true`: left, `false`: right). -/
inductive Node (P : Type) : Type
  | root : P → Node P
  | child : Node P → Bool → ℕ → ℕ → Node P

namespace Node

variable {P : Type}

/-- The depth of a node. -/
def depth : Node P → ℕ
  | root _ => 0
  | child n _ _ _ => n.depth + 1

theorem child_ne (n : Node P) (b : Bool) (i j : ℕ) : child n b i j ≠ n := fun h => by
  have := congrArg depth h
  simp [depth] at this

theorem child_child_ne (n : Node P) (b : Bool) (i j : ℕ) (b' : Bool) (i' j' : ℕ) :
    child (child n b i j) b' i' j' ≠ n := fun h => by
  have := congrArg depth h
  simp [depth] at this
  omega

end Node

/-- Position `j` of the witness attached at `n` for `(b, i)`: the node itself, then children. -/
def posN {P : Type} (n : Node P) (b : Bool) (i j : ℕ) : Node P :=
  if j = 0 then n else .child n b i j

section Pos

variable {P : Type}

theorem posN_zero (n : Node P) (b : Bool) (i : ℕ) : posN n b i 0 = n := if_pos rfl

theorem posN_ne {n : Node P} {b : Bool} {i j : ℕ} (hj : j ≠ 0) :
    posN n b i j = .child n b i j := if_neg hj

theorem posN_inj {n : Node P} {b : Bool} {i j j' : ℕ} (h : posN n b i j = posN n b i j') :
    j = j' := by
  by_cases hj : j = 0 <;> by_cases hj' : j' = 0
  · rw [hj, hj']
  · rw [hj, posN_zero, posN_ne hj'] at h
    exact absurd h.symm (Node.child_ne _ _ _ _)
  · rw [hj', posN_zero, posN_ne hj] at h
    exact absurd h (Node.child_ne _ _ _ _)
  · rw [posN_ne hj, posN_ne hj'] at h
    exact (Node.child.inj h).2.2.2

/-- Two witness placements sharing two distinct nodes are the same placement. -/
theorem posN_share {n n' : Node P} {b b' : Bool} {c c' i j i' j' : ℕ} (hij : i ≠ j)
    (h1 : posN n b c i = posN n' b' c' i') (h2 : posN n b c j = posN n' b' c' j') :
    n = n' ∧ b = b' ∧ c = c' := by
  have key : ∀ {x x' : ℕ}, x ≠ 0 → x' ≠ 0 → posN n b c x = posN n' b' c' x' →
      n = n' ∧ b = b' ∧ c = c' := by
    intro x x' hx hx' h
    rw [posN_ne hx, posN_ne hx'] at h
    obtain ⟨e1, e2, e3, -⟩ := Node.child.inj h
    exact ⟨e1, e2, e3⟩
  by_cases hi : i = 0
  · subst hi
    have hj : j ≠ 0 := fun h => hij h.symm
    by_cases hj' : j' = 0
    · subst hj'
      rw [posN_zero, posN_ne hj] at h2
      subst h2
      rw [posN_zero] at h1
      by_cases hi' : i' = 0
      · rw [hi', posN_zero] at h1
        exact absurd h1.symm (Node.child_ne _ _ _ _)
      · rw [posN_ne hi'] at h1
        exact absurd h1.symm (Node.child_child_ne _ _ _ _ _ _ _)
    · exact key hj hj' h2
  · by_cases hi' : i' = 0
    · subst hi'
      rw [posN_ne hi, posN_zero] at h1
      subst h1
      by_cases hj : j = 0
      · subst hj
        rw [posN_zero] at h2
        by_cases hj' : j' = 0
        · rw [hj', posN_zero] at h2
          exact absurd h2.symm (Node.child_ne _ _ _ _)
        · rw [posN_ne hj'] at h2
          exact absurd h2.symm (Node.child_child_ne _ _ _ _ _ _ _)
      · by_cases hj' : j' = 0
        · rw [hj', posN_zero, posN_ne hj] at h2
          exact absurd (Node.child.inj h2).2.2.2.symm hij
        · exact key hj hj' h2
    · exact key hi hi' h1

end Pos

/-- Attachments: a node alone, or the witness table at a node for a chase requirement. -/
inductive Att (P : Type) : Type
  | self : Node P → Att P
  | wit : Node P → Bool → ℕ → Att P

namespace Setup

variable (S : Setup τ)

/-- The two 1-types of a pair, on one position. -/
noncomputable def oneP (p : Pair τ) : PT τ := ⟨0, oneT p.1, oneT p.2⟩

/-- `T` is a `Z*`-compatible pair table with first types `p` that witnesses the chase requirement
`i` of side `b` (if there is one). -/
def WCond (p : Pair τ) (b : Bool) (i : ℕ) (T : PT τ) : Prop :=
  S.Compat S.Zs T.L T.R ∧ typ S.σL T.L 0 = p.1 ∧ typ S.σR T.R 0 = p.2 ∧
    ∀ r, (bif b then S.nL.I else S.nR.I)[i]? = some r → Wit r (bif b then T.L else T.R)

/-- The chosen witness table at a label for the chase requirement `i` of side `b`. -/
noncomputable def W (p : Pair τ) (b : Bool) (i : ℕ) : PT τ :=
  if h : ∃ T, S.WCond p b i T then h.choose else oneP p

variable (p0 : Pair τ)

/-- The labels. -/
noncomputable def label : Node (Pair τ) → Pair τ
  | .root p => if p ∈ S.Zs then p else p0
  | .child n b i j =>
    if h : j ≠ 0 ∧ j < (S.W (label n) b i).k + 1 then
      (typ S.σL (S.W (label n) b i).L ⟨j, h.2⟩, typ S.σR (S.W (label n) b i).R ⟨j, h.2⟩)
    else p0

theorem label_root (p : Pair τ) : S.label p0 (.root p) = if p ∈ S.Zs then p else p0 := rfl

theorem label_child (n : Node (Pair τ)) (b : Bool) (i j : ℕ) :
    S.label p0 (.child n b i j) =
      if h : j ≠ 0 ∧ j < (S.W (S.label p0 n) b i).k + 1 then
        (typ S.σL (S.W (S.label p0 n) b i).L ⟨j, h.2⟩,
          typ S.σR (S.W (S.label p0 n) b i).R ⟨j, h.2⟩)
      else p0 := rfl

/-- The number of non-first positions of an attachment. -/
noncomputable def attK : Att (Pair τ) → ℕ
  | .self _ => 0
  | .wit n b i => (S.W (S.label p0 n) b i).k

/-- The placement of an attachment. -/
noncomputable def attPos : (a : Att (Pair τ)) → Fin (S.attK p0 a + 1) → Node (Pair τ)
  | .self n => fun _ => n
  | .wit n b i => fun j => posN n b i j

/-- The left table of an attachment. -/
noncomputable def attL : (a : Att (Pair τ)) → Tab (extV τ ℕ) (S.attK p0 a + 1)
  | .self n => oneT (S.label p0 n).1
  | .wit n b i => (S.W (S.label p0 n) b i).L

/-- The right table of an attachment. -/
noncomputable def attR : (a : Att (Pair τ)) → Tab (extV τ ℕ) (S.attK p0 a + 1)
  | .self n => oneT (S.label p0 n).2
  | .wit n b i => (S.W (S.label p0 n) b i).R

/-- The left structure of the tree. -/
noncomputable def sysL : AttSys τ (Node (Pair τ)) := ⟨Att (Pair τ), S.attK p0, S.attPos p0, S.attL p0⟩

/-- The right structure of the tree. -/
noncomputable def sysR : AttSys τ (Node (Pair τ)) := ⟨Att (Pair τ), S.attK p0, S.attPos p0, S.attR p0⟩

variable {S}

theorem oneP_compat (hS : S.OK) {p : Pair τ} (hp : p ∈ S.Zs) :
    S.Compat S.Zs (k := 0) (oneT p.1) (oneT p.2) ∧ typ S.σL (oneT p.1) 0 = p.1 ∧
      typ S.σR (oneT p.2) 0 = p.2 := by
  have hZ0 := S.Zs_subset_Z0 hp
  obtain ⟨⟨h1, h2⟩, -⟩ := S.mem_Z0.1 hZ0
  obtain ⟨hs1, ha1⟩ := mem_piOf.1 h1
  obtain ⟨hs2, ha2⟩ := mem_piOf.1 h2
  refine ⟨⟨oneT_subset_atoms hs1, oneT_subset_atoms hs2, ha1, ha2, ?_, ?_⟩,
    typ_oneT hs1, typ_oneT hs2⟩
  · show ∀ q : Σ R : (extV τ ℕ).Sym, Fin ((extV τ ℕ).arity R) → Fin 1, q.1 ∈ S.σ0 →
      (q ∈ oneT p.1 ↔ q ∈ oneT p.2)
    intro q hq
    rw [mem_oneT, mem_oneT]
    exact S.Z0_agree hZ0 hq
  · show ∀ j : Fin 1, (typ S.σL (oneT p.1) j, typ S.σR (oneT p.2) j) ∈ S.Zs
    intro j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [typ_oneT hs1, typ_oneT hs2]
    exact hp

theorem W_base (hS : S.OK) {p : Pair τ} (hp : p ∈ S.Zs) (b : Bool) (i : ℕ) :
    S.Compat S.Zs (S.W p b i).L (S.W p b i).R ∧ typ S.σL (S.W p b i).L 0 = p.1 ∧
      typ S.σR (S.W p b i).R 0 = p.2 := by
  by_cases h : ∃ T, S.WCond p b i T
  · have e : S.W p b i = h.choose := dif_pos h
    rw [e]
    exact ⟨h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1⟩
  · have e : S.W p b i = oneP p := dif_neg h
    rw [e]
    exact oneP_compat hS hp

theorem W_witL (hS : S.OK) {p : Pair τ} (hp : p ∈ S.Zs) {i : ℕ} {r : ExReq (extV τ ℕ) ℕ}
    (hi : S.nL.I[i]? = some r) (hact : Active r p.1) : Wit r (S.W p true i).L := by
  have hex : ∃ T, S.WCond p true i T := by
    have hnl : ¬ S.leftDef S.Zs p := fun h => S.not_defective_Zs hp (Or.inl h)
    by_contra hno
    refine hnl ⟨r, List.mem_of_getElem? hi, hact, ?_⟩
    rintro ⟨k, tL, tR, hc, h1, h2, hw⟩
    exact hno ⟨⟨k, tL, tR⟩, hc, h1, h2, fun r' hr' => by
      rw [show (bif true then S.nL.I else S.nR.I) = S.nL.I from rfl, hi] at hr'
      cases hr'
      exact hw⟩
  unfold W
  rw [dif_pos hex]
  exact hex.choose_spec.2.2.2 r hi

theorem W_witR (hS : S.OK) {p : Pair τ} (hp : p ∈ S.Zs) {i : ℕ} {r : ExReq (extV τ ℕ) ℕ}
    (hi : S.nR.I[i]? = some r) (hact : Active r p.2) : Wit r (S.W p false i).R := by
  have hex : ∃ T, S.WCond p false i T := by
    have hnl : ¬ S.swap.leftDef (swapZ S.Zs) p.swap := fun h => S.not_defective_Zs hp (Or.inr h)
    by_contra hno
    refine hnl ⟨r, List.mem_of_getElem? hi, hact, ?_⟩
    rintro ⟨k, tL, tR, hc, h1, h2, hw⟩
    exact hno ⟨⟨k, tR, tL⟩, S.compat_swap.1 hc, h2, h1, fun r' hr' => by
      rw [show (bif false then S.nL.I else S.nR.I) = S.nR.I from rfl, hi] at hr'
      cases hr'
      exact hw⟩
  unfold W
  rw [dif_pos hex]
  exact hex.choose_spec.2.2.2 r hi

variable {p0}

theorem label_mem (hS : S.OK) (hp0 : p0 ∈ S.Zs) : ∀ n, S.label p0 n ∈ S.Zs
  | .root p => by
    rw [label_root]
    split_ifs with h
    · exact h
    · exact hp0
  | .child n b i j => by
    rw [label_child]
    split_ifs with h
    · exact (W_base hS (label_mem hS hp0 n) b i).1.types ⟨j, h.2⟩
    · exact hp0

theorem label_sub (hS : S.OK) (hp0 : p0 ∈ S.Zs) (n : Node (Pair τ)) :
    (S.label p0 n).1 ⊆ S.σL ∧ (S.label p0 n).2 ⊆ S.σR := by
  obtain ⟨⟨h1, h2⟩, -⟩ := S.mem_Z0.1 (S.Zs_subset_Z0 (label_mem hS hp0 n))
  exact ⟨(mem_piOf.1 h1).1, (mem_piOf.1 h2).1⟩

theorem attPos_inj (a : Att (Pair τ)) : Function.Injective (S.attPos p0 a) := by
  cases a with
  | self n =>
    intro i j _
    have hi := i.2
    have hj := j.2
    simp only [attK] at hi hj
    exact Fin.ext (by omega)
  | wit n b c =>
    intro i j h
    exact Fin.ext (posN_inj h)

theorem attPos_share (a a' : Att (Pair τ)) (i j : Fin (S.attK p0 a + 1))
    (i' j' : Fin (S.attK p0 a' + 1)) (hij : i ≠ j) (h1 : S.attPos p0 a i = S.attPos p0 a' i')
    (h2 : S.attPos p0 a j = S.attPos p0 a' j') : a = a' := by
  cases a with
  | self n =>
    exfalso
    have hi := i.2
    have hj := j.2
    simp only [attK] at hi hj
    exact hij (Fin.ext (by omega))
  | wit n b c =>
    cases a' with
    | self n' =>
      exfalso
      have : S.attPos p0 (.wit n b c) i = S.attPos p0 (.wit n b c) j := by
        rw [h1, h2]
        rfl
      exact hij (attPos_inj _ this)
    | wit n' b' c' =>
      have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      obtain ⟨rfl, rfl, rfl⟩ := posN_share hv h1 h2
      rfl

theorem attL_typ (hS : S.OK) (hp0 : p0 ∈ S.Zs) (a : Att (Pair τ)) (j : Fin (S.attK p0 a + 1)) :
    typ S.σL (S.attL p0 a) j = (S.label p0 (S.attPos p0 a j)).1 := by
  cases a with
  | self n =>
    have hj := j.2
    simp only [attK] at hj
    obtain rfl : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    exact typ_oneT (label_sub hS hp0 n).1
  | wit n b c =>
    show typ S.σL (S.W (S.label p0 n) b c).L j = (S.label p0 (posN n b c j)).1
    by_cases hj : j.val = 0
    · obtain rfl : j = 0 := Fin.ext hj
      rw [Fin.val_zero, posN_zero]
      exact (W_base hS (label_mem hS hp0 n) b c).2.1
    · rw [posN_ne hj, label_child, dif_pos ⟨hj, j.2⟩]
      rfl

theorem attR_typ (hS : S.OK) (hp0 : p0 ∈ S.Zs) (a : Att (Pair τ)) (j : Fin (S.attK p0 a + 1)) :
    typ S.σR (S.attR p0 a) j = (S.label p0 (S.attPos p0 a j)).2 := by
  cases a with
  | self n =>
    have hj := j.2
    simp only [attK] at hj
    obtain rfl : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    exact typ_oneT (label_sub hS hp0 n).2
  | wit n b c =>
    show typ S.σR (S.W (S.label p0 n) b c).R j = (S.label p0 (posN n b c j)).2
    by_cases hj : j.val = 0
    · obtain rfl : j = 0 := Fin.ext hj
      rw [Fin.val_zero, posN_zero]
      exact (W_base hS (label_mem hS hp0 n) b c).2.2
    · rw [posN_ne hj, label_child, dif_pos ⟨hj, j.2⟩]
      rfl

theorem label_root_eq {p : Pair τ} (hp : p ∈ S.Zs) : S.label p0 (.root p) = p := by
  rw [label_root, if_pos hp]

theorem sysL_good (hS : S.OK) (hp0 : p0 ∈ S.Zs) (hP : S.Passes) :
    (S.sysL p0).Good S.σL S.nL fun m => (S.label p0 m).1 := by
  refine ⟨attPos_inj, fun a => ?_, attL_typ hS hp0, attPos_share, fun a => ?_,
    fun m => ⟨.self m, fun _ => rfl⟩, fun r hr m hact => ?_, fun t ht => ?_⟩
  · cases a with
    | self n => exact oneT_subset_atoms (label_sub hS hp0 n).1
    | wit n b c => exact (W_base hS (label_mem hS hp0 n) b c).1.subL
  · cases a with
    | self n =>
      obtain ⟨⟨h1, -⟩, -⟩ := S.mem_Z0.1 (S.Zs_subset_Z0 (label_mem hS hp0 n))
      exact (mem_piOf.1 h1).2
    | wit n b c => exact (W_base hS (label_mem hS hp0 n) b c).1.admL
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    exact ⟨.wit m true i, posN_zero m true i, W_witL hS (label_mem hS hp0 m) hi hact⟩
  · obtain ⟨p, hp, hlam⟩ := hP.1 t ht
    exact ⟨.root p, by rw [label_root_eq hp]; exact hlam⟩

theorem sysR_good (hS : S.OK) (hp0 : p0 ∈ S.Zs) (hP : S.Passes) :
    (S.sysR p0).Good S.σR S.nR fun m => (S.label p0 m).2 := by
  refine ⟨attPos_inj, fun a => ?_, attR_typ hS hp0, attPos_share, fun a => ?_,
    fun m => ⟨.self m, fun _ => rfl⟩, fun r hr m hact => ?_, fun t ht => ?_⟩
  · cases a with
    | self n => exact oneT_subset_atoms (label_sub hS hp0 n).2
    | wit n b c => exact (W_base hS (label_mem hS hp0 n) b c).1.subR
  · cases a with
    | self n =>
      obtain ⟨⟨-, h2⟩, -⟩ := S.mem_Z0.1 (S.Zs_subset_Z0 (label_mem hS hp0 n))
      exact (mem_piOf.1 h2).2
    | wit n b c => exact (W_base hS (label_mem hS hp0 n) b c).1.admR
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    exact ⟨.wit m false i, posN_zero m false i, W_witR hS (label_mem hS hp0 m) hi hact⟩
  · obtain ⟨p, hp, hlam⟩ := hP.2 t ht
    exact ⟨.root p, by rw [label_root_eq hp]; exact hlam⟩

theorem sys_agree (hS : S.OK) (hp0 : p0 ∈ S.Zs) :
    ∀ R ∈ S.σ0, (S.sysL p0).J R = (S.sysR p0).J R := by
  intro R hR
  funext t
  apply propext
  refine exists_congr fun a => exists_congr fun f => and_congr_right fun _ => ?_
  cases a with
  | self n =>
    show (⟨R, f⟩ : Σ R : (extV τ ℕ).Sym, Fin ((extV τ ℕ).arity R) → Fin 1) ∈
        oneT (S.label p0 n).1 ↔ ⟨R, f⟩ ∈ oneT (S.label p0 n).2
    rw [mem_oneT, mem_oneT]
    exact S.Z0_agree (S.Zs_subset_Z0 (label_mem hS hp0 n)) hR
  | wit n b c => exact (W_base hS (label_mem hS hp0 n) b c).1.agree ⟨R, f⟩ hR

/-- **005, Lemma `int:lem:fixed`, (⇐).** If the fixed point passes the test, the two normal forms
have a joint model. -/
theorem joint_of_passes (hS : S.OK) (hP : S.Passes) :
    ∃ JL JR : (extV τ ℕ).Interp (Node (Pair τ)), S.Joint JL JR := by
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hS.TL
  obtain ⟨p0, hp0, -⟩ := hP.1 t ht
  exact ⟨(S.sysL p0).J, (S.sysR p0).J, AttSys.holdsAll hS.L hS.arν (sysL_good hS hp0 hP),
    AttSys.holdsAll hS.R hS.arν (sysR_good hS hp0 hP), sys_agree hS hp0⟩

/-- **005, Lemma `int:lem:fixed`.** The two normal forms have a joint model iff the fixed point
passes the test. -/
theorem joint_iff_passes (hS : S.OK) :
    (∃ JL JR : (extV τ ℕ).Interp (Node (Pair τ)), S.Joint JL JR) ↔ S.Passes := by
  constructor
  · rintro ⟨JL, JR, hJ⟩
    exact passes_of_joint hS hJ (.root (∅, ∅))
  · exact joint_of_passes hS

end Setup

end UGF

end Dissertation
