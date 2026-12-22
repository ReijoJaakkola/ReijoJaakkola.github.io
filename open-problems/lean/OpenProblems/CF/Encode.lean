import OpenProblems.CF.Succinct

/-!
# 013: the formulas `P` and `R` of Proposition `exp:prop:dnf`

013 (`Counterfactual-Explanations-December-14-2026`), Section "Binary bounds with CNF outputs",
paragraphs "Representing vertices by subcubes" and "Subcube property".

For a succinct 3-CNF `C` with `m` index bits, `a` address bits and `g` gates, the point `x` has
`d = 12m + a + g` bits (`Succ.dd`): six blocks of `r = 2m` bits, one per part `(j, b)`, then the
address bits and the gate values. Bit `k` of half `h` of the block of part `p` is the symbol
`12k + 6h + (2j + b)` (`bitV`); the blocks interleave and occupy the symbols below `12m`. The
address bit `k` is the symbol `12m + k` and the value of gate `k` is `12m + a + k`.

* `vcode`: the code `(i, i)` of the vertex `v_{j,b,i}` in the block of `(j, b)`, a term of
  exactly `r` literals (`vcode_length`). The sentinel `(0ᵐ, 1ᵐ)` (`sentT`) is not a code when
  `m ≥ 1` (`not_tsat_vcode_sent`).
* `Pf`: some block has equal halves (`eval_Pf`). It ignores the address and gate bits
  (`Succ.varsLt_Pf`); every code implies it (`pf_of_vcode`), and every point of it satisfies some
  code (`vcode_of_pf`).
* `Succ.Rf`: one of the seven patterns of the first two families (`pats`, `pat`: the two active
  blocks have equal halves and equal indices, the four other blocks hold the sentinel), or the
  third family (`Succ.clauseR`): one constraint per gate (`Succ.gateOK`) and, for each output
  literal, its index in both halves of the block selected by its sign and the sentinel in the
  block of the opposite sign (`Succ.matchFml`).

`Succ.gapHyp` establishes the hypotheses `GapHyp` of inequality (1): the codes and `P`, `R ⊨ P`
(`Succ.pf_of_rf`), the subcube property (`subcube`), a representative for every edge
(`Succ.rep`), and that every point of `R` represents an edge (`Succ.represents`: the vertices
whose codes hold at the point are exactly the vertices of one edge). The lengths of `P` and `R`
are bounded in the file `Dnf` (`nodes_Pf_le`, `Succ.nodes_Rf_le`).
-/

namespace OpenProblems

namespace CF

open Fml

/-! ### Disjunctions and representation lengths -/

/-- `⋁fs`, written `f₁ ∨ (f₂ ∨ ⋯ ∨ ⊥)`. -/
def disj (fs : List Fml) : Fml := fs.foldr or bot

@[simp] theorem disj_nil : disj [] = bot := rfl

@[simp] theorem disj_cons (f : Fml) (fs : List Fml) : disj (f :: fs) = or f (disj fs) := rfl

theorem eval_disj (a : ℕ → Bool) (fs : List Fml) :
    (disj fs).eval a = true ↔ ∃ f ∈ fs, f.eval a = true := by
  induction fs with
  | nil => simp
  | cons f fs ih => simp [ih]

theorem eval_disj_map {α : Type} (l : List α) (F : α → Fml) (a : ℕ → Bool) :
    (disj (l.map F)).eval a = true ↔ ∃ x ∈ l, (F x).eval a = true := by
  rw [eval_disj]; simp

theorem mem_vars_disj {v : ℕ} (fs : List Fml) : v ∈ (disj fs).vars ↔ ∃ f ∈ fs, v ∈ f.vars := by
  induction fs with
  | nil => simp
  | cons f fs ih => simp [ih]

theorem nodes_disj (fs : List Fml) :
    (disj fs).nodes = (fs.map fun f => f.nodes + 1).sum + 1 := by
  induction fs with
  | nil => simp
  | cons f fs ih => simp only [disj_cons, nodes_or, ih, List.map_cons, List.sum_cons]; omega

theorem nodes_conj_le : ∀ fs : List Fml, (conj fs).nodes ≤ (fs.map fun f => f.nodes + 1).sum + 2
  | [] => by simp [conj]
  | [f] => by simp only [conj, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  | f :: g :: fs => by
      have := nodes_conj_le (g :: fs)
      simp only [conj, nodes_and, List.map_cons, List.sum_cons] at this ⊢
      omega

theorem sum_map_le {α : Type} (l : List α) (f : α → ℕ) (B : ℕ) (h : ∀ x ∈ l, f x ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem nodes_conj_map_le {α : Type} (l : List α) (F : α → Fml) (B : ℕ)
    (h : ∀ x ∈ l, (F x).nodes ≤ B) : (conj (l.map F)).nodes ≤ l.length * (B + 1) + 2 := by
  have h1 := nodes_conj_le (l.map F)
  rw [List.map_map] at h1
  have h2 := sum_map_le l ((fun f : Fml => f.nodes + 1) ∘ F) (B + 1)
    (fun x hx => by have := h x hx; simp only [Function.comp]; omega)
  omega

theorem nodes_disj_map_le {α : Type} (l : List α) (F : α → Fml) (B : ℕ)
    (h : ∀ x ∈ l, (F x).nodes ≤ B) : (disj (l.map F)).nodes ≤ l.length * (B + 1) + 1 := by
  rw [nodes_disj, List.map_map]
  have h2 := sum_map_le l ((fun f : Fml => f.nodes + 1) ∘ F) (B + 1)
    (fun x hx => by have := h x hx; simp only [Function.comp]; omega)
  omega

theorem nodes_iffFml (f g : Fml) : (iffFml f g).nodes = 2 * f.nodes + 2 * g.nodes + 5 := by
  simp only [iffFml, nodes_or, nodes_and, nodes_neg]; omega

theorem nodes_termFml_le : ∀ T : List Lit, (termFml T).nodes ≤ 3 * T.length + 2
  | [] => by simp [termFml]
  | [l] => by have := Lit.nodes_fml_le l; simp only [termFml, List.length_singleton]; omega
  | l :: l' :: ls => by
      have h1 := Lit.nodes_fml_le l
      have h2 := nodes_termFml_le (l' :: ls)
      simp only [termFml, nodes_and, List.length_cons] at h2 ⊢
      omega

/-- A two-input Boolean operation applied to two formulas, by its truth table. -/
def opFml (op : Bool → Bool → Bool) (f g : Fml) : Fml :=
  or (or (if op true true then and f g else bot) (if op true false then and f (neg g) else bot))
    (or (if op false true then and (neg f) g else bot)
      (if op false false then and (neg f) (neg g) else bot))

theorem eval_opFml (op : Bool → Bool → Bool) (f g : Fml) (a : ℕ → Bool) :
    (opFml op f g).eval a = op (f.eval a) (g.eval a) := by
  unfold opFml
  cases hf : f.eval a <;> cases hg : g.eval a <;> split_ifs with h1 h2 h3 h4 <;>
    simp_all

theorem nodes_opFml_le (op : Bool → Bool → Bool) {f g : Fml} (hf : f.nodes ≤ 1)
    (hg : g.nodes ≤ 1) : (opFml op f g).nodes ≤ 19 := by
  unfold opFml
  split_ifs <;> simp only [nodes_or, nodes_and, nodes_neg, nodes_bot] <;> omega

/-! ### Symbols below a bound -/

/-- All symbols of `f` are below `B`. -/
def VarsLt (B : ℕ) (f : Fml) : Prop := ∀ v ∈ f.vars, v < B

theorem varsLt_var {B v : ℕ} (h : v < B) : VarsLt B (var v) := by
  intro w hw
  rw [vars_var, Finset.mem_singleton] at hw
  rw [hw]; exact h

theorem varsLt_bot (B : ℕ) : VarsLt B bot := by
  intro w hw; simp at hw

theorem varsLt_neg {B : ℕ} {f : Fml} (h : VarsLt B f) : VarsLt B (neg f) := h

theorem varsLt_and {B : ℕ} {f g : Fml} (hf : VarsLt B f) (hg : VarsLt B g) :
    VarsLt B (and f g) := by
  intro w hw
  rw [vars_and, Finset.mem_union] at hw
  rcases hw with hw | hw
  · exact hf w hw
  · exact hg w hw

theorem varsLt_or {B : ℕ} {f g : Fml} (hf : VarsLt B f) (hg : VarsLt B g) :
    VarsLt B (or f g) := by
  intro w hw
  rw [vars_or, Finset.mem_union] at hw
  rcases hw with hw | hw
  · exact hf w hw
  · exact hg w hw

theorem varsLt_ite {B : ℕ} {c : Prop} [Decidable c] {f g : Fml} (hf : VarsLt B f)
    (hg : VarsLt B g) : VarsLt B (if c then f else g) := by
  split_ifs
  · exact hf
  · exact hg

theorem varsLt_iffFml {B : ℕ} {f g : Fml} (hf : VarsLt B f) (hg : VarsLt B g) :
    VarsLt B (iffFml f g) :=
  varsLt_or (varsLt_and hf hg) (varsLt_and (varsLt_neg hf) (varsLt_neg hg))

theorem varsLt_opFml {B : ℕ} (op : Bool → Bool → Bool) {f g : Fml} (hf : VarsLt B f)
    (hg : VarsLt B g) : VarsLt B (opFml op f g) :=
  varsLt_or
    (varsLt_or (varsLt_ite (varsLt_and hf hg) (varsLt_bot B))
      (varsLt_ite (varsLt_and hf (varsLt_neg hg)) (varsLt_bot B)))
    (varsLt_or (varsLt_ite (varsLt_and (varsLt_neg hf) hg) (varsLt_bot B))
      (varsLt_ite (varsLt_and (varsLt_neg hf) (varsLt_neg hg)) (varsLt_bot B)))

theorem varsLt_conj_map {α : Type} {B : ℕ} {l : List α} {F : α → Fml}
    (h : ∀ x ∈ l, VarsLt B (F x)) : VarsLt B (conj (l.map F)) := by
  intro w hw
  rw [mem_vars_conj] at hw
  obtain ⟨f, hf, hw⟩ := hw
  rw [List.mem_map] at hf
  obtain ⟨x, hx, rfl⟩ := hf
  exact h x hx w hw

theorem varsLt_disj_map {α : Type} {B : ℕ} {l : List α} {F : α → Fml}
    (h : ∀ x ∈ l, VarsLt B (F x)) : VarsLt B (disj (l.map F)) := by
  intro w hw
  rw [mem_vars_disj] at hw
  obtain ⟨f, hf, hw⟩ := hw
  rw [List.mem_map] at hf
  obtain ⟨x, hx, rfl⟩ := hf
  exact h x hx w hw

theorem varsLt_termFml {B : ℕ} {T : List Lit} (h : ∀ l ∈ T, l.1 < B) : VarsLt B (termFml T) := by
  intro w hw
  rw [mem_vars_termFml] at hw
  obtain ⟨l, hl, rfl⟩ := hw
  exact h l hl

/-! ### Blocks -/

/-- The index `2j + b` of the part `(j, b)`. -/
def pidx (p : Fin 3 × Bool) : ℕ := 2 * p.1.val + p.2.toNat

theorem pidx_lt (p : Fin 3 × Bool) : pidx p < 6 := by
  rcases p with ⟨j, b⟩
  have := j.isLt
  cases b <;> simp only [pidx, Bool.toNat_false, Bool.toNat_true] <;> omega

theorem pidx_inj {p q : Fin 3 × Bool} (h : pidx p = pidx q) : p = q := by
  rcases p with ⟨j, b⟩
  rcases q with ⟨j', b'⟩
  simp only [pidx] at h
  cases b <;> cases b' <;> simp only [Bool.toNat_false, Bool.toNat_true] at h
  · rw [show j = j' from Fin.ext (by omega)]
  · omega
  · omega
  · rw [show j = j' from Fin.ext (by omega)]

/-- The part with index `n`. -/
def partOf (n : ℕ) : Fin 3 × Bool :=
  (⟨n / 2 % 3, Nat.mod_lt _ (by norm_num)⟩, decide (n % 2 = 1))

theorem partOf_pidx (p : Fin 3 × Bool) : partOf (pidx p) = p := by
  rcases p with ⟨j, b⟩
  have hj := j.isLt
  have h1 : (2 * j.val + b.toNat) / 2 % 3 = j.val := by
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  have h2 : decide ((2 * j.val + b.toNat) % 2 = 1) = b := by
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, decide_eq_true_eq,
      decide_eq_false_iff_not] <;> omega
  simp only [partOf, pidx, Prod.mk.injEq]
  exact ⟨Fin.ext h1, h2⟩

/-- The symbol of bit `k` of half `h` (`h = 0, 1`) of the block of part `p`. -/
def bitV (p : Fin 3 × Bool) (h k : ℕ) : ℕ := 12 * k + 6 * h + pidx p

theorem bitV_inj {p q : Fin 3 × Bool} {h h' k k' : ℕ} (hh : h < 2) (hh' : h' < 2)
    (he : bitV p h k = bitV q h' k') : p = q ∧ h = h' ∧ k = k' := by
  have hp := pidx_lt p
  have hq := pidx_lt q
  simp only [bitV] at he
  exact ⟨pidx_inj (by omega), by omega, by omega⟩

theorem bitV_lt (p : Fin 3 × Bool) {h k m : ℕ} (hh : h < 2) (hk : k < m) :
    bitV p h k < 12 * m := by
  have := pidx_lt p
  simp only [bitV]
  omega

theorem bitV_ne (p : Fin 3 × Bool) (k : ℕ) : bitV p 0 k ≠ bitV p 1 k := by
  simp only [bitV]; omega

/-- The code of the vertex `v_{j,b,i}`: both halves of the block of `(j, b)` hold `i`. -/
def vcode (m : ℕ) (u : Succ.Vtx m) : List Lit :=
  (List.finRange m).map (fun k : Fin m => (bitV (u.1, u.2.1) 0 k, u.2.2 k)) ++
    (List.finRange m).map (fun k : Fin m => (bitV (u.1, u.2.1) 1 k, u.2.2 k))

theorem tsat_vcode {m : ℕ} {a : ℕ → Bool} {u : Succ.Vtx m} :
    TSat a (vcode m u) ↔
      ∀ k : Fin m, a (bitV (u.1, u.2.1) 0 k) = u.2.2 k ∧ a (bitV (u.1, u.2.1) 1 k) = u.2.2 k := by
  simp only [TSat, vcode, List.mem_append, List.mem_map, List.mem_finRange, true_and]
  constructor
  · intro h k
    exact ⟨h _ (Or.inl ⟨k, rfl⟩), h _ (Or.inr ⟨k, rfl⟩)⟩
  · rintro h l (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact (h k).1
    · exact (h k).2

theorem vcode_length (m : ℕ) (u : Succ.Vtx m) : (vcode m u).length = 2 * m := by
  simp only [vcode, List.length_append, List.length_map, List.length_finRange]; omega

theorem vcode_nodup (m : ℕ) (u : Succ.Vtx m) : (vcode m u).Nodup := by
  rw [vcode, List.nodup_append]
  refine ⟨List.Nodup.map (fun k k' he => ?_) (List.nodup_finRange m),
    List.Nodup.map (fun k k' he => ?_) (List.nodup_finRange m), ?_⟩
  · exact Fin.ext (bitV_inj (by norm_num) (by norm_num) (congrArg Prod.fst he)).2.2
  · exact Fin.ext (bitV_inj (by norm_num) (by norm_num) (congrArg Prod.fst he)).2.2
  · simp only [List.mem_map, List.mem_finRange, true_and]
    rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ he
    have := (bitV_inj (by norm_num) (by norm_num) (congrArg Prod.fst he)).2.1
    omega

theorem vcode_lt {m : ℕ} {u : Succ.Vtx m} {l : Lit} (hl : l ∈ vcode m u) : l.1 < 12 * m := by
  simp only [vcode, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hl
  rcases hl with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact bitV_lt _ (by norm_num) k.isLt
  · exact bitV_lt _ (by norm_num) k.isLt

/-- The sentinel `(0ᵐ, 1ᵐ)` in the block of part `p`. -/
def sentT (m : ℕ) (p : Fin 3 × Bool) : List Lit :=
  (List.finRange m).map (fun k : Fin m => (bitV p 0 k, false)) ++
    (List.finRange m).map (fun k : Fin m => (bitV p 1 k, true))

theorem tsat_sentT {m : ℕ} {a : ℕ → Bool} {p : Fin 3 × Bool} :
    TSat a (sentT m p) ↔ ∀ k : Fin m, a (bitV p 0 k) = false ∧ a (bitV p 1 k) = true := by
  simp only [TSat, sentT, List.mem_append, List.mem_map, List.mem_finRange, true_and]
  constructor
  · intro h k
    exact ⟨h _ (Or.inl ⟨k, rfl⟩), h _ (Or.inr ⟨k, rfl⟩)⟩
  · rintro h l (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact (h k).1
    · exact (h k).2

theorem sentT_length (m : ℕ) (p : Fin 3 × Bool) : (sentT m p).length = 2 * m := by
  simp only [sentT, List.length_append, List.length_map, List.length_finRange]; omega

theorem sentT_lt {m : ℕ} {p : Fin 3 × Bool} {l : Lit} (hl : l ∈ sentT m p) : l.1 < 12 * m := by
  simp only [sentT, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hl
  rcases hl with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact bitV_lt _ (by norm_num) k.isLt
  · exact bitV_lt _ (by norm_num) k.isLt

/-- For `m ≥ 1` the sentinel is not a code. -/
theorem not_tsat_vcode_sent {m : ℕ} (hm : 1 ≤ m) {a : ℕ → Bool} {u : Succ.Vtx m}
    (hs : TSat a (sentT m (u.1, u.2.1))) : ¬ TSat a (vcode m u) := by
  intro hc
  have h1 := tsat_vcode.1 hc ⟨0, hm⟩
  have h2 := tsat_sentT.1 hs ⟨0, hm⟩
  exact Bool.noConfusion ((h2.1.symm.trans h1.1).trans (h1.2.symm.trans h2.2))

/-- A vertex is determined by its part and index. -/
theorem vtx_eq {m : ℕ} {u : Succ.Vtx m} {p : Fin 3 × Bool} {i : Fin m → Bool}
    (h1 : (u.1, u.2.1) = p) (h2 : u.2.2 = i) : u = (p.1, p.2, i) := by
  rcases u with ⟨j, b, i'⟩
  subst h1 h2
  rfl

/-! ### The predicate `P` -/

/-- The six parts. -/
def parts : List (Fin 3 × Bool) :=
  [(0, false), (0, true), (1, false), (1, true), (2, false), (2, true)]

theorem mem_parts : ∀ p : Fin 3 × Bool, p ∈ parts := by decide

theorem parts_nodup : parts.Nodup := by decide

theorem parts_length : parts.length = 6 := rfl

/-- `EQ_p`: the block of part `p` has equal halves. -/
def eqBlk (m : ℕ) (p : Fin 3 × Bool) : Fml :=
  conj ((List.finRange m).map fun k : Fin m => iffFml (var (bitV p 0 k)) (var (bitV p 1 k)))

theorem eval_eqBlk {m : ℕ} {p : Fin 3 × Bool} {a : ℕ → Bool} :
    (eqBlk m p).eval a = true ↔ ∀ k : Fin m, a (bitV p 0 k) = a (bitV p 1 k) := by
  rw [eqBlk, eval_conj_map]; simp [eval_iffFml]

/-- `P`: some block has equal halves. -/
def Pf (m : ℕ) : Fml := disj (parts.map (eqBlk m))

theorem eval_Pf {m : ℕ} {a : ℕ → Bool} :
    (Pf m).eval a = true ↔ ∃ p : Fin 3 × Bool, ∀ k : Fin m, a (bitV p 0 k) = a (bitV p 1 k) := by
  rw [Pf, eval_disj_map]
  constructor
  · rintro ⟨p, -, h⟩; exact ⟨p, eval_eqBlk.1 h⟩
  · rintro ⟨p, h⟩; exact ⟨p, mem_parts p, eval_eqBlk.2 h⟩

/-- The codes imply `P`. -/
theorem pf_of_vcode {m : ℕ} {a : ℕ → Bool} {u : Succ.Vtx m} (h : TSat a (vcode m u)) :
    (Pf m).eval a = true :=
  eval_Pf.2 ⟨(u.1, u.2.1), fun k => by rw [(tsat_vcode.1 h k).1, (tsat_vcode.1 h k).2]⟩

/-- Every point of `P` satisfies a code. -/
theorem vcode_of_pf {m : ℕ} {a : ℕ → Bool} (h : (Pf m).eval a = true) :
    ∃ u : Succ.Vtx m, TSat a (vcode m u) := by
  obtain ⟨⟨j, b⟩, hp⟩ := eval_Pf.1 h
  exact ⟨(j, b, fun k => a (bitV (j, b) 0 k)), tsat_vcode.2 fun k => ⟨rfl, (hp k).symm⟩⟩

/-! ### The subcube property -/

/-- A model of a term that does not force `u = w` can be changed at `u` or `w` to separate
them. -/
theorem exists_flip {T : List Lit} {a : ℕ → Bool} (ha : TSat a T) {u w : ℕ} (huw : u ≠ w)
    (hnf : ¬ ∃ c, (u, c) ∈ T ∧ (w, c) ∈ T) :
    ∃ a', TSat a' T ∧ a' u ≠ a' w ∧ ∀ v, v ≠ u → v ≠ w → a' v = a v := by
  by_cases hne : a u = a w
  · have hfree : ∀ v, (v, a v) ∉ T → ∀ c, (v, c) ∉ T := by
      intro v hv c hc
      have := ha _ hc
      simp only at this
      rw [this] at hv
      exact hv hc
    by_cases hu : (u, a u) ∈ T
    · have hw : (w, a w) ∉ T := fun hw => hnf ⟨a u, hu, by rw [hne]; exact hw⟩
      refine ⟨Function.update a w (!a w), fun l hl => ?_, ?_,
        fun v _ hv => Function.update_of_ne hv _ _⟩
      · have : l.1 ≠ w := fun h => hfree w hw l.2 (by rw [← h]; exact hl)
        rw [Function.update_of_ne this]
        exact ha l hl
      · rw [Function.update_of_ne huw, Function.update_self, hne]
        cases a w <;> decide
    · refine ⟨Function.update a u (!a u), fun l hl => ?_, ?_,
        fun v hv _ => Function.update_of_ne hv _ _⟩
      · have : l.1 ≠ u := fun h => hfree u hu l.2 (by rw [← h]; exact hl)
        rw [Function.update_of_ne this]
        exact ha l hl
      · rw [Function.update_of_ne (Ne.symm huw), Function.update_self, hne]
        cases a w <;> decide
  · exact ⟨a, ha, hne, fun _ _ _ => rfl⟩

/-- A consistent term that forces none of finitely many disjoint pairs to be equal has a model
separating all of them. -/
theorem exists_unequal {T : List Lit} (hT : Consistent T) :
    ∀ L : List (ℕ × ℕ), (∀ q ∈ L, q.1 ≠ q.2) →
      L.Pairwise (fun q q' => q.1 ≠ q'.1 ∧ q.1 ≠ q'.2 ∧ q.2 ≠ q'.1 ∧ q.2 ≠ q'.2) →
      (∀ q ∈ L, ¬ ∃ c, (q.1, c) ∈ T ∧ (q.2, c) ∈ T) →
      ∃ a, TSat a T ∧ ∀ q ∈ L, a q.1 ≠ a q.2
  | [], _, _, _ => ⟨tval T, tsat_tval hT, by simp⟩
  | q :: L, h1, h2, h3 => by
      obtain ⟨a, ha, haL⟩ := exists_unequal hT L
        (fun q' hq' => h1 q' (List.mem_cons_of_mem _ hq')) (List.Pairwise.of_cons h2)
        (fun q' hq' => h3 q' (List.mem_cons_of_mem _ hq'))
      obtain ⟨a', ha', hq, hrest⟩ :=
        exists_flip ha (h1 q (List.mem_cons_self ..)) (h3 q (List.mem_cons_self ..))
      refine ⟨a', ha', fun q' hq' => ?_⟩
      rcases List.mem_cons.1 hq' with rfl | hq'
      · exact hq
      · have hd := List.rel_of_pairwise_cons h2 hq'
        rw [hrest q'.1 (Ne.symm hd.1) (Ne.symm hd.2.2.1),
          hrest q'.2 (Ne.symm hd.2.1) (Ne.symm hd.2.2.2)]
        exact haL q' hq'

/-- **Subcube property.** A consistent term implying `P` contains the code of some vertex. -/
theorem subcube (m : ℕ) (T : List Lit) (hT : Consistent T)
    (hP : ∀ a, TSat a T → (Pf m).eval a = true) : ∃ u : Succ.Vtx m, ∀ l ∈ vcode m u, l ∈ T := by
  by_contra hno
  have hκ : ∀ p : Fin 3 × Bool, ∃ k : Fin m, ¬ ∃ c, (bitV p 0 k, c) ∈ T ∧ (bitV p 1 k, c) ∈ T := by
    rintro ⟨j, b⟩
    by_contra hall
    have hall' : ∀ k : Fin m, ∃ c, (bitV (j, b) 0 k, c) ∈ T ∧ (bitV (j, b) 1 k, c) ∈ T := by
      intro k
      by_contra hk
      exact hall ⟨k, hk⟩
    choose c hc using hall'
    refine hno ⟨(j, b, c), fun l hl => ?_⟩
    simp only [vcode, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hl
    rcases hl with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact (hc k).1
    · exact (hc k).2
  choose κ hκ using hκ
  let L := parts.map fun p => (bitV p 0 (κ p), bitV p 1 (κ p))
  have h1 : ∀ q ∈ L, q.1 ≠ q.2 := by
    simp only [L, List.mem_map]
    rintro _ ⟨p, -, rfl⟩
    exact bitV_ne p _
  have h2 : L.Pairwise (fun q q' => q.1 ≠ q'.1 ∧ q.1 ≠ q'.2 ∧ q.2 ≠ q'.1 ∧ q.2 ≠ q'.2) := by
    simp only [L]
    rw [List.pairwise_map]
    refine parts_nodup.pairwise_of_forall_ne fun p _ q _ hpq => ?_
    exact ⟨fun h => hpq (bitV_inj (by norm_num) (by norm_num) h).1,
      fun h => hpq (bitV_inj (by norm_num) (by norm_num) h).1,
      fun h => hpq (bitV_inj (by norm_num) (by norm_num) h).1,
      fun h => hpq (bitV_inj (by norm_num) (by norm_num) h).1⟩
  have h3 : ∀ q ∈ L, ¬ ∃ c, (q.1, c) ∈ T ∧ (q.2, c) ∈ T := by
    simp only [L, List.mem_map]
    rintro _ ⟨p, -, rfl⟩
    exact hκ p
  obtain ⟨a, ha, hne⟩ := exists_unequal hT L h1 h2 h3
  obtain ⟨p, hp⟩ := eval_Pf.1 (hP a ha)
  exact hne _ (List.mem_map.2 ⟨p, mem_parts p, rfl⟩) (hp (κ p))

/-! ### The patterns of the first two families -/

/-- The first halves of the blocks of `p` and `q` agree. -/
def sameIdx (m : ℕ) (p q : Fin 3 × Bool) : Fml :=
  conj ((List.finRange m).map fun k : Fin m => iffFml (var (bitV p 0 k)) (var (bitV q 0 k)))

theorem eval_sameIdx {m : ℕ} {p q : Fin 3 × Bool} {a : ℕ → Bool} :
    (sameIdx m p q).eval a = true ↔ ∀ k : Fin m, a (bitV p 0 k) = a (bitV q 0 k) := by
  rw [sameIdx, eval_conj_map]; simp [eval_iffFml]

/-- The sentinel in every block other than those of `p` and `q`. -/
def sentOthers (m : ℕ) (p q : Fin 3 × Bool) : Fml :=
  conj ((parts.filter fun r => r ≠ p ∧ r ≠ q).map fun r => termFml (sentT m r))

theorem eval_sentOthers {m : ℕ} {p q : Fin 3 × Bool} {a : ℕ → Bool} :
    (sentOthers m p q).eval a = true ↔ ∀ r, r ≠ p → r ≠ q → TSat a (sentT m r) := by
  rw [sentOthers, eval_conj_map]
  simp only [List.mem_filter, decide_eq_true_eq, eval_termFml]
  constructor
  · intro h r hp hq
    exact h r ⟨mem_parts r, hp, hq⟩
  · rintro h r ⟨-, hp, hq⟩
    exact h r hp hq

/-- The pattern of the edge with active parts `p` and `q`. -/
def pat (m : ℕ) (p q : Fin 3 × Bool) : Fml :=
  and (and (eqBlk m p) (eqBlk m q)) (and (sameIdx m p q) (sentOthers m p q))

/-- The seven patterns: `{v_{j,0,i}, v_{j,1,i}}` and `{v_{1,b,i}, v_{j,1-b,i}}` (`j = 2, 3`),
with positions numbered `0, 1, 2`. -/
def pats : List ((Fin 3 × Bool) × (Fin 3 × Bool)) :=
  [((0, false), (0, true)), ((1, false), (1, true)), ((2, false), (2, true)),
    ((0, false), (1, true)), ((0, true), (1, false)), ((0, false), (2, true)),
    ((0, true), (2, false))]

theorem pats_spec : ∀ pq ∈ pats, (pq.1.1 = pq.2.1 ∧ pq.1.2 = false ∧ pq.2.2 = true) ∨
    (pq.1.1 = 0 ∧ pq.2.1 ≠ 0 ∧ pq.2.2 = !pq.1.2) := by decide

theorem pats_fam1 : ∀ j : Fin 3, ((j, false), (j, true)) ∈ pats := by decide

theorem pats_fam2 : ∀ (j : Fin 3) (b : Bool), j ≠ 0 → ((0, b), (j, !b)) ∈ pats := by decide

/-! ### Representatives -/

/-- `i k` for `k < m`, `false` above. -/
def finApp {m : ℕ} (i : Fin m → Bool) (n : ℕ) : Bool := if h : n < m then i ⟨n, h⟩ else false

/-- The bit `(h, k)` of a block holding the code of `i` (`some i`) or the sentinel (`none`). -/
def blockBit {m : ℕ} : Option (Fin m → Bool) → ℕ → ℕ → Bool
  | some i, _, k => finApp i k
  | none, h, _ => decide (h = 1)

theorem blockBit_some {m : ℕ} (i : Fin m → Bool) (h : ℕ) (k : Fin m) :
    blockBit (some i) h k = i k := by
  simp [blockBit, finApp, k.isLt]

/-- The point whose block of part `p` holds `val p` and whose symbol `12m + w` holds `wire w`. -/
def repX (m : ℕ) (val : Fin 3 × Bool → Option (Fin m → Bool)) (wire : ℕ → Bool) (v : ℕ) : Bool :=
  if v < 12 * m then blockBit (val (partOf (v % 6))) (v % 12 / 6) (v / 12) else wire (v - 12 * m)

theorem repX_bitV {m : ℕ} (val : Fin 3 × Bool → Option (Fin m → Bool)) (wire : ℕ → Bool)
    (p : Fin 3 × Bool) {h : ℕ} (hh : h < 2) (k : Fin m) :
    repX m val wire (bitV p h k) = blockBit (val p) h k := by
  have hp := pidx_lt p
  have hk := k.isLt
  have hlt : bitV p h k < 12 * m := bitV_lt p hh hk
  have h1 : bitV p h k % 6 = pidx p := by simp only [bitV]; omega
  have h2 : bitV p h k % 12 / 6 = h := by simp only [bitV]; omega
  have h3 : bitV p h k / 12 = k := by simp only [bitV]; omega
  simp only [repX, hlt, ↓reduceIte, h1, h2, h3, partOf_pidx]

theorem repX_wire {m : ℕ} (val : Fin 3 × Bool → Option (Fin m → Bool)) (wire : ℕ → Bool)
    (w : ℕ) : repX m val wire (12 * m + w) = wire w := by
  simp only [repX, show ¬ (12 * m + w < 12 * m) by omega, ↓reduceIte]
  congr 1; omega

theorem tsat_repX_vcode {m : ℕ} (hm : 1 ≤ m) (val : Fin 3 × Bool → Option (Fin m → Bool))
    (wire : ℕ → Bool) (u : Succ.Vtx m) :
    TSat (repX m val wire) (vcode m u) ↔ val (u.1, u.2.1) = some u.2.2 := by
  rw [tsat_vcode]
  simp only [repX_bitV val wire _ (by norm_num : 0 < 2), repX_bitV val wire _ (by norm_num : 1 < 2)]
  constructor
  · intro h
    cases hv : val (u.1, u.2.1) with
    | none =>
      obtain ⟨h1, h2⟩ := h ⟨0, hm⟩
      rw [hv] at h1 h2
      simp only [blockBit] at h1 h2
      rw [← h1] at h2
      simp at h2
    | some i =>
      congr 1
      funext k
      have := (h k).1
      rw [hv, blockBit_some] at this
      exact this
  · intro hv k
    rw [hv, blockBit_some, blockBit_some]
    exact ⟨rfl, rfl⟩

theorem tsat_repX_sentT {m : ℕ} (val : Fin 3 × Bool → Option (Fin m → Bool)) (wire : ℕ → Bool)
    {p : Fin 3 × Bool} (hv : val p = none) : TSat (repX m val wire) (sentT m p) := by
  rw [tsat_sentT]
  intro k
  rw [repX_bitV val wire p (by norm_num) k, repX_bitV val wire p (by norm_num) k, hv]
  simp [blockBit]

/-- The values of the representative of the edge with active parts `p`, `q` and index `i`. -/
def patVal {m : ℕ} (p q : Fin 3 × Bool) (i : Fin m → Bool) :
    Fin 3 × Bool → Option (Fin m → Bool) :=
  fun r => if r = p ∨ r = q then some i else none

theorem pat_rep {m : ℕ} (hm : 1 ≤ m) (p q : Fin 3 × Bool) (i : Fin m → Bool) :
    (pat m p q).eval (repX m (patVal p q i) fun _ => false) = true ∧
      ∀ u : Succ.Vtx m, TSat (repX m (patVal p q i) fun _ => false) (vcode m u) →
        u = (p.1, p.2, i) ∨ u = (q.1, q.2, i) := by
  have hp : patVal p q i p = some i := by simp [patVal]
  have hq : patVal p q i q = some i := by simp [patVal]
  refine ⟨?_, fun u hu => ?_⟩
  · simp only [pat, eval_and, Bool.and_eq_true, eval_eqBlk, eval_sameIdx, eval_sentOthers]
    refine ⟨⟨fun k => ?_, fun k => ?_⟩, fun k => ?_, fun r hrp hrq => ?_⟩
    · simp only [repX_bitV _ _ _ (by norm_num : (0 : ℕ) < 2),
        repX_bitV _ _ _ (by norm_num : (1 : ℕ) < 2), hp, blockBit_some]
    · simp only [repX_bitV _ _ _ (by norm_num : (0 : ℕ) < 2),
        repX_bitV _ _ _ (by norm_num : (1 : ℕ) < 2), hq, blockBit_some]
    · simp only [repX_bitV _ _ _ (by norm_num : (0 : ℕ) < 2), hp, hq, blockBit_some]
    · exact tsat_repX_sentT _ _ (by simp [patVal, hrp, hrq])
  · rw [tsat_repX_vcode hm] at hu
    simp only [patVal] at hu
    split_ifs at hu with h
    · have hi : u.2.2 = i := (Option.some.inj hu).symm
      rcases h with h | h
      · exact Or.inl (vtx_eq h hi)
      · exact Or.inr (vtx_eq h hi)

namespace Succ

variable (C : Succ)

/-! ### The third family -/

/-- `d`: the number of bits of `x`. -/
def dd : ℕ := 12 * C.m + C.a + C.gates.length

/-- Wire `w` read from `x`: the symbol `12m + w`, or `⊥` for a missing wire. -/
def wireFml (w : ℕ) : Fml := if w < C.a + C.gates.length then var (12 * C.m + w) else bot

/-- Input `w` of gate `k`: an earlier wire, `⊥` otherwise. -/
def gateIn (k w : ℕ) : Fml := if w < C.a + k then var (12 * C.m + w) else bot

/-- `GateOK`: one local truth-table constraint per gate on the address and gate values. -/
def gateOK : Fml :=
  conj ((List.finRange C.gates.length).map fun k : Fin C.gates.length =>
    iffFml (var (12 * C.m + C.a + k))
      (opFml (C.gates.get k).op (C.gateIn k (C.gates.get k).i) (C.gateIn k (C.gates.get k).j)))

/-- The address read from `x`. -/
def addr (x : ℕ → Bool) : ℕ → Bool := fun k => x (12 * C.m + k)

theorem eval_wireFml (w : ℕ) (x : ℕ → Bool) :
    (C.wireFml w).eval x = if w < C.a + C.gates.length then x (12 * C.m + w) else false := by
  unfold wireFml; split_ifs <;> rfl

theorem eval_gateIn (k w : ℕ) (x : ℕ → Bool) :
    (C.gateIn k w).eval x = if w < C.a + k then x (12 * C.m + w) else false := by
  unfold gateIn; split_ifs <;> rfl

theorem eval_gateOK (x : ℕ → Bool) :
    C.gateOK.eval x = true ↔ ∀ k : Fin C.gates.length,
      x (12 * C.m + C.a + k) = (C.gates.get k).op ((C.gateIn k (C.gates.get k).i).eval x)
        ((C.gateIn k (C.gates.get k).j).eval x) := by
  rw [gateOK, eval_conj_map]
  simp only [List.mem_finRange, true_implies, eval_iffFml, eval_var, eval_opFml]

/-- Under `GateOK` the symbols `12m + w` carry the wire values of the circuit on the address. -/
theorem eval_wireFml_of_gateOK {x : ℕ → Bool} (hx : C.gateOK.eval x = true) (w : ℕ) :
    (C.wireFml w).eval x = C.wv (C.addr x) w := by
  rw [eval_gateOK] at hx
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rw [eval_wireFml]
    by_cases hwg : w < C.a + C.gates.length
    · simp only [hwg, ↓reduceIte]
      by_cases hwa : w < C.a
      · rw [C.wv_lt _ hwa]; rfl
      · obtain ⟨k, rfl⟩ : ∃ k, w = C.a + k := ⟨w - C.a, by omega⟩
        have hk : k < C.gates.length := by omega
        rw [C.wv_gate _ hk]
        have hxk := hx ⟨k, hk⟩
        simp only [List.get_eq_getElem] at hxk
        rw [show 12 * C.m + (C.a + k) = 12 * C.m + C.a + k by omega, hxk]
        have hin : ∀ v, (C.gateIn k v).eval x =
            if v < C.a + k then C.wv (C.addr x) v else false := by
          intro v
          rw [eval_gateIn]
          by_cases hv : v < C.a + k
          · simp only [hv, ↓reduceIte]
            have := ih v hv
            rw [eval_wireFml] at this
            simp only [show v < C.a + C.gates.length by omega, ↓reduceIte] at this
            exact this
          · simp only [hv, ↓reduceIte]
        rw [hin, hin]
    · simp only [hwg, ↓reduceIte]
      rw [C.wv_ge _ (by omega)]

/-- The circuit depends only on the first `a` bits of the address. -/
theorem wv_congr {c c' : ℕ → Bool} (h : ∀ k < C.a, c k = c' k) (w : ℕ) : C.wv c w = C.wv c' w := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases hwa : w < C.a
    · rw [C.wv_lt _ hwa, C.wv_lt _ hwa, h w hwa]
    · by_cases hwg : w < C.a + C.gates.length
      · obtain ⟨k, rfl⟩ : ∃ k, w = C.a + k := ⟨w - C.a, by omega⟩
        have hk : k < C.gates.length := by omega
        rw [C.wv_gate _ hk, C.wv_gate _ hk]
        have hin : ∀ v, (if v < C.a + k then C.wv c v else false) =
            (if v < C.a + k then C.wv c' v else false) := by
          intro v
          by_cases hv : v < C.a + k
          · simp only [hv, ↓reduceIte]; exact ih v hv
          · simp only [hv, ↓reduceIte]
        rw [hin, hin]
      · rw [C.wv_ge _ (by omega), C.wv_ge _ (by omega)]

/-- Index bit `k` of output literal `j`. -/
def outIdx (j : Fin 3) (k : Fin C.m) : Fml := C.wireFml (C.idx j k)

/-- The sign of output literal `j`. -/
def outSgn (j : Fin 3) : Fml := C.wireFml (C.sgn j)

end Succ

/-- Both halves of the block of `p` equal the formulas `F k`, bit by bit. -/
def blkIs (m : ℕ) (p : Fin 3 × Bool) (F : Fin m → Fml) : Fml :=
  conj ((List.finRange m).map fun k : Fin m =>
    and (iffFml (var (bitV p 0 k)) (F k)) (iffFml (var (bitV p 1 k)) (F k)))

theorem eval_blkIs {m : ℕ} {p : Fin 3 × Bool} {F : Fin m → Fml} {a : ℕ → Bool} :
    (blkIs m p F).eval a = true ↔
      ∀ k : Fin m, a (bitV p 0 k) = (F k).eval a ∧ a (bitV p 1 k) = (F k).eval a := by
  rw [blkIs, eval_conj_map]; simp [eval_iffFml]

namespace Succ

variable (C : Succ)

/-- Output literal `j` matched to the block of its sign, with the sentinel in the block of the
opposite sign. -/
def matchFml (j : Fin 3) : Fml :=
  or (and (C.outSgn j) (and (blkIs C.m (j, true) (C.outIdx j)) (termFml (sentT C.m (j, false)))))
    (and (neg (C.outSgn j))
      (and (blkIs C.m (j, false) (C.outIdx j)) (termFml (sentT C.m (j, true)))))

/-- The third family: `GateOK` and the three output literals. -/
def clauseR : Fml := and C.gateOK (conj ((List.finRange 3).map C.matchFml))

/-- `R`: the seven patterns or the third family. -/
def Rf : Fml := or (disj (pats.map fun pq => pat C.m pq.1 pq.2)) C.clauseR

theorem eval_matchFml_of_gateOK {x : ℕ → Bool} (hx : C.gateOK.eval x = true) (j : Fin 3) :
    (C.matchFml j).eval x = true ↔
      TSat x (vcode C.m (j, C.sg (C.addr x) j, C.ix (C.addr x) j)) ∧
        TSat x (sentT C.m (j, !C.sg (C.addr x) j)) := by
  have hs : (C.outSgn j).eval x = C.sg (C.addr x) j := C.eval_wireFml_of_gateOK hx _
  have hi : ∀ k, (C.outIdx j k).eval x = C.ix (C.addr x) j k :=
    fun k => C.eval_wireFml_of_gateOK hx _
  simp only [matchFml, eval_or, eval_and, eval_neg, Bool.or_eq_true, Bool.and_eq_true, hs,
    eval_blkIs, hi, eval_termFml, tsat_vcode]
  cases C.sg (C.addr x) j <;> simp

/-- The values of the representative of the clause at address `c`. -/
def clauseVal (c : ℕ → Bool) : Fin 3 × Bool → Option (Fin C.m → Bool) :=
  fun r => if r.2 = C.sg c r.1 then some (C.ix c r.1) else none

theorem clause_rep (hm : 1 ≤ C.m) (c : ℕ → Bool) :
    C.clauseR.eval (repX C.m (C.clauseVal c) (C.wv c)) = true ∧
      ∀ u, TSat (repX C.m (C.clauseVal c) (C.wv c)) (vcode C.m u) → u ∈ C.clauseEdge c := by
  set x := repX C.m (C.clauseVal c) (C.wv c) with hxdef
  have hw : ∀ w, x (12 * C.m + w) = C.wv c w := fun w => repX_wire _ _ w
  have hgate : C.gateOK.eval x = true := by
    rw [eval_gateOK]
    intro k
    rw [C.eval_gateIn, C.eval_gateIn]
    have := C.wv_gate c k.isLt
    simp only [List.get_eq_getElem]
    rw [show 12 * C.m + C.a + ↑k = 12 * C.m + (C.a + ↑k) by omega, hw, this]
    congr 1
    · split_ifs <;> simp [hw]
    · split_ifs <;> simp [hw]
  have haddr : ∀ w, C.wv (C.addr x) w = C.wv c w := by
    apply C.wv_congr
    intro k hk
    simp only [addr, hw, C.wv_lt _ hk]
  have hsg : ∀ j, C.sg (C.addr x) j = C.sg c j := fun j => haddr _
  have hix : ∀ j, C.ix (C.addr x) j = C.ix c j := fun j => funext fun k => haddr _
  refine ⟨?_, fun u hu => ?_⟩
  · simp only [clauseR, eval_and, Bool.and_eq_true, eval_conj_map, List.mem_finRange,
      true_implies]
    refine ⟨hgate, fun j => (C.eval_matchFml_of_gateOK hgate j).2 ⟨?_, ?_⟩⟩
    · rw [hsg, hix, tsat_repX_vcode hm]
      simp [clauseVal]
    · rw [hsg]
      exact tsat_repX_sentT _ _ (by simp [clauseVal])
  · rw [tsat_repX_vcode hm] at hu
    simp only [clauseVal] at hu
    split_ifs at hu with h
    have hi : C.ix c u.1 = u.2.2 := Option.some.inj hu
    simp only [clauseEdge, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨u.1, ?_⟩
    rcases u with ⟨j, b, i⟩
    simp only at h hi
    rw [h, hi]

/-- **Every edge has a representative**: a point of `R` whose satisfied codes are vertices of the
edge. -/
theorem rep (hm : 1 ≤ C.m) (e : Finset (Vtx C.m)) (he : C.IsEdge e) :
    ∃ x, C.Rf.eval x = true ∧ ∀ u, TSat x (vcode C.m u) → u ∈ e := by
  have hpat : ∀ pq ∈ pats, ∀ x, (pat C.m pq.1 pq.2).eval x = true → C.Rf.eval x = true := by
    intro pq hpq x hx
    rw [Rf, eval_or, Bool.or_eq_true, eval_disj_map]
    exact Or.inl ⟨pq, hpq, hx⟩
  rcases he with ⟨j, i, rfl⟩ | ⟨j, i, b, hj, rfl⟩ | ⟨c, rfl⟩
  · obtain ⟨h1, h2⟩ := pat_rep hm (j, false) (j, true) i
    refine ⟨_, hpat _ (pats_fam1 j) _ h1, fun u hu => ?_⟩
    rcases h2 u hu with rfl | rfl <;> simp
  · obtain ⟨h1, h2⟩ := pat_rep hm (0, b) (j, !b) i
    refine ⟨_, hpat _ (pats_fam2 j b hj) _ h1, fun u hu => ?_⟩
    rcases h2 u hu with rfl | rfl <;> simp
  · obtain ⟨h1, h2⟩ := C.clause_rep hm c
    refine ⟨_, ?_, h2⟩
    rw [Rf, eval_or, Bool.or_eq_true]
    exact Or.inr h1

/-- **Every point of `R` represents an edge**: the vertices whose codes hold at the point are
exactly the vertices of one edge. -/
theorem represents (hm : 1 ≤ C.m) {x : ℕ → Bool} (hx : C.Rf.eval x = true) :
    ∃ e, C.IsEdge e ∧ ∀ u, TSat x (vcode C.m u) ↔ u ∈ e := by
  rw [Rf, eval_or, Bool.or_eq_true, eval_disj_map] at hx
  rcases hx with ⟨⟨p, q⟩, hpq, hpat⟩ | hcl
  · simp only [pat, eval_and, Bool.and_eq_true, eval_eqBlk, eval_sameIdx,
      eval_sentOthers] at hpat
    obtain ⟨⟨hp, hq⟩, hsame, hsent⟩ := hpat
    let i : Fin C.m → Bool := fun k => x (bitV p 0 k)
    have hne : p ≠ q := by
      rcases pats_spec _ hpq with h | h
      · intro he; rw [he] at h; simp only at h; rw [h.2.1] at h; exact Bool.noConfusion h.2.2
      · intro he; rw [he] at h; exact h.2.1 h.1
    refine ⟨{(p.1, p.2, i), (q.1, q.2, i)}, ?_, fun u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
    · rcases pats_spec _ hpq with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · refine Or.inl ⟨p.1, i, ?_⟩
        simp only at h1 h2 h3
        rw [h2, ← h1, h3]
      · refine Or.inr (Or.inl ⟨q.1, i, p.2, h2, ?_⟩)
        simp only at h1 h2 h3
        rw [h1, h3]
    · rw [Finset.mem_insert, Finset.mem_singleton]
      have hcode := tsat_vcode.1 hu
      by_cases hup : (u.1, u.2.1) = p
      · refine Or.inl (vtx_eq hup (funext fun k => ?_))
        have := (hcode k).1
        rw [hup] at this
        exact this.symm
      · by_cases huq : (u.1, u.2.1) = q
        · refine Or.inr (vtx_eq huq (funext fun k => ?_))
          have := (hcode k).1
          rw [huq] at this
          rw [← this, ← hsame k]
        · exact absurd hu (not_tsat_vcode_sent hm (hsent _ hup huq))
    · rw [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [tsat_vcode]
      rcases hu with rfl | rfl
      · intro k
        exact ⟨rfl, (hp k).symm⟩
      · intro k
        exact ⟨(hsame k).symm, ((hq k).symm.trans (hsame k).symm)⟩
  · simp only [clauseR, eval_and, Bool.and_eq_true, eval_conj_map, List.mem_finRange,
      true_implies] at hcl
    obtain ⟨hgate, hmatch⟩ := hcl
    have hj := fun j => (C.eval_matchFml_of_gateOK hgate j).1 (hmatch j)
    refine ⟨C.clauseEdge (C.addr x), Or.inr (Or.inr ⟨_, rfl⟩), fun u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
    · simp only [clauseEdge, Finset.mem_image, Finset.mem_univ, true_and]
      rcases u with ⟨j, b, i⟩
      refine ⟨j, ?_⟩
      have hcode := tsat_vcode.1 hu
      by_cases hb : b = C.sg (C.addr x) j
      · subst hb
        have hcode' := tsat_vcode.1 (hj j).1
        have : C.ix (C.addr x) j = i := funext fun k => by
          have h1 := (hcode k).1
          have h2 := (hcode' k).1
          simp only at h1 h2
          rw [← h1, ← h2]
        rw [this]
      · exfalso
        have hb' : b = !C.sg (C.addr x) j := by
          cases b <;> cases h : C.sg (C.addr x) j <;> simp_all
        have hs := (hj j).2
        rw [← hb'] at hs
        exact not_tsat_vcode_sent hm hs hu
    · simp only [clauseEdge, Finset.mem_image, Finset.mem_univ, true_and] at hu
      obtain ⟨j, rfl⟩ := hu
      exact (hj j).1

/-! ### The hypotheses of inequality (1) -/

theorem varsLt_wireFml (w : ℕ) : VarsLt C.dd (C.wireFml w) := by
  unfold wireFml dd
  split_ifs with h
  · exact varsLt_var (by omega)
  · exact varsLt_bot _

theorem varsLt_Pf (m B : ℕ) (hB : 12 * m ≤ B) : VarsLt B (Pf m) :=
  varsLt_disj_map fun p _ => varsLt_conj_map fun k _ =>
    varsLt_iffFml (varsLt_var (lt_of_lt_of_le (bitV_lt p (by norm_num) k.isLt) hB))
      (varsLt_var (lt_of_lt_of_le (bitV_lt p (by norm_num) k.isLt) hB))

theorem varsLt_sent (m B : ℕ) (hB : 12 * m ≤ B) (p : Fin 3 × Bool) :
    VarsLt B (termFml (sentT m p)) :=
  varsLt_termFml fun _ hl => lt_of_lt_of_le (sentT_lt hl) hB

theorem varsLt_Rf : VarsLt C.dd C.Rf := by
  have hB : 12 * C.m ≤ C.dd := by unfold dd; omega
  have hbit : ∀ p (h : ℕ) (k : Fin C.m), h < 2 → VarsLt C.dd (var (bitV p h k)) :=
    fun p h k hh => varsLt_var (lt_of_lt_of_le (bitV_lt p hh k.isLt) hB)
  refine varsLt_or (varsLt_disj_map fun pq _ => ?_) (varsLt_and ?_ (varsLt_conj_map fun j _ => ?_))
  · refine varsLt_and (varsLt_and ?_ ?_) (varsLt_and ?_ ?_)
    · exact varsLt_conj_map fun k _ => varsLt_iffFml (hbit _ 0 k (by norm_num))
        (hbit _ 1 k (by norm_num))
    · exact varsLt_conj_map fun k _ => varsLt_iffFml (hbit _ 0 k (by norm_num))
        (hbit _ 1 k (by norm_num))
    · exact varsLt_conj_map fun k _ => varsLt_iffFml (hbit _ 0 k (by norm_num))
        (hbit _ 0 k (by norm_num))
    · exact varsLt_conj_map fun r _ => varsLt_sent C.m C.dd hB r
  · refine varsLt_conj_map fun k _ => varsLt_iffFml (varsLt_var ?_) (varsLt_opFml _ ?_ ?_)
    · have := k.isLt; unfold dd; omega
    · unfold gateIn; split_ifs with h
      · exact varsLt_var (by have := k.isLt; unfold dd; omega)
      · exact varsLt_bot _
    · unfold gateIn; split_ifs with h
      · exact varsLt_var (by have := k.isLt; unfold dd; omega)
      · exact varsLt_bot _
  · have hblk : ∀ b, VarsLt C.dd (blkIs C.m (j, b) (C.outIdx j)) := fun b =>
      varsLt_conj_map fun k _ => varsLt_and
        (varsLt_iffFml (hbit _ 0 k (by norm_num)) (C.varsLt_wireFml _))
        (varsLt_iffFml (hbit _ 1 k (by norm_num)) (C.varsLt_wireFml _))
    exact varsLt_or
      (varsLt_and (C.varsLt_wireFml _) (varsLt_and (hblk true) (varsLt_sent C.m C.dd hB _)))
      (varsLt_and (varsLt_neg (C.varsLt_wireFml _))
        (varsLt_and (hblk false) (varsLt_sent C.m C.dd hB _)))

/-- `R ⊨ P`. -/
theorem pf_of_rf {x : ℕ → Bool} (hx : C.Rf.eval x = true) : (Pf C.m).eval x = true := by
  rw [Rf, eval_or, Bool.or_eq_true, eval_disj_map] at hx
  rcases hx with ⟨pq, -, hpat⟩ | hcl
  · simp only [pat, eval_and, Bool.and_eq_true] at hpat
    exact eval_Pf.2 ⟨pq.1, eval_eqBlk.1 hpat.1.1⟩
  · simp only [clauseR, eval_and, Bool.and_eq_true, eval_conj_map, List.mem_finRange,
      true_implies] at hcl
    exact pf_of_vcode ((C.eval_matchFml_of_gateOK hcl.1 0).1 (hcl.2 0)).1

/-- The hypotheses of inequality (1) hold for the construction, with `r = 2m` and `d = 12m + a + g`. -/
theorem gapHyp (hm : 1 ≤ C.m) : GapHyp C.IsEdge (vcode C.m) (Pf C.m) C.Rf C.dd (2 * C.m) where
  varsP := varsLt_Pf C.m C.dd (by unfold dd; omega)
  varsR := C.varsLt_Rf
  code_vars := fun _ _ hl => lt_of_lt_of_le (vcode_lt hl) (by unfold dd; omega)
  code_len := fun u => vcode_length C.m u
  code_nodup := fun u => vcode_nodup C.m u
  code_P := fun _ _ h => pf_of_vcode h
  P_code := fun _ h => vcode_of_pf h
  R_P := fun _ h => C.pf_of_rf h
  subcube := fun T hT hP => subcube C.m T hT hP
  rep := fun e he => C.rep hm e he
  cover := fun x hx => by
    obtain ⟨e, he, hiff⟩ := C.represents hm hx
    exact ⟨e, he, fun u hu => (hiff u).2 hu⟩

end Succ

end CF

end OpenProblems
