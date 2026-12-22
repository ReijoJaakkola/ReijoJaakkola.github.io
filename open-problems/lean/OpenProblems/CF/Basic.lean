import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
# 013: propositional formulas and the counterfactual problems

013 (`Counterfactual-Explanations-December-14-2026`), paragraphs "Decision problem" and
"Shortest implicants". Propositional formulas `Fml` are built from `⊥`, the proposition symbols
`0, 1, 2, …`, negation, conjunction and disjunction. `Fml.size` counts the occurrences of
proposition symbols, as in the manuscript: `size ⊥ = 0`, `size p = 1`, negation preserves size,
and conjunction and disjunction add sizes. `⊤ = ¬⊥` (`Fml.top`). `Fml.nodes` counts all nodes of
the syntax tree; it is the length of the representation, used for the size of certificates.

An instance (`Inst`) is a finite list `S` of formulas and two formulas `φ`, `ψ`. With
`s = ⋀S`, `A = φ ∧ ¬ψ` and `B = ¬φ ∧ ψ`, a triple `(θ, θ', χ)` with `E = θ ∧ χ` and
`E' = θ' ∧ χ` is feasible (`Feasible`) when

  `s ⊨ E`, `E ⊨ A`, `E' ⊨ B` and (`E'` satisfiable ↔ `s` satisfiable),

and for the difference problem also `E ⊨ s`. Its cost is `size θ + size θ' + size χ`. The threshold
question `Yes O π I k` asks for a feasible triple of cost at most `k` whose three formulas belong
to the output class `O`: all formulas (`Arb`) or CNF formulas (`IsCNF`, the formulas `cnfFml C`
of clause lists `C`). `opt` is the minimum cost, `⊤` when no triple is feasible.

A term is a consistent list of literals. `si F` is the fewest literals in a term implying `F`
(`⊤` for unsatisfiable `F`), and `dnf G` is the fewest literal occurrences in a DNF equivalent to
`G` over the variables of `G`. Entailment is decidable by evaluation on the finitely many
assignments to the variables involved (`entails_iff_fin`), so `Feasible` is a finitary,
decidable condition.
-/

namespace OpenProblems

namespace CF

/-- Propositional formulas over the proposition symbols `0, 1, 2, …`. -/
inductive Fml where
  | bot : Fml
  | var (v : ℕ) : Fml
  | neg (f : Fml) : Fml
  | and (f g : Fml) : Fml
  | or (f g : Fml) : Fml
  deriving DecidableEq

namespace Fml

/-- `⊤ = ¬⊥`. -/
def top : Fml := neg bot

/-- The truth value of a formula under an assignment. -/
def eval (a : ℕ → Bool) : Fml → Bool
  | bot => false
  | var v => a v
  | neg f => !eval a f
  | and f g => eval a f && eval a g
  | or f g => eval a f || eval a g

/-- The size of the manuscript: the number of occurrences of proposition symbols. -/
def size : Fml → ℕ
  | bot => 0
  | var _ => 1
  | neg f => size f
  | and f g => size f + size g
  | or f g => size f + size g

/-- The number of nodes of the syntax tree, the length of the representation. -/
def nodes : Fml → ℕ
  | bot => 1
  | var _ => 1
  | neg f => nodes f + 1
  | and f g => nodes f + nodes g + 1
  | or f g => nodes f + nodes g + 1

/-- The proposition symbols occurring in a formula. -/
def vars : Fml → Finset ℕ
  | bot => ∅
  | var v => {v}
  | neg f => vars f
  | and f g => vars f ∪ vars g
  | or f g => vars f ∪ vars g

@[simp] theorem eval_bot (a : ℕ → Bool) : eval a bot = false := rfl
@[simp] theorem eval_var (a : ℕ → Bool) (v : ℕ) : eval a (var v) = a v := rfl
@[simp] theorem eval_neg (a : ℕ → Bool) (f : Fml) : eval a (neg f) = !eval a f := rfl
@[simp] theorem eval_and (a : ℕ → Bool) (f g : Fml) :
    eval a (and f g) = (eval a f && eval a g) := rfl
@[simp] theorem eval_or (a : ℕ → Bool) (f g : Fml) :
    eval a (or f g) = (eval a f || eval a g) := rfl
@[simp] theorem eval_top (a : ℕ → Bool) : eval a top = true := rfl

@[simp] theorem size_bot : size bot = 0 := rfl
@[simp] theorem size_var (v : ℕ) : size (var v) = 1 := rfl
@[simp] theorem size_neg (f : Fml) : size (neg f) = size f := rfl
@[simp] theorem size_and (f g : Fml) : size (and f g) = size f + size g := rfl
@[simp] theorem size_or (f g : Fml) : size (or f g) = size f + size g := rfl
@[simp] theorem size_top : size top = 0 := rfl

@[simp] theorem nodes_bot : nodes bot = 1 := rfl
@[simp] theorem nodes_var (v : ℕ) : nodes (var v) = 1 := rfl
@[simp] theorem nodes_neg (f : Fml) : nodes (neg f) = nodes f + 1 := rfl
@[simp] theorem nodes_and (f g : Fml) : nodes (and f g) = nodes f + nodes g + 1 := rfl
@[simp] theorem nodes_or (f g : Fml) : nodes (or f g) = nodes f + nodes g + 1 := rfl
@[simp] theorem nodes_top : nodes top = 2 := rfl

@[simp] theorem vars_bot : vars bot = ∅ := rfl
@[simp] theorem vars_var (v : ℕ) : vars (var v) = {v} := rfl
@[simp] theorem vars_neg (f : Fml) : vars (neg f) = vars f := rfl
@[simp] theorem vars_and (f g : Fml) : vars (and f g) = vars f ∪ vars g := rfl
@[simp] theorem vars_or (f g : Fml) : vars (or f g) = vars f ∪ vars g := rfl
@[simp] theorem vars_top : vars top = ∅ := rfl

/-- The value of a formula depends only on its variables. -/
theorem eval_congr {a b : ℕ → Bool} :
    ∀ {f : Fml}, (∀ v ∈ f.vars, a v = b v) → f.eval a = f.eval b
  | bot, _ => rfl
  | var v, h => h v (by simp)
  | neg f, h => by simp only [eval_neg, eval_congr (f := f) h]
  | and f g, h => by
      simp only [eval_and]
      rw [eval_congr (f := f) (fun v hv => h v (by simp [hv])),
        eval_congr (f := g) (fun v hv => h v (by simp [hv]))]
  | or f g, h => by
      simp only [eval_or]
      rw [eval_congr (f := f) (fun v hv => h v (by simp [hv])),
        eval_congr (f := g) (fun v hv => h v (by simp [hv]))]

/-- Different variables occur at least once each. -/
theorem card_vars_le_size : ∀ f : Fml, f.vars.card ≤ f.size
  | bot => by simp
  | var v => by simp
  | neg f => card_vars_le_size f
  | and f g => by
      have := card_vars_le_size f
      have := card_vars_le_size g
      have := Finset.card_union_le f.vars g.vars
      simp only [vars_and, size_and]; omega
  | or f g => by
      have := card_vars_le_size f
      have := card_vars_le_size g
      have := Finset.card_union_le f.vars g.vars
      simp only [vars_or, size_or]; omega

/-! ### Satisfiability and entailment -/

/-- `f` is satisfiable. -/
def Sat (f : Fml) : Prop := ∃ a, f.eval a = true

/-- `f ⊨ g`. -/
def Entails (f g : Fml) : Prop := ∀ a, f.eval a = true → g.eval a = true

/-- `f ≡ g`. -/
def Equiv (f g : Fml) : Prop := ∀ a, f.eval a = g.eval a

theorem Entails.trans {f g h : Fml} (h₁ : Entails f g) (h₂ : Entails g h) : Entails f h :=
  fun a ha => h₂ a (h₁ a ha)

theorem Equiv.entails {f g : Fml} (h : Equiv f g) : Entails f g :=
  fun a ha => (h a) ▸ ha

theorem Equiv.symm {f g : Fml} (h : Equiv f g) : Equiv g f := fun a => (h a).symm

/-! ### Substitution of truth values -/

/-- Replace each symbol `v` with `σ v = some b` by the constant `b` (`⊤` or `⊥`). -/
def subst (σ : ℕ → Option Bool) : Fml → Fml
  | bot => bot
  | var v =>
    match σ v with
    | none => var v
    | some true => top
    | some false => bot
  | neg f => neg (subst σ f)
  | and f g => and (subst σ f) (subst σ g)
  | or f g => or (subst σ f) (subst σ g)

theorem eval_subst (σ : ℕ → Option Bool) (a : ℕ → Bool) :
    ∀ f : Fml, (subst σ f).eval a = f.eval (fun v => (σ v).getD (a v))
  | bot => rfl
  | var v => by
      unfold subst
      split <;> simp_all
  | neg f => by simp only [subst, eval_neg, eval_subst σ a f]
  | and f g => by simp only [subst, eval_and, eval_subst σ a f, eval_subst σ a g]
  | or f g => by simp only [subst, eval_or, eval_subst σ a f, eval_subst σ a g]

theorem size_subst_le (σ : ℕ → Option Bool) : ∀ f : Fml, (subst σ f).size ≤ f.size
  | bot => le_rfl
  | var v => by
      unfold subst
      split <;> simp
  | neg f => size_subst_le σ f
  | and f g => by
      have := size_subst_le σ f; have := size_subst_le σ g
      simp only [subst, size_and]; omega
  | or f g => by
      have := size_subst_le σ f; have := size_subst_le σ g
      simp only [subst, size_or]; omega

theorem mem_vars_subst {σ : ℕ → Option Bool} {v : ℕ} :
    ∀ {f : Fml}, v ∈ (subst σ f).vars → v ∈ f.vars ∧ σ v = none
  | bot, h => by simp [subst] at h
  | var w, h => by
      unfold subst at h
      split at h
      · simp only [vars_var, Finset.mem_singleton] at h
        subst h
        exact ⟨by simp, by assumption⟩
      · simp at h
      · simp at h
  | neg f, h => mem_vars_subst (f := f) h
  | and f g, h => by
      simp only [subst, vars_and, Finset.mem_union] at h ⊢
      rcases h with h | h
      · exact ⟨Or.inl (mem_vars_subst h).1, (mem_vars_subst h).2⟩
      · exact ⟨Or.inr (mem_vars_subst h).1, (mem_vars_subst h).2⟩
  | or f g, h => by
      simp only [subst, vars_or, Finset.mem_union] at h ⊢
      rcases h with h | h
      · exact ⟨Or.inl (mem_vars_subst h).1, (mem_vars_subst h).2⟩
      · exact ⟨Or.inr (mem_vars_subst h).1, (mem_vars_subst h).2⟩

/-! ### Occurrences by polarity -/

/-- `occ p b f`: the number of occurrences of `p` in `f` under an even (`b = true`) or odd
(`b = false`) number of negations. -/
def occ (p : ℕ) : Bool → Fml → ℕ
  | _, bot => 0
  | b, var v => if v = p ∧ b = true then 1 else 0
  | b, neg f => occ p (!b) f
  | b, and f g => occ p b f + occ p b g
  | b, or f g => occ p b f + occ p b g

/-- The number of occurrences of symbols other than `p`. -/
def sizeOff (p : ℕ) : Fml → ℕ
  | bot => 0
  | var v => if v = p then 0 else 1
  | neg f => sizeOff p f
  | and f g => sizeOff p f + sizeOff p g
  | or f g => sizeOff p f + sizeOff p g

theorem size_eq_occ (p : ℕ) : ∀ (b : Bool) (f : Fml), f.size = f.sizeOff p + f.occ p b + f.occ p (!b)
  | b, bot => rfl
  | b, var v => by
      by_cases hv : v = p <;> cases b <;> simp [sizeOff, occ, hv]
  | b, neg f => by
      have := size_eq_occ p (!b) f
      simp only [Bool.not_not] at this
      simp only [size_neg, sizeOff, occ, Bool.not_not]; omega
  | b, and f g => by
      have := size_eq_occ p b f; have := size_eq_occ p b g
      simp only [size_and, sizeOff, occ]; omega
  | b, or f g => by
      have := size_eq_occ p b f; have := size_eq_occ p b g
      simp only [size_or, sizeOff, occ]; omega

theorem card_erase_vars_le (p : ℕ) : ∀ f : Fml, (f.vars.erase p).card ≤ f.sizeOff p
  | bot => by simp
  | var v => by
      by_cases hv : v = p
      · subst hv; simp [sizeOff]
      · simp only [sizeOff, hv]
        exact Finset.card_erase_le.trans (by simp)
  | neg f => card_erase_vars_le p f
  | and f g => by
      have := card_erase_vars_le p f; have := card_erase_vars_le p g
      have := Finset.card_union_le (f.vars.erase p) (g.vars.erase p)
      simp only [vars_and, Finset.erase_union_distrib, sizeOff]; omega
  | or f g => by
      have := card_erase_vars_le p f; have := card_erase_vars_le p g
      have := Finset.card_union_le (f.vars.erase p) (g.vars.erase p)
      simp only [vars_or, Finset.erase_union_distrib, sizeOff]; omega

/-- A formula without negative occurrences of `p` is monotone in `p`, and one without positive
occurrences is antitone: if `f` has no occurrence of `p` of polarity `!b`, then changing the value
of `p` from `!b` to `b` preserves truth. -/
theorem eval_update_of_occ {p : ℕ} {a : ℕ → Bool} :
    ∀ (b : Bool) (f : Fml), f.occ p (!b) = 0 →
      f.eval (Function.update a p (!b)) = true → f.eval (Function.update a p b) = true
  | b, bot, _, h => h
  | b, var v, h0, h => by
      by_cases hv : v = p
      · subst hv
        cases b
        · simp [occ] at h0
        · simp at h
      · simpa [Function.update_of_ne hv] using h
  | b, neg f, h0, h => by
      simp only [occ, Bool.not_not] at h0
      have ih := eval_update_of_occ (a := a) (!b) f (by simpa using h0)
      simp only [Bool.not_not] at ih
      simp only [eval_neg, Bool.not_eq_true'] at h ⊢
      by_contra hc
      simp only [Bool.not_eq_false] at hc
      rw [ih hc] at h
      exact Bool.noConfusion h
  | b, and f g, h0, h => by
      simp only [occ] at h0
      simp only [eval_and, Bool.and_eq_true] at h ⊢
      exact ⟨eval_update_of_occ b f (by omega) h.1, eval_update_of_occ b g (by omega) h.2⟩
  | b, or f g, h0, h => by
      simp only [occ] at h0
      simp only [eval_or, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (eval_update_of_occ b f (by omega) h)
      · exact Or.inr (eval_update_of_occ b g (by omega) h)

/-- A symbol of positive count occurs. -/
theorem mem_vars_of_occ {p : ℕ} : ∀ {b : Bool} {f : Fml}, f.occ p b ≠ 0 → p ∈ f.vars
  | _, bot, h => by simp [occ] at h
  | b, var v, h => by
      by_cases hv : v = p
      · simp [hv]
      · simp [occ, hv] at h
  | b, neg f, h => mem_vars_of_occ (b := !b) (f := f) h
  | b, and f g, h => by
      simp only [occ] at h
      simp only [vars_and, Finset.mem_union]
      by_cases hf : f.occ p b = 0
      · exact Or.inr (mem_vars_of_occ (b := b) (by omega))
      · exact Or.inl (mem_vars_of_occ hf)
  | b, or f g, h => by
      simp only [occ] at h
      simp only [vars_or, Finset.mem_union]
      by_cases hf : f.occ p b = 0
      · exact Or.inr (mem_vars_of_occ (b := b) (by omega))
      · exact Or.inl (mem_vars_of_occ hf)

end Fml

open Fml

/-! ### Finite evaluation -/

/-- The assignment that extends `β : V → Bool` by `false`. -/
def ext {V : Finset ℕ} (β : V → Bool) : ℕ → Bool :=
  fun v => if h : v ∈ V then β ⟨v, h⟩ else false

theorem ext_restrict {V : Finset ℕ} (a : ℕ → Bool) {v : ℕ} (hv : v ∈ V) :
    ext (fun w : V => a w.1) v = a v := by
  simp [ext, hv]

/-- Entailment is decided by the assignments to the finitely many variables involved. -/
theorem entails_iff_fin (f g : Fml) :
    Entails f g ↔ ∀ β : (f.vars ∪ g.vars : Finset ℕ) → Bool,
      f.eval (ext β) = true → g.eval (ext β) = true := by
  constructor
  · exact fun h β => h _
  · intro h a ha
    have key : ∀ h' : Fml, h'.vars ⊆ f.vars ∪ g.vars →
        h'.eval (ext (fun w : (f.vars ∪ g.vars : Finset ℕ) => a w.1)) = h'.eval a :=
      fun h' hs => eval_congr (fun v hv => ext_restrict a (hs hv))
    have := h (fun w => a w.1)
    rw [key f Finset.subset_union_left, key g Finset.subset_union_right] at this
    exact this ha

/-- Satisfiability is decided by the assignments to the variables. -/
theorem sat_iff_fin (f : Fml) : f.Sat ↔ ∃ β : f.vars → Bool, f.eval (ext β) = true := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun w => a w.1, ?_⟩
    rw [eval_congr (fun v hv => ext_restrict a hv)]
    exact ha
  · rintro ⟨β, hβ⟩
    exact ⟨_, hβ⟩

instance (f g : Fml) : Decidable (Entails f g) := decidable_of_iff _ (entails_iff_fin f g).symm

instance (f : Fml) : Decidable f.Sat := decidable_of_iff _ (sat_iff_fin f).symm

/-! ### Literals, terms, clauses -/

/-- A literal: a symbol and the value that makes the literal true. -/
abbrev Lit := ℕ × Bool

/-- The literal as a formula: `p` or `¬p`. -/
def Lit.fml : Lit → Fml
  | (v, true) => var v
  | (v, false) => neg (var v)

@[simp] theorem Lit.eval_fml (a : ℕ → Bool) (l : Lit) : l.fml.eval a = true ↔ a l.1 = l.2 := by
  rcases l with ⟨v, _ | _⟩ <;> simp [Lit.fml]

@[simp] theorem Lit.size_fml (l : Lit) : l.fml.size = 1 := by
  rcases l with ⟨v, _ | _⟩ <;> rfl

@[simp] theorem Lit.vars_fml (l : Lit) : l.fml.vars = {l.1} := by
  rcases l with ⟨v, _ | _⟩ <;> rfl

theorem Lit.nodes_fml_le (l : Lit) : l.fml.nodes ≤ 2 := by
  rcases l with ⟨v, _ | _⟩ <;> simp [Lit.fml]

/-- A list of literals all true at `a` (a term holds). -/
def TSat (a : ℕ → Bool) (T : List Lit) : Prop := ∀ l ∈ T, a l.1 = l.2

/-- Some literal of the list is true at `a` (a clause holds). -/
def CSat (a : ℕ → Bool) (c : List Lit) : Prop := ∃ l ∈ c, a l.1 = l.2

/-- No two literals of the list are complementary. -/
def Consistent (T : List Lit) : Prop := ∀ l ∈ T, ∀ l' ∈ T, l.1 = l'.1 → l.2 = l'.2

/-- The assignment that makes a term true and every other symbol false. -/
def tval (T : List Lit) (v : ℕ) : Bool := decide ((v, true) ∈ T)

theorem tsat_tval {T : List Lit} (hT : Consistent T) : TSat (tval T) T := by
  rintro ⟨v, b⟩ hl
  cases b
  · simp only [tval, decide_eq_false_iff_not]
    intro ht
    exact Bool.noConfusion (hT _ hl _ ht rfl)
  · simpa [tval] using hl

theorem consistent_of_tsat {a : ℕ → Bool} {T : List Lit} (h : TSat a T) : Consistent T :=
  fun l hl l' hl' he => by rw [← h l hl, ← h l' hl', he]

/-- The total number of literal occurrences of a list of clauses or terms. -/
def lits (C : List (List Lit)) : ℕ := (C.map List.length).sum

@[simp] theorem lits_nil : lits [] = 0 := rfl
@[simp] theorem lits_cons (c : List Lit) (C : List (List Lit)) :
    lits (c :: C) = c.length + lits C := by simp [lits]
@[simp] theorem lits_append (C D : List (List Lit)) : lits (C ++ D) = lits C + lits D := by
  simp [lits]

/-! ### CNF and DNF -/

/-- A clause as a formula: `⊥` for the empty clause, otherwise `l₁ ∨ (l₂ ∨ ⋯)`. -/
def clauseFml : List Lit → Fml
  | [] => bot
  | [l] => l.fml
  | l :: l' :: ls => or l.fml (clauseFml (l' :: ls))

/-- A list of clauses as a CNF formula: `⊤` for the empty list, otherwise `C₁ ∧ (C₂ ∧ ⋯)`. -/
def cnfFml : List (List Lit) → Fml
  | [] => top
  | [c] => clauseFml c
  | c :: c' :: cs => and (clauseFml c) (cnfFml (c' :: cs))

theorem eval_clauseFml (a : ℕ → Bool) :
    ∀ c : List Lit, (clauseFml c).eval a = true ↔ CSat a c
  | [] => by simp [clauseFml, CSat]
  | [l] => by simp [clauseFml, CSat]
  | l :: l' :: ls => by
      simp only [clauseFml, eval_or, Bool.or_eq_true, Lit.eval_fml]
      rw [eval_clauseFml a (l' :: ls)]
      simp [CSat]

theorem eval_cnfFml (a : ℕ → Bool) :
    ∀ C : List (List Lit), (cnfFml C).eval a = true ↔ ∀ c ∈ C, CSat a c
  | [] => by simp [cnfFml]
  | [c] => by simp [cnfFml, eval_clauseFml]
  | c :: c' :: cs => by
      simp only [cnfFml, eval_and, Bool.and_eq_true]
      rw [eval_clauseFml, eval_cnfFml a (c' :: cs)]
      simp

theorem size_clauseFml : ∀ c : List Lit, (clauseFml c).size = c.length
  | [] => rfl
  | [l] => by simp [clauseFml]
  | l :: l' :: ls => by
      simp only [clauseFml, size_or, Lit.size_fml]
      rw [size_clauseFml (l' :: ls)]
      simp [Nat.add_comm]

theorem size_cnfFml : ∀ C : List (List Lit), (cnfFml C).size = lits C
  | [] => rfl
  | [c] => by simp [cnfFml, size_clauseFml]
  | c :: c' :: cs => by
      simp only [cnfFml, size_and]
      rw [size_clauseFml, size_cnfFml (c' :: cs)]
      simp

theorem mem_vars_clauseFml {v : ℕ} :
    ∀ c : List Lit, v ∈ (clauseFml c).vars ↔ ∃ l ∈ c, l.1 = v
  | [] => by simp [clauseFml]
  | [l] => by simp [clauseFml, eq_comm]
  | l :: l' :: ls => by
      simp only [clauseFml, vars_or, Finset.mem_union, Lit.vars_fml, Finset.mem_singleton]
      rw [mem_vars_clauseFml (l' :: ls)]
      simp [eq_comm]

theorem mem_vars_cnfFml {v : ℕ} :
    ∀ C : List (List Lit), v ∈ (cnfFml C).vars ↔ ∃ c ∈ C, ∃ l ∈ c, l.1 = v
  | [] => by simp [cnfFml]
  | [c] => by simp [cnfFml, mem_vars_clauseFml]
  | c :: c' :: cs => by
      simp only [cnfFml, vars_and, Finset.mem_union]
      rw [mem_vars_clauseFml, mem_vars_cnfFml (c' :: cs)]
      simp

/-- A list of terms holds as a DNF: some term holds. -/
def DSat (a : ℕ → Bool) (D : List (List Lit)) : Prop := ∃ T ∈ D, TSat a T

/-! ### Conjunction of a list -/

/-- `⋀S`: `⊤` for the empty list, otherwise `f₁ ∧ (f₂ ∧ ⋯)`. -/
def conj : List Fml → Fml
  | [] => top
  | [f] => f
  | f :: g :: fs => and f (conj (g :: fs))

theorem eval_conj (a : ℕ → Bool) :
    ∀ S : List Fml, (conj S).eval a = true ↔ ∀ f ∈ S, f.eval a = true
  | [] => by simp [conj]
  | [f] => by simp [conj]
  | f :: g :: fs => by
      simp only [conj, eval_and, Bool.and_eq_true]
      rw [eval_conj a (g :: fs)]
      simp

theorem size_conj : ∀ S : List Fml, (conj S).size = (S.map size).sum
  | [] => rfl
  | [f] => by simp [conj]
  | f :: g :: fs => by
      simp only [conj, size_and]
      rw [size_conj (g :: fs)]
      simp

theorem mem_vars_conj {v : ℕ} : ∀ S : List Fml, v ∈ (conj S).vars ↔ ∃ f ∈ S, v ∈ f.vars
  | [] => by simp [conj]
  | [f] => by simp [conj]
  | f :: g :: fs => by
      simp only [conj, vars_and, Finset.mem_union]
      rw [mem_vars_conj (g :: fs)]
      simp

/-! ### The counterfactual problems -/

/-- An input: a finite list `S` of formulas and the formulas `φ` and `ψ`. -/
structure Inst where
  S : List Fml
  φ : Fml
  ψ : Fml

namespace Inst

/-- `s = ⋀S`. -/
def s (I : Inst) : Fml := conj I.S

/-- `A = φ ∧ ¬ψ`. -/
def A (I : Inst) : Fml := and I.φ (neg I.ψ)

/-- `B = ¬φ ∧ ψ`. -/
def B (I : Inst) : Fml := and (neg I.φ) I.ψ

/-- The input vocabulary. -/
def vars (I : Inst) : Finset ℕ := I.s.vars ∪ I.φ.vars ∪ I.ψ.vars

/-- The length of the input. -/
def nodes (I : Inst) : ℕ := (I.S.map Fml.nodes).sum + I.φ.nodes + I.ψ.nodes

theorem vars_s_sub (I : Inst) : I.s.vars ⊆ I.vars := fun _ h => by simp [vars, h]

theorem vars_A_sub (I : Inst) : I.A.vars ⊆ I.vars := by
  intro v h
  simp only [A, vars_and, vars_neg, Finset.mem_union] at h
  simp only [vars, Finset.mem_union]
  tauto

theorem vars_B_sub (I : Inst) : I.B.vars ⊆ I.vars := by
  intro v h
  simp only [B, vars_and, vars_neg, Finset.mem_union] at h
  simp only [vars, Finset.mem_union]
  tauto

/-- `A ∧ B` is inconsistent. -/
theorem not_A_and_B (I : Inst) (a : ℕ → Bool) : ¬ (I.A.eval a = true ∧ I.B.eval a = true) := by
  simp only [A, B, eval_and, eval_neg, Bool.and_eq_true, Bool.not_eq_true']
  rintro ⟨⟨h1, -⟩, h2, -⟩
  rw [h1] at h2
  exact Bool.noConfusion h2

end Inst

/-- A proposed triple `(θ, θ', χ)`. -/
structure Triple where
  θ : Fml
  θ' : Fml
  χ : Fml

namespace Triple

/-- `E = θ ∧ χ`. -/
def E (t : Triple) : Fml := and t.θ t.χ

/-- `E' = θ' ∧ χ`. -/
def E' (t : Triple) : Fml := and t.θ' t.χ

/-- `cost = size θ + size θ' + size χ`. -/
def cost (t : Triple) : ℕ := t.θ.size + t.θ'.size + t.χ.size

/-- The length of the representation of the triple. -/
def nodes (t : Triple) : ℕ := t.θ.nodes + t.θ'.nodes + t.χ.nodes

/-- The symbols of the triple. -/
def vars (t : Triple) : Finset ℕ := t.θ.vars ∪ t.θ'.vars ∪ t.χ.vars

/-- The three formulas belong to the output class `O`. -/
def In (O : Fml → Prop) (t : Triple) : Prop := O t.θ ∧ O t.θ' ∧ O t.χ

end Triple

/-- The two problems: the counterfactual contrastive explanation problem and the counterfactual
difference problem. -/
inductive Problem where
  | explanation
  | difference
  deriving DecidableEq

/-- The conditions of the manuscript on a triple. -/
def Feasible (π : Problem) (I : Inst) (t : Triple) : Prop :=
  Entails I.s t.E ∧ Entails t.E I.A ∧ Entails t.E' I.B ∧ (t.E'.Sat ↔ I.s.Sat) ∧
    (π = .difference → Entails t.E I.s)

instance (π : Problem) (I : Inst) (t : Triple) : Decidable (Feasible π I t) := by
  unfold Feasible; infer_instance

/-- Arbitrary output formulas. -/
def Arb : Fml → Prop := fun _ => True

/-- CNF output formulas: the formulas `cnfFml C`. -/
def IsCNF (f : Fml) : Prop := ∃ C : List (List Lit), cnfFml C = f

/-- The threshold question: a feasible triple with formulas in `O` of cost at most `k`. -/
def Yes (O : Fml → Prop) (π : Problem) (I : Inst) (k : ℕ) : Prop :=
  ∃ t : Triple, t.In O ∧ Feasible π I t ∧ t.cost ≤ k

/-- The optimum: the minimum cost of a feasible triple with formulas in `O`, and `⊤` if there is
none. -/
noncomputable def opt (O : Fml → Prop) (π : Problem) (I : Inst) : ℕ∞ :=
  sInf ((fun t : Triple => (t.cost : ℕ∞)) '' {t | t.In O ∧ Feasible π I t})

/-! ### Shortest implicants and minimum DNFs -/

/-- `T` is an implicant of `F`: a term (consistent list of literals) implying `F`. -/
def IsImplicant (F : Fml) (T : List Lit) : Prop :=
  Consistent T ∧ ∀ a, TSat a T → F.eval a = true

/-- `si F`: the fewest literals in a term implying `F`, `⊤` if `F` is unsatisfiable. -/
noncomputable def si (F : Fml) : ℕ∞ :=
  sInf ((fun T : List Lit => (T.length : ℕ∞)) '' {T | IsImplicant F T})

/-- Shortest Implicant: `F` has an implicant of at most `h` literals. -/
def SI (F : Fml) (h : ℕ) : Prop := ∃ T, IsImplicant F T ∧ T.length ≤ h

/-- `D` is a DNF for `G` over the variables of `G`. -/
def DNFOf (G : Fml) (D : List (List Lit)) : Prop :=
  (∀ a, DSat a D ↔ G.eval a = true) ∧ ∀ T ∈ D, ∀ l ∈ T, l.1 ∈ G.vars

/-- `dnf G`: the fewest literal occurrences in a DNF for `G` over its variables. -/
noncomputable def dnf (G : Fml) : ℕ := sInf {k | ∃ D, DNFOf G D ∧ lits D = k}

/-! ### Infima in `ℕ∞` -/

theorem sInf_le_coe_iff {S : Set ℕ∞} {k : ℕ} : sInf S ≤ k ↔ ∃ x ∈ S, x ≤ k := by
  constructor
  · intro h
    rcases S.eq_empty_or_nonempty with hS | hS
    · rw [hS, sInf_empty] at h
      exact absurd h (by simp)
    · exact ⟨sInf S, csInf_mem hS, h⟩
  · rintro ⟨x, hx, hxk⟩
    exact (sInf_le hx).trans hxk

/-- Two values of `ℕ∞` with the same finite upper bounds are equal. -/
theorem enat_eq_of_le_iff {x y : ℕ∞} (h : ∀ k : ℕ, x ≤ k ↔ y ≤ k) : x = y := by
  induction x using ENat.recTopCoe with
  | top =>
    induction y using ENat.recTopCoe with
    | top => rfl
    | coe n => exact absurd ((h n).2 le_rfl) (by simp)
  | coe n =>
    induction y using ENat.recTopCoe with
    | top => exact absurd ((h n).1 le_rfl) (by simp)
    | coe m =>
      have h1 := (h n).1 le_rfl
      have h2 := (h m).2 le_rfl
      simp only [Nat.cast_le] at h1 h2
      rw [le_antisymm h2 h1]

theorem opt_le_iff {O : Fml → Prop} {π : Problem} {I : Inst} {k : ℕ} :
    opt O π I ≤ k ↔ Yes O π I k := by
  rw [opt, sInf_le_coe_iff]
  constructor
  · rintro ⟨_, ⟨t, ⟨hO, hF⟩, rfl⟩, hk⟩
    exact ⟨t, hO, hF, by simpa using hk⟩
  · rintro ⟨t, hO, hF, hk⟩
    exact ⟨_, ⟨t, ⟨hO, hF⟩, rfl⟩, by simpa using hk⟩

theorem si_le_iff {F : Fml} {h : ℕ} : si F ≤ h ↔ SI F h := by
  rw [si, sInf_le_coe_iff]
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, hk⟩
    exact ⟨T, hT, by simpa using hk⟩
  · rintro ⟨T, hT, hk⟩
    exact ⟨_, ⟨T, hT, rfl⟩, by simpa using hk⟩

/-! ### Enumerating assignments -/

/-- All assignments that are `false` outside the list `V`. -/
def assigns : List ℕ → List (ℕ → Bool)
  | [] => [fun _ => false]
  | v :: V => (assigns V).flatMap (fun β => [Function.update β v false, Function.update β v true])

theorem mem_assigns {β : ℕ → Bool} : ∀ {V : List ℕ}, β ∈ assigns V ↔ ∀ w, w ∉ V → β w = false
  | [] => by
      simp only [assigns, List.mem_singleton, List.not_mem_nil, not_false_eq_true, forall_const]
      constructor
      · rintro rfl w; rfl
      · intro h; funext w; exact h w
  | v :: V => by
      simp only [assigns, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨β', hβ', rfl | rfl⟩ w hw
        · simp only [not_or] at hw
          rw [Function.update_of_ne hw.1]
          exact mem_assigns.1 hβ' w hw.2
        · simp only [not_or] at hw
          rw [Function.update_of_ne hw.1]
          exact mem_assigns.1 hβ' w hw.2
      · intro h
        refine ⟨Function.update β v false, mem_assigns.2 fun w hw => ?_, ?_⟩
        · by_cases hwv : w = v
          · subst hwv; simp
          · rw [Function.update_of_ne hwv]
            exact h w (by simp [hwv, hw])
        · cases hb : β v
          · left; funext w
            by_cases hwv : w = v
            · subst hwv; simp [hb]
            · simp [Function.update_of_ne hwv]
          · right; funext w
            by_cases hwv : w = v
            · subst hwv; simp [hb]
            · simp [Function.update_of_ne hwv]

theorem length_assigns : ∀ V : List ℕ, (assigns V).length = 2 ^ V.length
  | [] => rfl
  | v :: V => by
      simp only [assigns, List.length_flatMap, List.length_cons, List.length_nil]
      rw [List.map_const', List.sum_replicate, length_assigns V]
      simp [pow_succ, Nat.mul_comm]

/-- The restriction of `a` to the list `V`. -/
def restr (V : List ℕ) (a : ℕ → Bool) : ℕ → Bool := fun v => if v ∈ V then a v else false

theorem restr_mem_assigns (V : List ℕ) (a : ℕ → Bool) : restr V a ∈ assigns V :=
  mem_assigns.2 fun w hw => by simp [restr, hw]

/-- The term fixing the symbols of `V` to their values under `β`. -/
def fixTerm (V : List ℕ) (β : ℕ → Bool) : List Lit := V.map fun v => (v, β v)

theorem tsat_fixTerm {V : List ℕ} {a β : ℕ → Bool} : TSat a (fixTerm V β) ↔ ∀ v ∈ V, a v = β v := by
  simp [TSat, fixTerm]

/-- The canonical DNF of `G` over the list `V`. -/
def canonDNF (G : Fml) (V : List ℕ) : List (List Lit) :=
  ((assigns V).filter fun β => G.eval β).map (fixTerm V)

theorem dsat_canonDNF {G : Fml} {V : List ℕ} (hV : ∀ v ∈ G.vars, v ∈ V) (a : ℕ → Bool) :
    DSat a (canonDNF G V) ↔ G.eval a = true := by
  simp only [DSat, canonDNF, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨_, ⟨β, ⟨-, hβ⟩, rfl⟩, hT⟩
    rw [tsat_fixTerm] at hT
    rw [eval_congr (fun v hv => hT v (hV v hv))]
    exact hβ
  · intro ha
    refine ⟨_, ⟨restr V a, ⟨restr_mem_assigns V a, ?_⟩, rfl⟩, ?_⟩
    · rw [eval_congr (fun v hv => (show restr V a v = a v by simp [restr, hV v hv]))]
      exact ha
    · rw [tsat_fixTerm]
      intro v hv
      simp [restr, hv]

theorem lits_canonDNF (G : Fml) (V : List ℕ) : lits (canonDNF G V) ≤ V.length * 2 ^ V.length := by
  have h1 : lits (canonDNF G V) = ((assigns V).filter fun β => G.eval β).length * V.length := by
    simp only [lits, canonDNF, List.map_map]
    have : (List.length ∘ fixTerm V) = fun _ => V.length := by
      funext β; simp [fixTerm]
    rw [this, List.map_const', List.sum_replicate, smul_eq_mul]
  have h2 := List.length_filter_le (fun β => G.eval β) (assigns V)
  rw [length_assigns] at h2
  rw [h1, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ h2

theorem mem_vars_canonDNF {G : Fml} {V : List ℕ} {T : List Lit} (hT : T ∈ canonDNF G V)
    {l : Lit} (hl : l ∈ T) : l.1 ∈ V := by
  simp only [canonDNF, List.mem_map] at hT
  obtain ⟨β, -, rfl⟩ := hT
  simp only [fixTerm, List.mem_map] at hl
  obtain ⟨v, hv, rfl⟩ := hl
  exact hv

/-- Every formula has a DNF over its variables with at most `n 2ⁿ` literal occurrences, `n` the
number of its variables. -/
theorem exists_dnfOf (G : Fml) : ∃ D, DNFOf G D ∧ lits D ≤ G.vars.card * 2 ^ G.vars.card := by
  refine ⟨canonDNF G G.vars.toList, ⟨fun a => dsat_canonDNF (by simp) a, ?_⟩, ?_⟩
  · intro T hT l hl
    simpa using mem_vars_canonDNF hT hl
  · simpa using lits_canonDNF G G.vars.toList

/-- Restricting a DNF to the variables of `G`: a DNF equivalent to `G` over any variables gives
one over the variables of `G` with no more literal occurrences. -/
theorem exists_dnfOf_of_equiv {G : Fml} {D : List (List Lit)}
    (hD : ∀ a, DSat a D ↔ G.eval a = true) : ∃ D', DNFOf G D' ∧ lits D' ≤ lits D := by
  classical
  let keep : List Lit → Bool := fun T => T.all fun l => decide (l.1 ∈ G.vars) || !l.2
  let D' := (D.filter keep).map (List.filter fun l => decide (l.1 ∈ G.vars))
  let r : (ℕ → Bool) → ℕ → Bool := fun a v => if v ∈ G.vars then a v else false
  have hr : ∀ a, G.eval (r a) = G.eval a := fun a =>
    eval_congr (fun v hv => by simp [r, hv])
  refine ⟨D', ⟨fun a => ?_, ?_⟩, ?_⟩
  · rw [← hr a, ← hD (r a)]
    simp only [DSat, D', List.mem_map, List.mem_filter, keep, TSat]
    constructor
    · rintro ⟨_, ⟨T, ⟨hT, hk⟩, rfl⟩, hsat⟩
      refine ⟨T, hT, fun l hl => ?_⟩
      simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hk
      by_cases hv : l.1 ∈ G.vars
      · simp only [r, hv, ↓reduceIte]
        exact hsat l (List.mem_filter.2 ⟨hl, by simp [hv]⟩)
      · simp only [r, hv, ↓reduceIte]
        rcases hk l hl with h | h
        · exact absurd h hv
        · exact h.symm
    · rintro ⟨T, hT, hsat⟩
      refine ⟨_, ⟨T, ⟨hT, ?_⟩, rfl⟩, fun l hl => ?_⟩
      · simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        intro l hl
        by_cases hv : l.1 ∈ G.vars
        · exact Or.inl hv
        · right
          have := hsat l hl
          simp only [r, hv, ↓reduceIte] at this
          exact this.symm
      · rw [List.mem_filter] at hl
        have := hsat l hl.1
        simp only [decide_eq_true_eq] at hl
        simpa [r, hl.2] using this
  · intro T hT l hl
    simp only [D', List.mem_map] at hT
    obtain ⟨T', -, rfl⟩ := hT
    rw [List.mem_filter] at hl
    simpa using hl.2
  · simp only [D', lits, List.map_map]
    have : ∀ L : List (List Lit),
        ((L.filter keep).map (List.length ∘ List.filter fun l => decide (l.1 ∈ G.vars))).sum ≤
          (L.map List.length).sum := by
      intro L
      induction L with
      | nil => simp
      | cons T L ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        have hle : (T.filter fun l => decide (l.1 ∈ G.vars)).length ≤ T.length :=
          List.length_filter_le _ _
        split
        · simp only [List.map_cons, List.sum_cons, Function.comp]; omega
        · omega
    exact this D

theorem dnf_spec (G : Fml) : ∃ D, DNFOf G D ∧ lits D = dnf G := by
  obtain ⟨D, hD, -⟩ := exists_dnfOf G
  have hne : {k | ∃ D, DNFOf G D ∧ lits D = k}.Nonempty := ⟨_, D, hD, rfl⟩
  exact Nat.sInf_mem hne

theorem dnf_le {G : Fml} {D : List (List Lit)} (hD : ∀ a, DSat a D ↔ G.eval a = true) :
    dnf G ≤ lits D := by
  obtain ⟨D', hD', hle⟩ := exists_dnfOf_of_equiv hD
  have hmem : lits D' ∈ {k | ∃ D, DNFOf G D ∧ lits D = k} := ⟨D', hD', rfl⟩
  exact (Nat.sInf_le hmem).trans hle

theorem dnf_le_iff {G : Fml} {K : ℕ} : dnf G ≤ K ↔ ∃ D, DNFOf G D ∧ lits D ≤ K := by
  constructor
  · intro h
    obtain ⟨D, hD, he⟩ := dnf_spec G
    exact ⟨D, hD, he ▸ h⟩
  · rintro ⟨D, hD, hK⟩
    exact (dnf_le hD.1).trans hK

end CF

end OpenProblems
