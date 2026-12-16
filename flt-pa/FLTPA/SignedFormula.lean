module

public import FLTPA.Signed

/-!
# Definability of signed polynomial conditions

The tactic `signed_formula` supplies explicit syntax witnesses. In particular
`positive_min` applies only after constructing an arithmetic formula for the
predicate used in the search.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Signed

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

variable {k : ℕ}

abbrev Vec (V : Type*) (k : ℕ) := Fin k → V

/-- A signed expression in `k` nonnegative variables, written as the difference
of two terms of arithmetic with parameters. -/
def Poly (f : Vec V k → Signed V) : Prop :=
  ∃ p q : ArithmeticSemiterm V k, ∀ v, f v = inc (p.val v id) - inc (q.val v id)

def Formula (P : Vec V k → Prop) : Prop :=
  ∃ φ : ArithmeticSemiformula V k, ∀ v, P v ↔ φ.Eval v id

namespace Poly

variable {f g : Vec V k → Signed V}

lemma const (a : Signed V) : Poly (k := k) (fun _ ↦ a) := by
  obtain ⟨x, y, h⟩ := exists_diff a
  exact ⟨&x, &y, fun _ ↦ h⟩

lemma coord (i : Fin k) : Poly (fun v : Vec V k ↦ inc (v i)) :=
  ⟨#i, ‘0’, by intro v; simp⟩

lemma add (hf : Poly f) (hg : Poly g) : Poly (fun v ↦ f v + g v) := by
  obtain ⟨a, b, h⟩ := hf
  obtain ⟨c, d, m⟩ := hg
  exact ⟨‘!!a + !!c’, ‘!!b + !!d’, by intro v; simp [h, m]; ring⟩

lemma sub (hf : Poly f) (hg : Poly g) : Poly (fun v ↦ f v - g v) := by
  obtain ⟨a, b, h⟩ := hf
  obtain ⟨c, d, m⟩ := hg
  exact ⟨‘!!a + !!d’, ‘!!b + !!c’, by intro v; simp [h, m]; ring⟩

lemma neg (hf : Poly f) : Poly (fun v ↦ -f v) := by
  obtain ⟨a, b, h⟩ := hf
  exact ⟨b, a, by intro v; simp [h]⟩

lemma mul (hf : Poly f) (hg : Poly g) : Poly (fun v ↦ f v * g v) := by
  obtain ⟨a, b, h⟩ := hf
  obtain ⟨c, d, m⟩ := hg
  exact ⟨‘!!a * !!c + !!b * !!d’, ‘!!a * !!d + !!b * !!c’, by intro v; simp [h, m]; ring⟩

lemma pow (hf : Poly f) (n : ℕ) : Poly (fun v ↦ f v ^ n) := by
  induction n with
  | zero => simp only [_root_.pow_zero]; exact const 1
  | succ n ih => simp only [_root_.pow_succ]; exact ih.mul hf

lemma eq (hf : Poly f) (hg : Poly g) : Formula (fun v ↦ f v = g v) := by
  obtain ⟨a, b, h⟩ := hf
  obtain ⟨c, d, m⟩ := hg
  refine ⟨“!!a + !!d = !!c + !!b”, ?_⟩
  intro v
  dsimp only
  rw [h, m, sub_eq_sub_iff_add_eq_add, ← map_add, ← map_add, inc_inj]
  simp

end Poly

namespace Formula

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
lemma and {P Q : Vec V k → Prop} (hp : Formula P) (hq : Formula Q) :
    Formula (fun v ↦ P v ∧ Q v) := by
  obtain ⟨φ, hφ⟩ := hp
  obtain ⟨ψ, hψ⟩ := hq
  exact ⟨φ ⋏ ψ, by intro v; simp [hφ, hψ]⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
lemma not {P : Vec V k → Prop} (hp : Formula P) : Formula (fun v ↦ ¬ P v) := by
  obtain ⟨φ, hφ⟩ := hp
  exact ⟨∼φ, by intro v; simp [hφ]⟩

lemma ex {P : Vec V k → Signed V → Prop}
    (hp : Formula (fun v : Vec V (k + 2) ↦
      P (fun i ↦ v i.succ.succ) (inc (v 1) - inc (v 0)))) : Formula (fun v ↦ ∃ x, P v x) := by
  obtain ⟨φ, hφ⟩ := hp
  refine ⟨∃¹ ∃¹ φ, ?_⟩
  intro v
  simp only [Semiformula.eval_ex, ← hφ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨u, w, rfl⟩ := exists_diff x
    exact ⟨u, w, hx⟩
  · rintro ⟨u, w, hp⟩
    exact ⟨_, hp⟩

end Formula

/-- Minimize a signed expression on the strictly positive part of its range.
The formula supplied here describes that range on nonnegative arguments. -/
lemma positive_min {P : Signed V → Prop}
    (hp : Formula (fun v : Vec V 1 ↦ P (inc (v 0)))) (hex : ∃ t, 0 < t ∧ P t) :
    ∃ t, 0 < t ∧ P t ∧ ∀ s, 0 < s → P s → t ≤ s := by
  obtain ⟨φ, hφ⟩ := hp
  have ha : ArithPred (fun n : V ↦ 0 < n ∧ P (inc n)) := by
    refine ⟨“x. 0 < x ∧ !φ x”, ?_⟩
    intro n
    simpa [Semiformula.eval_substs] using and_congr_right (fun _ : 0 < n ↦ hφ ![n])
  obtain ⟨t, ht, hpt⟩ := hex
  obtain ⟨n, rfl⟩ := of_nonneg ht.le
  obtain ⟨a, ⟨ha, pa⟩, hmin⟩ := pa_least ha ⟨n, inc_pos.mp ht, hpt⟩
  refine ⟨inc a, inc_pos.mpr ha, pa, fun s hs hps ↦ ?_⟩
  obtain ⟨b, rfl⟩ := of_nonneg hs.le
  exact inc_le.mpr (le_of_not_gt fun h ↦ hmin b h ⟨inc_pos.mp hs, hps⟩)

/-- Build the formula for a signed polynomial condition, replacing each quantified
signed integer by a pair of elements of the original model. -/
macro "signed_formula" : tactic =>
  `(tactic| repeat' first
    | apply Formula.ex
    | apply Formula.and
    | apply Formula.not
    | apply Poly.eq
    | apply Poly.const
    | apply Poly.coord
    | apply Poly.add
    | apply Poly.sub
    | apply Poly.neg
    | apply Poly.mul
    | apply Poly.pow)

end FLTPA.Signed
