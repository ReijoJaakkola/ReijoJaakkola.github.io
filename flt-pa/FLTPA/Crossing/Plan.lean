module

public import FLTPA.Crossing.Pruning

/-!
# An internal branching calculation of standard depth

The node names, fanouts, exponents, coefficients and values may all be
nonstandard. The depth is an ordinary natural, as is the patch depth
for a fixed bound on the number of vertices. Boundary data only affect
the valuation. In particular the list of paths is independent of them.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Window

/-- A fixed branching rule. At node `r`, edge `j` leads to `child r j`
and carries the coefficient `2^(power r j - d)`. -/
structure Plan (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  count : V → V
  child : V → V → V
  power : V → V → V
  count_def : Numeric count
  child_def : Numeric₂ child
  power_def : Numeric₂ power

namespace Plan

variable (s : Plan V)

noncomputable def image (f : V → Signed V) (r : V) : Signed V :=
  zsum (s.count r) (fun j ↦ scale (s.power r j) * f (s.child r j))

/-- The nonterminal requirement is the one-step error obtained by summing
the crossing test over at most `2^H` old assignments. -/
def Valid (f : V → Signed V) (d T H M q : V) : ℕ → V → Prop
  | 0, r => |f r| ≤ scale H
  | h+1, r => |f r| ≤ scale H ∧ s.count r ≤ Exp.exp q ∧
    Near d (T+H+M) (T+M) (scale d * f r - s.image f r) ∧
    ∀ j < s.count r, Valid f d T H M q h (s.child r j)

/-- Compute a pruned expansion at a fixed cumulative exponent `t`,
with the denominator of the whole calculation suppressed. -/
noncomputable def run (f : V → Signed V) (d R : V) : ℕ → V → V → Signed V
  | 0, r, t => inc (keep d R t) * (scale t * f r)
  | h+1, r, t => inc (keep d R t) *
    zsum (s.count r) (fun j ↦ run f d R h (s.child r j) (t-d+s.power r j))

variable {f : V → Signed V}

lemma run_integral (hf : Integral f) (d R : V) (h : ℕ) :
    Integral₂ (s.run f d R h) := by
  induction h with
  | zero =>
    simp only [Integral₂, run]
    exact (Integral.embed (keep_numeric d R Numeric.id.snd)).mul
      ((scale_internal Numeric.id.snd).mul (hf.compose Numeric.id.fst))
  | succ h ih =>
    simp only [Integral₂, run]
    apply Integral.mul (Integral.embed (keep_numeric d R Numeric.id.snd))
    apply Integral₂.zsum_family (hp := s.count_def.compose Numeric.id.fst)
    exact ih.apply (s.child_def.apply Numeric.id.fst.fst Numeric.id.snd)
      ((Numeric.id.fst.snd.sub (.const d)).add
        (s.power_def.apply Numeric.id.fst.fst Numeric.id.snd))

lemma image_integral (hf : Integral f) (r : V) :
    Integral (fun j ↦ scale (s.power r j) * f (s.child r j)) :=
  (scale_internal (s.power_def.left r)).mul (hf.compose (s.child_def.left r))

lemma row_integral (hf : Integral f) (d R r t : V) (h : ℕ) :
    Integral (fun j ↦ s.run f d R h (s.child r j) (t-d+s.power r j)) :=
  (s.run_integral hf d R h).apply (s.child_def.left r)
    ((Numeric.const (t-d)).add (s.power_def.left r))

variable {s : Plan V} {d T H M P q r : V}

lemma Valid.bound {h : ℕ} (hv : s.Valid f d T H M q h r) : |f r| ≤ scale H := by
  cases h with
  | zero => exact hv
  | succ h => rw [Valid] at hv; exact hv.1

/-- The extra absolute precision at depth `h` is linear in `h`. No
coefficient bound on individual branches is required. -/
theorem valid_run (hf : Integral f) {h : ℕ} (hv : s.Valid f d T H M q h r)
    (hp : P + (h:V)*(q+1) ≤ T) (t : V) :
    Near (d+T+H) M P
      (scale t * f r - s.run f d (T+H+M) h r t) := by
  induction h generalizing r P t with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hp
    rw [run]
    rcases keep_cases d (T+H+M) t with he|he
    · rw [he, map_zero, zero_mul, _root_.sub_zero]
      exact Pruning.removed hv.bound hp he
    · rw [he, map_one, one_mul, _root_.sub_self]
      exact Near.zero _ _ _
  | succ h ih =>
    have hh : P+1+q+(h:V)*(q+1) ≤ T := by
      rw [Nat.cast_succ] at hp
      exact le_trans (le_of_eq (by ring)) hp
    have hh' : P+1 ≤ T := le_trans (by simp) hh
    rw [run]
    rcases keep_cases d (T+H+M) t with he|he
    · rw [he, map_zero, zero_mul, _root_.sub_zero]
      exact Pruning.removed hv.bound (le_trans (by simp) hh') he
    rw [he, map_one, one_mul]
    rw [Valid] at hv
    obtain ⟨_,hn,hx,hchildren⟩ := hv
    apply (Pruning.retained he hh' hx).trans
    unfold image
    have ha := s.image_integral hf r
    have hb := s.row_integral hf d (T+H+M) r t h
    have hc := (Integral.const (scale (t-d))).mul ha
    rw [← mul_zsum ha, ← zsum_sub hc hb]
    apply Near.sum (hc.sub hb) hn
    intro j hj
    rw [← mul_assoc, ← scale_add]
    exact ih (hchildren j hj) hh _

end Plan
end FLTPA.Crossing
