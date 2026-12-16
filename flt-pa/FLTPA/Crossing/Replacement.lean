module

public import FLTPA.Crossing.Paths

/-!
# From a fixed trial to an expansion of a patch

The remaining graph-theoretic task is to supply a plan for the patch.
Its valuation depends on the boundary input. Each internal node either
passes one value through unchanged or substitutes the same crossing
trial in a sum over old assignments.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Plan

variable (s : Plan V)

def Pass (f : V → Signed V) (r d : V) : Prop :=
  s.count r = 1 ∧ s.power r 0 = d ∧ f (s.child r 0) = f r

def Replace (w : Trial V) (f : V → Signed V) (r k H : V) : Prop :=
  s.count r = w.n ∧ (∀ j < w.n, s.power r j = w.p j) ∧
  ∃ (N : V) (x : V → Quad V) (g : V → Signed V),
    Labels x ∧ Integral g ∧ N ≤ Exp.exp H ∧
    (∀ i < N, Inside k (x i)) ∧ (∀ i < N, |g i| ≤ 1) ∧
    f r = zsum N (fun i ↦ g i * target (x i)) ∧
    ∀ j < w.n, f (s.child r j) = w.child x g N j

def Built (w : Trial V) (f : V → Signed V) (k d H : V) : ℕ → V → Prop
  | 0, r => |f r| ≤ scale H
  | h+1, r => |f r| ≤ scale H ∧ (s.Pass f r d ∨ s.Replace w f r k H) ∧
    ∀ j < s.count r, Built w f k d H h (s.child r j)

variable {s : Plan V} {w : Trial V} {f : V → Signed V} {r k d H T M q : V}

lemma Pass.exact (hh : s.Pass f r d) (hf : Integral f) :
    s.image f r = scale d * f r := by
  obtain ⟨h₁,h₂,h₃⟩ := hh
  unfold image
  rw [h₁, show (1:V) = 0+1 by simp, zsum_succ (s.image_integral hf r),
    zsum_zero, zero_add, h₂, h₃]

lemma Replace.near (hh : s.Replace w f r k H) (hf : Integral f)
    (hc : w.Close k d (T+H+M)) :
    Near d (T+H+M) (T+M) (scale d * f r - s.image f r) := by
  obtain ⟨hn,hp,N,x,g,hx,hg,hN,hi,ht,he,hj⟩ := hh
  have he' : s.image f r = w.combine (w.child x g N) := by
    unfold image Trial.combine
    rw [hn]
    apply zsum_congr (s.image_integral hf r) ((scale_internal w.hp).mul (w.child_integral hx hg N))
    intro j h
    rw [hp j h, hj j h]
  rw [he', he]
  exact Trial.uncross hc hx hg hi ht hN (le_of_eq (by ring))

theorem Built.valid (hf : Integral f) (hn : w.n ≤ Exp.exp q) (hc : w.Close k d (T+H+M))
    {h : ℕ} (ht : s.Built w f k d H h r) : s.Valid f d T H M q h r := by
  induction h generalizing r with
  | zero => exact ht
  | succ h ih =>
    rw [Built] at ht
    rw [Valid]
    obtain ⟨hb,hs,hh⟩ := ht
    refine ⟨hb, ?_, ?_, fun j hj ↦ ih (hh j hj)⟩
    · rcases hs with h'|h'
      · rw [h'.1]; exact pos_iff_one_le.mp (exp_pos _)
      · rw [h'.1]; exact hn
    · rcases hs with h'|h'
      · rw [h'.exact hf, _root_.sub_self]; exact Near.zero _ _ _
      · exact h'.near hf hc

end Plan
end FLTPA.Crossing
