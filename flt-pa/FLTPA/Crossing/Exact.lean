module

public import FLTPA.Crossing.TermCount

/-!
# Exact expansion with one test precision

This is the arithmetic conclusion of the patch calculation, conditional
on a branching plan and the output of the terminal decoder. The two
correction tables are represented by their signed binary expansions.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Crossing

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed FLTPA.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Restore

noncomputable def digits (m : V) (x : Signed V) : Signed V :=
  zsum (m+1) (fun j ↦ scale j * digit x j)

/-- `L` is the lower cutoff in bits and `P` is the total length of
the retained exponent window. The displayed equality has been scaled
by `2^L`. The two correction blocks carry exponents `j` and `P+j`. -/
def Exact (x : Signed V) (D L P n m : V) (p : V → V) (f : V → Signed V) : Prop :=
  ∃ a b : Signed V, |a| ≤ scale m ∧ |b| ≤ scale m ∧
    scale L * x = middle D L P n p f + digits m a + scale P * digits m b

theorem exact_of_near {x : Signed V} {D L P n B U : V} {p : V → V} {f : V → Signed V}
    (hp : Numeric p) (hf : Integral f) (hn : n ≤ Exp.exp U)
    (ht : ∀ i < n, |f i| ≤ scale (B*U)) (hx : |x| ≤ scale (B*U))
    (hl : L ≤ P) (hP : 0 < P) (hu : 1 ≤ U)
    (he : Near D P P (scale D * x - zsum n (fun i ↦ scale (p i)*f i))) :
    Exact x D L P n ((B+3)*U) p f := by
  obtain ⟨a,b,ha,hb,hh⟩ := equality hp hf hn ht hx hl hP he
  have hh' : U+B*U+2 ≤ (B+3)*U := calc
    _ ≤ U+B*U+2*U := add_le_add (le_refl _) (by
      simpa only [mul_one] using Arithmetic.mul_le_mul_left (a := 2) hu)
    _ = _ := by ring
  have ha' := ha.trans (scale_mono (le_trans (add_le_add (le_refl _) (by norm_num)) hh'))
  have hb' := hb.trans (scale_mono hh')
  refine ⟨a,b,ha',hb',?_⟩
  unfold digits
  rw [expand ha', expand hb']
  exact hh

end Restore

namespace Plan

/-- Arithmetic conclusion for all boundary inputs and all plans using
one common trial. Here `B` bounds terminal terms per unit of width
(the intended value is `12000*K`) and `a` is the sum of the two cutoffs. -/
theorem fixed_exact {h : ℕ} {a L C B J U k : V}
    (hj : 0 < J) (hu : U = J*k) (hk : 2*(h:V) ≤ k)
    (ha : 0 < a) (hl : L ≤ a)
    (hu₀ : 64 ≤ U) (hc : C+1 ≤ U) (hb : B+3+1 ≤ U)
    (ht : F (accuracy J a C) (2*(h:V)) k) :
    let R := accuracy J a C
    let d := (R+4)*k
    let q := k/(2*(h:V))
    let P := a*U
    let D := d+(P+U)+C*U
    let m := C*U+1
    let n := slots q h * m
    n + 2*((B+3)*U+1) ≤ Exp.exp (2*U) ∧
    ∃ w : Trial V, w.Fits k ∧ w.Bounded k 1 ∧ w.n ≤ Exp.exp q ∧
      (∀ j < w.n, w.p j < d+R*k) ∧ w.Close k d (R*k) ∧
      ∀ (s : Plan V) (r : V) (f : V → Signed V) (g : V → V → Signed V),
        Integral f → Integral₂ g → |f r| ≤ scale (B*U) →
        s.Built w f k d (C*U) h r →
        s.Decoded f g d (R*k) q m (B*U) h r D →
        Restore.Exact (f r) D (L*U) P n ((B+3)*U)
          (s.slotPower d (R*k) q m h r D) (s.slotEntry g d (R*k) q m h r D) := by
  obtain ⟨w,hfit,hw,hn,hp,hclose,hnear⟩ := fixed_precision hj hu hk ht
  have hk' : k ≤ U := hu.symm ▸ Arithmetic.le_mul_of_pos_left hj
  have hn' := terminal_count hu₀ hc hk' h
  have hu' : 1 ≤ U := le_trans (by norm_num) hu₀
  refine ⟨restored_count hu₀ hb hn',w,hfit,hw,hn,hp,hclose,?_⟩
  intro s r f g hf hg hx hs hd
  refine Restore.exact_of_near (s.slotPower_numeric _ _ _ _ _ _ _)
    (s.slotEntry_integral hg _ _ _ _ _ _ _) hn' (fun _ hi ↦ hd.bound hi)
    hx (Arithmetic.mul_le_mul_right hl) (mul_pos ha (pos_iff_one_le.mpr hu')) hu' ?_
  rw [hd.value hf hg]
  exact hnear s r f hf hs

end Plan
end FLTPA.Crossing
