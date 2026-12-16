module

public import FLTPA.Internal.Integral

/-!
# Signed sums and changes of summation order in PA models

Every induction below is on a predicate with an arithmetic graph.
The dimensions and the codes for all the arrays are model elements.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FLTPA.Internal

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FLTPA.Signed

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

variable {f g : V → Signed V} {a : V → V → Signed V}

noncomputable def zsum (n : V) (f : V → Signed V) : Signed V :=
  inc (sum n (fun i ↦ pos (f i))) - inc (sum n (fun i ↦ pos (-f i)))

@[simp] lemma zsum_zero (f : V → Signed V) : zsum 0 f = 0 := by simp [zsum]

lemma zsum_succ (hf : Integral f) (n : V) : zsum (n+1) f = zsum n f + f n := by
  unfold zsum
  rw [sum_succ hf.plus, sum_succ hf.minus, map_add, map_add]
  linarith only [parts (f n)]

lemma zsum_congr (hf : Integral f) (hg : Integral g) {n : V} (h : ∀ i < n, f i = g i) :
    zsum n f = zsum n g := by
  unfold zsum
  rw [sum_congr hf.plus hg.plus (fun i hi ↦ by rw [h i hi]),
      sum_congr hf.minus hg.minus (fun i hi ↦ by rw [h i hi])]

lemma Integral.prefixes (hf : Integral f) : Integral (fun n ↦ zsum n f) :=
  .of_diff hf.plus.prefixes hf.minus.prefixes (fun _ ↦ rfl)

lemma Integral₂.zsum_family (ha : Integral₂ a) {p : V → V} (hp : Numeric p) :
    Integral (fun x ↦ zsum (p x) (a x)) := by
  have h₁ : Numeric₂ (fun i j ↦ pos (a i j)) := ha.plus
  have h₂ : Numeric₂ (fun i j ↦ pos (-a i j)) := ha.minus
  exact .of_diff (h₁.sum_family hp) (h₂.sum_family hp) (fun _ ↦ rfl)

lemma zsum_le (hf : Integral f) (hg : Integral g) {n : V} (h : ∀ i < n, f i ≤ g i) :
    zsum n f ≤ zsum n g := by
  refine initial_induction n (hf.prefixes.le hg.prefixes) ?_ ?_
  · simp
  · intro i hi ih
    rw [zsum_succ hf, zsum_succ hg]
    exact add_le_add ih (h i hi)

lemma zsum_add (hf : Integral f) (hg : Integral g) (n : V) :
    zsum n (fun i ↦ f i + g i) = zsum n f + zsum n g := by
  refine initial_induction n ((hf.add hg).prefixes.eq (hf.prefixes.add hg.prefixes)) ?_ ?_
  · simp
  · intro i _ ih
    rw [zsum_succ (hf.add hg), zsum_succ hf, zsum_succ hg, ih]; ring

lemma zsum_mul (hf : Integral f) (n : V) (c : Signed V) :
    zsum n (fun i ↦ f i * c) = zsum n f * c := by
  have hc : Integral (fun _ : V ↦ c) := .const c
  refine initial_induction n ((hf.mul hc).prefixes.eq (hf.prefixes.mul hc)) ?_ ?_
  · simp
  · intro i _ ih
    rw [zsum_succ (hf.mul hc), zsum_succ hf, ih, add_mul]

lemma mul_zsum (hf : Integral f) (n : V) (c : Signed V) :
    zsum n (fun i ↦ c * f i) = c * zsum n f := by
  simpa only [mul_comm c] using zsum_mul hf n c

lemma zsum_const (n : V) (c : Signed V) : zsum n (fun _ ↦ c) = inc n * c := by
  have hc : Integral (fun _ : V ↦ c) := .const c
  refine initial_induction n (hc.prefixes.eq ((Integral.embed .id).mul hc)) ?_ ?_
  · simp
  · intro i _ ih
    rw [zsum_succ hc, ih, map_add, map_one, add_mul, one_mul]

lemma abs_zsum_le (hf : Integral f) {n : V} {B : Signed V}
    (h : ∀ i < n, |f i| ≤ B) : |zsum n f| ≤ inc n * B := by
  rw [abs_le]
  constructor
  · have hh := zsum_le (.const (-B)) hf (n := n) (fun i hi ↦ (abs_le.mp (h i hi)).1)
    simpa only [zsum_const, mul_neg] using hh
  · have hh := zsum_le hf (.const B) (n := n) (fun i hi ↦ (abs_le.mp (h i hi)).2)
    rwa [zsum_const] at hh

lemma zsum_comm (ha : Integral₂ a) (n m : V) :
    zsum n (fun i ↦ zsum m (a i)) = zsum m (fun j ↦ zsum n (fun i ↦ a i j)) := by
  have h₁ := ha.zsum_family (.const m)
  have h₂ : Integral₂ (fun k j ↦ zsum k (fun i ↦ a i j)) := by
    apply Integral₂.zsum_family (a := fun w i ↦ a i (π₂ w)) (hp := Numeric.id.fst)
    exact ha.apply Numeric.id.snd Numeric.id.fst.snd
  refine initial_induction n (h₁.prefixes.eq (h₂.zsum_family (.const m))) ?_ ?_
  · simp [zsum_const]
  · intro k _ ih
    rw [zsum_succ h₁, ih]
    have hh := ha.flip.zsum_family (.const k)
    simp_rw [zsum_succ (ha.right _)]
    rw [zsum_add hh (ha.left k)]

lemma zsum_append (hf : Integral f) (n m : V) :
    zsum (n+m) f = zsum n f + zsum m (fun i ↦ f (n+i)) := by
  have hd := (Numeric.const n).add .id
  have hh := hf.compose hd
  refine initial_induction m ((hf.prefixes.compose hd).eq
    ((Integral.const (zsum n f)).add hh.prefixes)) ?_ ?_
  · simp
  · intro i _ ih
    rw [← add_assoc, zsum_succ hf, ih, zsum_succ hh, add_assoc]

/-- Group a flat sum into consecutive blocks of a common length. -/
lemma zsum_blocks (hf : Integral f) (n m : V) :
    zsum (n*m) f = zsum n (fun i ↦ zsum m (fun j ↦ f (i*m+j))) := by
  have hh : Integral₂ (fun i j ↦ f (i*m+j)) :=
    hf.compose ((Numeric.id.fst.mul (.const m)).add Numeric.id.snd)
  have hd := hh.zsum_family (.const m)
  refine initial_induction n ((hf.prefixes.compose (Numeric.id.mul (.const m))).eq
    hd.prefixes) ?_ ?_
  · simp
  · intro i _ ih
    rw [add_mul, one_mul, zsum_append hf, ih, zsum_succ hd]

lemma zsum_flatten (ha : Integral₂ a) (n m : V) :
    zsum (n*m) (fun u ↦ a (u/m) (u%m)) = zsum n (fun i ↦ zsum m (a i)) := by
  have hh := ha.apply (Numeric.id.div (.const m)) (Numeric.id.mod (.const m))
  have hs : Integral₂ (fun i j ↦ a ((i*m+j)/m) ((i*m+j)%m)) :=
    hh.compose ((Numeric.id.fst.mul (.const m)).add Numeric.id.snd)
  rw [zsum_blocks hh]
  apply zsum_congr (hs.zsum_family (.const m)) (ha.zsum_family (.const m))
  intro i _
  apply zsum_congr (hs.left i) (ha.left i)
  intro j hj
  rw [Arithmetic.div_mul_add _ _ hj, mod_mul_add_of_lt _ _ hj]

lemma zsum_product (hf : Integral f) (hg : Integral g) (n m : V) :
    zsum (n*m) (fun u ↦ f (u/m) * g (u%m)) = zsum n f * zsum m g := by
  have hh : Integral₂ (fun i j ↦ f i * g j) :=
    (hf.compose Numeric.id.fst).mul (hg.compose Numeric.id.snd)
  rw [zsum_flatten hh]
  simp_rw [mul_zsum hg, zsum_mul hf]

end FLTPA.Internal
