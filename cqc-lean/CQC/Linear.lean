import CQC.Validity
import Mathlib.Algebra.Field.ZMod

/-!
# A finite counterexample when the machine halts (Section 7)

From rows `w_0, …, w_N` satisfying property 1 (abstracted as `HaltRows`) we build the binary
vector space `V` with basis `e_{n,σ,j}` (`n ≤ N`, `σ ∈ {+,-}^n` encoded as `c < 2^n`,
`j ∈ ℤ/m`), the maps `T`, `P_a`, `F_±`, and the linear observations of six independent uniform
vectors. The induced rank function `hlin S = dim Ω - dim ⋂_{ℓ ∈ S} ker obs_ℓ` (the entropy, in
bits, of the observations in `S` of a uniform vector of `Ω`) is a polymatroid with `δ = 0` and
positive left-hand side, so inequality (4) fails.
-/

open Finset Module

namespace CQC
open Obs Idx

variable {Sym : Type} [DecidableEq Sym] [Fintype Sym]

/-- Properties of the rows of a halting computation used in Section 7. -/
structure HaltRows (S : RuleSystem Sym) (w : ℕ → List Sym) (N m : ℕ) : Prop where
  init : w 0 = [S.init]
  len : ∀ n ≤ N, (w n).length + 2 ≤ m
  sound : ∀ n < N, ∀ ρ ∈ S.rules, ∀ k, Occurs ρ.1 (w n) k →
    (w (n + 1))[k + ρ.2.1]? = some ρ.2.2
  nolive : ∀ a ∈ w N, S.live a = false
  small : ∀ ρ ∈ S.rules, 1 ≤ ρ.1.length ∧ ρ.1.length ≤ 3 ∧ ρ.2.1 ≤ 2

namespace LinModel


variable (N m : ℕ)

/-- Basis indices `(n, c, j)` with `n ≤ N` and `c < 2^n` (a binary history of length `n`). -/
def Bas : Type := {b : ℕ × ℕ × ZMod m // b.1 ≤ N ∧ b.2.1 < 2 ^ b.1}

instance : DecidableEq (Bas N m) := by unfold Bas; infer_instance

instance [NeZero m] : Fintype (Bas N m) :=
  Fintype.subtype (((range (N + 1)) ×ˢ (range (2 ^ N)) ×ˢ (univ : Finset (ZMod m))).filter
    (fun b => b.1 ≤ N ∧ b.2.1 < 2 ^ b.1)) (by
      intro b
      simp only [mem_filter, mem_product, mem_range, mem_univ, and_true]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨⟨by omega, lt_of_lt_of_le h.2 (Nat.pow_le_pow_right (by norm_num) h.1)⟩, h⟩)

/-- The binary vector space `V`. -/
abbrev V : Type := Bas N m → ZMod 2

/-- The space of six independent vectors. -/
abbrev Ω : Type := Idx → V N m

variable {N m}

/-- Shift the position by `-r` (mod `m`). -/
def shiftB (r : ℕ) (b : Bas N m) : Bas N m :=
  ⟨(b.1.1, b.1.2.1, b.1.2.2 - (r : ZMod m)), b.2⟩

/-- Shift the position by `+1` (mod `m`). -/
def unshiftB (b : Bas N m) : Bas N m := ⟨(b.1.1, b.1.2.1, b.1.2.2 + 1), b.2⟩

/-- The predecessor level: `(n, c, j) ↦ (n - 1, c / 2, j)`. -/
def predB (b : Bas N m) (h : 1 ≤ b.1.1) : Bas N m :=
  ⟨(b.1.1 - 1, b.1.2.1 / 2, b.1.2.2), by
    obtain ⟨⟨n, c, j⟩, hn, hc⟩ := b
    simp only at h hn hc ⊢
    refine ⟨by omega, ?_⟩
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]
    calc c < 2 ^ n := hc
      _ = 2 ^ (n - 1) * 2 := by rw [← pow_succ]; congr 1; omega⟩

/-- The successor `(n, c, j) ↦ (n + 1, 2c + s, j)` for `n < N`. -/
def succB (b : Bas N m) (s : Bool) (h : b.1.1 < N) : Bas N m :=
  ⟨(b.1.1 + 1, 2 * b.1.2.1 + s.toNat, b.1.2.2), by
    obtain ⟨⟨n, c, j⟩, hn, hc⟩ := b
    simp only at h hn hc ⊢
    refine ⟨by omega, ?_⟩
    have : s.toNat ≤ 1 := Bool.toNat_le s
    rw [pow_succ]; omega⟩

variable [NeZero m]

/-- `T^r`, as the linear map `v ↦ v ∘ shiftB r`. -/
def shift (r : ℕ) : V N m →ₗ[ZMod 2] V N m := LinearMap.funLeft (ZMod 2) (ZMod 2) (shiftB r)

/-- `T^{-1}`. -/
def unshift : V N m →ₗ[ZMod 2] V N m := LinearMap.funLeft (ZMod 2) (ZMod 2) unshiftB

theorem shift_apply (r : ℕ) (v : V N m) (b : Bas N m) : shift r v b = v (shiftB r b) := rfl

theorem shiftB_shiftB (r s : ℕ) (b : Bas N m) : shiftB s (shiftB r b) = shiftB (r + s) b := by
  apply Subtype.ext
  simp only [shiftB, Nat.cast_add, Prod.mk.injEq, true_and]
  ring

theorem shift_shift (r s : ℕ) (v : V N m) : shift r (shift s v) = shift (s + r) v := by
  funext b; simp only [shift_apply, shiftB_shiftB, add_comm r s]

theorem shift_zero (v : V N m) : shift 0 v = v := by
  funext b; simp only [shift_apply, shiftB, Nat.cast_zero, sub_zero]; rfl

theorem shift_unshift (v : V N m) : shift 1 (unshift v) = v := by
  funext b
  rw [shift_apply, unshift, LinearMap.funLeft_apply]
  congr 1
  apply Subtype.ext
  simp only [unshiftB, shiftB, Nat.cast_one, sub_add_cancel]

theorem unshift_shift (v : V N m) : unshift (shift 1 v) = v := by
  funext b
  rw [unshift, LinearMap.funLeft_apply, shift_apply]
  congr 1
  apply Subtype.ext
  simp only [unshiftB, shiftB, Nat.cast_one, add_sub_cancel_right]

theorem shift_one_injective : Function.Injective (shift 1 : V N m → V N m) := by
  intro v v' h
  rw [← unshift_shift v, ← unshift_shift v', h]

variable (w : ℕ → List Sym)

/-- The label of a basis vector: `w_n[j]` if `j < |w_n|`. -/
def lab (b : Bas N m) : Option Sym := (w b.1.1)[b.1.2.2.val]?

/-- `P_a`: kill the basis vectors labelled `a`. -/
def P (a : Sym) : V N m →ₗ[ZMod 2] V N m where
  toFun v b := if lab w b = some a then 0 else v b
  map_add' v v' := by funext b; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by funext b; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

theorem P_apply (a : Sym) (v : V N m) (b : Bas N m) :
    P w a v b = if lab w b = some a then 0 else v b := rfl

/-- `F_s`: the copy maps `e_{n,σ,j} ↦ e_{n+1,σs,j}` (zero at the final level). -/
def Fs (s : Bool) : V N m →ₗ[ZMod 2] V N m where
  toFun v b := if h : 1 ≤ b.1.1 ∧ b.1.2.1 % 2 = s.toNat then v (predB b h.1) else 0
  map_add' v v' := by funext b; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by funext b; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

theorem Fs_apply (s : Bool) (v : V N m) (b : Bas N m) :
    Fs s v b = if h : 1 ≤ b.1.1 ∧ b.1.2.1 % 2 = s.toNat then v (predB b h.1) else 0 := rfl

theorem shift_Fs (r : ℕ) (s : Bool) (v : V N m) : shift r (Fs s v) = Fs s (shift r v) := by
  funext b
  rw [shift_apply, Fs_apply, Fs_apply]
  by_cases h : 1 ≤ b.1.1 ∧ b.1.2.1 % 2 = s.toNat
  · have h' : 1 ≤ (shiftB r b).1.1 ∧ (shiftB r b).1.2.1 % 2 = s.toNat := h
    rw [dif_pos h', dif_pos h, shift_apply]
    rfl
  · have h' : ¬(1 ≤ (shiftB r b).1.1 ∧ (shiftB r b).1.2.1 % 2 = s.toNat) := h
    rw [dif_neg h', dif_neg h]

/-- The `i`-th coordinate projection `Ω → V`. -/
def pr (i : Idx) : Ω N m →ₗ[ZMod 2] V N m := LinearMap.proj (R := ZMod 2) (φ := fun _ : Idx => V N m) i

@[simp] theorem pr_apply (i : Idx) (x : Ω N m) : pr i x = x i := rfl

/-- The linear observations. -/
def obs : Obs Sym → (Ω N m →ₗ[ZMod 2] V N m)
  | .X i => pr i
  | .W i => pr i - (Fs true).comp (pr (pl i)) - (Fs false).comp (pr (mi i))
  | .E i j => pr j - pr i
  | .Z i j => pr j - (shift 1).comp (pr i)
  | .D i a r => (P w a).comp ((shift r).comp (pr i))

@[simp] theorem obs_X (i : Idx) (x : Ω N m) : obs w (X i) x = x i := rfl
@[simp] theorem obs_W (i : Idx) (x : Ω N m) :
    obs w (W i) x = x i - Fs true (x (pl i)) - Fs false (x (mi i)) := rfl
@[simp] theorem obs_E (i j : Idx) (x : Ω N m) : obs w (E i j) x = x j - x i := rfl
@[simp] theorem obs_Z (i j : Idx) (x : Ω N m) : obs w (Z i j) x = x j - shift 1 (x i) := rfl
@[simp] theorem obs_D (i : Idx) (a : Sym) (r : ℕ) (x : Ω N m) :
    obs w (D i a r) x = P w a (shift r (x i)) := rfl

/-- The common kernel of the observations in `S`. -/
def K (N m : ℕ) [NeZero m] (w : ℕ → List Sym) (S : Finset (Obs Sym)) : Submodule (ZMod 2) (Ω N m) := ⨅ ℓ ∈ S, LinearMap.ker (obs w ℓ)

theorem mem_K {S : Finset (Obs Sym)} {x : Ω N m} : x ∈ K N m w S ↔ ∀ ℓ ∈ S, obs w ℓ x = 0 := by
  simp [K, Submodule.mem_iInf, LinearMap.mem_ker]

theorem K_union (A B : Finset (Obs Sym)) : K N m w (A ∪ B) = (K N m w A ⊓ K N m w B : Submodule _ _) := by
  ext x; simp only [mem_K, Submodule.mem_inf, mem_union]
  constructor
  · intro h; exact ⟨fun ℓ hℓ => h ℓ (Or.inl hℓ), fun ℓ hℓ => h ℓ (Or.inr hℓ)⟩
  · rintro ⟨h1, h2⟩ ℓ (hℓ | hℓ)
    · exact h1 ℓ hℓ
    · exact h2 ℓ hℓ

theorem K_anti {A B : Finset (Obs Sym)} (h : A ⊆ B) : K N m w B ≤ (K N m w A : Submodule _ _) := by
  intro x hx; rw [mem_K] at hx ⊢; exact fun ℓ hℓ => hx ℓ (h hℓ)

/-- The rank function: the entropy (in bits) of the observations of a uniform vector. -/
noncomputable def hlin (N m : ℕ) [NeZero m] (w : ℕ → List Sym) (S : Finset (Obs Sym)) : ℝ :=
  (finrank (ZMod 2) (Ω N m) : ℝ) - finrank (ZMod 2) (K N m w S)

/-- `finrank` of a submodule of `Ω`, as a real number. -/
noncomputable def fr (s : Submodule (ZMod 2) (Ω N m)) : ℝ := (finrank (ZMod 2) s : ℝ)

theorem fr_mono {s t : Submodule (ZMod 2) (Ω N m)} (h : s ≤ t) : fr s ≤ fr t := by
  unfold fr; exact_mod_cast Submodule.finrank_mono h

theorem fr_sup_inf (s t : Submodule (ZMod 2) (Ω N m)) : fr (s ⊔ t) + fr (s ⊓ t) = fr s + fr t := by
  unfold fr; exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq (K := ZMod 2) s t

theorem hlin_eq (S : Finset (Obs Sym)) :
    hlin N m w S = (finrank (ZMod 2) (Ω N m) : ℝ) - fr (K N m w S) := rfl

theorem hlin_isPoly : IsPoly (hlin N m w) := by
  constructor
  · intro s t hst
    have := fr_mono (K_anti (N := N) (m := m) w hst)
    rw [hlin_eq, hlin_eq]; linarith
  · intro s t
    have h1 := fr_sup_inf (K N m w s) (K N m w t)
    have h2 : (K N m w s ⊔ K N m w t : Submodule _ _) ≤ K N m w (s ∩ t) :=
      sup_le (K_anti w inter_subset_left) (K_anti w inter_subset_right)
    have h3 := fr_mono h2
    rw [← K_union] at h1
    rw [hlin_eq, hlin_eq, hlin_eq, hlin_eq]; linarith

/-- A conditional entropy vanishes when the kernels are nested. -/
theorem H_lin_zero {A B : Finset (Obs Sym)} (h : ∀ x : Ω N m, x ∈ K N m w B → x ∈ K N m w A) :
    H (hlin N m w) A B = 0 := by
  have e : K N m w (A ∪ B) = K N m w B := by
    rw [K_union]; exact inf_eq_right.mpr (fun x hx => h x hx)
  simp only [H, hlin_eq, e]; ring

/-- A conditional mutual information vanishes when the kernels decompose. -/
theorem MI_lin_zero {A B C : Finset (Obs Sym)}
    (h : ∀ x : Ω N m, x ∈ K N m w C →
      ∃ y, y ∈ K N m w (A ∪ C) ∧ ∃ z, z ∈ K N m w (B ∪ C) ∧ x = y + z) :
    MI (hlin N m w) A B C = 0 := by
  have hsup : (K N m w (A ∪ C) ⊔ K N m w (B ∪ C) : Submodule _ _) = K N m w C := by
    apply le_antisymm
    · exact sup_le (K_anti w subset_union_right) (K_anti w subset_union_right)
    · intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := h x hx
      exact Submodule.add_mem_sup hy hz
  have hinf : (K N m w (A ∪ C) ⊓ K N m w (B ∪ C) : Submodule _ _) = K N m w (A ∪ B ∪ C) := by
    rw [← K_union]; congr 1; ext; simp only [mem_union]; tauto
  have h1 := fr_sup_inf (K N m w (A ∪ C)) (K N m w (B ∪ C))
  rw [hsup, hinf] at h1
  simp only [MI, hlin_eq]
  linarith

/-! ### The terms of `δ` vanish -/

section Terms

variable {N m : ℕ} [NeZero m] (w : ℕ → List Sym)

theorem sub_eq_zero_iff' {v v' : V N m} : v - v' = 0 ↔ v = v' := sub_eq_zero

theorem XX_zero {i j : Idx} (hij : i ≠ j) : MI (hlin N m w) {X i} {X j} ∅ = 0 := by
  apply MI_lin_zero
  intro x _
  refine ⟨Function.update x i 0, ?_, Pi.single i (x i), ?_, ?_⟩
  · rw [mem_K]; simp
  · rw [mem_K]; simp [Pi.single_apply, Ne.symm hij]
  · funext k; by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_apply, Pi.single_apply, hk]

theorem EXX_zero (i j : Idx) : H (hlin N m w) {E i j} ({X i} ∪ {X j}) = 0 := by
  apply H_lin_zero; intro x hx; rw [mem_K] at hx ⊢; simp at hx ⊢; simp [hx.1, hx.2]

theorem EX_zero {i j : Idx} (hij : i ≠ j) : MI (hlin N m w) {E i j} {X i} ∅ = 0 := by
  apply MI_lin_zero
  intro x _
  refine ⟨Pi.single i (x i) + Pi.single j (x i), ?_, x - (Pi.single i (x i) + Pi.single j (x i)),
    ?_, by abel⟩
  · rw [mem_K]; simp [Pi.single_apply, hij, Ne.symm hij]
  · rw [mem_K]; simp [Pi.single_apply, hij, Ne.symm hij]

theorem XZ1_zero (i j : Idx) : H (hlin N m w) {X j} ({X i} ∪ {Z i j}) = 0 := by
  apply H_lin_zero; intro x hx; rw [mem_K] at hx ⊢; simp at hx ⊢
  obtain ⟨h1, h2⟩ := hx
  rw [h1, map_zero, sub_zero] at h2; exact h2

theorem XZ2_zero (i j : Idx) : H (hlin N m w) {X i} ({X j} ∪ {Z i j}) = 0 := by
  apply H_lin_zero; intro x hx; rw [mem_K] at hx ⊢; simp at hx ⊢
  obtain ⟨h1, h2⟩ := hx
  rw [h1, zero_sub, neg_eq_zero] at h2
  exact shift_one_injective (by rw [h2, map_zero])

theorem ZX_zero {i j : Idx} (hij : i ≠ j) : MI (hlin N m w) {Z i j} {X j} ∅ = 0 := by
  apply MI_lin_zero
  intro x _
  refine ⟨Pi.single i (unshift (x j)) + Pi.single j (x j), ?_,
    x - (Pi.single i (unshift (x j)) + Pi.single j (x j)), ?_, by abel⟩
  · rw [mem_K]; simp [Pi.single_apply, hij, Ne.symm hij, shift_unshift]
  · rw [mem_K]; simp [Pi.single_apply, hij, Ne.symm hij]

theorem ZXX_zero {i j k : Idx} (hd : Distinct3 i j k) :
    MI (hlin N m w) {Z i j} ({X i} ∪ {X k}) ∅ = 0 := by
  obtain ⟨hij, hik, hjk⟩ := hd
  apply MI_lin_zero
  intro x _
  refine ⟨Pi.single i (x i) + Pi.single k (x k) + Pi.single j (shift 1 (x i)), ?_,
    x - (Pi.single i (x i) + Pi.single k (x k) + Pi.single j (shift 1 (x i))), ?_, by abel⟩
  · rw [mem_K]; simp [Pi.single_apply, hij, hik, hjk, Ne.symm hij, Ne.symm hik, Ne.symm hjk]
  · rw [mem_K]; simp [Pi.single_apply, hij, hik, hjk, Ne.symm hij, Ne.symm hik, Ne.symm hjk]

theorem ZZ_zero {i j k : Idx} (hd : Distinct3 i j k) :
    MI (hlin N m w) ({Z i j} ∪ {X j}) ({Z i k} ∪ {X k}) {X i} = 0 := by
  obtain ⟨hij, hik, hjk⟩ := hd
  apply MI_lin_zero
  intro x hx
  rw [mem_K] at hx; simp at hx
  refine ⟨x - Pi.single j (x j), ?_, Pi.single j (x j), ?_, by abel⟩
  · rw [mem_K]; simp [Pi.single_apply, hij, Ne.symm hij, hx]
  · rw [mem_K]; simp [Pi.single_apply, hij, hik, hjk, Ne.symm hij, Ne.symm hik, Ne.symm hjk]

theorem ZE1_zero (i j k : Idx) : H (hlin N m w) {Z i k} ({Z i j} ∪ {E j k}) = 0 := by
  apply H_lin_zero; intro x hx; rw [mem_K] at hx ⊢; simp at hx ⊢
  obtain ⟨h1, h2⟩ := hx
  rw [sub_eq_zero] at h1 h2 ⊢; rw [h2, h1]

theorem ZE2_zero (i j k : Idx) : H (hlin N m w) {Z k j} ({Z i j} ∪ {E i k}) = 0 := by
  apply H_lin_zero; intro x hx; rw [mem_K] at hx ⊢; simp at hx ⊢
  obtain ⟨h1, h2⟩ := hx
  rw [sub_eq_zero] at h1 h2 ⊢; rw [h1, h2]

theorem D1_zero (i : Idx) (a : Sym) (r : ℕ) : H (hlin N m w) {D i a r} {X i} = 0 := by
  apply H_lin_zero; intro x hx; rw [mem_K] at hx ⊢; simp at hx ⊢; simp [hx]

theorem D2_zero (i j : Idx) (a : Sym) (r : ℕ) :
    H (hlin N m w) {D j a r} ({E i j} ∪ {D i a r}) = 0 := by
  apply H_lin_zero; intro x hx; rw [mem_K] at hx ⊢; simp at hx ⊢
  obtain ⟨h1, h2⟩ := hx
  rw [sub_eq_zero] at h1; rw [h1]; exact h2

theorem D3_zero (i j : Idx) (a : Sym) (r : ℕ) :
    H (hlin N m w) {D i a (r + 1)} ({Z i j} ∪ {D j a r}) = 0 := by
  apply H_lin_zero; intro x hx; rw [mem_K] at hx ⊢; simp at hx ⊢
  obtain ⟨h1, h2⟩ := hx
  rw [sub_eq_zero] at h1; rw [h1, shift_shift] at h2; rwa [add_comm]

theorem D4_zero (i j : Idx) (a : Sym) (r : ℕ) :
    H (hlin N m w) {D j a r} ({Z i j} ∪ {D i a (r + 1)}) = 0 := by
  apply H_lin_zero; intro x hx; rw [mem_K] at hx ⊢; simp at hx ⊢
  obtain ⟨h1, h2⟩ := hx
  rw [sub_eq_zero] at h1; rw [h1, shift_shift, add_comm]; exact h2

theorem W1_zero (i : Idx) : H (hlin N m w) {W i} (Gset i) = 0 := by
  apply H_lin_zero; intro x hx; rw [mem_K] at hx ⊢
  simp [Gset, Yset] at hx ⊢; simp [hx.1, hx.2.1, hx.2.2]

theorem W2_zero (i : Idx) : MI (hlin N m w) {W i} (Yset i) ∅ = 0 := by
  have h1 := pl_ne i; have h2 := mi_ne i; have h3 := pl_ne_mi i
  apply MI_lin_zero
  intro x _
  set y : Ω N m := Pi.single (pl i) (x (pl i)) + Pi.single (mi i) (x (mi i)) +
    Pi.single i (Fs true (x (pl i)) + Fs false (x (mi i))) with hy
  refine ⟨y, ?_, x - y, ?_, by abel⟩
  · rw [mem_K]
    simp [hy, Pi.single_apply, h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
    abel
  · rw [mem_K]
    simp [Yset, hy, Pi.single_apply, h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]

/-- The opposite triple is disjoint from the triple `i, i⁺, i⁻`. -/
theorem triple_facts (i : Idx) :
    bar i ≠ i ∧ bar i ≠ pl i ∧ bar i ≠ mi i ∧ bar (pl i) ≠ i ∧ bar (pl i) ≠ pl i ∧
      bar (pl i) ≠ mi i ∧ bar (mi i) ≠ i ∧ bar (mi i) ≠ pl i ∧ bar (mi i) ≠ mi i ∧
      bar (bar i) = i ∧ bar (bar (pl i)) = pl i ∧ bar (bar (mi i)) = mi i ∧
      (∀ c : Idx, c = i ∨ c = pl i ∨ c = mi i ∨ c = bar i ∨ c = bar (pl i) ∨ c = bar (mi i)) := by
  revert i; decide

theorem W3_zero (i : Idx) : MI (hlin N m w) (Lset i) (Gset i) ∅ = 0 := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, b1, b2, b3, -⟩ := triple_facts i
  have h1 := pl_ne i; have h2 := mi_ne i; have h3 := pl_ne_mi i
  apply MI_lin_zero
  intro x _
  set y : Ω N m := fun c => if c = i ∨ c = pl i ∨ c = mi i then x c else shift 1 (x (bar c))
    with hy
  refine ⟨y, ?_, x - y, ?_, by abel⟩
  · rw [mem_K]
    simp [Lset, hy, t1, t2, t3, t4, t5, t6, t7, t8, t9, b1, b2, b3]
  · rw [mem_K]
    simp [Gset, Yset, hy]

theorem W4_zero (i : Idx) : H (hlin N m w) {W (bar i)} ({W i} ∪ Lset i) = 0 := by
  apply H_lin_zero; intro x hx; rw [mem_K] at hx ⊢
  have hW := hx (W i) (by simp)
  have hZ1 := hx (Z i (bar i)) (by simp [Lset])
  have hZ2 := hx (Z (pl i) (bar (pl i))) (by simp [Lset])
  have hZ3 := hx (Z (mi i) (bar (mi i))) (by simp [Lset])
  simp only [obs_W, obs_Z, sub_eq_zero] at hW hZ1 hZ2 hZ3
  simp only [mem_singleton, forall_eq, obs_W]
  rw [← bar_pl, ← bar_mi, hZ1, hZ2, hZ3, ← shift_Fs, ← shift_Fs, sub_sub, ← map_add, ← map_sub]
  rw [← sub_sub, hW, sub_self, map_zero]

/-- Positions do not wrap around: the arithmetic of `ZMod m` agrees with `ℕ` below `m`. -/
theorem val_add_nat {j : ZMod m} {r : ℕ} (h : j.val + r < m) : (j + (r : ZMod m)).val = j.val + r := by
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : r < m)]
  exact Nat.mod_eq_of_lt h

variable {S : RuleSystem Sym} {N' : ℕ}

/-- The key fact behind the rule terms: `F_± K_u ⊆ ker(P_a T^b)`. -/
theorem rule_key (hw : HaltRows S w N m) {u : List Sym} {b : ℕ} {a : Sym}
    (hρ : (u, b, a) ∈ S.rules) (s : Bool) (v : V N m)
    (hv : ∀ r (hr : r < u.length), P w u[r] (shift r v) = 0) :
    P w a (shift b (Fs s v)) = 0 := by
  obtain ⟨hu1, hu3, hb2⟩ := hw.small _ hρ
  simp only at hu1 hu3 hb2
  have hm3 : 3 ≤ m := by have := hw.len 0 (Nat.zero_le _); rw [hw.init] at this; simpa using this
  funext β
  rw [P_apply, shift_apply, Fs_apply]
  by_cases hlab : lab w β = some a
  · rw [if_pos hlab]; rfl
  rw [if_neg hlab]
  by_cases hcond : 1 ≤ (shiftB b β).1.1 ∧ (shiftB b β).1.2.1 % 2 = s.toNat
  swap
  · rw [dif_neg hcond]; rfl
  rw [dif_pos hcond]
  have hγ2 := (predB (shiftB b β) hcond.1).2
  obtain ⟨⟨n, c, j⟩, hn, hc⟩ := β
  simp only [shiftB, predB] at hcond hlab hγ2 ⊢
  obtain ⟨hn1, -⟩ := hcond
  show v ⟨(n - 1, c / 2, j - (b : ZMod m)), _⟩ = 0
  by_contra hvγ
  -- every symbol of `u` labels the corresponding position of row `n - 1`
  have hlabr : ∀ r (hr : r < u.length),
      (w (n - 1))[((j - (b : ZMod m)) + (r : ZMod m)).val]? = some u[r] := by
    intro r hr
    have hz : (if lab w ⟨(n - 1, c / 2, (j - (b : ZMod m)) + (r : ZMod m)), hγ2⟩ = some u[r] then 0
        else v (shiftB r ⟨(n - 1, c / 2, (j - (b : ZMod m)) + (r : ZMod m)), hγ2⟩)) = 0 :=
      congrFun (hv r hr) _
    by_contra hne
    have e : shiftB r (⟨(n - 1, c / 2, (j - (b : ZMod m)) + (r : ZMod m)), hγ2⟩ : Bas N m) =
        ⟨(n - 1, c / 2, j - (b : ZMod m)), hγ2⟩ := by
      apply Subtype.ext; simp [shiftB]
    have hne' : ¬lab w ⟨(n - 1, c / 2, (j - (b : ZMod m)) + (r : ZMod m)), hγ2⟩ = some u[r] := by
      simpa [lab] using hne
    rw [if_neg hne', e] at hz
    exact hvγ hz
  have hlen := hw.len (n - 1) (by omega)
  have h0 := hlabr 0 (by omega)
  simp only [Nat.cast_zero, add_zero] at h0
  have hj0 : (j - (b : ZMod m)).val < (w (n - 1)).length := by
    by_contra hge; push_neg at hge; rw [List.getElem?_eq_none hge] at h0; simp at h0
  -- so `u` occurs in row `n - 1` at position `(j - b).val`
  have hocc : Occurs u (w (n - 1)) (j - (b : ZMod m)).val := by
    intro r hr
    have hr' := hlabr r hr
    rw [val_add_nat (by omega)] at hr'
    have hlt : (j - (b : ZMod m)).val + r < (w (n - 1)).length := by
      by_contra hge; push_neg at hge; rw [List.getElem?_eq_none hge] at hr'; simp at hr'
    exact ⟨hlt, by rw [List.getElem?_eq_getElem hlt] at hr'; exact Option.some_injective _ hr'⟩
  have hs := hw.sound (n - 1) (by omega) _ hρ _ hocc
  simp only at hs
  rw [show n - 1 + 1 = n by omega] at hs
  have hlt : (j - (b : ZMod m)).val + b < (w n).length := by
    by_contra hge; push_neg at hge; rw [List.getElem?_eq_none hge] at hs; simp at hs
  have hjv : j.val = (j - (b : ZMod m)).val + b := by
    have hlen' := hw.len n hn
    rw [← val_add_nat (by omega), sub_add_cancel]
  apply hlab
  simp only [lab]
  rw [hjv]; exact hs

theorem rule_zero (hw : HaltRows S w N m) (i : Idx) {ρ : Rule Sym} (hρ : ρ ∈ S.rules) :
    ruleTerm (hlin N m w) i ρ = 0 := by
  obtain ⟨u, b, a⟩ := ρ
  apply H_lin_zero; intro x hx; rw [mem_K] at hx ⊢
  have hW := hx (W i) (by simp)
  have hu : ∀ r (hr : r < u.length), P w u[r] (shift r (x (pl i))) = 0 ∧
      P w u[r] (shift r (x (mi i))) = 0 := by
    intro r hr
    obtain ⟨m1, m2⟩ := D_pl_mem_Bu (i := i) (k := 0) hr
    rw [zero_add] at m1 m2
    exact ⟨hx _ (mem_union_right _ m1), hx _ (mem_union_right _ m2)⟩
  simp only [mem_singleton, forall_eq, obs_D]
  simp only [obs_W, sub_sub, sub_eq_zero] at hW
  rw [hW, map_add, map_add,
    rule_key w hw hρ true _ (fun r hr => (hu r hr).1),
    rule_key w hw hρ false _ (fun r hr => (hu r hr).2), add_zero]

/-- Recovery of the inputs for a live symbol. -/
theorem live_key (hw : HaltRows S w N m) {a : Sym} (ha : S.live a = true) (vp vm : V N m)
    (hp : P w a vp = 0) (hm : P w a vm = 0) (hF : Fs true vp + Fs false vm = 0) :
    vp = 0 ∧ vm = 0 := by
  -- at the final level nothing is labelled by a live symbol
  have hfin : ∀ β : Bas N m, β.1.1 = N → lab w β ≠ some a := by
    intro β hβ hl
    simp only [lab, hβ] at hl
    have hmem : a ∈ w N := List.mem_of_getElem? hl
    have := hw.nolive a hmem
    rw [ha] at this; exact Bool.noConfusion this
  have key : ∀ (s : Bool) (v : V N m), P w a v = 0 →
      (∀ β : Bas N m, ∀ h : β.1.1 < N, (Fs true vp + Fs false vm) (succB β s h) = v β) → v = 0 := by
    intro s v hv hsucc
    funext β
    by_cases hβ : β.1.1 < N
    · rw [← hsucc β hβ, hF]; rfl
    · have hβN : β.1.1 = N := by have := β.2.1; omega
      have h1 := congrFun hv β
      rw [P_apply, if_neg (hfin β hβN)] at h1
      exact h1
  have hpred : ∀ (β : Bas N m) (s : Bool) (h : β.1.1 < N) (h1 : 1 ≤ (succB β s h).1.1),
      predB (succB β s h) h1 = β := by
    intro β s h h1
    apply Subtype.ext
    obtain ⟨⟨n, c, j⟩, -⟩ := β
    cases s <;> simp [predB, succB] <;> omega
  constructor
  · apply key true vp hp
    intro β h
    simp only [Pi.add_apply, Fs_apply]
    rw [dif_pos ⟨by simp [succB], by simp [succB]⟩, dif_neg (by simp [succB]), hpred, add_zero]
  · apply key false vm hm
    intro β h
    simp only [Pi.add_apply, Fs_apply]
    rw [dif_neg (by simp [succB]), dif_pos ⟨by simp [succB], by simp [succB]⟩, hpred, zero_add]

theorem live_zero (hw : HaltRows S w N m) (i : Idx) {a : Sym} (ha : S.live a = true) :
    liveTerm (hlin N m w) i a = 0 := by
  apply H_lin_zero; intro x hx; rw [mem_K] at hx ⊢
  have hW := hx (W i) (by simp)
  have hX := hx (X i) (by simp)
  have hp := hx (D (pl i) a 0) (by simp [Bset])
  have hm := hx (D (mi i) a 0) (by simp [Bset])
  simp only [obs_W, obs_X, obs_D, shift_zero] at hW hX hp hm
  rw [hX, zero_sub, sub_eq_zero, neg_eq_iff_add_eq_zero] at hW
  have hF : Fs true (x (pl i)) + Fs false (x (mi i)) = 0 := by
    first | exact hW | linear_combination hW | linear_combination -hW
  obtain ⟨h1, h2⟩ := live_key w hw ha _ _ hp hm hF
  simp [Yset, h1, h2]

end Terms

/-! ### `δ = 0` and a positive left-hand side -/

section Final

variable {N m : ℕ} [NeZero m] (w : ℕ → List Sym) {S : RuleSystem Sym}

theorem code_zero (c : Code) : c.val (hlin N m w) = 0 := by
  cases c with
  | XX i j => simp only [Code.val]; split_ifs with h; exacts [XX_zero w h, rfl]
  | EXX i j => simp only [Code.val]; split_ifs; exacts [EXX_zero w i j, rfl]
  | EX i j => simp only [Code.val]; split_ifs with h; exacts [EX_zero w h, rfl]
  | XZ1 i j => simp only [Code.val]; split_ifs; exacts [XZ1_zero w i j, rfl]
  | XZ2 i j => simp only [Code.val]; split_ifs; exacts [XZ2_zero w i j, rfl]
  | ZX i j => simp only [Code.val]; split_ifs with h; exacts [ZX_zero w h, rfl]
  | ZXX i j k => simp only [Code.val]; split_ifs with h; exacts [ZXX_zero w h, rfl]
  | ZZ i j k => simp only [Code.val]; split_ifs with h; exacts [ZZ_zero w h, rfl]
  | ZE1 i j k => simp only [Code.val]; split_ifs; exacts [ZE1_zero w i j k, rfl]
  | ZE2 i j k => simp only [Code.val]; split_ifs; exacts [ZE2_zero w i j k, rfl]
  | W1 i => exact W1_zero w i
  | W2 i => exact W2_zero w i
  | W3 i => exact W3_zero w i
  | W4 i => exact W4_zero w i

theorem code2_zero (a : Sym) (c : Code2) : c.val (hlin N m w) a = 0 := by
  cases c with
  | D1 r i => exact D1_zero w i a r
  | D2 r i j => simp only [Code2.val]; split_ifs; exacts [D2_zero w i j a r, rfl]
  | D3 r i j => simp only [Code2.val]; split_ifs; exacts [D3_zero w i j a r, rfl]
  | D4 r i j => simp only [Code2.val]; split_ifs; exacts [D4_zero w i j a r, rfl]

/-- **All terms of `δ` vanish** in the linear model. -/
theorem delta_zero (hw : HaltRows S w N m) : delta S (hlin N m w) = 0 := by
  unfold delta
  rw [Finset.sum_eq_zero (fun c _ => code_zero w c),
    Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun c _ => code2_zero w a c)),
    Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun ρ hρ => rule_zero w hw i hρ)),
    Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun a ha =>
      live_zero w hw i (by simpa using ha)))]
  simp

/-- `H(X_i | D_i(a*, 0)) = dim ker P_{a*} ≥ 1`. -/
theorem lhs_term_pos (hw : HaltRows S w N m) (i : Idx) :
    0 < H (hlin N m w) {X i} {D i S.init 0} := by
  let β0 : Bas N m := ⟨(0, 0, 0), by simp⟩
  let x0 : Ω N m := Pi.single i (Pi.single β0 1)
  have hlab0 : lab w β0 = some S.init := by simp [lab, β0, hw.init]
  have hx0 : x0 ∈ K N m w {D i S.init 0} := by
    rw [mem_K]
    simp only [mem_singleton, forall_eq, obs_D, shift_zero, x0, Pi.single_eq_same]
    funext β
    rw [P_apply]
    split_ifs with hβ
    · rfl
    · have : β ≠ β0 := by rintro rfl; exact hβ hlab0
      simp [Pi.single_apply, this]
  have hx0' : x0 ∉ K N m w ({X i} ∪ {D i S.init 0}) := by
    rw [mem_K]
    intro h
    have h1 := congrFun (h (X i) (by simp)) β0
    simp [x0] at h1
  have hlt : K N m w ({X i} ∪ {D i S.init 0}) < K N m w {D i S.init 0} :=
    lt_of_le_of_ne (K_anti w subset_union_right) (fun e => hx0' (e ▸ hx0))
  have := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 : fr (K N m w ({X i} ∪ {D i S.init 0})) < fr (K N m w {D i S.init 0}) := by
    unfold fr; exact_mod_cast this
  simp only [H, hlin_eq]; linarith

theorem lhs_pos (hw : HaltRows S w N m) : 0 < lhs S (hlin N m w) :=
  Finset.sum_pos (fun i _ => lhs_term_pos w hw i) Finset.univ_nonempty

/-- **Theorem 2, halting direction (abstract form).** The rank function of the linear model is
a polymatroid with `δ = 0` and positive left-hand side, so inequality (4) fails. -/
theorem ineq4_fails (hw : HaltRows S w N m) :
    IsPoly (hlin N m w) ∧ delta S (hlin N m w) = 0 ∧ 0 < lhs S (hlin N m w) ∧
      ¬ Ineq4 S (hlin N m w) := by
  refine ⟨hlin_isPoly w, delta_zero w hw, lhs_pos w hw, ?_⟩
  unfold Ineq4
  rw [delta_zero w hw, mul_zero, not_le]
  exact lhs_pos w hw

end Final

end LinModel

end CQC
