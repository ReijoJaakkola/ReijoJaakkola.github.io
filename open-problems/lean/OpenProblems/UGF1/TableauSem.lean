import OpenProblems.UGF1.Tableau

/-!
# 005: the succinct tableau encoding (Lemma `int:lem:tableau`): semantics

This file evaluates the sentences of `Tableau.lean` at addresses.

**Addresses.** For an ordered pair `(z, o)` of distinct elements and `A : ℕ → Bool` (the address
bits `b < 2r`), `encV r z o A` assigns `z`, `o` to the variables `z`, `o` and `(z, o)` or `(o, z)`
to the pair `(x_b, y_b)` according to the bit `A b`. `adr r z o A` is the tuple of the values of
the variables. An assignment that satisfies `Addr(v̄)` encodes the address of its pair
(`addr_enc`), and every assignment encoding an address satisfies `Addr(v̄)` (`sat_addrF`). The
time of an address is `tm A` (bits `0, …, r - 1`) and its cell is `cl A` (bits
`r, …, 2r - 1`).

**Atoms with exchanged pairs** (`sat_atomD`). If the assignment encodes `A`, then the atom
`R(κ v̄)` that exchanges the pairs of the bits in `D` holds iff `R` holds at the address `A`
with the bits in `D` flipped. This is how the sentences reach the neighbouring addresses without
substituting variables.

The remaining lemmas evaluate each constraint at an encoded address.
-/

universe u

namespace OpenProblems

open Dissertation UGF Fml

namespace UGF1

open scoped Classical

section Encoding

variable {X : Type u} {r : ℕ}

/-- The values of the variables for the pair `(z, o)` and the address bits `A`. -/
def encV (r : ℕ) (z o : X) (A : ℕ → Bool) (v : ℕ) : X :=
  if v < 2 then (if v = 0 then z else o)
  else if v < 2 + 2 * r then (if A (v - 2) = true then o else z)
  else (if A (v - 2 - 2 * r) = true then z else o)

theorem encV_zero (z o : X) (A : ℕ → Bool) : encV r z o A 0 = z := by simp [encV]

theorem encV_one (z o : X) (A : ℕ → Bool) : encV r z o A 1 = o := by simp [encV]

theorem encV_x (z o : X) (A : ℕ → Bool) {b : ℕ} (hb : b < 2 * r) :
    encV r z o A (2 + b) = if A b = true then o else z := by
  have h1 : (2 + b < 2) = False := eq_false (by omega)
  have h2 : (2 + b < 2 + 2 * r) = True := eq_true (by omega)
  simp only [encV, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]

theorem encV_y (z o : X) (A : ℕ → Bool) {b : ℕ} (hb : b < 2 * r) :
    encV r z o A (2 + 2 * r + b) = if A b = true then z else o := by
  have h1 : (2 + 2 * r + b < 2) = False := eq_false (by omega)
  have h2 : (2 + 2 * r + b < 2 + 2 * r) = False := eq_false (by omega)
  have e : 2 + 2 * r + b - 2 - 2 * r = b := by omega
  simp only [encV, h1, h2, ↓reduceIte, e]

/-- Flipping the bits `D` of the address. -/
def flipA (A D : ℕ → Bool) : ℕ → Bool := fun b => xor (A b) (D b)

theorem encV_swapD (z o : X) (A D : ℕ → Bool) {v : ℕ} (hv : v < 4 * r + 2) :
    encV r z o A (swapD r D v) = encV r z o (flipA A D) v := by
  rcases var_cases hv with h | ⟨b, hb, rfl | rfl⟩
  · rw [swapD_small r D h]
    simp [encV, h]
  · rw [swapD_x r D hb]
    cases hD : D b <;> cases hA : A b <;>
      simp [encV_x z o _ hb, encV_y z o _ hb, flipA, hD, hA]
  · rw [swapD_y r D hb]
    cases hD : D b <;> cases hA : A b <;>
      simp [encV_x z o _ hb, encV_y z o _ hb, flipA, hD, hA]

/-- The tuple of the variables for the pair `(z, o)` and the address `A`. -/
def adr (r : ℕ) (z o : X) (A : ℕ → Bool) : Fin (4 * r + 2) → X := fun p => encV r z o A p.1

/-- The assignment `s` encodes the address `A` for the pair `(z, o)`. -/
def Enc (r : ℕ) (s : ℕ → X) (z o : X) (A : ℕ → Bool) : Prop :=
  ∀ v < 4 * r + 2, s v = encV r z o A v

theorem adr_congr {z o : X} {A A' : ℕ → Bool} (h : ∀ b < 2 * r, A b = A' b) :
    adr r z o A = adr r z o A' := by
  funext p
  have hp := p.2
  simp only [adr]
  rcases var_cases hp with h' | ⟨b, hb, e | e⟩
  · simp [encV, h']
  · rw [e, encV_x z o A hb, encV_x z o A' hb, h b hb]
  · rw [e, encV_y z o A hb, encV_y z o A' hb, h b hb]

theorem adr_inj {z o : X} (hzo : z ≠ o) {A A' : ℕ → Bool} (h : adr r z o A = adr r z o A') :
    ∀ b < 2 * r, A b = A' b := by
  intro b hb
  have := congrFun h ⟨2 + b, by omega⟩
  simp only [adr, encV_x z o _ hb] at this
  cases hA : A b <;> cases hA' : A' b
  · rfl
  · simp only [hA, hA', Bool.false_eq_true, ↓reduceIte] at this
    exact absurd this hzo
  · simp only [hA, hA', Bool.false_eq_true, ↓reduceIte] at this
    exact absurd this.symm hzo
  · rfl

theorem adr_pair {z o z' o' : X} {A A' : ℕ → Bool} (h : adr r z o A = adr r z' o' A') :
    z = z' ∧ o = o' := by
  have h0 := congrFun h ⟨0, by omega⟩
  have h1 := congrFun h ⟨1, by omega⟩
  simp only [adr, encV_zero, encV_one] at h0 h1
  exact ⟨h0, h1⟩

theorem enc_encV (z o : X) (A : ℕ → Bool) : Enc r (encV r z o A) z o A := fun _ _ => rfl

theorem enc_upd {s t : ℕ → X} {z o : X} {A : ℕ → Bool} (h : Enc r t z o A) :
    Enc r (upd (Finset.range (4 * r + 2)) t s) z o A := fun v hv => by
  rw [upd_of_mem (Finset.mem_range.2 hv)]
  exact h v hv

variable {s : ℕ → X} {z o : X} {A : ℕ → Bool}

theorem Enc.zero (h : Enc r s z o A) : s 0 = z := by rw [h 0 (by omega), encV_zero]

theorem Enc.one (h : Enc r s z o A) : s 1 = o := by rw [h 1 (by omega), encV_one]

theorem Enc.x (h : Enc r s z o A) {b : ℕ} (hb : b < 2 * r) :
    s (2 + b) = if A b = true then o else z := by
  rw [h _ (by omega), encV_x z o A hb]

theorem Enc.y (h : Enc r s z o A) {b : ℕ} (hb : b < 2 * r) :
    s (2 + 2 * r + b) = if A b = true then z else o := by
  rw [h _ (by omega), encV_y z o A hb]

theorem Enc.comp (h : Enc r s z o A) (D : ℕ → Bool) :
    (fun p : Fin (4 * r + 2) => s (swapD r D p.1)) = adr r z o (flipA A D) := by
  funext p
  rw [h _ (swapD_lt r D p.2), encV_swapD z o A D p.2]
  rfl

end Encoding

/-! ### Grid coordinates -/

/-- The time of an address. -/
def tm (r : ℕ) (A : ℕ → Bool) : Fin r → Bool := fun j => A j.1

/-- The cell of an address. -/
def cl (r : ℕ) (A : ℕ → Bool) : Fin r → Bool := fun j => A (r + j.1)

/-- The address with time `t` and cell `i`. -/
def encA {r : ℕ} (t i : Fin r → Bool) : ℕ → Bool := fun b =>
  if h : b < r then t ⟨b, h⟩ else if h' : b < 2 * r then i ⟨b - r, by omega⟩ else false

theorem tm_encA {r : ℕ} (t i : Fin r → Bool) : tm r (encA t i) = t := by
  funext j
  simp [tm, encA, j.2]

theorem cl_encA {r : ℕ} (t i : Fin r → Bool) : cl r (encA t i) = i := by
  funext j
  have h1 : ¬ (r + j.1 < r) := by omega
  have h2 : r + j.1 < 2 * r := by omega
  simp only [cl, encA, h1, h2, dite_false, dite_true]
  congr 1
  ext
  simp

theorem encA_tm_cl {r : ℕ} (A : ℕ → Bool) : ∀ b < 2 * r, encA (tm r A) (cl r A) b = A b := by
  intro b hb
  by_cases h : b < r
  · simp [encA, tm, h]
  · simp only [encA, h, hb, dite_false, dite_true, cl]
    congr 1
    omega

theorem tm_flipT {r c : ℕ} (hc : c < r) (A : ℕ → Bool) :
    tm r (flipA A (flipT c)) = flipTo ⟨c, hc⟩ (tm r A) := by
  funext j
  simp only [tm, flipA, flipT, flipTo, Fin.le_def]
  by_cases h : j.1 ≤ c <;> simp [h]

theorem cl_flipT {r c : ℕ} (hc : c < r) (A : ℕ → Bool) :
    cl r (flipA A (flipT c)) = cl r A := by
  funext j
  have : ¬ (r + j.1 ≤ c) := by omega
  simp [cl, flipA, flipT, this]

theorem tm_flipC {r c : ℕ} (A : ℕ → Bool) : tm r (flipA A (flipC r c)) = tm r A := by
  funext j
  have : ¬ (r ≤ j.1) := by omega
  simp [tm, flipA, flipC, this]

theorem cl_flipC {r c : ℕ} (hc : c < r) (A : ℕ → Bool) :
    cl r (flipA A (flipC r c)) = flipTo ⟨c, hc⟩ (cl r A) := by
  funext j
  simp only [cl, flipA, flipC, flipTo, Fin.le_def]
  by_cases h : j.1 ≤ c
  · have : r ≤ r + j.1 ∧ r + j.1 ≤ r + c := ⟨by omega, by omega⟩
    simp [h, this]
  · have : ¬ (r ≤ r + j.1 ∧ r + j.1 ≤ r + c) := fun h' => h (by omega)
    simp [h, this]

theorem flipA_flipBit (A : ℕ → Bool) (b : ℕ) : ∀ b', flipA (flipA A (flipBit b)) (flipBit b) b' = A b' := by
  intro b'
  simp only [flipA, flipBit]
  by_cases h : b' = b <;> simp [h]

/-! ### Truth of the formulas at an encoded address -/

section Sat

variable {M0 M1 : WSys} {r : ℕ} {X : Type u} {I : (TV M0 M1 r).Interp X} {s : ℕ → X} {z o : X}
  {A : ℕ → Bool}

theorem sat_atomD (hE : Enc r s z o A) (R : TSym M0.Lab M1.Lab) (D : ℕ → Bool) :
    Sat I (atomD R D : TF M0 M1 r) s ↔ I R (adr r z o (flipA A D)) := by
  simp only [atomD, sat_rel]
  rw [show (s ∘ fun p : Fin (4 * r + 2) => swapD r D p.1) = adr r z o (flipA A D) from hE.comp D]

theorem flipA_noFlip (A : ℕ → Bool) : flipA A noFlip = A := by
  funext b
  simp [flipA, noFlip]

theorem sat_atom0 (hE : Enc r s z o A) (R : TSym M0.Lab M1.Lab) :
    Sat I (atomD R noFlip : TF M0 M1 r) s ↔ I R (adr r z o A) := by
  rw [sat_atomD hE, flipA_noFlip]

theorem sat_bitF (hE : Enc r s z o A) (hzo : z ≠ o) {b : ℕ} (hb : b < 2 * r) (v : Bool) :
    Sat I (bitF b v : TF M0 M1 r) s ↔ A b = v := by
  simp only [bitF, xv, sat_eq]
  cases v <;> cases hA : A b <;> simp [hE.x hb, hE.zero, hE.one, hA, hzo, Ne.symm hzo]

theorem sat_cj {l : List (TF M0 M1 r)} : Sat I (cj l) s ↔ ∀ φ ∈ l, Sat I φ s := sat_conjL l

theorem sat_dj {l : List (TF M0 M1 r)} : Sat I (dj l) s ↔ ∃ φ ∈ l, Sat I φ s := sat_disjL l

theorem sat_addrF (hE : Enc r s z o A) (hzo : z ≠ o) : Sat I (addrF : TF M0 M1 r) s := by
  simp only [addrF, sat_conj, sat_neg, sat_eq, sat_cj, List.mem_map, List.mem_range]
  refine ⟨by rw [hE.zero, hE.one]; exact hzo, ?_⟩
  rintro φ ⟨b, hb, rfl⟩
  simp only [bitPair, sat_disj, sat_conj, sat_eq, xv, yv]
  cases hA : A b <;> simp [hE.x hb, hE.y hb, hE.zero, hE.one, hA]

/-- An assignment satisfying `Addr(v̄)` encodes the address of its pair. -/
theorem addr_enc (h : Sat I (addrF : TF M0 M1 r) s) :
    s 0 ≠ s 1 ∧ Enc r s (s 0) (s 1) (fun b => decide (s (2 + b) = s 1)) := by
  simp only [addrF, sat_conj, sat_neg, sat_eq, sat_cj, List.mem_map, List.mem_range] at h
  obtain ⟨hzo, h⟩ := h
  refine ⟨hzo, fun v hv => ?_⟩
  rcases var_cases hv with h' | ⟨b, hb, rfl | rfl⟩
  · rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · simp [encV]
    · simp [encV]
  · rw [encV_x _ _ _ hb]
    by_cases e : s (2 + b) = s 1
    · simp [e]
    · have hp := h (bitPair b) ⟨b, hb, rfl⟩
      simp only [bitPair, sat_disj, sat_conj, sat_eq, xv, yv] at hp
      simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases hp with hp | hp
      · exact hp.1
      · exact absurd hp.1 e
  · rw [encV_y _ _ _ hb]
    have hp := h (bitPair b) ⟨b, hb, rfl⟩
    simp only [bitPair, sat_disj, sat_conj, sat_eq, xv, yv] at hp
    by_cases e : s (2 + b) = s 1
    · simp only [e, decide_true, ↓reduceIte]
      rcases hp with hp | hp
      · exact absurd (hp.1.symm.trans e) hzo
      · exact hp.2
    · simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases hp with hp | hp
      · exact hp.2
      · exact absurd hp.1 e

theorem sat_univF {κ : TF M0 M1 r} :
    Sat I (univF κ) s ↔ ∀ t : ℕ → X, Sat I gAt (upd (Finset.range (4 * r + 2)) t s) →
      Sat I addrF (upd (Finset.range (4 * r + 2)) t s) →
        Sat I κ (upd (Finset.range (4 * r + 2)) t s) := by
  simp only [univF, sat_gall, sat_imp]

/-- A universal constraint holds at every guarded address. -/
theorem univF_elim {κ : TF M0 M1 r} (h : Sat I (univF κ) s) (hzo : z ≠ o)
    (hG : I .G (adr r z o A)) :
    Sat I κ (upd (Finset.range (4 * r + 2)) (encV r z o A) s) := by
  have hE := enc_upd (s := s) (enc_encV (r := r) z o A)
  exact sat_univF.1 h _ ((sat_atom0 hE .G).2 hG) (sat_addrF hE hzo)

/-- A universal constraint holds if it holds at every guarded address. -/
theorem univF_intro {κ : TF M0 M1 r}
    (h : ∀ (s' : ℕ → X) (z o : X) (A : ℕ → Bool), z ≠ o → Enc r s' z o A →
      I .G (adr r z o A) → Sat I κ s') : Sat I (univF κ) s :=
  sat_univF.2 fun t hg ha => by
    obtain ⟨hzo, hE⟩ := addr_enc ha
    exact h _ _ _ _ hzo hE ((sat_atom0 hE .G).1 hg)

theorem sat_allT (hE : Enc r s z o A) (hzo : z ≠ o) (v : Bool) :
    Sat I (allT v : TF M0 M1 r) s ↔ ∀ j : Fin r, tm r A j = v := by
  simp only [allT, sat_cj, List.mem_map, List.mem_range]
  constructor
  · intro h j
    exact (sat_bitF hE hzo (by omega) v).1 (h _ ⟨j.1, j.2, rfl⟩)
  · rintro h φ ⟨j, hj, rfl⟩
    exact (sat_bitF hE hzo (by omega) v).2 (h ⟨j, hj⟩)

theorem sat_allC (hE : Enc r s z o A) (hzo : z ≠ o) (v : Bool) :
    Sat I (allC v : TF M0 M1 r) s ↔ ∀ j : Fin r, cl r A j = v := by
  simp only [allC, sat_cj, List.mem_map, List.mem_range]
  constructor
  · intro h j
    exact (sat_bitF hE hzo (by omega) v).1 (h _ ⟨j.1, j.2, rfl⟩)
  · rintro h φ ⟨j, hj, rfl⟩
    exact (sat_bitF hE hzo (by omega) v).2 (h ⟨j, hj⟩)

theorem sat_caseT (hE : Enc r s z o A) (hzo : z ≠ o) {c : ℕ} (hc : c < r) :
    Sat I (caseT c : TF M0 M1 r) s ↔ SuccAt ⟨c, hc⟩ (tm r A) := by
  simp only [caseT, sat_cj, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
    SuccAt, tm, Fin.lt_def]
  constructor
  · intro h
    refine ⟨fun j hj => (sat_bitF hE hzo (by omega) _).1 (h _ (Or.inl ⟨j.1, hj, rfl⟩)),
      (sat_bitF hE hzo (by omega) _).1 (h _ (Or.inr rfl))⟩
  · rintro ⟨h1, h2⟩ φ (⟨j, hj, rfl⟩ | rfl)
    · exact (sat_bitF hE hzo (by omega) _).2 (h1 ⟨j, by omega⟩ hj)
    · exact (sat_bitF hE hzo (by omega) _).2 h2

theorem sat_caseS (hE : Enc r s z o A) (hzo : z ≠ o) {c : ℕ} (hc : c < r) :
    Sat I (caseS c : TF M0 M1 r) s ↔ SuccAt ⟨c, hc⟩ (cl r A) := by
  simp only [caseS, sat_cj, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
    SuccAt, cl, Fin.lt_def]
  constructor
  · intro h
    refine ⟨fun j hj => (sat_bitF hE hzo (by omega) _).1 (h _ (Or.inl ⟨j.1, hj, rfl⟩)),
      (sat_bitF hE hzo (by omega) _).1 (h _ (Or.inr rfl))⟩
  · rintro ⟨h1, h2⟩ φ (⟨j, hj, rfl⟩ | rfl)
    · exact (sat_bitF hE hzo (by omega) _).2 (h1 ⟨j, by omega⟩ hj)
    · exact (sat_bitF hE hzo (by omega) _).2 h2

theorem sat_caseP (hE : Enc r s z o A) (hzo : z ≠ o) {c : ℕ} (hc : c < r) :
    Sat I (caseP c : TF M0 M1 r) s ↔ PredAt ⟨c, hc⟩ (cl r A) := by
  simp only [caseP, sat_cj, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
    PredAt, cl, Fin.lt_def]
  constructor
  · intro h
    refine ⟨fun j hj => (sat_bitF hE hzo (by omega) _).1 (h _ (Or.inl ⟨j.1, hj, rfl⟩)),
      (sat_bitF hE hzo (by omega) _).1 (h _ (Or.inr rfl))⟩
  · rintro ⟨h1, h2⟩ φ (⟨j, hj, rfl⟩ | rfl)
    · exact (sat_bitF hE hzo (by omega) _).2 (h1 ⟨j, by omega⟩ hj)
    · exact (sat_bitF hE hzo (by omega) _).2 h2

theorem sat_lowC (hE : Enc r s z o A) (hzo : z ≠ o) (m : ℕ) :
    Sat I (lowC m : TF M0 M1 r) s ↔ ∀ j : Fin r, m ≤ j.1 → cl r A j = false := by
  simp only [lowC, sat_cj, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h j hj
    exact (sat_bitF hE hzo (by omega) _).1 (h _ ⟨j.1, ⟨j.2, hj⟩, rfl⟩)
  · rintro h φ ⟨j, ⟨hj, hmj⟩, rfl⟩
    exact (sat_bitF hE hzo (by omega) _).2 (h ⟨j, hj⟩ hmj)

theorem sat_delimC (hE : Enc r s z o A) (hzo : z ≠ o) (m : ℕ) :
    Sat I (delimC m : TF M0 M1 r) s ↔ ∀ j : Fin r, cl r A j = decide (j.1 = m) := by
  simp only [delimC, sat_cj, List.mem_map, List.mem_range]
  constructor
  · intro h j
    exact (sat_bitF hE hzo (by omega) _).1 (h _ ⟨j.1, j.2, rfl⟩)
  · rintro h φ ⟨j, hj, rfl⟩
    exact (sat_bitF hE hzo (by omega) _).2 (h ⟨j, hj⟩)

/-- The kind of the cell `i` when `I(v̄)` has the truth value `ib`. -/
noncomputable def clsOf (m : ℕ) {r : ℕ} (i : Fin r → Bool) (ib : Bool) : Cls :=
  if ∀ j : Fin r, m ≤ j.1 → i j = false then .inp (decide (∀ j, i j = false)) ib
  else if ∀ j : Fin r, i j = decide (j.1 = m) then .delim else .blank

theorem clsOf_low {m r : ℕ} {i : Fin r → Bool} {ib : Bool}
    (h : ∀ j : Fin r, m ≤ j.1 → i j = false) :
    clsOf m i ib = .inp (decide (∀ j, i j = false)) ib :=
  ite_cond_eq_true _ _ (eq_true h)

theorem clsOf_delim {m r : ℕ} {i : Fin r → Bool} {ib : Bool}
    (h : ¬ ∀ j : Fin r, m ≤ j.1 → i j = false) (hd : ∀ j : Fin r, i j = decide (j.1 = m)) :
    clsOf m i ib = .delim := by
  rw [clsOf, ite_cond_eq_false _ _ (eq_false h), ite_cond_eq_true _ _ (eq_true hd)]

theorem clsOf_blank {m r : ℕ} {i : Fin r → Bool} {ib : Bool}
    (h : ¬ ∀ j : Fin r, m ≤ j.1 → i j = false) (hd : ¬ ∀ j : Fin r, i j = decide (j.1 = m)) :
    clsOf m i ib = .blank := by
  rw [clsOf, ite_cond_eq_false _ _ (eq_false h), ite_cond_eq_false _ _ (eq_false hd)]

theorem cellCls_eq (m : ℕ) {r : ℕ} (w : (Fin m → Bool) → Bool) (i : Fin r → Bool) :
    cellCls m w i = clsOf m i (w (lowOf m i)) := rfl

theorem sat_clsF (hE : Enc r s z o A) (hzo : z ≠ o) (m : ℕ) (c : Cls) :
    Sat I (clsF m c : TF M0 M1 r) s ↔
      clsOf m (cl r A) (decide (I .I (adr r z o A))) = c := by
  have hl := sat_lowC (I := I) hE hzo m
  have hd := sat_delimC (I := I) hE hzo m
  have hz := sat_allC (I := I) hE hzo false
  have hi := sat_atom0 (I := I) hE (TSym.I : TSym M0.Lab M1.Lab)
  cases c with
  | inp f v =>
    simp only [clsF, sat_cj, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    rw [hl]
    by_cases hlow : ∀ j : Fin r, m ≤ j.1 → cl r A j = false
    · rw [clsOf_low hlow]
      simp only [eq_true hlow, true_and]
      cases f <;> cases v <;> simp [sat_neg, hz, hi, iAt]
    · simp only [eq_false hlow, false_and, false_iff]
      by_cases hdel : ∀ j : Fin r, cl r A j = decide (j.1 = m)
      · rw [clsOf_delim hlow hdel]
        simp
      · rw [clsOf_blank hlow hdel]
        simp
  | delim =>
    simp only [clsF, sat_conj, sat_neg]
    rw [hl, hd]
    by_cases hlow : ∀ j : Fin r, m ≤ j.1 → cl r A j = false
    · rw [clsOf_low hlow]
      simp only [eq_true hlow, not_true_eq_false, false_and, false_iff]
      simp
    · by_cases hdel : ∀ j : Fin r, cl r A j = decide (j.1 = m)
      · rw [clsOf_delim hlow hdel]
        simp only [eq_false hlow, eq_true hdel, not_false_eq_true, and_true]
      · rw [clsOf_blank hlow hdel]
        simp only [eq_false hdel, and_false, false_iff]
        simp
  | blank =>
    simp only [clsF, sat_conj, sat_neg]
    rw [hl, hd]
    by_cases hlow : ∀ j : Fin r, m ≤ j.1 → cl r A j = false
    · rw [clsOf_low hlow]
      simp only [eq_true hlow, not_true_eq_false, false_and, false_iff]
      simp
    · by_cases hdel : ∀ j : Fin r, cl r A j = decide (j.1 = m)
      · rw [clsOf_delim hlow hdel]
        simp only [eq_true hdel, not_true_eq_false, and_false, false_iff]
        simp
      · rw [clsOf_blank hlow hdel]
        simp only [eq_false hlow, eq_false hdel, not_false_eq_true, and_true]

theorem sat_labsF (hE : Enc r s z o A) (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab)
    (P : M.Lab → Prop) (D : ℕ → Bool) :
    Sat I (labsF M T P D : TF M0 M1 r) s ↔ ∃ a, P a ∧ I (T a) (adr r z o (flipA A D)) := by
  simp only [labsF, sat_dj, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨φ, ⟨a, ha, rfl⟩, h⟩
    exact ⟨a, ha, (sat_atomD hE _ D).1 h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨_, ⟨a, ha, rfl⟩, (sat_atomD hE _ D).2 h⟩

theorem sat_oneF (hE : Enc r s z o A) (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) :
    Sat I (oneF M T : TF M0 M1 r) s ↔ (∃ a, I (T a) (adr r z o A)) ∧
      ∀ a a', a ≠ a' → ¬ (I (T a) (adr r z o A) ∧ I (T a') (adr r z o A)) := by
  simp only [oneF, sat_conj, sat_labsF hE, flipA_noFlip, true_and, sat_cj, List.mem_map,
    Finset.mem_toList, Finset.mem_filter, Finset.mem_univ]
  apply and_congr Iff.rfl
  constructor
  · intro h a a' haa'
    have := h _ ⟨(a, a'), haa', rfl⟩
    simpa [sat_neg, sat_conj, sat_atom0 hE] using this
  · rintro h φ ⟨x, hx, rfl⟩
    simpa [sat_neg, sat_conj, sat_atom0 hE] using h x.1 x.2 hx

theorem sat_initF (hE : Enc r s z o A) (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) (m : ℕ) :
    Sat I (initF M T m : TF M0 M1 r) s ↔ ∀ c : Cls, Sat I (allT false : TF M0 M1 r) s →
      Sat I (clsF m c : TF M0 M1 r) s → ∃ a, M.init c a ∧ I (T a) (adr r z o A) := by
  simp only [initF, sat_cj, List.mem_map]
  constructor
  · intro h c h1 h2
    have := h _ ⟨c, mem_allCls c, rfl⟩
    rw [sat_imp, sat_conj, sat_labsF hE, flipA_noFlip] at this
    exact this ⟨h1, h2⟩
  · rintro h φ ⟨c, -, rfl⟩
    rw [sat_imp, sat_conj, sat_labsF hE, flipA_noFlip]
    exact fun hc => h c hc.1 hc.2

theorem sat_accF (hE : Enc r s z o A) (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) :
    Sat I (accF M T : TF M0 M1 r) s ↔ (Sat I (allT true : TF M0 M1 r) s →
      Sat I (allC false : TF M0 M1 r) s → ∃ a, M.acc a ∧ I (T a) (adr r z o A)) := by
  simp only [accF, sat_imp, sat_conj, sat_labsF hE, flipA_noFlip]
  exact ⟨fun h h1 h2 => h ⟨h1, h2⟩, fun h h' => h h'.1 h'.2⟩

theorem sat_stepF (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) :
    Sat I (stepF M T : TF M0 M1 r) s ↔ ∀ c < r, ∀ P ∈ optCases r, ∀ S ∈ optCases r,
      Sat I (winF M T c P S : TF M0 M1 r) s := by
  simp only [stepF, sat_cj, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · intro h c hc P hP S hS
    exact h _ ⟨c, hc, P, hP, S, hS, rfl⟩
  · rintro h φ ⟨c, hc, P, hP, S, hS, rfl⟩
    exact h c hc P hP S hS

theorem sat_winF (hE : Enc r s z o A) (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) (c : ℕ)
    (P S : Option ℕ) :
    Sat I (winF M T c P S : TF M0 M1 r) s ↔
      (Sat I (caseT c : TF M0 M1 r) s → Sat I (casePO P : TF M0 M1 r) s →
        Sat I (caseSO S : TF M0 M1 r) s →
        ∃ x ∈ winList M, Sat I (nbF M T P x.1 : TF M0 M1 r) s ∧ I (T x.2.1) (adr r z o A) ∧
          Sat I (nbF M T S x.2.2.1 : TF M0 M1 r) s ∧
          I (T x.2.2.2) (adr r z o (flipA A (flipT c)))) := by
  simp only [winF, sat_imp, sat_cj, sat_dj, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.mem_map]
  constructor
  · intro h h1 h2 h3
    obtain ⟨φ, ⟨x, hx, rfl⟩, hφ⟩ := h ⟨h1, h2, h3⟩
    rw [sat_cj] at hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hφ
    exact ⟨x, hx, hφ.1, (sat_atom0 hE _).1 hφ.2.1, hφ.2.2.1, (sat_atomD hE _ _).1 hφ.2.2.2⟩
  · rintro h ⟨h1, h2, h3⟩
    obtain ⟨x, hx, k1, k2, k3, k4⟩ := h h1 h2 h3
    refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
    rw [sat_cj]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨k1, (sat_atom0 hE _).2 k2, k3, (sat_atomD hE _ _).2 k4⟩

theorem sat_nbF_none (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) (o' : Option M.Lab) :
    Sat I (nbF M T none o' : TF M0 M1 r) s ↔ o' = none := by
  cases o' with
  | none =>
    show Sat I (eq 0 0 : TF M0 M1 r) s ↔ _
    simp
  | some a =>
    show Sat I (neg (eq 0 0) : TF M0 M1 r) s ↔ _
    simp

theorem sat_nbF_some (hE : Enc r s z o A) (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab) (c : ℕ)
    (o' : Option M.Lab) :
    Sat I (nbF M T (some c) o' : TF M0 M1 r) s ↔
      ∃ a, o' = some a ∧ I (T a) (adr r z o (flipA A (flipC r c))) := by
  cases o' with
  | none =>
    show Sat I (neg (eq 0 0) : TF M0 M1 r) s ↔ _
    simp
  | some a =>
    show Sat I (atomD (T a) (flipC r c) : TF M0 M1 r) s ↔ _
    rw [sat_atomD hE]
    simp

end Sat

end UGF1

end OpenProblems
