import OpenProblems.UGF1.TableauLemma
import Dissertation.UGF1.Size

/-!
# 005: symbols and size of the tableau sentences (Lemma `int:lem:tableau`)

**Symbols** (`syms_common`). The relation symbols of `α_m` are `G`, `I` and the label symbols
of the first system; those of `β_m` are `G`, `I` and the label symbols of the second system.
So every symbol common to `α_m` and `¬β_m` is `G` or `I`. All symbols have arity `4r + 2`.

**Size** (`size_tableau`). With `k₀, k₁` labels and `2^r × 2^r` tableaux,
`|α_m| + |¬β_m| ≤ 1400 (k₀ + k₁ + 1)^4 (r + 1)^4`.
The largest part is constraint (c): `r` cases of the time successor, `r + 1` cases of each cell
neighbour, and at most `(k + 1)² k²` windows per case, each of size `O(r)`. Since `r = O(m)` in
005, the combined size is polynomial in `m`.
-/

namespace OpenProblems

open Dissertation UGF Fml

namespace UGF1

open scoped Classical

/-! ### Symbols -/

/-- Every relation symbol of `φ` satisfies `P`. -/
def SymsIn {τ : Vocab} (P : τ.Sym → Prop) (φ : Fml τ ℕ) : Prop := ∀ R ∈ φ.syms, P R

namespace SymsIn

variable {τ : Vocab} {P : τ.Sym → Prop}

theorem rel' {R : τ.Sym} (h : P R) (xs : Fin (τ.arity R) → ℕ) : SymsIn P (Fml.rel R xs) := by
  intro R' hR'
  simp only [Fml.syms, Set.mem_singleton_iff] at hR'
  exact hR' ▸ h

theorem eq' (x y : ℕ) : SymsIn P (Fml.eq x y : Fml τ ℕ) := by
  intro R hR
  simp [Fml.syms] at hR

theorem neg' {φ : Fml τ ℕ} (h : SymsIn P φ) : SymsIn P (Fml.neg φ) := h

theorem conj' {φ ψ : Fml τ ℕ} (h1 : SymsIn P φ) (h2 : SymsIn P ψ) :
    SymsIn P (Fml.conj φ ψ) := by
  intro R hR
  rcases (Set.mem_union R φ.syms ψ.syms).1 hR with h | h
  exacts [h1 R h, h2 R h]

theorem ex' {φ : Fml τ ℕ} (ys : Finset ℕ) (h : SymsIn P φ) : SymsIn P (Fml.ex ys φ) := h

theorem disj' {φ ψ : Fml τ ℕ} (h1 : SymsIn P φ) (h2 : SymsIn P ψ) : SymsIn P (disj φ ψ) :=
  neg' (conj' (neg' h1) (neg' h2))

theorem imp' {φ ψ : Fml τ ℕ} (h1 : SymsIn P φ) (h2 : SymsIn P ψ) : SymsIn P (imp φ ψ) :=
  neg' (conj' h1 (neg' h2))

theorem gall' {α φ : Fml τ ℕ} (xs : Finset ℕ) (h1 : SymsIn P α) (h2 : SymsIn P φ) :
    SymsIn P (gall xs α φ) :=
  neg' (ex' xs (conj' h1 (neg' h2)))

theorem bigConj' {e : Fml τ ℕ} (he : SymsIn P e) :
    ∀ l : List (Fml τ ℕ), (∀ φ ∈ l, SymsIn P φ) → SymsIn P (bigConj e l)
  | [], _ => he
  | [φ], h => h φ (List.mem_singleton_self φ)
  | φ :: ψ :: l, h => conj' (h φ (List.mem_cons_self ..))
      (bigConj' he (ψ :: l) fun χ hχ => h χ (List.mem_cons_of_mem _ hχ))

theorem bigDisj' {e : Fml τ ℕ} (he : SymsIn P e) :
    ∀ l : List (Fml τ ℕ), (∀ φ ∈ l, SymsIn P φ) → SymsIn P (bigDisj e l)
  | [], _ => he
  | [φ], h => h φ (List.mem_singleton_self φ)
  | φ :: ψ :: l, h => disj' (h φ (List.mem_cons_self ..))
      (bigDisj' he (ψ :: l) fun χ hχ => h χ (List.mem_cons_of_mem _ hχ))

end SymsIn

section Syms

variable {M0 M1 : WSys} {r : ℕ} {P : TSym M0.Lab M1.Lab → Prop}

open SymsIn

theorem sy_atomD {R : TSym M0.Lab M1.Lab} (h : P R) (D : ℕ → Bool) :
    SymsIn P (atomD R D : TF M0 M1 r) :=
  rel' h _

theorem sy_cj {l : List (TF M0 M1 r)} (h : ∀ φ ∈ l, SymsIn P φ) : SymsIn P (cj l) :=
  bigConj' (eq' 0 0) l h

theorem sy_dj {l : List (TF M0 M1 r)} (h : ∀ φ ∈ l, SymsIn P φ) : SymsIn P (dj l) :=
  bigDisj' (neg' (eq' 0 0)) l h

theorem sy_bitF (b : ℕ) (v : Bool) : SymsIn P (bitF b v : TF M0 M1 r) := eq' _ _

theorem sy_addrF : SymsIn P (addrF : TF M0 M1 r) :=
  conj' (neg' (eq' _ _)) (sy_cj fun φ hφ => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hφ
    exact disj' (conj' (eq' _ _) (eq' _ _)) (conj' (eq' _ _) (eq' _ _)))

theorem sy_univF {κ : TF M0 M1 r} (hG : P .G) (hκ : SymsIn P κ) : SymsIn P (univF κ) :=
  gall' _ (sy_atomD hG _) (imp' sy_addrF hκ)

theorem sy_closF (hG : P .G) : SymsIn P (closF : TF M0 M1 r) :=
  sy_univF hG (sy_cj fun φ hφ => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hφ
    exact sy_atomD hG _)


theorem sy_allT (v : Bool) : SymsIn P (allT v : TF M0 M1 r) :=
  sy_cj fun φ hφ => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
    exact sy_bitF _ _

theorem sy_allC (v : Bool) : SymsIn P (allC v : TF M0 M1 r) :=
  sy_cj fun φ hφ => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
    exact sy_bitF _ _

theorem sy_caseT (c : ℕ) : SymsIn P (caseT c : TF M0 M1 r) :=
  sy_cj fun φ hφ => by
    rcases List.mem_append.1 hφ with hφ | hφ
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
      exact sy_bitF _ _
    · rw [List.mem_singleton.1 hφ]
      exact sy_bitF _ _

theorem sy_caseS (c : ℕ) : SymsIn P (caseS c : TF M0 M1 r) :=
  sy_cj fun φ hφ => by
    rcases List.mem_append.1 hφ with hφ | hφ
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
      exact sy_bitF _ _
    · rw [List.mem_singleton.1 hφ]
      exact sy_bitF _ _

theorem sy_caseP (c : ℕ) : SymsIn P (caseP c : TF M0 M1 r) :=
  sy_cj fun φ hφ => by
    rcases List.mem_append.1 hφ with hφ | hφ
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
      exact sy_bitF _ _
    · rw [List.mem_singleton.1 hφ]
      exact sy_bitF _ _

theorem sy_lowC (m : ℕ) : SymsIn P (lowC m : TF M0 M1 r) :=
  sy_cj fun φ hφ => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
    exact sy_bitF _ _

theorem sy_delimC (m : ℕ) : SymsIn P (delimC m : TF M0 M1 r) :=
  sy_cj fun φ hφ => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
    exact sy_bitF _ _

theorem sy_clsF (hI : P .I) (m : ℕ) (c : Cls) : SymsIn P (clsF m c : TF M0 M1 r) := by
  cases c with
  | inp f v =>
    refine sy_cj fun φ hφ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · exact sy_lowC m
    · split_ifs
      · exact sy_allC false
      · exact neg' (sy_allC false)
    · split_ifs
      · exact sy_atomD hI _
      · exact neg' (sy_atomD hI _)
  | delim => exact conj' (neg' (sy_lowC m)) (sy_delimC m)
  | blank => exact conj' (neg' (sy_lowC m)) (neg' (sy_delimC m))

variable {M : WSys} {T : M.Lab → TSym M0.Lab M1.Lab}

theorem sy_labsF (hT : ∀ a, P (T a)) (Q : M.Lab → Prop) (D : ℕ → Bool) :
    SymsIn P (labsF M T Q D : TF M0 M1 r) :=
  sy_dj fun φ hφ => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hφ
    exact sy_atomD (hT a) _

theorem sy_oneF (hT : ∀ a, P (T a)) : SymsIn P (oneF M T : TF M0 M1 r) :=
  conj' (sy_labsF hT _ _) (sy_cj fun φ hφ => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hφ
    exact neg' (conj' (sy_atomD (hT _) _) (sy_atomD (hT _) _)))

theorem sy_initF (hI : P .I) (hT : ∀ a, P (T a)) (m : ℕ) :
    SymsIn P (initF M T m : TF M0 M1 r) :=
  sy_cj fun φ hφ => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hφ
    exact imp' (conj' (sy_allT false) (sy_clsF hI m c)) (sy_labsF hT _ _)

theorem sy_nbF (hT : ∀ a, P (T a)) (Q : Option ℕ) (o : Option M.Lab) :
    SymsIn P (nbF M T Q o : TF M0 M1 r) := by
  cases Q with
  | none =>
    cases o with
    | none => exact eq' _ _
    | some a => exact neg' (eq' _ _)
  | some c =>
    cases o with
    | none => exact neg' (eq' _ _)
    | some a => exact sy_atomD (hT a) _

theorem sy_casePO (Q : Option ℕ) : SymsIn P (casePO Q : TF M0 M1 r) := by
  cases Q with
  | none => exact sy_allC false
  | some c => exact sy_caseP c

theorem sy_caseSO (Q : Option ℕ) : SymsIn P (caseSO Q : TF M0 M1 r) := by
  cases Q with
  | none => exact sy_allC true
  | some c => exact sy_caseS c

theorem sy_winF (hT : ∀ a, P (T a)) (c : ℕ) (Q S : Option ℕ) :
    SymsIn P (winF M T c Q S : TF M0 M1 r) := by
  refine imp' (sy_cj fun φ hφ => ?_) (sy_dj fun φ hφ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · exact sy_caseT c
    · exact sy_casePO Q
    · exact sy_caseSO S
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hφ
    refine sy_cj fun ψ hψ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl
    · exact sy_nbF hT _ _
    · exact sy_atomD (hT _) _
    · exact sy_nbF hT _ _
    · exact sy_atomD (hT _) _

theorem sy_stepF (hT : ∀ a, P (T a)) : SymsIn P (stepF M T : TF M0 M1 r) :=
  sy_cj fun φ hφ => by
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hφ
    obtain ⟨c, -, Q, -, S, -, rfl⟩ := hφ
    exact sy_winF hT c Q S

theorem sy_accF (hT : ∀ a, P (T a)) : SymsIn P (accF M T : TF M0 M1 r) :=
  imp' (conj' (sy_allT true) (sy_allC false)) (sy_labsF hT _ _)

theorem sy_sysF (hG : P .G) (hI : P .I) (hT : ∀ a, P (T a)) (m : ℕ) :
    SymsIn P (sysF M T m : TF M0 M1 r) :=
  conj' (sy_closF hG) (conj' (sy_univF hG (sy_oneF hT)) (conj' (sy_univF hG (sy_initF hI hT m))
    (conj' (sy_univF hG (sy_stepF hT)) (sy_univF hG (sy_accF hT)))))

theorem sy_activeF (hG : P .G) : SymsIn P (activeF : TF M0 M1 r) :=
  ex' _ (conj' (sy_atomD hG _) sy_addrF)

end Syms

/-- **Symbols of Lemma `int:lem:tableau`.** Every symbol common to `α_m` and `¬β_m` is `G` or
`I`. -/
theorem syms_common (M0 M1 : WSys) (r m : ℕ) :
    (alphaT M0 M1 r m).syms ∩ (neg (betaT M0 M1 r m)).syms ⊆ commonT M0 M1 := by
  rintro R ⟨h0, h1⟩
  have e0 := sy_sysF (P := fun R => R = .G ∨ R = .I ∨ ∃ a, R = TSym.T0 a) (M := M0)
    (T := TSym.T0) (r := r) (Or.inl rfl) (Or.inr (Or.inl rfl))
    (fun a => Or.inr (Or.inr ⟨a, rfl⟩)) m R h0
  have e1 := SymsIn.conj' (sy_sysF (P := fun R => R = .G ∨ R = .I ∨ ∃ a, R = TSym.T1 a)
    (M := M1) (T := TSym.T1) (r := r) (Or.inl rfl) (Or.inr (Or.inl rfl))
    (fun a => Or.inr (Or.inr ⟨a, rfl⟩)) m) (sy_activeF (Or.inl rfl)) R h1
  simp only [commonT, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases e0 with rfl | rfl | ⟨a, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · rcases e1 with h | h | ⟨b, h⟩ <;> cases h

/-! ### Size -/

theorem length_flatMap_const {α β : Type*} (f : α → List β) (c : ℕ) (hf : ∀ a, (f a).length = c) :
    ∀ l : List α, (l.flatMap f).length = l.length * c
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, hf, length_flatMap_const f c hf l,
      List.length_cons]
    ring

section Size

variable {M0 M1 : WSys} {r : ℕ}

theorem size_atomD (R : TSym M0.Lab M1.Lab) (D : ℕ → Bool) :
    (atomD R D : TF M0 M1 r).size = 4 * r + 3 := rfl

theorem size_bitF (b : ℕ) (v : Bool) : (bitF b v : TF M0 M1 r).size = 3 := rfl

theorem size_bitPair (b : ℕ) : (bitPair b : TF M0 M1 r).size = 18 := rfl

theorem size_cj_le {l : List (TF M0 M1 r)} {L B : ℕ} (hl : l.length ≤ L)
    (h : ∀ φ ∈ l, φ.size ≤ B) : (cj l).size ≤ L * (B + 1) + 3 :=
  (Dissertation.UGF.size_conjL_le 0 l B h).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right (B + 1) hl) 3)

theorem size_dj_le {l : List (TF M0 M1 r)} {L B : ℕ} (hl : l.length ≤ L)
    (h : ∀ φ ∈ l, φ.size ≤ B) : (dj l).size ≤ L * (B + 4) + 4 :=
  (Dissertation.UGF.size_disjL_le 0 l B h).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right (B + 4) hl) 4)

theorem size_imp' (φ ψ : TF M0 M1 r) : (imp φ ψ).size = φ.size + ψ.size + 3 := by
  simp only [imp, Fml.size]
  omega

theorem size_gall' (xs : Finset ℕ) (α φ : TF M0 M1 r) :
    (gall xs α φ).size = xs.card + α.size + φ.size + 4 := by
  simp only [gall, Fml.size]
  omega

theorem size_addrF : (addrF : TF M0 M1 r).size ≤ 38 * r + 8 := by
  unfold addrF
  have h : (cj ((List.range (2 * r)).map (bitPair : ℕ → TF M0 M1 r))).size ≤
      2 * r * (18 + 1) + 3 :=
    size_cj_le (by simp) fun φ hφ => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hφ
      exact (size_bitPair b).le
  simp only [Fml.size]
  omega

theorem size_univF (κ : TF M0 M1 r) : (univF κ).size ≤ κ.size + 46 * r + 20 := by
  have h := size_addrF (M0 := M0) (M1 := M1) (r := r)
  simp only [univF, size_gall', size_imp', Finset.card_range, gAt, size_atomD]
  omega

theorem size_closF : (closF : TF M0 M1 r).size ≤ 2 * r * (4 * r + 3 + 1) + 46 * r + 23 := by
  unfold closF
  refine (size_univF _).trans ?_
  have h : (cj ((List.range (2 * r)).map fun b => (atomD .G (flipBit b) : TF M0 M1 r))).size ≤
      2 * r * (4 * r + 3 + 1) + 3 :=
    size_cj_le (by simp) fun φ hφ => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hφ
      exact (size_atomD _ _).le
  omega

theorem size_allT (v : Bool) : (allT v : TF M0 M1 r).size ≤ 4 * r + 3 := by
  unfold allT
  refine (size_cj_le (L := r) (B := 3) (by simp) fun φ hφ => ?_).trans (by omega)
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
  exact (size_bitF _ _).le

theorem size_allC (v : Bool) : (allC v : TF M0 M1 r).size ≤ 4 * r + 3 := by
  unfold allC
  refine (size_cj_le (L := r) (B := 3) (by simp) fun φ hφ => ?_).trans (by omega)
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
  exact (size_bitF _ _).le

theorem size_bitsApp {c : ℕ} (hc : c < r) (f : ℕ → TF M0 M1 r) (x : TF M0 M1 r)
    (hf : ∀ j, (f j).size = 3) (hx : x.size = 3) :
    (cj ((List.range c).map f ++ [x])).size ≤ 4 * r + 3 := by
  refine (size_cj_le (L := r) (B := 3) ?_ fun φ hφ => ?_).trans (by omega)
  · simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]
    omega
  · rcases List.mem_append.1 hφ with hφ | hφ
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
      exact (hf j).le
    · rw [List.mem_singleton.1 hφ]
      exact hx.le

theorem size_caseT {c : ℕ} (hc : c < r) : (caseT c : TF M0 M1 r).size ≤ 4 * r + 3 :=
  size_bitsApp hc _ _ (fun _ => rfl) rfl

theorem size_caseS {c : ℕ} (hc : c < r) : (caseS c : TF M0 M1 r).size ≤ 4 * r + 3 :=
  size_bitsApp hc _ _ (fun _ => rfl) rfl

theorem size_caseP {c : ℕ} (hc : c < r) : (caseP c : TF M0 M1 r).size ≤ 4 * r + 3 :=
  size_bitsApp hc _ _ (fun _ => rfl) rfl

theorem size_lowC (m : ℕ) : (lowC m : TF M0 M1 r).size ≤ 4 * r + 3 := by
  unfold lowC
  refine (size_cj_le (L := r) (B := 3) ?_ fun φ hφ => ?_).trans (by omega)
  · rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
    exact (size_bitF _ _).le

theorem size_delimC (m : ℕ) : (delimC m : TF M0 M1 r).size ≤ 4 * r + 3 := by
  unfold delimC
  refine (size_cj_le (L := r) (B := 3) (by simp) fun φ hφ => ?_).trans (by omega)
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
  exact (size_bitF _ _).le

theorem size_clsF (m : ℕ) (c : Cls) : (clsF m c : TF M0 M1 r).size ≤ 12 * r + 18 := by
  have h1 := size_lowC (M0 := M0) (M1 := M1) (r := r) m
  have h2 := size_delimC (M0 := M0) (M1 := M1) (r := r) m
  have h3 := size_allC (M0 := M0) (M1 := M1) (r := r) false
  cases c with
  | inp f v =>
    refine (size_cj_le (L := 3) (B := 4 * r + 4) (by simp) fun φ hφ => ?_).trans (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · omega
    · split_ifs
      · omega
      · show (allC false : TF M0 M1 r).size + 1 ≤ _
        omega
    · split_ifs
      · show 4 * r + 3 ≤ _
        omega
      · show 4 * r + 3 + 1 ≤ _
        omega
  | delim =>
    show (lowC m : TF M0 M1 r).size + 1 + (delimC m : TF M0 M1 r).size + 1 ≤ _
    omega
  | blank =>
    show (lowC m : TF M0 M1 r).size + 1 + ((delimC m : TF M0 M1 r).size + 1) + 1 ≤ _
    omega

variable (M : WSys) (T : M.Lab → TSym M0.Lab M1.Lab)

theorem size_labsF (Q : M.Lab → Prop) (D : ℕ → Bool) :
    (labsF M T Q D : TF M0 M1 r).size ≤ Fintype.card M.Lab * (4 * r + 7) + 4 := by
  unfold labsF
  refine (size_dj_le (L := Fintype.card M.Lab) (B := 4 * r + 3) ?_ fun φ hφ => ?_).trans
    (le_of_eq (by ring))
  · rw [List.length_map, Finset.length_toList]
    exact (Finset.card_filter_le _ _).trans (by simp)
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hφ
    exact (size_atomD _ _).le

theorem size_oneF :
    (oneF M T : TF M0 M1 r).size ≤
      Fintype.card M.Lab * (4 * r + 7) + 4 +
        Fintype.card M.Lab * Fintype.card M.Lab * (8 * r + 8 + 1) + 3 + 1 := by
  unfold oneF
  refine Nat.add_le_add_right (Nat.add_le_add (size_labsF M T _ _)
    (size_cj_le (L := Fintype.card M.Lab * Fintype.card M.Lab) (B := 8 * r + 8) ?_ ?_)) 1
  · rw [List.length_map, Finset.length_toList]
    exact (Finset.card_filter_le _ _).trans (by simp [Fintype.card_prod])
  · intro φ hφ
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hφ
    show (atomD (T x.1) noFlip : TF M0 M1 r).size + (atomD (T x.2) noFlip : TF M0 M1 r).size +
      1 + 1 ≤ _
    rw [size_atomD, size_atomD]
    omega

theorem size_initF (m : ℕ) :
    (initF M T m : TF M0 M1 r).size ≤
      6 * (16 * r + 29 + Fintype.card M.Lab * (4 * r + 7) + 1) + 3 := by
  unfold initF
  refine size_cj_le (by simp [allCls]) fun φ hφ => ?_
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hφ
  rw [size_imp']
  have h1 := size_allT (M0 := M0) (M1 := M1) (r := r) false
  have h2 := size_clsF (M0 := M0) (M1 := M1) (r := r) m c
  have h3 := size_labsF (r := r) M T (M.init c) noFlip
  simp only [Fml.size]
  omega

theorem size_nbF (Q : Option ℕ) (o : Option M.Lab) :
    (nbF M T Q o : TF M0 M1 r).size ≤ 4 * r + 4 := by
  cases Q with
  | none =>
    cases o with
    | none =>
      show 3 ≤ _
      omega
    | some a =>
      show 4 ≤ _
      omega
  | some c =>
    cases o with
    | none =>
      show 4 ≤ _
      omega
    | some a =>
      show 4 * r + 3 ≤ _
      omega

theorem size_casePO {Q : Option ℕ} (hQ : ∀ c ∈ Q, c < r) :
    (casePO Q : TF M0 M1 r).size ≤ 4 * r + 3 := by
  cases Q with
  | none => exact size_allC false
  | some c => exact size_caseP (hQ c rfl)

theorem size_caseSO {Q : Option ℕ} (hQ : ∀ c ∈ Q, c < r) :
    (caseSO Q : TF M0 M1 r).size ≤ 4 * r + 3 := by
  cases Q with
  | none => exact size_allC true
  | some c => exact size_caseS (hQ c rfl)

/-- A bound on the number of windows. -/
abbrev winB (k : ℕ) : ℕ := (k + 1) * (k * ((k + 1) * k))

theorem length_winList : (winList M).length ≤ winB (Fintype.card M.Lab) := by
  unfold winList
  rw [Finset.length_toList]
  exact (Finset.card_filter_le _ _).trans (by simp [Fintype.card_prod, Fintype.card_option])

theorem size_winF {c : ℕ} (hc : c < r) {Q S : Option ℕ} (hQ : ∀ c ∈ Q, c < r)
    (hS : ∀ c ∈ S, c < r) :
    (winF M T c Q S : TF M0 M1 r).size ≤
      3 * (4 * r + 3 + 1) + 3 + (winB (Fintype.card M.Lab) * (16 * r + 23 + 4) + 4) + 3 := by
  unfold winF
  rw [size_imp']
  refine Nat.add_le_add_right (Nat.add_le_add (size_cj_le (by simp) fun φ hφ => ?_)
    (size_dj_le (length_winList M |>.trans_eq' (by simp)) fun φ hφ => ?_)) 3
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · exact size_caseT hc
    · exact size_casePO hQ
    · exact size_caseSO hS
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hφ
    refine (size_cj_le (L := 4) (B := 4 * r + 4) (by simp) fun ψ hψ => ?_).trans (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl
    · exact size_nbF M T _ _
    · exact (size_atomD _ _).le.trans (by omega)
    · exact size_nbF M T _ _
    · exact (size_atomD _ _).le.trans (by omega)

theorem size_stepF :
    (stepF M T : TF M0 M1 r).size ≤
      r * ((r + 1) * (r + 1)) *
        (3 * (4 * r + 3 + 1) + 3 + (winB (Fintype.card M.Lab) * (16 * r + 23 + 4) + 4) + 3 + 1) +
        3 := by
  unfold stepF
  refine size_cj_le (le_of_eq ?_) fun φ hφ => ?_
  · rw [length_flatMap_const _ ((r + 1) * (r + 1)), List.length_range]
    intro c
    rw [length_flatMap_const _ (r + 1)]
    · simp [optCases]
    · intro Q
      simp [optCases]
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hφ
    obtain ⟨c, hc, Q, hQ, S, hS, rfl⟩ := hφ
    exact size_winF M T hc (mem_optCases hQ) (mem_optCases hS)

theorem size_accF :
    (accF M T : TF M0 M1 r).size ≤ 8 * r + 14 + Fintype.card M.Lab * (4 * r + 7) := by
  unfold accF
  rw [size_imp']
  have h1 := size_allT (M0 := M0) (M1 := M1) (r := r) true
  have h2 := size_allC (M0 := M0) (M1 := M1) (r := r) false
  have h3 := size_labsF (r := r) M T M.acc noFlip
  simp only [Fml.size]
  omega

/-- The explicit polynomial bound on `|sysF|` for `k` labels. -/
def sysBound (k r : ℕ) : ℕ :=
  (2 * r * (4 * r + 3 + 1) + 46 * r + 23) +
    (k * (4 * r + 7) + 4 + k * k * (8 * r + 8 + 1) + 3 + 1 + 46 * r + 20) +
    (6 * (16 * r + 29 + k * (4 * r + 7) + 1) + 3 + 46 * r + 20) +
    (r * ((r + 1) * (r + 1)) * (3 * (4 * r + 3 + 1) + 3 + (winB k * (16 * r + 23 + 4) + 4) + 3 + 1)
      + 3 + 46 * r + 20) +
    (8 * r + 14 + k * (4 * r + 7) + 46 * r + 20) + 4

theorem size_sysF (m : ℕ) : (sysF M T m : TF M0 M1 r).size ≤ sysBound (Fintype.card M.Lab) r := by
  have h0 := size_closF (M0 := M0) (M1 := M1) (r := r)
  have h1 := (size_univF (oneF M T : TF M0 M1 r)).trans (Nat.add_le_add_right
    (Nat.add_le_add_right (size_oneF M T) _) _)
  have h2 := (size_univF (initF M T m : TF M0 M1 r)).trans (Nat.add_le_add_right
    (Nat.add_le_add_right (size_initF M T m) _) _)
  have h3 := (size_univF (stepF M T : TF M0 M1 r)).trans (Nat.add_le_add_right
    (Nat.add_le_add_right (size_stepF M T) _) _)
  have h4 := (size_univF (accF M T : TF M0 M1 r)).trans (Nat.add_le_add_right
    (Nat.add_le_add_right (size_accF M T) _) _)
  unfold sysF sysBound
  simp only [Fml.size]
  omega

theorem size_activeF : (activeF : TF M0 M1 r).size ≤ 46 * r + 15 := by
  have h := size_addrF (M0 := M0) (M1 := M1) (r := r)
  simp only [activeF, Fml.size, Finset.card_range, gAt, size_atomD]
  omega

end Size

theorem sysBound_le (k r : ℕ) : sysBound k r ≤ 653 * ((k + 1) ^ 4 * (r + 1) ^ 4) := by
  unfold sysBound winB
  nlinarith [Nat.zero_le (k * r), Nat.zero_le (k * k * r), Nat.zero_le (k * k),
    Nat.zero_le (r * r), Nat.zero_le (r * r * r), Nat.zero_le (r * r * r * r),
    Nat.zero_le (k * k * k), Nat.zero_le (k * k * k * k),
    Nat.zero_le (k * k * k * k * r), Nat.zero_le (k * k * k * k * r * r),
    Nat.zero_le (k * k * k * k * r * r * r), Nat.zero_le (k * k * k * k * r * r * r * r),
    Nat.zero_le (k * k * k * r), Nat.zero_le (k * k * k * r * r),
    Nat.zero_le (k * k * k * r * r * r), Nat.zero_le (k * k * k * r * r * r * r),
    Nat.zero_le (k * k * r * r), Nat.zero_le (k * k * r * r * r),
    Nat.zero_le (k * k * r * r * r * r), Nat.zero_le (k * r * r), Nat.zero_le (k * r * r * r),
    Nat.zero_le (k * r * r * r * r)]

/-- The explicit polynomial bound on the combined size of the tableau sentences. -/
def tabSize (k0 k1 r : ℕ) : ℕ := 1400 * ((k0 + k1 + 1) ^ 4 * (r + 1) ^ 4)

/-- **Size of Lemma `int:lem:tableau`.** With `k₀` and `k₁` labels,
`|α_m| + |¬β_m| ≤ 1400 (k₀ + k₁ + 1)^4 (r + 1)^4`. -/
theorem size_tableau (M0 M1 : WSys) (r m : ℕ) :
    (alphaT M0 M1 r m).size + (neg (betaT M0 M1 r m)).size ≤
      tabSize (Fintype.card M0.Lab) (Fintype.card M1.Lab) r := by
  set k0 := Fintype.card M0.Lab
  set k1 := Fintype.card M1.Lab
  have h0 := (size_sysF (M1 := M1) (r := r) M0 TSym.T0 m).trans (sysBound_le k0 r)
  have h1 := (size_sysF (M0 := M0) (r := r) M1 TSym.T1 m).trans (sysBound_le k1 r)
  have h2 := size_activeF (M0 := M0) (M1 := M1) (r := r)
  have e0 : (k0 + 1) ^ 4 ≤ (k0 + k1 + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have e1 : (k1 + 1) ^ 4 ≤ (k0 + k1 + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hZ : r + 1 ≤ (k0 + k1 + 1) ^ 4 * (r + 1) ^ 4 := by
    have a1 : 1 ≤ (k0 + k1 + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    have a2 : r + 1 ≤ (r + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    calc r + 1 = 1 * (r + 1) := (one_mul _).symm
      _ ≤ (k0 + k1 + 1) ^ 4 * (r + 1) ^ 4 := Nat.mul_le_mul a1 a2
  have f0 : (k0 + 1) ^ 4 * (r + 1) ^ 4 ≤ (k0 + k1 + 1) ^ 4 * (r + 1) ^ 4 :=
    Nat.mul_le_mul_right _ e0
  have f1 : (k1 + 1) ^ 4 * (r + 1) ^ 4 ≤ (k0 + k1 + 1) ^ 4 * (r + 1) ^ 4 :=
    Nat.mul_le_mul_right _ e1
  show (sysF M0 TSym.T0 m : TF M0 M1 r).size +
    ((sysF M1 TSym.T1 m : TF M0 M1 r).size + (activeF : TF M0 M1 r).size + 1 + 1) ≤ _
  unfold tabSize
  omega

end UGF1

end OpenProblems
