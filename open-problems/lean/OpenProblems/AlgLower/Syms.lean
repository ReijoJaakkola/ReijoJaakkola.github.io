import OpenProblems.AlgLower.LargeTerm

/-!
# Symbols of formulas

`φ.SymIn P` says that every relation symbol occurring in `φ` satisfies `P`. The truth of such a
formula depends only on the relations of the symbols satisfying `P` (`Fm.holds_congr`). This is
used to combine the systems of the lower bound: each system is satisfied by an expansion that
changes only its own symbols, and the systems built before stay satisfied.

The file also shows that `largeSys m` uses only the symbols of Lemma `alg:lem:large`
(`largeSys_symIn`).
-/

namespace OpenProblems

open Dissertation

namespace AlgLower

open GRA

variable {σ : Vocab}

/-- The relation symbol of a base relation satisfies `P`. -/
def Base.SymIn (P : σ.Sym → Prop) : Base σ → Prop
  | .rel R => P R
  | .srel R => P R
  | .eqv _ => True

/-- Every relation symbol of `φ` satisfies `P`. -/
def Fm.SymIn (P : σ.Sym → Prop) : Fm σ → Prop
  | .atom b _ => b.SymIn P
  | .tt => True
  | .neg φ => φ.SymIn P
  | .and φ ψ => φ.SymIn P ∧ ψ.SymIn P
  | .ex φ => φ.SymIn P
  | .swp φ => φ.SymIn P

section Congr

variable {A : Type} {J J' : LInterp σ A} {P : σ.Sym → Prop}

theorem Base.holds_congr (h : ∀ R, P R → J R = J' R) {b : Base σ} (hb : b.SymIn P) (l : List A) :
    b.Holds J l ↔ b.Holds J' l := by
  cases b with
  | rel R => simp only [Base.Holds, h R hb]
  | srel R => simp only [Base.Holds, h R hb]
  | eqv j => exact Iff.rfl

/-- **Congruence**: a formula has the same truth value in two structures that agree on its
symbols. -/
theorem Fm.holds_congr (h : ∀ R, P R → J R = J' R) :
    ∀ (φ : Fm σ), φ.SymIn P → ∀ l, (φ.Holds J l ↔ φ.Holds J' l)
  | .atom b i, hφ, l => by
      simp only [Fm.Holds]
      exact exists_congr fun a => and_congr Iff.rfl (Base.holds_congr h hφ _)
  | .tt, _, _ => Iff.rfl
  | .neg φ, hφ, l => not_congr (Fm.holds_congr h φ hφ l)
  | .and φ ψ, hφ, l => and_congr (Fm.holds_congr h φ hφ.1 l) (Fm.holds_congr h ψ hφ.2 l)
  | .ex φ, hφ, l => exists_congr fun a => Fm.holds_congr h φ hφ _
  | .swp φ, hφ, l => Fm.holds_congr h φ hφ _

theorem Fm.SymIn.mono {P Q : σ.Sym → Prop} (hPQ : ∀ R, P R → Q R) {φ : Fm σ}
    (h : φ.SymIn P) : φ.SymIn Q := by
  induction φ with
  | atom b i =>
    cases b with
    | rel R => exact hPQ R h
    | srel R => exact hPQ R h
    | eqv j => trivial
  | tt => trivial
  | neg φ ih => exact ih h
  | and φ ψ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | ex φ ih => exact ih h
  | swp φ ih => exact ih h

end Congr

/-! ### Simplification lemmas -/

section Simp

variable {P : σ.Sym → Prop}

@[simp] theorem symIn_rel {R : σ.Sym} : (Base.rel R).SymIn P ↔ P R := Iff.rfl
@[simp] theorem symIn_srel {R : σ.Sym} : (Base.srel R).SymIn P ↔ P R := Iff.rfl
@[simp] theorem symIn_eqv {j : ℕ} : (Base.eqv j : Base σ).SymIn P ↔ True := Iff.rfl
@[simp] theorem symIn_atom {b : Base σ} {i : ℕ} : (Fm.atom b i).SymIn P ↔ b.SymIn P := Iff.rfl
@[simp] theorem symIn_tt : (Fm.tt : Fm σ).SymIn P ↔ True := Iff.rfl
@[simp] theorem symIn_neg {φ : Fm σ} : (Fm.neg φ).SymIn P ↔ φ.SymIn P := Iff.rfl
@[simp] theorem symIn_and {φ ψ : Fm σ} : (Fm.and φ ψ).SymIn P ↔ φ.SymIn P ∧ ψ.SymIn P := Iff.rfl
@[simp] theorem symIn_ex {φ : Fm σ} : (Fm.ex φ).SymIn P ↔ φ.SymIn P := Iff.rfl
@[simp] theorem symIn_swp {φ : Fm σ} : (Fm.swp φ).SymIn P ↔ φ.SymIn P := Iff.rfl
@[simp] theorem symIn_or {φ ψ : Fm σ} : (Fm.or φ ψ).SymIn P ↔ φ.SymIn P ∧ ψ.SymIn P := Iff.rfl
@[simp] theorem symIn_imp {φ ψ : Fm σ} : (Fm.imp φ ψ).SymIn P ↔ φ.SymIn P ∧ ψ.SymIn P := Iff.rfl
@[simp] theorem symIn_iff {φ ψ : Fm σ} : (Fm.iff φ ψ).SymIn P ↔ φ.SymIn P ∧ ψ.SymIn P := by
  simp only [Fm.iff, symIn_and, symIn_imp]; tauto
@[simp] theorem symIn_all {φ : Fm σ} : (Fm.all φ).SymIn P ↔ φ.SymIn P := Iff.rfl
@[simp] theorem symIn_ff : (Fm.ff : Fm σ).SymIn P ↔ True := Iff.rfl
@[simp] theorem symIn_xor {φ ψ : Fm σ} : (Fm.xor φ ψ).SymIn P ↔ φ.SymIn P ∧ ψ.SymIn P := by
  simp only [Fm.xor, symIn_neg, symIn_iff]

theorem symIn_conj {Φ : List (Fm σ)} : (Fm.conj Φ).SymIn P ↔ ∀ φ ∈ Φ, φ.SymIn P := by
  induction Φ with
  | nil => simp [Fm.conj]
  | cons φ Φ ih => simp [Fm.conj, ih]

theorem symIn_disj {Φ : List (Fm σ)} : (Fm.disj Φ).SymIn P ↔ ∀ φ ∈ Φ, φ.SymIn P := by
  induction Φ with
  | nil => simp [Fm.disj]
  | cons φ Φ ih => simp [Fm.disj, ih]

end Simp

/-! ### Bit formulas and gadgets -/

section Blocks

variable {P : σ.Sym → Prop} {X Y : ℕ → Fm σ}

theorem eqB_symIn (hX : ∀ j, (X j).SymIn P) (hY : ∀ j, (Y j).SymIn P) :
    ∀ n, (eqB X Y n).SymIn P
  | 0 => trivial
  | n + 1 => ⟨eqB_symIn hX hY n, symIn_iff.mpr ⟨hX n, hY n⟩⟩

theorem ltB_symIn (hX : ∀ j, (X j).SymIn P) (hY : ∀ j, (Y j).SymIn P) :
    ∀ n, (ltB X Y n).SymIn P
  | 0 => trivial
  | n + 1 => ⟨⟨hX n, hY n⟩, symIn_iff.mpr ⟨hX n, hY n⟩, ltB_symIn hX hY n⟩

theorem zeroB_symIn (hX : ∀ j, (X j).SymIn P) : ∀ n, (zeroB X n).SymIn P
  | 0 => trivial
  | n + 1 => ⟨zeroB_symIn hX n, hX n⟩

theorem oneB_symIn (hX : ∀ j, (X j).SymIn P) : ∀ n, (oneB X n).SymIn P
  | 0 => trivial
  | n + 1 => ⟨oneB_symIn hX n, hX n⟩

theorem succB_symIn (hX : ∀ j, (X j).SymIn P) (hY : ∀ j, (Y j).SymIn P) :
    ∀ n, (succB X Y n).SymIn P
  | 0 => trivial
  | n + 1 => ⟨⟨symIn_iff.mpr ⟨hX n, hY n⟩, succB_symIn hX hY n⟩,
      hX n, hY n, oneB_symIn hX n, zeroB_symIn hY n⟩

theorem bij_symIn {p : ℕ} {U V : Base σ} {R : σ.Sym} (hU : U.SymIn P) (hV : V.SymIn P)
    (hR : P R) : ∀ φ ∈ bij p U V R, φ.SymIn P := by
  intro φ hφ
  simp only [bij, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl <;> simp [hU, hV, hR]

theorem sum_symIn {p : ℕ} {W U V : Base σ} {W₁ W₂ R₁ R₂ : σ.Sym} (hW : W.SymIn P)
    (hU : U.SymIn P) (hV : V.SymIn P) (h₁ : P W₁) (h₂ : P W₂) (hR₁ : P R₁) (hR₂ : P R₂) :
    ∀ φ ∈ sum p W U V W₁ W₂ R₁ R₂, φ.SymIn P := by
  intro φ hφ
  simp only [sum, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with ((rfl | rfl) | hφ) | hφ
  · simp [hW, h₁, h₂]
  · simp [h₁, h₂]
  · exact bij_symIn (U := .rel W₁) h₁ hU hR₁ φ hφ
  · exact bij_symIn (U := .rel W₂) h₂ hV hR₂ φ hφ

theorem prod_symIn {p : ℕ} {W U V : Base σ} {f M : σ.Sym} (hW : W.SymIn P) (hU : U.SymIn P)
    (hV : V.SymIn P) (hf : P f) (hM : P M) : ∀ φ ∈ prod p W U V f M, φ.SymIn P := by
  intro φ hφ
  simp only [prod, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl
  · simp [hW, hU, hf]
  · simp [hW, hf]
  · simp [hf]
  · simp only [symIn_all, symIn_imp, symIn_atom, symIn_conj]
    exact ⟨hU, bij_symIn hf hV hM⟩

theorem two_symIn {p : ℕ} {U : Base σ} (hU : U.SymIn P) : (two p U).SymIn P := by
  simp [two, hU]

theorem one_symIn {p : ℕ} {U : Base σ} (hU : U.SymIn P) : (one p U).SymIn P := by
  simp [one, hU]

end Blocks

/-! ### The symbols of Lemma `alg:lem:large` -/

/-- The symbols of `largeSys`. -/
def IsLargeSym : Sym → Prop
  | .I | .lab _ | .Tn | .dep _ | .Ch | .Pc | .Leaf | .B | .adr _ _ | .D | .H0 | .H1 | .Dl
  | .A => True
  | .pr t _ _ => t = 0 ∨ t = 1
  | _ => False

theorem rb_symIn {K : ℕ → Sym} (hK : ∀ j, IsLargeSym (K j)) (i : ℕ) :
    ∀ j, (rb K i j).SymIn IsLargeSym := fun j => hK j

theorem neq_symIn {m c : ℕ} {Ra Rb : Fm voc} (ha : Ra.SymIn IsLargeSym)
    (hb : Rb.SymIn IsLargeSym) : (neq m c Ra Rb).SymIn IsLargeSym := by
  simp only [neq, vread, vreadS, symIn_xor, symIn_ex, symIn_and, symIn_swp]
  refine ⟨⟨trivial, ha, ?_⟩, trivial, hb, ?_⟩
  · exact eqB_symIn (σ := voc) (P := IsLargeSym) (X := fun j => ra (.adr c j) 1) (Y := rb .lab 2)
      (fun _ => trivial) (fun _ => trivial) m
  · exact eqB_symIn (σ := voc) (P := IsLargeSym) (X := fun j => rs (.adr c j) 1) (Y := rb .lab 2)
      (fun _ => trivial) (fun _ => trivial) m

/-- `largeSys m` uses only the symbols of Lemma `alg:lem:large`. -/
theorem largeSys_symIn (m : ℕ) : ∀ φ ∈ largeSys m, φ.SymIn IsLargeSym := by
  have hl := rb_symIn (K := Sym.lab) (fun _ => trivial)
  have hd := rb_symIn (K := Sym.dep) (fun _ => trivial)
  have hrdBp : (rdBp m).SymIn IsLargeSym := by
    simp only [rdBp, symIn_xor, symIn_all, symIn_imp, symIn_and]
    exact ⟨trivial, ⟨trivial, ltB_symIn (hl _) (hl _) m⟩, trivial⟩
  intro φ hφ
  rw [largeSys, List.mem_append] at hφ
  rcases hφ with hφ | hφ
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · simp only [axIuniq, symIn_all, symIn_imp, symIn_and]
      exact ⟨⟨trivial, trivial, eqB_symIn (hl _) (hl _) m⟩, trivial⟩
    · exact ⟨trivial, zeroB_symIn (hl _) m⟩
    · simp only [axIsucc, symIn_all, symIn_imp, symIn_and, symIn_neg, symIn_ex]
      exact ⟨⟨trivial, oneB_symIn (hl _) m⟩, trivial, succB_symIn (hl _) (hl _) m⟩
    · exact ⟨trivial, zeroB_symIn (hd _) _⟩
    · simp only [axChildren, child, symIn_all, symIn_imp, symIn_and, symIn_neg, symIn_ex,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, trivial, succB_symIn (hd _) (hd _) _⟩,
        trivial, trivial, trivial, succB_symIn (hd _) (hd _) _⟩
    · simp [axParent, IsLargeSym]
    · simp only [axLeaf, symIn_all, symIn_iff, symIn_and]
      exact ⟨trivial, trivial, trivial, zeroB_symIn (hd _) m⟩
    · simp only [axWords, symIn_all, symIn_imp, symIn_and, symIn_neg]
      exact ⟨⟨trivial, trivial, trivial⟩, neq_symIn trivial trivial⟩
    · simp [axHdom, IsLargeSym]
    · simp [axHfun, IsLargeSym]
    · simp only [axHwit, symIn_all, symIn_imp, symIn_and, symIn_neg]
      exact ⟨⟨trivial, trivial, trivial⟩, neq_symIn trivial trivial⟩
    · simp [axHdom, IsLargeSym]
    · simp [axHfun, IsLargeSym]
    · simp only [axHwit, symIn_all, symIn_imp, symIn_and, symIn_neg]
      exact ⟨⟨trivial, trivial, trivial⟩, neq_symIn trivial hrdBp⟩
    · simp only [axZero, allB, symIn_all, symIn_imp, symIn_and, Bool.false_eq_true, ↓reduceIte,
        symIn_neg]
      exact ⟨⟨trivial, trivial, trivial⟩, two_symIn trivial⟩
    · simp only [axSquare, allB, symIn_all, symIn_imp, symIn_and, ↓reduceIte, symIn_neg,
        symIn_conj]
      refine ⟨⟨trivial, trivial, trivial⟩, prod_symIn ?_ ?_ ?_ ?_ ?_⟩
      · exact trivial
      · exact trivial
      · exact trivial
      · exact Or.inl rfl
      · exact Or.inl rfl
    · simp only [axLast, allB, symIn_all, symIn_iff, symIn_and, ↓reduceIte, symIn_imp]
      exact ⟨trivial, trivial, trivial, trivial⟩
  · exact prod_symIn (σ := voc) (P := IsLargeSym) (W := .rel Sym.A) (U := .rel Sym.Dl)
      (V := .rel Sym.Dl) (f := Sym.pr 1 0 2) (M := Sym.pr 1 1 3) trivial trivial trivial (Or.inr rfl) (Or.inr rfl) φ hφ

end AlgLower

end OpenProblems
