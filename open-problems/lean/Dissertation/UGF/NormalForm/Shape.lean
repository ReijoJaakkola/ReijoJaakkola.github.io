import Dissertation.UGF.NormalForm.Translation

/-!
# The normal form (FoSSaCS Lemma 6): shape, uniformity and size

For every run `g` this file shows that the conjunction `φ'` of `nfOf g φ` satisfies the following.
* It is a UGF sentence in normal form, with the strengthened variable conditions (`IsStrongNF`).
  Every guard has exactly the displayed variables and `x̄ ∩ ȳ = ∅`; manuscript 004 uses this.
* Its size is at most `75 (|φ| + 1)²`.

Two facts carry the uniformity argument.
* `isUniform_of_wAtom`: a quantifier-free formula is uniform if each of its relational atoms has
  one variable or exactly the formula's free variables.
* `fv_eq_of_boolSub`: in a uniform formula, a Boolean constituent `θ = ∃ȳ(α ∧ ψ)` of the body
  `α' ∧ ψ'` of an enclosing quantifier, with `|Free θ| ≥ 2`, has `Free θ = Free α'`. So the
  enclosing guard is a legitimate outer guard `κ` for `θ`'s universal requirement.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace UGF

open Fml

open scoped Classical

section General

variable {σ : Vocab} {V : Type} [DecidableEq V]

theorem isGF_of_qf : ∀ {χ : Fml σ V}, χ.IsQF → χ.IsGF
  | rel R xs, _ => .rel R xs
  | eq x y, _ => .eq x y
  | neg χ, h => .neg (isGF_of_qf (χ := χ) h)
  | conj _ _, h => .conj (isGF_of_qf h.1) (isGF_of_qf h.2)
  | ex _ _, h => absurd h (by simp [IsQF])

theorem relAtom_of_atomic {α : Fml σ V} (hα : α.IsAtomic) : RelAtom α.freeVars α := by
  cases α with
  | rel R xs => exact ⟨.rel R xs, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  | eq x y =>
    exact ⟨.eq x y, Or.inr (Or.inr (Or.inl ⟨x, y, by simp [freeVars], by simp [freeVars], rfl⟩))⟩
  | _ => simp [IsAtomic] at hα

theorem isUniform_neg {φ : Fml σ V} :
    (neg φ).IsUniform ↔ BoolComb (RelAtom φ.freeVars) (neg φ) ∧ φ.IsUniform := by
  simp only [IsUniform, sub, Set.forall_mem_insert, freeVars]

theorem isUniform_conj {φ ψ : Fml σ V} :
    (conj φ ψ).IsUniform ↔ BoolComb (RelAtom (φ.freeVars ∪ ψ.freeVars)) (conj φ ψ) ∧
      φ.IsUniform ∧ ψ.IsUniform := by
  simp only [IsUniform, sub, Set.forall_mem_insert, Set.mem_union, freeVars]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun ζ hζ => h2 ζ (Or.inl hζ), fun ζ hζ => h2 ζ (Or.inr hζ)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun ζ hζ => hζ.elim (h2 ζ) (h3 ζ)⟩

theorem isUniform_ex {ys : Finset V} {φ : Fml σ V} :
    (ex ys φ).IsUniform ↔ BoolComb (RelAtom (φ.freeVars \ ys)) (ex ys φ) ∧ φ.IsUniform := by
  simp only [IsUniform, sub, Set.forall_mem_insert, freeVars]

theorem isUniform_atom {α : Fml σ V} (hα : α.IsAtomic) : α.IsUniform := by
  cases α with
  | rel R xs =>
    intro ζ hζ
    simp only [sub, Set.mem_singleton_iff] at hζ
    subst hζ
    exact .base (relAtom_of_atomic trivial)
  | eq x y =>
    intro ζ hζ
    simp only [sub, Set.mem_singleton_iff] at hζ
    subst hζ
    exact .base (relAtom_of_atomic trivial)
  | _ => simp [IsAtomic] at hα

/-! ### Well-supported quantifier-free formulas -/

/-- An atom is well supported over `X`: an equality, a relational atom in one variable, or a
relational atom whose variable set is `X`. -/
def WAtom (X : Finset V) : Fml σ V → Prop
  | rel _ xs => (∃ x, Finset.univ.image xs = {x}) ∨ Finset.univ.image xs = X
  | eq _ _ => True
  | _ => False

theorem atomsSat_wAtom_of_atomic {α : Fml σ V} (hα : α.IsAtomic) :
    α.AtomsSat (WAtom α.freeVars) := by
  cases α with
  | rel R xs => exact Or.inr rfl
  | eq x y => trivial
  | _ => simp [IsAtomic] at hα

theorem boolComb_of_wAtom {X : Finset V} :
    ∀ {χ : Fml σ V}, χ.IsQF → χ.freeVars ⊆ X → χ.AtomsSat (WAtom X) → BoolComb (RelAtom X) χ
  | rel R xs, _, hX, h => by
    refine .base ⟨.rel R xs, ?_⟩
    rcases h with ⟨x, hx⟩ | h
    · refine Or.inr (Or.inl ⟨x, hX ?_, hx⟩)
      show x ∈ Finset.univ.image xs
      rw [hx]
      exact Finset.mem_singleton_self x
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  | eq x y, _, hX, _ =>
    .base ⟨.eq x y, Or.inr (Or.inr (Or.inl ⟨x, y, hX (by simp [freeVars]),
      hX (by simp [freeVars]), rfl⟩))⟩
  | neg χ, hq, hX, h => .neg (boolComb_of_wAtom (χ := χ) hq hX h)
  | conj χ ψ, hq, hX, h =>
    .conj (boolComb_of_wAtom hq.1 (fun v hv => hX (by simp [freeVars, hv])) h.1)
      (boolComb_of_wAtom hq.2 (fun v hv => hX (by simp [freeVars, hv])) h.2)
  | ex _ _, hq, _, _ => absurd hq (by simp [IsQF])

theorem atomsSat_wAtom_anti {X Y : Finset V} (hYX : Y ⊆ X) :
    ∀ {χ : Fml σ V}, χ.IsQF → χ.freeVars ⊆ Y → χ.AtomsSat (WAtom X) → χ.AtomsSat (WAtom Y)
  | rel R xs, _, hY, h => by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.Subset.antisymm hY (h ▸ hYX))
  | eq _ _, _, _, _ => trivial
  | neg χ, hq, hY, h => atomsSat_wAtom_anti hYX (χ := χ) hq hY h
  | conj χ ψ, hq, hY, h =>
    ⟨atomsSat_wAtom_anti hYX hq.1 (fun v hv => hY (by simp [freeVars, hv])) h.1,
      atomsSat_wAtom_anti hYX hq.2 (fun v hv => hY (by simp [freeVars, hv])) h.2⟩
  | ex _ _, hq, _, _ => absurd hq (by simp [IsQF])

theorem Fml.IsQF.of_mem_sub : ∀ {χ ζ : Fml σ V}, χ.IsQF → ζ ∈ χ.sub → ζ.IsQF
  | rel _ _, _, _, h => by simp only [sub, Set.mem_singleton_iff] at h; subst h; trivial
  | eq _ _, _, _, h => by simp only [sub, Set.mem_singleton_iff] at h; subst h; trivial
  | neg χ, _, hq, h => by
    rcases h with rfl | h
    · exact hq
    · exact Fml.IsQF.of_mem_sub (χ := χ) hq h
  | conj _ _, _, hq, h => by
    rcases h with rfl | h | h
    · exact hq
    · exact Fml.IsQF.of_mem_sub hq.1 h
    · exact Fml.IsQF.of_mem_sub hq.2 h
  | ex _ _, _, hq, _ => absurd hq (by simp [IsQF])

theorem atomsSat_of_mem_sub {P : Fml σ V → Prop} :
    ∀ {χ ζ : Fml σ V}, χ.IsQF → χ.AtomsSat P → ζ ∈ χ.sub → ζ.AtomsSat P
  | rel _ _, _, _, hP, h => by simp only [sub, Set.mem_singleton_iff] at h; subst h; exact hP
  | eq _ _, _, _, hP, h => by simp only [sub, Set.mem_singleton_iff] at h; subst h; exact hP
  | neg χ, _, hq, hP, h => by
    rcases h with rfl | h
    · exact hP
    · exact atomsSat_of_mem_sub (χ := χ) hq hP h
  | conj _ _, _, hq, hP, h => by
    rcases h with rfl | h | h
    · exact hP
    · exact atomsSat_of_mem_sub hq.1 hP.1 h
    · exact atomsSat_of_mem_sub hq.2 hP.2 h
  | ex _ _, _, hq, _, _ => absurd hq (by simp [IsQF])

theorem freeVars_subset_of_mem_sub_qf :
    ∀ {χ ζ : Fml σ V}, χ.IsQF → ζ ∈ χ.sub → ζ.freeVars ⊆ χ.freeVars
  | rel _ _, _, _, h => by simp only [sub, Set.mem_singleton_iff] at h; subst h; exact le_rfl
  | eq _ _, _, _, h => by simp only [sub, Set.mem_singleton_iff] at h; subst h; exact le_rfl
  | neg χ, _, hq, h => by
    rcases h with rfl | h
    · exact le_rfl
    · exact freeVars_subset_of_mem_sub_qf (χ := χ) hq h
  | conj _ _, _, hq, h => by
    rcases h with rfl | h | h
    · exact le_rfl
    · exact (freeVars_subset_of_mem_sub_qf hq.1 h).trans Finset.subset_union_left
    · exact (freeVars_subset_of_mem_sub_qf hq.2 h).trans Finset.subset_union_right
  | ex _ _, _, hq, _ => absurd hq (by simp [IsQF])

/-- A quantifier-free formula whose relational atoms have one variable or exactly its free
variables is uniform. -/
theorem isUniform_of_wAtom {χ : Fml σ V} (hq : χ.IsQF) (h : χ.AtomsSat (WAtom χ.freeVars)) :
    χ.IsUniform := by
  intro ζ hζ
  have hqζ := hq.of_mem_sub hζ
  exact boolComb_of_wAtom hqζ le_rfl (atomsSat_wAtom_anti (freeVars_subset_of_mem_sub_qf hq hζ)
    hqζ le_rfl (atomsSat_of_mem_sub hq h hζ))

/-! ### Requirements that are UGF sentences -/

/-- The conditions on a one-type requirement. -/
def TReq.Good (t : TReq σ V) : Prop := t.lam.IsAtomic ∧ t.lam.freeVars = {t.z}

/-- The conditions on an existential requirement: the strong variable conditions, and a
well-supported matrix. -/
def ExReq.Good (r : ExReq σ V) : Prop :=
  r.xs.Nonempty ∧ Disjoint r.xs r.ys ∧ r.α.IsAtomic ∧ r.α.freeVars = r.xs ∧ r.β.IsAtomic ∧
    r.β.freeVars = r.xs ∪ r.ys ∧ r.ψ.IsQF ∧ r.ψ.freeVars ⊆ r.xs ∪ r.ys ∧
    (conj r.β r.ψ).AtomsSat (WAtom (r.xs ∪ r.ys))

/-- The conditions on a universal requirement. -/
def UnReq.Good (r : UnReq σ V) : Prop :=
  r.xs.Nonempty ∧ Disjoint r.xs r.ys ∧ r.κ.IsAtomic ∧ r.κ.freeVars = r.xs ∧ r.θ.IsQF ∧
    r.θ.freeVars ⊆ r.xs ∧ r.θ.AtomsSat (WAtom r.xs) ∧ r.γ.IsAtomic ∧
    r.γ.freeVars = r.xs ∪ r.ys ∧ r.χ.IsQF ∧ r.χ.freeVars ⊆ r.xs ∪ r.ys ∧
    r.χ.AtomsSat (WAtom (r.xs ∪ r.ys))

def NF.Good (n : NF σ V) : Prop :=
  (∀ t ∈ n.T, t.Good) ∧ (∀ r ∈ n.I, r.Good) ∧ (∀ r ∈ n.J, r.Good)

theorem NF.good_app {a b : NF σ V} : (a.app b).Good ↔ a.Good ∧ b.Good := by
  simp only [NF.Good, NF.app, List.mem_append]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun t ht => h1 t (Or.inl ht), fun r hr => h2 r (Or.inl hr),
      fun r hr => h3 r (Or.inl hr)⟩, ⟨fun t ht => h1 t (Or.inr ht),
      fun r hr => h2 r (Or.inr hr), fun r hr => h3 r (Or.inr hr)⟩⟩
  · rintro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩
    exact ⟨fun t ht => ht.elim (a1 t) (b1 t), fun r hr => hr.elim (a2 r) (b2 r),
      fun r hr => hr.elim (a3 r) (b3 r)⟩

theorem NF.good_empty : (NF.empty : NF σ V).Good := by simp [NF.Good, NF.empty]

theorem NF.Good.strong {n : NF σ V} (h : n.Good) : n.Strong :=
  ⟨fun t ht => h.1 t ht, fun r hr => by
    obtain ⟨a, b, c, d, e, f, g, -, -⟩ := h.2.1 r hr
    exact ⟨a, b, c, d, e, f, g⟩, fun r hr => by
    obtain ⟨a, b, c, d, e, -, -, f, g, h', -, -⟩ := h.2.2 r hr
    exact ⟨a, b, c, d, e, f, g, h'⟩⟩

theorem TReq.Good.isUGF {t : TReq σ V} (h : t.Good) : t.toFml.IsUGF ∧ t.toFml.IsSentence := by
  obtain ⟨hl, hz⟩ := h
  have gf : t.toFml.IsGF := .ex hl (isGF_of_qf hl.isQF) le_rfl (by rw [hz])
  have hfv : t.toFml.freeVars = ∅ := by
    simp only [TReq.toFml, freeVars, Finset.union_self, hz, Finset.sdiff_self]
  refine ⟨⟨gf, ?_⟩, hfv⟩
  refine isUniform_ex.2 ⟨.base ⟨gf, Or.inl hfv⟩, isUniform_conj.2 ⟨?_, isUniform_atom hl,
    isUniform_atom hl⟩⟩
  rw [Finset.union_self]
  exact .conj (.base (relAtom_of_atomic hl)) (.base (relAtom_of_atomic hl))

theorem ExReq.Good.isUGF {r : ExReq σ V} (h : r.Good) :
    r.toFml.IsUGF ∧ r.toFml.IsSentence := by
  obtain ⟨-, hd, hα, hαx, hβ, hβx, hψ, hψx, hw⟩ := h
  have hfvq : (conj r.β r.ψ).freeVars = r.xs ∪ r.ys := by
    simp only [freeVars, hβx]
    exact Finset.union_eq_left.2 hψx
  have hE'fv : (ex r.ys (conj r.β r.ψ)).freeVars = r.xs := by
    show (conj r.β r.ψ).freeVars \ r.ys = r.xs
    rw [hfvq, Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hd]
  have gfE' : (ex r.ys (conj r.β r.ψ)).IsGF :=
    .ex hβ (isGF_of_qf hψ) (hβx ▸ hψx) (hβx ▸ Finset.subset_union_right)
  have hCfv : (conj r.α (neg (ex r.ys (conj r.β r.ψ)))).freeVars = r.xs := by
    show r.α.freeVars ∪ (ex r.ys (conj r.β r.ψ)).freeVars = r.xs
    rw [hE'fv, hαx, Finset.union_self]
  have gfE : (ex r.xs (conj r.α (neg (ex r.ys (conj r.β r.ψ))))).IsGF :=
    .ex hα (.neg gfE') (by show (ex r.ys (conj r.β r.ψ)).freeVars ⊆ r.α.freeVars; rw [hE'fv, hαx])
      (by rw [hαx])
  have hEfv : (ex r.xs (conj r.α (neg (ex r.ys (conj r.β r.ψ))))).freeVars = ∅ := by
    show (conj r.α (neg (ex r.ys (conj r.β r.ψ)))).freeVars \ r.xs = ∅
    rw [hCfv, Finset.sdiff_self]
  have uq : (conj r.β r.ψ).IsUniform := isUniform_of_wAtom ⟨hβ.isQF, hψ⟩ (hfvq ▸ hw)
  have bE' : BoolComb (RelAtom r.xs) (ex r.ys (conj r.β r.ψ)) :=
    .base ⟨gfE', Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, hE'fv⟩)))⟩
  have uE' : (ex r.ys (conj r.β r.ψ)).IsUniform :=
    isUniform_ex.2 ⟨by have h' : (conj r.β r.ψ).freeVars \ r.ys = r.xs := hE'fv; rw [h']; exact bE', uq⟩
  have uN : (neg (ex r.ys (conj r.β r.ψ))).IsUniform :=
    isUniform_neg.2 ⟨hE'fv.symm ▸ .neg bE', uE'⟩
  have uC : (conj r.α (neg (ex r.ys (conj r.β r.ψ)))).IsUniform := by
    refine isUniform_conj.2 ⟨?_, isUniform_atom hα, uN⟩
    have : r.α.freeVars ∪ (neg (ex r.ys (conj r.β r.ψ))).freeVars = r.xs := hCfv
    rw [this]
    exact .conj (.base (hαx ▸ relAtom_of_atomic hα)) (.neg bE')
  have uE : (ex r.xs (conj r.α (neg (ex r.ys (conj r.β r.ψ))))).IsUniform :=
    isUniform_ex.2 ⟨.base ⟨gfE, Or.inl hEfv⟩, uC⟩
  refine ⟨⟨.neg gfE, isUniform_neg.2 ⟨.neg (.base ⟨gfE, Or.inl hEfv⟩), uE⟩⟩, hEfv⟩

theorem UnReq.Good.isUGF {r : UnReq σ V} (h : r.Good) :
    r.toFml.IsUGF ∧ r.toFml.IsSentence := by
  obtain ⟨-, hd, hκ, hκx, hθ, hθx, hθw, hγ, hγx, hχ, hχx, hχw⟩ := h
  have hfvq : (conj r.γ (neg r.χ)).freeVars = r.xs ∪ r.ys := by
    simp only [freeVars, hγx]
    exact Finset.union_eq_left.2 hχx
  have hGfv : (ex r.ys (conj r.γ (neg r.χ))).freeVars = r.xs := by
    show (conj r.γ (neg r.χ)).freeVars \ r.ys = r.xs
    rw [hfvq, Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hd]
  have gfG : (ex r.ys (conj r.γ (neg r.χ))).IsGF :=
    .ex hγ (.neg (isGF_of_qf hχ)) (hγx ▸ hχx) (hγx ▸ Finset.subset_union_right)
  -- the matrix of the inner quantifier
  have hwq : (conj r.γ (neg r.χ)).AtomsSat (WAtom (r.xs ∪ r.ys)) :=
    ⟨hγx ▸ atomsSat_wAtom_of_atomic hγ, hχw⟩
  have uq : (conj r.γ (neg r.χ)).IsUniform :=
    isUniform_of_wAtom ⟨hγ.isQF, hχ⟩ (hfvq ▸ hwq)
  have bG : BoolComb (RelAtom r.xs) (ex r.ys (conj r.γ (neg r.χ))) :=
    .base ⟨gfG, Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, hGfv⟩)))⟩
  have uG : (ex r.ys (conj r.γ (neg r.χ))).IsUniform := isUniform_ex.2 ⟨by
    have h' : (conj r.γ (neg r.χ)).freeVars \ r.ys = r.xs := hGfv; rw [h']; exact bG, uq⟩
  have uNG : (neg (ex r.ys (conj r.γ (neg r.χ)))).IsUniform :=
    isUniform_neg.2 ⟨hGfv.symm ▸ .neg bG, uG⟩
  have uNNG : (neg (neg (ex r.ys (conj r.γ (neg r.χ))))).IsUniform :=
    isUniform_neg.2 ⟨hGfv.symm ▸ .neg (.neg bG), uNG⟩
  -- the condition `θ`
  have uθ : r.θ.IsUniform :=
    isUniform_of_wAtom hθ (atomsSat_wAtom_anti hθx hθ le_rfl hθw)
  have bθ : BoolComb (RelAtom r.xs) r.θ := boolComb_of_wAtom hθ hθx hθw
  have hC2fv : (conj r.θ (neg (neg (ex r.ys (conj r.γ (neg r.χ)))))).freeVars = r.xs := by
    show r.θ.freeVars ∪ (ex r.ys (conj r.γ (neg r.χ))).freeVars = r.xs
    rw [hGfv]
    exact Finset.union_eq_right.2 hθx
  have bC2 : BoolComb (RelAtom r.xs) (conj r.θ (neg (neg (ex r.ys (conj r.γ (neg r.χ)))))) :=
    .conj bθ (.neg (.neg bG))
  have uC2 : (conj r.θ (neg (neg (ex r.ys (conj r.γ (neg r.χ)))))).IsUniform := by
    refine isUniform_conj.2 ⟨?_, uθ, uNNG⟩
    have : r.θ.freeVars ∪ (neg (neg (ex r.ys (conj r.γ (neg r.χ))))).freeVars = r.xs := hC2fv
    rw [this]
    exact bC2
  have uI : (imp r.θ (gall r.ys r.γ r.χ)).IsUniform :=
    isUniform_neg.2 ⟨hC2fv.symm ▸ .neg bC2, uC2⟩
  have hIfv : (imp r.θ (gall r.ys r.γ r.χ)).freeVars = r.xs := hC2fv
  have uNI : (neg (imp r.θ (gall r.ys r.γ r.χ))).IsUniform :=
    isUniform_neg.2 ⟨hIfv.symm ▸ .neg (.neg bC2), uI⟩
  have hC1fv : (conj r.κ (neg (imp r.θ (gall r.ys r.γ r.χ)))).freeVars = r.xs := by
    show r.κ.freeVars ∪ (imp r.θ (gall r.ys r.γ r.χ)).freeVars = r.xs
    rw [hIfv, hκx, Finset.union_self]
  have uC1 : (conj r.κ (neg (imp r.θ (gall r.ys r.γ r.χ)))).IsUniform := by
    refine isUniform_conj.2 ⟨?_, isUniform_atom hκ, uNI⟩
    have : r.κ.freeVars ∪ (neg (imp r.θ (gall r.ys r.γ r.χ))).freeVars = r.xs := hC1fv
    rw [this]
    exact .conj (.base (hκx ▸ relAtom_of_atomic hκ)) (.neg (.neg bC2))
  have gfI : (imp r.θ (gall r.ys r.γ r.χ)).IsGF :=
    .neg (.conj (isGF_of_qf hθ) (.neg (.neg gfG)))
  have hsubκ : (imp r.θ (gall r.ys r.γ r.χ)).freeVars ⊆ r.κ.freeVars := by rw [hIfv, hκx]
  have gfE : (ex r.xs (conj r.κ (neg (imp r.θ (gall r.ys r.γ r.χ))))).IsGF :=
    .ex hκ (.neg gfI) hsubκ (by rw [hκx])
  have hEfv : (ex r.xs (conj r.κ (neg (imp r.θ (gall r.ys r.γ r.χ))))).freeVars = ∅ := by
    show (conj r.κ (neg (imp r.θ (gall r.ys r.γ r.χ)))).freeVars \ r.xs = ∅
    rw [hC1fv, Finset.sdiff_self]
  have uE : (ex r.xs (conj r.κ (neg (imp r.θ (gall r.ys r.γ r.χ))))).IsUniform :=
    isUniform_ex.2 ⟨.base ⟨gfE, Or.inl hEfv⟩, uC1⟩
  exact ⟨⟨.neg gfE, isUniform_neg.2 ⟨.neg (.base ⟨gfE, Or.inl hEfv⟩), uE⟩⟩, hEfv⟩

/-- A conjunction of UGF sentences is a UGF sentence. -/
theorem conjList_isUGF :
    ∀ {l : List (Fml σ V)} {φ : Fml σ V}, conjList l = some φ →
      (∀ ψ ∈ l, ψ.IsUGF ∧ ψ.IsSentence) → φ.IsUGF ∧ φ.IsSentence
  | [], _, h, _ => by simp [conjList] at h
  | ψ :: l, φ, h, hl => by
    simp only [conjList, Option.some.injEq] at h
    subst h
    have hψ := hl ψ (List.mem_cons_self ..)
    cases hc : conjList l with
    | none => exact hψ
    | some χ =>
      have hχ := conjList_isUGF hc fun ξ hξ => hl ξ (List.mem_cons_of_mem _ hξ)
      have hfv : (conj ψ χ).freeVars = ∅ := by
        show ψ.freeVars ∪ χ.freeVars = ∅
        rw [show ψ.freeVars = ∅ from hψ.2, show χ.freeVars = ∅ from hχ.2, Finset.union_self]
      refine ⟨⟨.conj hψ.1.1 hχ.1.1, isUniform_conj.2 ⟨?_, hψ.1.2, hχ.1.2⟩⟩, hfv⟩
      have : ψ.freeVars ∪ χ.freeVars = ∅ := hfv
      rw [this]
      exact .conj (.base ⟨hψ.1.1, Or.inl hψ.2⟩) (.base ⟨hχ.1.1, Or.inl hχ.2⟩)

/-! ### Sizes -/

theorem size_pos : ∀ χ : Fml σ V, 1 ≤ χ.size
  | rel _ _ => by simp [size]
  | eq _ _ => by simp [size]
  | neg _ => by simp [size]
  | conj _ _ => by simp [size]
  | ex _ _ => by simp [size]

theorem card_freeVars_le_size : ∀ χ : Fml σ V, χ.freeVars.card ≤ χ.size
  | rel R xs => by
    simp only [freeVars, size]
    exact (Finset.card_image_le).trans (by simp)
  | eq x y => by
    simp only [freeVars, size]
    exact (Finset.card_insert_le _ _).trans (by simp)
  | neg χ => by
    simp only [freeVars, size]
    have := card_freeVars_le_size χ
    omega
  | conj χ ψ => by
    simp only [freeVars, size]
    have := card_freeVars_le_size χ
    have := card_freeVars_le_size ψ
    have := Finset.card_union_le χ.freeVars ψ.freeVars
    omega
  | ex ys χ => by
    simp only [freeVars, size]
    have := card_freeVars_le_size χ
    have := Finset.card_le_card (Finset.sdiff_subset (s := χ.freeVars) (t := ys))
    omega

theorem size_conjList :
    ∀ {l : List (Fml σ V)} {φ : Fml σ V}, conjList l = some φ →
      φ.size + 1 ≤ (l.map fun ψ => ψ.size + 1).sum
  | [], _, h => by simp [conjList] at h
  | ψ :: l, φ, h => by
    simp only [conjList, Option.some.injEq] at h
    subst h
    cases hc : conjList l with
    | none => simp
    | some χ =>
      have := size_conjList hc
      simp only [List.map_cons, List.sum_cons, size]
      omega

end General

/-! ### The translation -/

section Translation

variable {τ : Vocab} {V : Type} [DecidableEq V]

/-- `ξ` is reachable from `χ₀` through `¬` and `∧`. -/
inductive BoolSub (χ₀ : Fml τ V) : Fml τ V → Prop
  | refl : BoolSub χ₀ χ₀
  | neg {χ : Fml τ V} : BoolSub χ₀ (neg χ) → BoolSub χ₀ χ
  | conjL {χ ψ : Fml τ V} : BoolSub χ₀ (conj χ ψ) → BoolSub χ₀ χ
  | conjR {χ ψ : Fml τ V} : BoolSub χ₀ (conj χ ψ) → BoolSub χ₀ ψ

theorem boolSub_inv {X : Finset V} {χ₀ : Fml τ V} (h₀ : BoolComb (RelAtom X) χ₀) {ξ : Fml τ V}
    (h : BoolSub χ₀ ξ) : BoolComb (RelAtom X) ξ ∨ ξ.freeVars.card ≤ 1 := by
  induction h with
  | refl => exact Or.inl h₀
  | @neg χ _ ih =>
    rcases ih with h | h
    · cases h with
      | base hr =>
        right
        obtain ⟨-, h1 | ⟨x, -, h2⟩ | ⟨x, y, -, -, h3⟩ | h4 | ⟨zs, α, ξ, h5, -⟩⟩ := hr
        · have : χ.freeVars = ∅ := h1
          rw [this]
          simp
        · have : χ.freeVars = {x} := h2
          rw [this]
          simp
        · cases h3
        · exact absurd h4 (by simp [IsXAtom])
        · cases h5
      | neg h => exact Or.inl h
    · right
      exact h
  | @conjL χ ψ _ ih =>
    rcases ih with h | h
    · cases h with
      | base hr =>
        right
        obtain ⟨-, h1 | ⟨x, -, h2⟩ | ⟨x, y, -, -, h3⟩ | h4 | ⟨zs, α, ξ, h5, -⟩⟩ := hr
        · have : χ.freeVars ∪ ψ.freeVars = ∅ := h1
          rw [Finset.union_eq_empty] at this
          rw [this.1]
          simp
        · have : χ.freeVars ∪ ψ.freeVars = {x} := h2
          exact (Finset.card_le_card (this ▸ Finset.subset_union_left)).trans (by simp)
        · cases h3
        · exact absurd h4 (by simp [IsXAtom])
        · cases h5
      | conj h _ => exact Or.inl h
    · right
      exact (Finset.card_le_card Finset.subset_union_left).trans h
  | @conjR χ ψ _ ih =>
    rcases ih with h | h
    · cases h with
      | base hr =>
        right
        obtain ⟨-, h1 | ⟨x, -, h2⟩ | ⟨x, y, -, -, h3⟩ | h4 | ⟨zs, α, ξ, h5, -⟩⟩ := hr
        · have : χ.freeVars ∪ ψ.freeVars = ∅ := h1
          rw [Finset.union_eq_empty] at this
          rw [this.2]
          simp
        · have : χ.freeVars ∪ ψ.freeVars = {x} := h2
          exact (Finset.card_le_card (this ▸ Finset.subset_union_right)).trans (by simp)
        · cases h3
        · exact absurd h4 (by simp [IsXAtom])
        · cases h5
      | conj _ h => exact Or.inl h
    · right
      exact (Finset.card_le_card Finset.subset_union_right).trans h

/-- **The enclosing guard.** An existential Boolean constituent with at least two free variables
of a Boolean combination of relative `X`-atoms has free variables exactly `X`. -/
theorem fv_eq_of_boolSub {X : Finset V} {χ₀ : Fml τ V} (h₀ : BoolComb (RelAtom X) χ₀)
    {ys : Finset V} {χ : Fml τ V} (h : BoolSub χ₀ (ex ys χ))
    (h2 : 2 ≤ (ex ys χ).freeVars.card) : (ex ys χ).freeVars = X := by
  rcases boolSub_inv h₀ h with h | h
  · cases h with
    | base hr =>
      obtain ⟨-, h1 | ⟨x, -, h2'⟩ | ⟨x, y, -, -, h3⟩ | h4 | ⟨zs, α, ξ, -, h5⟩⟩ := hr
      · rw [h1] at h2
        simp at h2
      · rw [h2'] at h2
        simp at h2
      · cases h3
      · exact absurd h4 (by simp [IsXAtom])
      · exact h5
  · omega

/-- The context invariant of the translation: at the top level formulas are sentences; below a
quantifier with guard `α'`, they are Boolean constituents of a Boolean combination of relative
`Free α'`-atoms. -/
def CtxOK : Option (Fml τ V) → Fml τ V → Prop
  | none, χ => χ.IsSentence
  | some α', χ => α'.IsAtomic ∧ χ.freeVars ⊆ α'.freeVars ∧
      ∃ χ₀, BoolComb (RelAtom α'.freeVars) χ₀ ∧ BoolSub χ₀ χ

theorem ctxOK_neg {c : Option (Fml τ V)} {χ : Fml τ V} (h : CtxOK c (neg χ)) : CtxOK c χ := by
  cases c with
  | none => exact h
  | some α' =>
    obtain ⟨h1, h2, χ₀, h3, h4⟩ := h
    exact ⟨h1, h2, χ₀, h3, .neg h4⟩

theorem ctxOK_conjL {c : Option (Fml τ V)} {χ ψ : Fml τ V} (h : CtxOK c (conj χ ψ)) :
    CtxOK c χ := by
  cases c with
  | none =>
    have : χ.freeVars ∪ ψ.freeVars = ∅ := h
    exact (Finset.union_eq_empty.1 this).1
  | some α' =>
    obtain ⟨h1, h2, χ₀, h3, h4⟩ := h
    exact ⟨h1, Finset.subset_union_left.trans h2, χ₀, h3, .conjL h4⟩

theorem ctxOK_conjR {c : Option (Fml τ V)} {χ ψ : Fml τ V} (h : CtxOK c (conj χ ψ)) :
    CtxOK c ψ := by
  cases c with
  | none =>
    have : χ.freeVars ∪ ψ.freeVars = ∅ := h
    exact (Finset.union_eq_empty.1 this).2
  | some α' =>
    obtain ⟨h1, h2, χ₀, h3, h4⟩ := h
    exact ⟨h1, Finset.subset_union_right.trans h2, χ₀, h3, .conjR h4⟩

theorem mem_sub_body {ys : Finset V} {α ψ : Fml τ V} :
    conj α ψ ∈ (ex ys (conj α ψ)).sub ∧ ψ ∈ (ex ys (conj α ψ)).sub := by
  refine ⟨Set.mem_insert_of_mem _ (self_mem_sub _), ?_⟩
  exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr (self_mem_sub ψ)))

theorem ctxOK_body {ys : Finset V} {α ψ : Fml τ V} (hgf : (ex ys (conj α ψ)).IsGF)
    (hun : (ex ys (conj α ψ)).IsUniform) : CtxOK (some α) ψ := by
  cases hgf with
  | ex hα _ hfv _ =>
    have hb := hun _ mem_sub_body.1
    have : (conj α ψ).freeVars = α.freeVars := Finset.union_eq_left.2 hfv
    rw [this] at hb
    exact ⟨hα, hfv, _, hb, .conjR .refl⟩

/-- Boolean leaves (atoms and existential formulas reachable through `¬` and `∧`). -/
def BLeaves {σ : Vocab} (P : Fml σ V → Prop) : Fml σ V → Prop
  | rel R xs => P (rel R xs)
  | eq x y => P (eq x y)
  | neg χ => BLeaves P χ
  | conj χ ψ => BLeaves P χ ∧ BLeaves P ψ
  | ex ys χ => P (ex ys χ)

theorem BLeaves.mono {σ : Vocab} {P Q : Fml σ V → Prop} (hPQ : ∀ a, P a → Q a) :
    ∀ {χ : Fml σ V}, BLeaves P χ → BLeaves Q χ
  | rel _ _, h => hPQ _ h
  | eq _ _, h => hPQ _ h
  | neg χ, h => BLeaves.mono hPQ (χ := χ) h
  | conj _ _, h => ⟨BLeaves.mono hPQ h.1, BLeaves.mono hPQ h.2⟩
  | ex _ _, h => hPQ _ h

theorem bLeaves_fv {σ : Vocab} {Y : Finset V} :
    ∀ {χ : Fml σ V}, χ.freeVars ⊆ Y → BLeaves (fun a => a.freeVars ⊆ Y) χ
  | rel _ _, h => h
  | eq _ _, h => h
  | neg χ, h => bLeaves_fv (χ := χ) h
  | conj _ _, h => ⟨bLeaves_fv (fun v hv => h (by simp [freeVars, hv])),
      bLeaves_fv (fun v hv => h (by simp [freeVars, hv]))⟩
  | ex _ _, h => h

/-- The admissible Boolean leaves below a guard with variables `X`. -/
def LeafOK {σ : Vocab} (X : Finset V) (a : Fml σ V) : Prop :=
  a.freeVars ⊆ X ∧ (a.freeVars.card ≤ 1 ∨ a.freeVars = X ∨ ∃ x y, a = eq x y)

theorem bLeaves_of_relAtom {X : Finset V} {χ : Fml τ V} (h : RelAtom X χ) :
    BLeaves (LeafOK X) χ := by
  obtain ⟨-, h1 | ⟨x, hx, h2⟩ | ⟨x, y, hx, hy, rfl⟩ | h4 | ⟨zs, α, ξ, rfl, h5⟩⟩ := h
  · refine (bLeaves_fv (Y := ∅) h1.le).mono fun a ha => ⟨ha.trans (Finset.empty_subset _),
      Or.inl ?_⟩
    rw [Finset.subset_empty.1 ha]
    simp
  · exact (bLeaves_fv (Y := {x}) h2.le).mono fun a ha =>
      ⟨ha.trans (Finset.singleton_subset_iff.2 hx),
        Or.inl ((Finset.card_le_card ha).trans (by simp))⟩
  · show LeafOK X (eq x y)
    refine ⟨?_, Or.inr (Or.inr ⟨x, y, rfl⟩)⟩
    intro v hv
    simp only [freeVars, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hx
    · exact hy
  · cases χ with
    | rel R xs => exact ⟨h4.le, Or.inr (Or.inl h4)⟩
    | _ => simp [IsXAtom] at h4
  · exact ⟨h5.le, Or.inr (Or.inl h5)⟩

theorem bLeaves_of_boolComb {X : Finset V} {χ : Fml τ V} (h : BoolComb (RelAtom X) χ) :
    BLeaves (LeafOK X) χ := by
  induction h with
  | base hr => exact bLeaves_of_relAtom hr
  | neg _ ih => exact ih
  | conj _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

theorem lift_isAtomic {α : Fml τ V} (h : α.IsAtomic) : α.lift.IsAtomic := by
  cases α <;> simp_all [IsAtomic, lift]

theorem size_lift : ∀ α : Fml τ V, α.lift.size = α.size
  | rel _ _ => rfl
  | eq _ _ => rfl
  | neg α => by simp only [lift, size, size_lift α]
  | conj α β => by simp only [lift, size, size_lift α, size_lift β]
  | ex ys α => by simp only [lift, size, size_lift α]

theorem flat_isQF (g : Fml τ V → Prop) (u : V) : ∀ χ : Fml τ V, (flat g u χ).IsQF
  | rel _ _ => trivial
  | eq _ _ => trivial
  | neg χ => flat_isQF g u χ
  | conj χ ψ => ⟨flat_isQF g u χ, flat_isQF g u ψ⟩
  | ex ys χ => by
    simp only [flat]
    split_ifs <;> trivial

theorem freeVars_name (θ : Fml τ V) (d : V) :
    (name θ d).freeVars = Finset.univ.image (enumV θ.freeVars d) := rfl

theorem freeVars_name_of_ne {θ : Fml τ V} (d : V) (h : θ.freeVars.Nonempty) :
    (name θ d).freeVars = θ.freeVars := (freeVars_name θ d).trans (image_enumV h d)

theorem freeVars_name_of_empty {θ : Fml τ V} (d : V) (h : θ.freeVars = ∅) :
    (name θ d).freeVars = {d} := (freeVars_name θ d).trans (image_enumV_empty h d)

/-- The flattening of a formula with admissible leaves is well supported over `X`. -/
theorem flat_wAtom (hτ : ∀ R, 0 < τ.arity R) (g : Fml τ V → Prop) {X : Finset V} {u : V}
    (hu : u ∈ X) :
    ∀ {χ : Fml τ V}, BLeaves (LeafOK X) χ →
      (flat g u χ).AtomsSat (WAtom X) ∧ (flat g u χ).freeVars ⊆ X
  | rel R xs, h => by
    obtain ⟨h1, h2 | h2 | ⟨x, y, h2⟩⟩ := h
    · refine ⟨Or.inl ?_, h1⟩
      have hne : (Finset.univ.image xs).Nonempty := ⟨xs ⟨0, hτ R⟩, by simp⟩
      exact Finset.card_eq_one.1 (le_antisymm h2 hne.card_pos)
    · exact ⟨Or.inr h2, h1⟩
    · cases h2
  | eq _ _, h => ⟨trivial, h.1⟩
  | neg χ, h => flat_wAtom hτ g hu (χ := χ) h
  | conj χ ψ, h => by
    obtain ⟨a1, b1⟩ := flat_wAtom hτ g hu (χ := χ) h.1
    obtain ⟨a2, b2⟩ := flat_wAtom hτ g hu (χ := ψ) h.2
    exact ⟨⟨a1, a2⟩, Finset.union_subset b1 b2⟩
  | ex ys χ, h => by
    by_cases hθ : (ex ys χ).freeVars = ∅
    · simp only [flat]
      rw [if_pos hθ]
      split_ifs
      · exact ⟨trivial, by simp [freeVars, hu]⟩
      · exact ⟨trivial, by simp [freeVars, hu]⟩
    · have hne := Finset.nonempty_iff_ne_empty.2 hθ
      simp only [flat]
      rw [if_neg hθ]
      obtain ⟨h1, h2 | h2 | ⟨x, y, h2⟩⟩ := h
      · refine ⟨Or.inl ?_, (freeVars_name_of_ne u hne).trans_subset h1⟩
        show ∃ x, Finset.univ.image (enumV (ex ys χ).freeVars u) = {x}
        rw [image_enumV hne]
        exact Finset.card_eq_one.1 (le_antisymm h2 hne.card_pos)
      · refine ⟨Or.inr ?_, (freeVars_name_of_ne u hne).trans_subset h1⟩
        show Finset.univ.image (enumV (ex ys χ).freeVars u) = X
        rw [image_enumV hne]
        exact h2
      · cases h2

theorem size_flat (g : Fml τ V → Prop) (u : V) : ∀ χ : Fml τ V, (flat g u χ).size ≤ 2 * χ.size
  | rel _ _ => by simp only [flat, size]; omega
  | eq _ _ => by simp [flat, size]
  | neg χ => by
    simp only [flat, size]
    have := size_flat g u χ
    omega
  | conj χ ψ => by
    simp only [flat, size]
    have := size_flat g u χ
    have := size_flat g u ψ
    omega
  | ex ys χ => by
    have h1 := size_pos χ
    have h2 := card_freeVars_le_size χ
    have h3 : (ex ys χ).freeVars.card ≤ χ.freeVars.card :=
      Finset.card_le_card Finset.sdiff_subset
    simp only [flat]
    split_ifs
    · simp only [size]
      omega
    · simp only [size]
      omega
    · show max 1 (ex ys χ).freeVars.card + 1 ≤ 2 * (ys.card + χ.size + 1)
      have : max 1 (ex ys χ).freeVars.card ≤ χ.size := max_le h1 (h3.trans h2)
      omega

/-! ### The requirements are good -/

theorem kappa_good [Inhabited V] {c : Option (Fml τ V)} {ys : Finset V} {α ψ : Fml τ V}
    (hc : CtxOK c (ex ys (conj α ψ))) (hθ : (ex ys (conj α ψ)).freeVars ≠ ∅) :
    (kappa c (ex ys (conj α ψ)).freeVars).IsAtomic ∧
      (kappa c (ex ys (conj α ψ)).freeVars).freeVars = (ex ys (conj α ψ)).freeVars := by
  cases c with
  | none => exact absurd hc hθ
  | some α' =>
    obtain ⟨hα', -, χ₀, h₀, hb⟩ := hc
    simp only [kappa]
    split_ifs with h2
    · exact ⟨lift_isAtomic hα', by rw [freeVars_lift]; exact (fv_eq_of_boolSub h₀ hb h2).symm⟩
    · refine ⟨trivial, ?_⟩
      have hne := Finset.nonempty_iff_ne_empty.2 hθ
      have h1 : (ex ys (conj α ψ)).freeVars.card = 1 := by
        have := hne.card_pos
        omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
      have hp : pick (ex ys (conj α ψ)).freeVars = a :=
        Finset.mem_singleton.1 (by rw [← ha]; exact pick_mem hne)
      rw [hp, ha]
      simp [freeVars]

theorem own_good [Inhabited V] (hτ : ∀ R, 0 < τ.arity R) (g : Fml τ V → Prop)
    {c : Option (Fml τ V)} {ys : Finset V} {α ψ : Fml τ V} (hgf : (ex ys (conj α ψ)).IsGF)
    (hun : (ex ys (conj α ψ)).IsUniform) (hc : CtxOK c (ex ys (conj α ψ))) :
    (own g c ys α ψ).Good := by
  obtain ⟨hα, hψα, hysα⟩ : α.IsAtomic ∧ ψ.freeVars ⊆ α.freeVars ∧ ys ⊆ α.freeVars := by
    cases hgf with
    | ex hα _ hfv hys => exact ⟨hα, hfv, hys⟩
  have hαne : α.freeVars.Nonempty := freeVars_nonempty_of_qf hτ hα.isQF
  have hX : (ex ys (conj α ψ)).freeVars = α.freeVars \ ys := by
    show (α.freeVars ∪ ψ.freeVars) \ ys = α.freeVars \ ys
    rw [Finset.union_eq_left.2 hψα]
  have hXys : (ex ys (conj α ψ)).freeVars ∪ ys = α.freeVars := by
    rw [hX]
    exact Finset.sdiff_union_of_subset hysα
  have hdisj : Disjoint (ex ys (conj α ψ)).freeVars ys := by
    rw [hX]
    exact Finset.sdiff_disjoint
  -- the matrix `α ∧ flat ψ` is well supported over `Free α`
  have hleaves : BLeaves (LeafOK α.freeVars) ψ := by
    have hb := hun _ mem_sub_body.1
    have : (conj α ψ).freeVars = α.freeVars := Finset.union_eq_left.2 hψα
    rw [this] at hb
    exact (bLeaves_of_boolComb hb).2
  have hflat := flat_wAtom hτ g (pick_mem hαne) hleaves
  have hαw : α.lift.AtomsSat (WAtom α.freeVars) := by
    have := atomsSat_wAtom_of_atomic (lift_isAtomic hα)
    rwa [freeVars_lift] at this
  have hmat : (conj α.lift (flat g (pick α.freeVars) ψ)).AtomsSat (WAtom α.freeVars) :=
    ⟨hαw, hflat.1⟩
  unfold own
  by_cases hθ : (ex ys (conj α ψ)).freeVars = ∅
  · rw [if_pos hθ]
    have hysα' : ys = α.freeVars := by
      refine Finset.Subset.antisymm hysα fun v hv => ?_
      by_contra hvy
      have : v ∈ (ex ys (conj α ψ)).freeVars := by
        rw [hX]
        exact Finset.mem_sdiff.2 ⟨hv, hvy⟩
      rw [hθ] at this
      simp at this
    have hy1 : pick ys ∈ ys := pick_mem (hysα' ▸ hαne)
    have hsplit : {pick ys} ∪ (ys \ {pick ys}) = α.freeVars := by
      rw [Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.2 hy1), hysα']
    have hd1 : Disjoint ({pick ys} : Finset V) (ys \ {pick ys}) := Finset.disjoint_sdiff
    split_ifs with hg
    · refine ⟨?_, ?_, by simp⟩
      · simp only [List.mem_singleton, forall_eq]
        exact ⟨trivial, freeVars_name_of_empty _ hθ⟩
      · simp only [List.mem_singleton, forall_eq]
        refine ⟨Finset.singleton_nonempty _, hd1, trivial, freeVars_name_of_empty _ hθ,
          lift_isAtomic hα, ?_, flat_isQF g _ ψ, ?_, ?_⟩
        · show α.lift.freeVars = {pick ys} ∪ (ys \ {pick ys})
          rw [freeVars_lift, hsplit]
        · show (flat g (pick α.freeVars) ψ).freeVars ⊆ {pick ys} ∪ (ys \ {pick ys})
          rw [hsplit]
          exact hflat.2
        · show (conj α.lift (flat g (pick α.freeVars) ψ)).AtomsSat
            (WAtom ({pick ys} ∪ (ys \ {pick ys})))
          rw [hsplit]
          exact hmat
    · refine ⟨by simp, by simp, ?_⟩
      simp only [List.mem_singleton, forall_eq]
      refine ⟨Finset.singleton_nonempty _, hd1, trivial, by simp [ownJs, freeVars], trivial,
        by simp [ownJs, freeVars], trivial, lift_isAtomic hα, ?_, flat_isQF g _ ψ, ?_, ?_⟩
      · show α.lift.freeVars = {pick ys} ∪ (ys \ {pick ys})
        rw [freeVars_lift, hsplit]
      · show (flat g (pick α.freeVars) ψ).freeVars ⊆ {pick ys} ∪ (ys \ {pick ys})
        rw [hsplit]
        exact hflat.2
      · show (flat g (pick α.freeVars) ψ).AtomsSat (WAtom ({pick ys} ∪ (ys \ {pick ys})))
        rw [hsplit]
        exact hflat.1
  · rw [if_neg hθ]
    have hXne : (ex ys (conj α ψ)).freeVars.Nonempty := Finset.nonempty_iff_ne_empty.2 hθ
    obtain ⟨hκ, hκx⟩ := kappa_good hc hθ
    refine ⟨by simp, ?_, ?_⟩
    · simp only [List.mem_singleton, forall_eq]
      refine ⟨hXne, hdisj, trivial, freeVars_name_of_ne _ hXne, lift_isAtomic hα, ?_,
        flat_isQF g _ ψ, ?_, ?_⟩
      · show α.lift.freeVars = (ex ys (conj α ψ)).freeVars ∪ ys
        rw [freeVars_lift, hXys]
      · show (flat g (pick α.freeVars) ψ).freeVars ⊆ (ex ys (conj α ψ)).freeVars ∪ ys
        rw [hXys]
        exact hflat.2
      · show (conj α.lift (flat g (pick α.freeVars) ψ)).AtomsSat
          (WAtom ((ex ys (conj α ψ)).freeVars ∪ ys))
        rw [hXys]
        exact hmat
    · simp only [List.mem_singleton, forall_eq]
      refine ⟨hXne, hdisj, hκ, hκx, trivial, ?_, ?_, lift_isAtomic hα, ?_,
        flat_isQF g _ ψ, ?_, ?_⟩
      · show (name (ex ys (conj α ψ)) (pick ys)).freeVars ⊆ (ex ys (conj α ψ)).freeVars
        rw [freeVars_name_of_ne _ hXne]
      · show WAtom (ex ys (conj α ψ)).freeVars (name (ex ys (conj α ψ)) (pick ys))
        exact Or.inr (freeVars_name_of_ne _ hXne)
      · show α.lift.freeVars = (ex ys (conj α ψ)).freeVars ∪ ys
        rw [freeVars_lift, hXys]
      · show (flat g (pick α.freeVars) ψ).freeVars ⊆ (ex ys (conj α ψ)).freeVars ∪ ys
        rw [hXys]
        exact hflat.2
      · show (flat g (pick α.freeVars) ψ).AtomsSat (WAtom ((ex ys (conj α ψ)).freeVars ∪ ys))
        rw [hXys]
        exact hflat.1

theorem reqs_good [Inhabited V] (hτ : ∀ R, 0 < τ.arity R) (g : Fml τ V → Prop) :
    ∀ (c : Option (Fml τ V)) (χ : Fml τ V), χ.IsGF → χ.IsUniform → CtxOK c χ →
      (reqs g c χ).Good
  | _, rel _ _, _, _, _ => NF.good_empty
  | _, eq _ _, _, _, _ => NF.good_empty
  | c, neg χ, hgf, hun, hc =>
    reqs_good hτ g c χ (by cases hgf; assumption)
      (hun.of_mem_sub (Set.mem_insert_of_mem _ (self_mem_sub χ))) (ctxOK_neg hc)
  | c, conj χ ψ, hgf, hun, hc => by
    have ⟨h1, h2⟩ : χ.IsGF ∧ ψ.IsGF := by cases hgf; constructor <;> assumption
    exact NF.good_app.2
      ⟨reqs_good hτ g c χ h1 (hun.of_mem_sub (Set.mem_insert_of_mem _ (Or.inl (self_mem_sub χ))))
        (ctxOK_conjL hc),
       reqs_good hτ g c ψ h2 (hun.of_mem_sub (Set.mem_insert_of_mem _ (Or.inr (self_mem_sub ψ))))
        (ctxOK_conjR hc)⟩
  | c, ex ys (conj α ψ), hgf, hun, hc => by
    have hψ : ψ.IsGF := by
      cases hgf with
      | ex _ h _ _ => exact h
    exact NF.good_app.2 ⟨own_good hτ g hgf hun hc,
      reqs_good hτ g (some α) ψ hψ (hun.of_mem_sub mem_sub_body.2) (ctxOK_body hgf hun)⟩
  | _, ex _ (rel _ _), hgf, _, _ => by cases hgf
  | _, ex _ (eq _ _), hgf, _, _ => by cases hgf
  | _, ex _ (neg _), hgf, _, _ => by cases hgf
  | _, ex _ (ex _ _), hgf, _, _ => by cases hgf

theorem pads_good [Inhabited V] :
    (padT : TReq (extV τ V) V).Good ∧ (padI : ExReq (extV τ V) V).Good ∧
      (padJ : UnReq (extV τ V) V).Good := by
  refine ⟨⟨trivial, by simp [padT, freeVars]⟩, ?_, ?_⟩
  · refine ⟨by simp [padI], by simp [padI], trivial, by simp [padI, freeVars], trivial,
      by simp [padI, freeVars], trivial, by simp [padI, freeVars], ?_⟩
    exact ⟨trivial, trivial⟩
  · exact ⟨by simp [padJ], by simp [padJ], trivial, by simp [padJ, freeVars], trivial,
      by simp [padJ, freeVars], trivial, trivial, by simp [padJ, freeVars], trivial,
      by simp [padJ, freeVars], trivial⟩

theorem nfOf_good [Inhabited V] (hτ : ∀ R, 0 < τ.arity R) (g : Fml τ V → Prop) {φ : Fml τ V}
    (hu : φ.IsUGF) (hs : φ.IsSentence) : (nfOf g φ).Good := by
  obtain ⟨h1, h2, h3⟩ := reqs_good hτ g none φ hu.1 hu.2 hs
  obtain ⟨p1, p2, p3⟩ := pads_good (τ := τ) (V := V)
  simp only [NF.Good, nfOf, List.mem_cons, forall_eq_or_imp]
  exact ⟨⟨p1, h1⟩, ⟨p2, h2⟩, ⟨p3, h3⟩⟩

/-! ### Size of the translation -/

/-- The number of requirements. -/
def NF.len {σ : Vocab} (n : NF σ V) : ℕ := n.T.length + n.I.length + n.J.length

/-- Every requirement has size at most `B`. -/
def NF.SizeLe {σ : Vocab} (n : NF σ V) (B : ℕ) : Prop :=
  (∀ t ∈ n.T, t.toFml.size ≤ B) ∧ (∀ r ∈ n.I, r.toFml.size ≤ B) ∧ (∀ r ∈ n.J, r.toFml.size ≤ B)

theorem NF.sizeLe_app {σ : Vocab} {a b : NF σ V} {B : ℕ} :
    (a.app b).SizeLe B ↔ a.SizeLe B ∧ b.SizeLe B := by
  simp only [NF.SizeLe, NF.app, List.mem_append]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun t ht => h1 t (Or.inl ht), fun r hr => h2 r (Or.inl hr),
      fun r hr => h3 r (Or.inl hr)⟩, ⟨fun t ht => h1 t (Or.inr ht),
      fun r hr => h2 r (Or.inr hr), fun r hr => h3 r (Or.inr hr)⟩⟩
  · rintro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩
    exact ⟨fun t ht => ht.elim (a1 t) (b1 t), fun r hr => hr.elim (a2 r) (b2 r),
      fun r hr => hr.elim (a3 r) (b3 r)⟩

theorem size_exReq {σ : Vocab} (r : ExReq σ V) :
    r.toFml.size = r.xs.card + r.ys.card + r.α.size + r.β.size + r.ψ.size + 6 := by
  simp only [ExReq.toFml, gall, size]
  omega

theorem size_unReq {σ : Vocab} (r : UnReq σ V) :
    r.toFml.size = r.xs.card + r.ys.card + r.κ.size + r.θ.size + r.γ.size + r.χ.size + 11 := by
  simp only [UnReq.toFml, gall, imp, size]
  omega

theorem size_tReq {σ : Vocab} (t : TReq σ V) : t.toFml.size = 2 * t.lam.size + 3 := by
  simp only [TReq.toFml, size, Finset.card_singleton]
  omega

theorem size_name (θ : Fml τ V) (d : V) : (name θ d).size = max 1 θ.freeVars.card + 1 := rfl

theorem own_size [Inhabited V] (g : Fml τ V → Prop) {c : Option (Fml τ V)} {ys : Finset V}
    {α ψ : Fml τ V} {M : ℕ} (hθ : (ex ys (conj α ψ)).size ≤ M)
    (hc : ∀ α', c = some α' → α'.size ≤ M) :
    (own g c ys α ψ).SizeLe (8 * M + 24) ∧ (own g c ys α ψ).len ≤ 2 := by
  have hX := card_freeVars_le_size (ex ys (conj α ψ))
  have hfl := size_flat g (pick α.freeVars) ψ
  have hl := size_lift α
  have hsz : (ex ys (conj α ψ)).size = ys.card + (α.size + ψ.size + 1) + 1 := rfl
  have hmax : max 1 (ex ys (conj α ψ)).freeVars.card ≤ M := max_le (by omega) (by omega)
  have hsd : (ys \ {pick ys}).card ≤ ys.card := Finset.card_le_card Finset.sdiff_subset
  have hk : (kappa c (ex ys (conj α ψ)).freeVars).size ≤ M + 3 := by
    cases c with
    | none => simp [kappa, size]
    | some α' =>
      simp only [kappa]
      split_ifs
      · rw [size_lift]
        have := hc α' rfl
        omega
      · simp [size]
  unfold own
  split_ifs with h1 h2
  · refine ⟨⟨?_, ?_, by simp⟩, by simp [NF.len]⟩
    · simp only [List.mem_singleton, forall_eq, size_tReq, ownT, size_name]
      omega
    · simp only [List.mem_singleton, forall_eq, size_exReq, ownIs, size_name,
        Finset.card_singleton]
      omega
  · refine ⟨⟨by simp, by simp, ?_⟩, by simp [NF.len]⟩
    simp only [List.mem_singleton, forall_eq, size_unReq, ownJs, size, Finset.card_singleton]
    omega
  · refine ⟨⟨by simp, ?_, ?_⟩, by simp [NF.len]⟩
    · simp only [List.mem_singleton, forall_eq, size_exReq, ownI, size_name]
      omega
    · simp only [List.mem_singleton, forall_eq, size_unReq, ownJ]
      simp only [size, size_name]
      omega

theorem reqs_size [Inhabited V] (g : Fml τ V → Prop) :
    ∀ (c : Option (Fml τ V)) (χ : Fml τ V) (M : ℕ), χ.size ≤ M →
      (∀ α', c = some α' → α'.size ≤ M) →
        (reqs g c χ).SizeLe (8 * M + 24) ∧ (reqs g c χ).len ≤ 2 * χ.size
  | _, rel _ _, _, _, _ => ⟨by simp [reqs, NF.SizeLe, NF.empty], by simp [reqs, NF.len, NF.empty]⟩
  | _, eq _ _, _, _, _ => ⟨by simp [reqs, NF.SizeLe, NF.empty], by simp [reqs, NF.len, NF.empty]⟩
  | c, neg χ, M, hM, hc => by
    have := reqs_size g c χ M (by simp only [size] at hM; omega) hc
    simp only [reqs, size]
    exact ⟨this.1, by omega⟩
  | c, conj χ ψ, M, hM, hc => by
    have h1 := reqs_size g c χ M (by simp only [size] at hM; omega) hc
    have h2 := reqs_size g c ψ M (by simp only [size] at hM; omega) hc
    simp only [reqs]
    refine ⟨NF.sizeLe_app.2 ⟨h1.1, h2.1⟩, ?_⟩
    have := h1.2
    have := h2.2
    simp only [NF.len, NF.app, List.length_append, size] at *
    omega
  | c, ex ys (conj α ψ), M, hM, hc => by
    have hsz : (ex ys (conj α ψ)).size = ys.card + (α.size + ψ.size + 1) + 1 := rfl
    have ho := own_size g (c := c) hM hc
    have hr := reqs_size g (some α) ψ M (by omega) (fun α' h => by cases h; omega)
    simp only [reqs]
    refine ⟨NF.sizeLe_app.2 ⟨ho.1, hr.1⟩, ?_⟩
    have := ho.2
    have := hr.2
    simp only [NF.len, NF.app, List.length_append] at *
    omega
  | _, ex _ (rel _ _), _, _, _ =>
    ⟨by simp [reqs, NF.SizeLe, NF.empty], by simp [reqs, NF.len, NF.empty]⟩
  | _, ex _ (eq _ _), _, _, _ =>
    ⟨by simp [reqs, NF.SizeLe, NF.empty], by simp [reqs, NF.len, NF.empty]⟩
  | _, ex _ (neg _), _, _, _ =>
    ⟨by simp [reqs, NF.SizeLe, NF.empty], by simp [reqs, NF.len, NF.empty]⟩
  | _, ex _ (ex _ _), _, _, _ =>
    ⟨by simp [reqs, NF.SizeLe, NF.empty], by simp [reqs, NF.len, NF.empty]⟩

theorem conjuncts_length {σ : Vocab} (n : NF σ V) : n.conjuncts.length = n.len := by
  simp only [NF.conjuncts, NF.len, List.length_append, List.length_map]

theorem sum_map_le {α : Type*} (f : α → ℕ) (B : ℕ) :
    ∀ (l : List α), (∀ a ∈ l, f a ≤ B) → (l.map f).sum ≤ l.length * B
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a (List.mem_cons_self ..)
    have h2 := sum_map_le f B l fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem mem_conjuncts {σ : Vocab} {n : NF σ V} {ψ : Fml σ V} :
    ψ ∈ n.conjuncts ↔ (∃ t ∈ n.T, t.toFml = ψ) ∨ (∃ r ∈ n.I, r.toFml = ψ) ∨
      ∃ r ∈ n.J, r.toFml = ψ := by
  simp [NF.conjuncts, or_assoc]

/-- **FoSSaCS Lemma 6, the syntactic part (strengthened).** For every run, the conjunction of the
requirements is a UGF sentence in normal form with the strong variable conditions, of size at
most `75 (|φ| + 1)²`. -/
theorem nfOf_shape [Inhabited V] (hτ : ∀ R, 0 < τ.arity R) (g : Fml τ V → Prop) {φ : Fml τ V}
    (hu : φ.IsUGF) (hs : φ.IsSentence) :
    ∃ φ' : Fml (extV τ V) V, conjList (nfOf g φ).conjuncts = some φ' ∧ IsStrongNF φ' ∧
      (nfOf g φ).Strong ∧ φ'.size ≤ 75 * (φ.size + 1) ^ 2 := by
  have hgood := nfOf_good hτ g hu hs
  obtain ⟨φ', hφ'⟩ : ∃ φ', conjList (nfOf g φ).conjuncts = some φ' := by
    simp only [NF.conjuncts, nfOf, List.map_cons, List.cons_append]
    exact conjList_cons_isSome _ _
  have hconj : ∀ ψ ∈ (nfOf g φ).conjuncts, ψ.IsUGF ∧ ψ.IsSentence := by
    intro ψ hψ
    rcases mem_conjuncts.1 hψ with ⟨t, ht, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · exact (hgood.1 t ht).isUGF
    · exact (hgood.2.1 r hr).isUGF
    · exact (hgood.2.2 r hr).isUGF
  obtain ⟨hU, hS⟩ := conjList_isUGF hφ' hconj
  refine ⟨φ', hφ', ⟨hS, hU, nfOf g φ, hφ', by simp [nfOf], by simp [nfOf], by simp [nfOf],
    hgood.strong⟩, hgood.strong, ?_⟩
  -- size
  obtain ⟨⟨b1, b2, b3⟩, hlen⟩ := reqs_size g none φ φ.size le_rfl (fun _ h => by cases h)
  have hB : ∀ ψ ∈ (nfOf g φ).conjuncts, ψ.size + 1 ≤ 8 * φ.size + 25 := by
    intro ψ hψ
    rcases mem_conjuncts.1 hψ with ⟨t, ht, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · simp only [nfOf, List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp [size_tReq, padT, size]
      · have := b1 t ht
        omega
    · simp only [nfOf, List.mem_cons] at hr
      rcases hr with rfl | hr
      · simp [size_exReq, padI, size]
      · have := b2 r hr
        omega
    · simp only [nfOf, List.mem_cons] at hr
      rcases hr with rfl | hr
      · simp [size_unReq, padJ, size]
      · have := b3 r hr
        omega
  have hsum := size_conjList hφ'
  have hsum' : ((nfOf g φ).conjuncts.map fun ψ => ψ.size + 1).sum ≤
      (nfOf g φ).conjuncts.length * (8 * φ.size + 25) :=
    sum_map_le _ _ _ hB
  have hl : (nfOf g φ).conjuncts.length ≤ 2 * φ.size + 3 := by
    rw [conjuncts_length]
    have e : (nfOf g φ).len = (reqs g none φ).len + 3 := by
      simp only [NF.len, nfOf, List.length_cons]
      omega
    omega
  have h1 : φ'.size + 1 ≤ (2 * φ.size + 3) * (8 * φ.size + 25) :=
    hsum.trans (hsum'.trans (Nat.mul_le_mul_right _ hl))
  have h2 : (2 * φ.size + 3) * (8 * φ.size + 25) ≤ (3 * (φ.size + 1)) * (25 * (φ.size + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : (3 * (φ.size + 1)) * (25 * (φ.size + 1)) = 75 * (φ.size + 1) ^ 2 := by
    rw [Nat.mul_mul_mul_comm, ← Nat.pow_two]
  omega

end Translation

end UGF

end Dissertation
