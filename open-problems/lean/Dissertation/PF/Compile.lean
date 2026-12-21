import Dissertation.PF.Defs
import Dissertation.Games.Stages

/-!
# Positive fixed-point formulas in SCL

Every positive formula with nested least fixed points (`PF/Defs.lean`) without free relation
variables has an equivalent SCL formula of linear size: `holds_toSCL` and `len_toSCL`. This is the
direction `LFP₁ ≤ SCL` of Theorem 4.21 (dissertation pp. 99–101), for the larger logic used in
manuscript 012.

The translation follows the dissertation's proof. A fixed point `[LFP_{X,x̄} φ](ū)` becomes
`[x̄' := ū] L φ*`, where `L` is a fresh label and every `X(ȳ)` in `φ` becomes `[x̄' := ȳ] C_L`; "no
variable is re-quantified". Here the renaming is built in: the bound variables of the input are
renamed to fresh variables `b, b + 1, …` according to their depth, and `[x̄ := ȳ]` is the gadget
`∃x₁(x₁ = y₁ ∧ ∃x₂(x₂ = y₂ ∧ ⋯))` (`assign`). A claim `C_L` jumps back to its label with the
parameters of the fixed point unchanged, because only deeper fresh variables were quantified in
between (`Agree` in `SCL/Game.lean`).

Correctness has two halves, proved by induction on the formula at its occurrence in the whole
translation (`Inv`):
* `compile_complete`: if the formula is true, the position is in the Verifier's attractor. At a
  fixed point, the tuples whose label position is winning form a relation closed under the
  operator, so they contain the least fixed point.
* `compile_sound`: if the position is in stage `α` of the attractor, the formula is true. At a fixed
  point this is an induction on the stage of the label position.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

open SCL SCL.Formula

namespace PF

variable {τ : Vocab}

/-! ### Gadgets -/

/-- `∃x₁(x₁ = y₁ ∧ ∃x₂(x₂ = y₂ ∧ ⋯ θ))`: the Verifier has to assign `x̄ := ȳ` before `θ`. -/
def assign : List ℕ → List ℕ → SCL.Formula τ ℕ → SCL.Formula τ ℕ
  | x :: xs, y :: ys, θ => .ex x (.conj (.eq x y) (assign xs ys θ))
  | _, _, θ => θ

/-- The path from `assign xs ys θ` down to `θ`, for `|xs| = |ys| = n`. -/
def apath : ℕ → List Bool
  | 0 => []
  | n + 1 => false :: true :: apath n

/-- The variables `b + d, …, b + d + n - 1`. -/
def fresh (b d n : ℕ) : List ℕ := (List.range n).map (b + d + ·)

/-- `∀v (v = v)`. -/
def trueF (v : ℕ) : SCL.Formula τ ℕ := .all v (.eq v v)

/-! ### The translation -/

/-- The translation. `b` exceeds the free variables of the input; `σ` renames the variables of
`φ`; `κ X = (L, x̄')` gives the label of the fixed point that binds `X` and the variables that carry
its arguments; `d` is the depth: the next fresh variable is `b + d`, and labels introduced inside
have names `≥ d`. -/
def compile (b : ℕ) : Fml τ → (ℕ → ℕ) → (ℕ → ℕ × List ℕ) → ℕ → SCL.Formula τ ℕ
  | .lit pos R ys, σ, _, _ => if pos then .rel R (σ ∘ ys) else .neg (.rel R (σ ∘ ys))
  | .eq pos x y, σ, _, _ => if pos then .eq (σ x) (σ y) else .neg (.eq (σ x) (σ y))
  | .tt, _, _, d => trueF (b + d)
  | .ff, _, _, d => .neg (trueF (b + d))
  | .and φ ψ, σ, κ, d => .conj (compile b φ σ κ d) (compile b ψ σ κ d)
  | .or φ ψ, σ, κ, d => .disj (compile b φ σ κ d) (compile b ψ σ κ d)
  | .ex x φ, σ, κ, d => .ex (b + d) (compile b φ (Function.update σ x (b + d)) κ (d + 1))
  | .all x φ, σ, κ, d => .all (b + d) (compile b φ (Function.update σ x (b + d)) κ (d + 1))
  | .rvar X ys, σ, κ, d =>
    assign (fresh b d ys.length) (ys.map σ)
      (assign (κ X).2 (fresh b d ys.length) (.claim (κ X).1))
  | .lfp X xs φ us, σ, κ, d =>
    assign (fresh b d xs.length) (us.map σ)
      (.label d (compile b φ (updL σ xs (fresh b d xs.length))
        (Function.update κ X (d, fresh b d xs.length)) (d + xs.length + 1)))

/-- The variables occurring in a formula. -/
def Fml.vars : Fml τ → List ℕ
  | .lit _ _ ys => List.ofFn ys
  | .eq _ x y => [x, y]
  | .tt => []
  | .ff => []
  | .and φ ψ => φ.vars ++ ψ.vars
  | .or φ ψ => φ.vars ++ ψ.vars
  | .ex x φ => x :: φ.vars
  | .all x φ => x :: φ.vars
  | .rvar _ ys => ys
  | .lfp _ xs φ us => xs ++ φ.vars ++ us

/-- **The SCL formula of a positive formula.** -/
def Fml.toSCL (φ : Fml τ) : SCL.Formula τ ℕ :=
  compile (φ.vars.sum + 1) φ id (fun _ => (0, [])) 0

/-! ### Fresh variables and assignments -/

@[simp] theorem length_fresh (b d n : ℕ) : (fresh b d n).length = n := by simp [fresh]

theorem mem_fresh {b d n v : ℕ} : v ∈ fresh b d n ↔ b + d ≤ v ∧ v < b + d + n := by
  simp only [fresh, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨v - (b + d), by omega, by omega⟩

theorem nodup_fresh (b d n : ℕ) : (fresh b d n).Nodup :=
  List.Nodup.map (fun i j h => by simpa using h) List.nodup_range

theorem updL_agree {B : Type*} {N : ℕ} : ∀ (s s' : ℕ → B) (xs : List ℕ) (t : List B),
    (∀ v < N, s v = s' v) → ∀ v < N, updL s xs t v = updL s' xs t v
  | s, s', [], t, h => by simpa using h
  | _, _, _ :: _, [], h => h
  | s, s', x :: xs, a :: as, h => by
    simp only [updL_cons_cons]
    refine updL_agree _ _ xs as fun v hv => ?_
    by_cases hvx : v = x
    · subst hvx
      simp
    · simp only [Function.update_of_ne hvx]
      exact h v hv

theorem updL_mem {B : Type*} (s : ℕ → B) {xs : List ℕ} {t : List B} (hl : t.length = xs.length)
    {v : ℕ} (hv : v ∈ xs) (hnd : xs.Nodup) : updL s xs t v ∈ t := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  rw [updL_getElem s hnd hl i hi]
  exact List.getElem_mem _

/-- Renaming and then assigning is assigning to the renamed variables. -/
theorem updL_comp_updL {B : Type*} (s : ℕ → B) (σ : ℕ → ℕ) {xs ys : List ℕ} (t : List B)
    (hxs : xs.Nodup) (hys : ys.Nodup) (hl : ys.length = xs.length) (ht : t.length = xs.length)
    {v : ℕ} (hv : v ∉ xs → σ v ∉ ys) :
    updL s ys t (updL σ xs ys v) = updL (s ∘ σ) xs t v := by
  by_cases hvx : v ∈ xs
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvx
    rw [updL_getElem σ hxs hl i hi, updL_getElem s hys (ht.trans hl.symm) i (by omega),
      updL_getElem (s ∘ σ) hxs ht i hi]
  · rw [updL_of_not_mem σ xs ys hvx, updL_of_not_mem s ys t (hv hvx),
      updL_of_not_mem (s ∘ σ) xs t hvx]
    rfl

/-! ### The assignment gadget: syntax -/

theorem subAt_assign : ∀ (xs ys : List ℕ) (θ : SCL.Formula τ ℕ), xs.length = ys.length →
    (assign xs ys θ).subAt (apath xs.length) = some θ
  | [], _, _, _ => rfl
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, θ, h => by
    simp only [assign, List.length_cons, apath]
    exact subAt_assign xs ys θ (by simpa using h)

theorem subAt_assign_append {Φ θ : SCL.Formula τ ℕ} {p : List Bool} {xs ys : List ℕ}
    (hp : Φ.subAt p = some (assign xs ys θ)) (h : xs.length = ys.length) :
    Φ.subAt (p ++ apath xs.length) = some θ := by
  rw [subAt_append, hp]
  exact subAt_assign xs ys θ h

/-- One step down from a node that is not a label `L`: the reference formula is unchanged. -/
theorem ref_snoc_of_not_label {V : Type} {θ χ : SCL.Formula τ V} {p : List Bool} {L : ℕ}
    (hp : θ.subAt p = some χ) (hχ : χ.isLabelOf L = false) (c : Bool) :
    ref θ L (p ++ [c]) = ref θ L p := by
  unfold ref
  rw [List.length_append, List.length_singleton, List.range_succ, List.reverse_append,
    List.map_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append]
  have h0 : (p ++ [c]).take p.length = p := by simp
  rw [h0, List.find?_cons_of_neg (by simp [hp, hχ])]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  simp only [List.mem_reverse, List.mem_range] at hk
  simp [List.take_append_of_le_length hk.le]

/-- One step down from a label `L`: the reference formula is that label. -/
theorem ref_snoc_of_label {V : Type} {θ χ : SCL.Formula τ V} {q : List Bool} {L : ℕ}
    (hq : θ.subAt q = some (label L χ)) (c : Bool) : ref θ L (q ++ [c]) = some q := by
  unfold ref
  rw [List.length_append, List.length_singleton, List.range_succ, List.reverse_append,
    List.map_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append]
  have h0 : (q ++ [c]).take q.length = q := by simp
  rw [h0, List.find?_cons_of_pos (by simp [hq, isLabelOf])]

theorem ref_assign {Φ : SCL.Formula τ ℕ} {L : ℕ} :
    ∀ (xs ys : List ℕ) (θ : SCL.Formula τ ℕ) (p : List Bool), Φ.subAt p = some (assign xs ys θ) →
      xs.length = ys.length → ref Φ L (p ++ apath xs.length) = ref Φ L p
  | [], _, _, p, _, _ => by simp [apath]
  | _ :: _, [], _, _, _, h => by simp at h
  | x :: xs, y :: ys, θ, p, hp, h => by
    have hp' : Φ.subAt p = some (.ex x (.conj (.eq x y) (assign xs ys θ))) := hp
    have h1 : Φ.subAt (p ++ [false]) = some (.conj (.eq x y) (assign xs ys θ)) := by
      rw [subAt_snoc_of_eq hp']
      rfl
    have h3 : Φ.subAt (p ++ [false] ++ [true]) = some (assign xs ys θ) := by
      rw [subAt_snoc_of_eq h1]
      rfl
    have := ref_assign (L := L) xs ys θ _ h3 (by simpa using h)
    rw [show p ++ apath (x :: xs).length = p ++ [false] ++ [true] ++ apath xs.length by
      simp [apath], this, ref_snoc_of_not_label h1 rfl, ref_snoc_of_not_label hp' rfl]

theorem boundAlong_assign {Φ : SCL.Formula τ ℕ} :
    ∀ (xs ys : List ℕ) (θ : SCL.Formula τ ℕ) (p : List Bool), Φ.subAt p = some (assign xs ys θ) →
      xs.length = ys.length → boundAlong Φ (p ++ apath xs.length) ⊆ boundAlong Φ p ∪ {v | v ∈ xs}
  | [], _, _, p, _, _ => by simp [apath]
  | _ :: _, [], _, _, _, h => by simp at h
  | x :: xs, y :: ys, θ, p, hp, h => by
    have hp' : Φ.subAt p = some (.ex x (.conj (.eq x y) (assign xs ys θ))) := hp
    have h1 : Φ.subAt (p ++ [false]) = some (.conj (.eq x y) (assign xs ys θ)) := by
      rw [subAt_snoc_of_eq hp']
      rfl
    have h3 : Φ.subAt (p ++ [false] ++ [true]) = some (assign xs ys θ) := by
      rw [subAt_snoc_of_eq h1]
      rfl
    rw [show p ++ apath (x :: xs).length = p ++ [false] ++ [true] ++ apath xs.length by
      simp [apath]]
    intro v hv
    rcases boundAlong_assign xs ys θ _ h3 (by simpa using h) hv with hv | hv
    · rcases boundAlong_snoc_of_not_quant true hv with hv | ⟨χ, hχ⟩
      · rcases boundAlong_snoc_of_not_quant false hv with hv | ⟨χ, hχ⟩
        · exact Or.inl hv
        · rw [hp'] at hχ
          simp only [Option.some.injEq, Formula.ex.injEq, reduceCtorEq, or_false] at hχ
          exact Or.inr (by simp [hχ.1])
      · rw [h1] at hχ
        simp at hχ
    · exact Or.inr (List.mem_cons_of_mem _ hv)

theorem freeVars_assign : ∀ (xs ys : List ℕ) (θ : SCL.Formula τ ℕ),
    (assign xs ys θ).freeVars ⊆ {v | v ∈ ys} ∪ θ.freeVars
  | [], _, _ => fun v hv => Or.inr hv
  | _ :: _, [], _ => fun v hv => Or.inr hv
  | x :: xs, y :: ys, θ => by
    intro v hv
    simp only [assign, freeVars, Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv
    obtain ⟨(hv | hv) | hv, hvx⟩ := hv
    · exact absurd hv hvx
    · exact Or.inl (by simp [hv])
    · rcases freeVars_assign xs ys θ hv with hv | hv
      · exact Or.inl (List.mem_cons_of_mem _ hv)
      · exact Or.inr hv

theorem freeVars_assign_of_length : ∀ (xs ys : List ℕ) (θ : SCL.Formula τ ℕ),
    xs.length = ys.length → (assign xs ys θ).freeVars ⊆ {v | v ∈ ys} ∪ (θ.freeVars \ {v | v ∈ xs})
  | [], _, _, _ => fun v hv => Or.inr ⟨hv, by simp⟩
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, θ, h => by
    intro v hv
    simp only [assign, freeVars, Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv
    obtain ⟨(hv | hv) | hv, hvx⟩ := hv
    · exact absurd hv hvx
    · exact Or.inl (by simp [hv])
    · rcases freeVars_assign_of_length xs ys θ (by simpa using h) hv with hv | ⟨hv, hv'⟩
      · exact Or.inl (List.mem_cons_of_mem _ hv)
      · refine Or.inr ⟨hv, ?_⟩
        simp only [Set.mem_ofPred_eq, List.mem_cons, not_or]
        exact ⟨hvx, hv'⟩

/-! ### Games: stages, agreement, the assignment gadget -/

section Game

variable {A : Type u} (I : τ.Interp A)

theorem stage_step {θ : SCL.Formula τ ℕ} {c : Pos ℕ A} {α : Ordinal.{u}}
    (h : c ∈ (arena I θ).stage .ver α) :
    ∃ β < α, (owner I θ c = .ver ∧ ∃ e, Move θ c e ∧ e ∈ (arena I θ).stage .ver β) ∨
      (owner I θ c ≠ .ver ∧ ∀ e, Move θ c e → e ∈ (arena I θ).stage .ver β) :=
  (arena I θ).mem_stage.1 h

theorem stage_ex {θ χ : SCL.Formula τ ℕ} {p : List Bool} {x : ℕ} (hp : θ.subAt p = some (.ex x χ))
    {s : ℕ → A} {α : Ordinal.{u}} (h : (⟨p, s, true⟩ : Pos ℕ A) ∈ (arena I θ).stage .ver α) :
    ∃ β < α, ∃ a, (⟨p ++ [false], Function.update s x a, true⟩ : Pos ℕ A) ∈
      (arena I θ).stage .ver β := by
  obtain ⟨β, hβ, (⟨_, e, hmv, he⟩ | ⟨ho, _⟩)⟩ := stage_step I h
  · simp only [Move, hp] at hmv
    obtain ⟨a, rfl⟩ := hmv
    exact ⟨β, hβ, a, he⟩
  · exact absurd (by simp [owner, hp]) ho

theorem stage_all {θ χ : SCL.Formula τ ℕ} {p : List Bool} {x : ℕ}
    (hp : θ.subAt p = some (.all x χ))
    {s : ℕ → A} {α : Ordinal.{u}} (h : (⟨p, s, true⟩ : Pos ℕ A) ∈ (arena I θ).stage .ver α) :
    ∃ β < α, ∀ a, (⟨p ++ [false], Function.update s x a, true⟩ : Pos ℕ A) ∈
      (arena I θ).stage .ver β := by
  obtain ⟨β, hβ, (⟨ho, _⟩ | ⟨_, hall⟩)⟩ := stage_step I h
  · exact absurd ho (by simp [owner, hp])
  · exact ⟨β, hβ, fun a => hall _ (by simp only [Move, hp]; exact ⟨a, rfl⟩)⟩

theorem stage_conj {θ χ₁ χ₂ : SCL.Formula τ ℕ} {p : List Bool}
    (hp : θ.subAt p = some (.conj χ₁ χ₂))
    {s : ℕ → A} {α : Ordinal.{u}} (h : (⟨p, s, true⟩ : Pos ℕ A) ∈ (arena I θ).stage .ver α) :
    ∃ β < α, ∀ c, (⟨p ++ [c], s, true⟩ : Pos ℕ A) ∈ (arena I θ).stage .ver β := by
  obtain ⟨β, hβ, (⟨ho, _⟩ | ⟨_, hall⟩)⟩ := stage_step I h
  · exact absurd ho (by simp [owner, hp])
  · exact ⟨β, hβ, fun c => hall _ (by simp only [Move, hp]; exact ⟨c, rfl⟩)⟩

theorem stage_disj {θ χ₁ χ₂ : SCL.Formula τ ℕ} {p : List Bool}
    (hp : θ.subAt p = some (.disj χ₁ χ₂))
    {s : ℕ → A} {α : Ordinal.{u}} (h : (⟨p, s, true⟩ : Pos ℕ A) ∈ (arena I θ).stage .ver α) :
    ∃ β < α, ∃ c, (⟨p ++ [c], s, true⟩ : Pos ℕ A) ∈ (arena I θ).stage .ver β := by
  obtain ⟨β, hβ, (⟨_, e, hmv, he⟩ | ⟨ho, _⟩)⟩ := stage_step I h
  · simp only [Move, hp] at hmv
    obtain ⟨c, rfl⟩ := hmv
    exact ⟨β, hβ, c, he⟩
  · exact absurd (by simp [owner, hp]) ho

theorem stage_unique {θ : SCL.Formula τ ℕ} {c c' : Pos ℕ A} (hmv : ∀ e, Move θ c e ↔ e = c')
    {α : Ordinal.{u}} (h : c ∈ (arena I θ).stage .ver α) :
    ∃ β < α, c' ∈ (arena I θ).stage .ver β := by
  obtain ⟨β, hβ, (⟨_, e, he, hm⟩ | ⟨_, hall⟩)⟩ := stage_step I h
  · exact ⟨β, hβ, (hmv e).1 he ▸ hm⟩
  · exact ⟨β, hβ, hall c' ((hmv c').2 rfl)⟩

theorem agree_of_lt {Φ : SCL.Formula τ ℕ} {q : List Bool} {N : ℕ} {s s' : ℕ → A} (pol : Bool)
    (hq : ∀ v ∈ boundAlong Φ q, v < N) (hΦ : ∀ v ∈ Φ.freeVars, v < N)
    (h : ∀ v < N, s v = s' v) : Agree Φ (⟨q, s, pol⟩ : Pos ℕ A) ⟨q, s', pol⟩ := by
  refine ⟨rfl, rfl, fun v hv => h v ?_⟩
  rcases hv with hv | hv
  · exact hq v hv
  · exact hΦ v hv

theorem mem_attr_of_agree {Φ : SCL.Formula τ ℕ} {c c' : Pos ℕ A} (h : Agree Φ c c') :
    c ∈ (arena I Φ).attr .ver → c' ∈ (arena I Φ).attr .ver :=
  Arena.attr_transfer (G := arena I Φ) (H := arena I Φ) (Z := Agree Φ)
    (fun _ _ hZ => agree_owner hZ) (fun _ _ hZ _ hmv => agree_forth hZ hmv)
    (fun _ _ hZ _ hmv => by
      obtain ⟨c'', hmv', hZ'⟩ := agree_forth (agree_symm hZ) hmv
      exact ⟨c'', hmv', agree_symm hZ'⟩) c c' h

theorem mem_stage_of_agree {Φ : SCL.Formula τ ℕ} {c c' : Pos ℕ A} (h : Agree Φ c c')
    (α : Ordinal.{u}) :
    c ∈ (arena I Φ).stage .ver α → c' ∈ (arena I Φ).stage .ver α :=
  Arena.stage_transfer (G := arena I Φ) (H := arena I Φ) (Z := Agree Φ)
    (fun _ _ hZ => agree_owner hZ) (fun _ _ hZ _ hmv => agree_forth hZ hmv)
    (fun _ _ hZ _ hmv => by
      obtain ⟨c'', hmv', hZ'⟩ := agree_forth (agree_symm hZ) hmv
      exact ⟨c'', hmv', agree_symm hZ'⟩) α c c' h

variable {Φ : SCL.Formula τ ℕ}

/-- In the gadget, the Verifier wins by assigning `x̄ := ȳ`. -/
theorem assign_attr : ∀ (xs ys : List ℕ) (θ : SCL.Formula τ ℕ) (p : List Bool) (s : ℕ → A),
    Φ.subAt p = some (assign xs ys θ) → xs.length = ys.length → (∀ x ∈ xs, x ∉ ys) →
    (⟨p ++ apath xs.length, updL s xs (ys.map s), true⟩ : Pos ℕ A) ∈ (arena I Φ).attr .ver →
    (⟨p, s, true⟩ : Pos ℕ A) ∈ (arena I Φ).attr .ver
  | [], _, _, p, s, _, _, _, h => by simpa [apath] using h
  | _ :: _, [], _, _, _, _, hl, _, _ => by simp at hl
  | x :: xs, y :: ys, θ, p, s, hp, hl, hd, h => by
    have hp' : Φ.subAt p = some (.ex x (.conj (.eq x y) (assign xs ys θ))) := hp
    have h1 : Φ.subAt (p ++ [false]) = some (.conj (.eq x y) (assign xs ys θ)) := by
      rw [subAt_snoc_of_eq hp']
      rfl
    have h2 : Φ.subAt (p ++ [false] ++ [false]) = some (.eq x y) := by
      rw [subAt_snoc_of_eq h1]
      rfl
    have h3 : Φ.subAt (p ++ [false] ++ [true]) = some (assign xs ys θ) := by
      rw [subAt_snoc_of_eq h1]
      rfl
    have hxy : y ≠ x := fun e => hd x List.mem_cons_self (e ▸ List.mem_cons_self)
    have hys : ∀ y' ∈ ys, y' ≠ x := fun y' hy' e =>
      hd x List.mem_cons_self (e ▸ List.mem_cons_of_mem _ hy')
    refine (mem_attr_ex I hp' s .ver).2 (Or.inl ⟨rfl, s y, ?_⟩)
    refine (mem_attr_conj I h1 _ .ver).2 (Or.inr ⟨by decide, fun c => ?_⟩)
    cases c
    · refine (mem_attr_iff_sat I Φ _ _ h2 trivial _ true).2 ?_
      simp [Formula.Sat, Function.update_of_ne hxy]
    · refine assign_attr xs ys θ _ _ h3 (by simpa using hl)
        (fun x' hx' hy' => hd x' (List.mem_cons_of_mem _ hx') (List.mem_cons_of_mem _ hy')) ?_
      have hmap : ys.map (Function.update s x (s y)) = ys.map s :=
        List.map_congr_left fun y' hy' => Function.update_of_ne (hys y' hy') _ _
      rw [hmap]
      simpa [apath, List.append_assoc] using h

/-- From a stage of the gadget, the position after the assignment `x̄ := ȳ` is in a stage that
is not later. -/
theorem assign_stage : ∀ (xs ys : List ℕ) (θ : SCL.Formula τ ℕ) (p : List Bool) (s : ℕ → A)
    (α : Ordinal.{u}), Φ.subAt p = some (assign xs ys θ) → xs.length = ys.length →
    (∀ x ∈ xs, x ∉ ys) → (⟨p, s, true⟩ : Pos ℕ A) ∈ (arena I Φ).stage .ver α →
    ∃ β ≤ α, (⟨p ++ apath xs.length, updL s xs (ys.map s), true⟩ : Pos ℕ A) ∈
      (arena I Φ).stage .ver β
  | [], _, _, p, s, α, _, _, _, h => ⟨α, le_rfl, by simpa [apath] using h⟩
  | _ :: _, [], _, _, _, _, _, hl, _, _ => by simp at hl
  | x :: xs, y :: ys, θ, p, s, α, hp, hl, hd, h => by
    have hp' : Φ.subAt p = some (.ex x (.conj (.eq x y) (assign xs ys θ))) := hp
    have h1 : Φ.subAt (p ++ [false]) = some (.conj (.eq x y) (assign xs ys θ)) := by
      rw [subAt_snoc_of_eq hp']
      rfl
    have h2 : Φ.subAt (p ++ [false] ++ [false]) = some (.eq x y) := by
      rw [subAt_snoc_of_eq h1]
      rfl
    have h3 : Φ.subAt (p ++ [false] ++ [true]) = some (assign xs ys θ) := by
      rw [subAt_snoc_of_eq h1]
      rfl
    have hxy : y ≠ x := fun e => hd x List.mem_cons_self (e ▸ List.mem_cons_self)
    have hys : ∀ y' ∈ ys, y' ≠ x := fun y' hy' e =>
      hd x List.mem_cons_self (e ▸ List.mem_cons_of_mem _ hy')
    obtain ⟨β₁, hβ₁, a, hmem⟩ := stage_ex I hp' h
    obtain ⟨β₂, hβ₂, hall⟩ := stage_conj I h1 hmem
    have heq := (mem_attr_iff_sat I Φ _ _ h2 trivial _ true).1
      ((arena I Φ).stage_subset_attr .ver β₂ (hall false))
    have ha : a = s y := by
      simpa [Formula.Sat, Function.update_of_ne hxy] using heq
    subst ha
    obtain ⟨β₃, hβ₃, hmem₃⟩ := assign_stage xs ys θ _ _ β₂ h3 (by simpa using hl)
      (fun x' hx' hy' => hd x' (List.mem_cons_of_mem _ hx') (List.mem_cons_of_mem _ hy'))
      (hall true)
    have hmap : ys.map (Function.update s x (s y)) = ys.map s :=
      List.map_congr_left fun y' hy' => Function.update_of_ne (hys y' hy') _ _
    rw [hmap] at hmem₃
    exact ⟨β₃, hβ₃.trans (hβ₂.trans hβ₁).le, by simpa [apath, List.append_assoc] using hmem₃⟩

end Game

/-! ### The invariant -/

/-- The invariant of the correctness proof: `compile b φ σ κ d` occurs at `p` in `Φ`; the free
variables of `Φ` are below `b`; the variables bound above `p`, the renamed free variables of `φ` and
the argument variables of the free relation variables of `φ` are below `b + d`; for a free relation
variable `X` of `φ`, `κ X = (L, x̄')` has the arity of `X`, the reference formula of a claim `C_L`
at `p` is the label at `Q X`, and `L < d`. -/
structure Inv (b : ℕ) (Φ : SCL.Formula τ ℕ) (Γ : ℕ → Option ℕ) (φ : Fml τ) (σ : ℕ → ℕ)
    (κ : ℕ → ℕ × List ℕ) (Q : ℕ → List Bool) (d : ℕ) (p : List Bool) : Prop where
  sub : Φ.subAt p = some (compile b φ σ κ d)
  wf : φ.WF Γ
  fvΦ : ∀ v ∈ Φ.freeVars, v < b
  bound : ∀ v ∈ boundAlong Φ p, v < b + d
  fv : ∀ v ∈ φ.fv, σ v < b + d
  ar : ∀ X ∈ φ.frv, Γ X = some (κ X).2.length
  hRef : ∀ X ∈ φ.frv, ref Φ (κ X).1 p = some (Q X)
  lab : ∀ X ∈ φ.frv, (κ X).1 < d
  lt : ∀ X ∈ φ.frv, ∀ v ∈ (κ X).2, v < b + d

section Inv

variable {b : ℕ} {Φ : SCL.Formula τ ℕ} {Γ : ℕ → Option ℕ} {σ : ℕ → ℕ} {κ : ℕ → ℕ × List ℕ}
  {Q : ℕ → List Bool} {d : ℕ} {p : List Bool}

theorem Inv.fvΦ' {φ : Fml τ} (h : Inv b Φ Γ φ σ κ Q d p) : ∀ v ∈ Φ.freeVars, v < b + d :=
  fun v hv => by have := h.fvΦ v hv; omega

theorem Inv.boundQ {φ : Fml τ} (h : Inv b Φ Γ φ σ κ Q d p) :
    ∀ X ∈ φ.frv, ∀ v ∈ boundAlong Φ (Q X), v < b + d :=
  fun X hX v hv => h.bound v (boundAlong_mono (ref_spec (h.hRef X hX)).1 hv)

/-- Descent to a child of a binary connective. -/
theorem Inv.child {φ₀ φ : Fml τ} {c : Bool} (h : Inv b Φ Γ φ₀ σ κ Q d p)
    (hc : (compile b φ₀ σ κ d).child c = some (compile b φ σ κ d))
    (hq : ∀ x χ, compile b φ₀ σ κ d ≠ .ex x χ ∧ compile b φ₀ σ κ d ≠ .all x χ)
    (hl : ∀ L, (compile b φ₀ σ κ d).isLabelOf L = false)
    (hwf : φ.WF Γ) (hfv : φ.fv ⊆ φ₀.fv) (hfrv : φ.frv ⊆ φ₀.frv) :
    Inv b Φ Γ φ σ κ Q d (p ++ [c]) where
  sub := by rw [subAt_snoc_of_eq h.sub]; exact hc
  wf := hwf
  fvΦ := h.fvΦ
  bound v hv := by
    rcases boundAlong_snoc_of_not_quant c hv with hv | ⟨χ, hχ⟩
    · exact h.bound v hv
    · rw [h.sub] at hχ
      rcases hχ with hχ | hχ
      · exact absurd (Option.some.inj hχ) (hq v χ).1
      · exact absurd (Option.some.inj hχ) (hq v χ).2
  fv v hv := h.fv v (hfv hv)
  ar X hX := h.ar X (hfrv hX)
  hRef X hX := by rw [ref_snoc_of_not_label h.sub (hl _)]; exact h.hRef X (hfrv hX)
  lab X hX := h.lab X (hfrv hX)
  lt X hX := h.lt X (hfrv hX)

theorem Inv.quant {x : ℕ} {φ : Fml τ} {φ₀ : Fml τ} (h : Inv b Φ Γ φ₀ σ κ Q d p)
    (hsub : Φ.subAt p = some (.ex (b + d) (compile b φ (Function.update σ x (b + d)) κ (d + 1))) ∨
      Φ.subAt p = some (.all (b + d) (compile b φ (Function.update σ x (b + d)) κ (d + 1))))
    (hwf : φ.WF Γ) (hfv : φ.fv \ {x} ⊆ φ₀.fv) (hfrv : φ.frv ⊆ φ₀.frv) :
    Inv b Φ Γ φ (Function.update σ x (b + d)) κ Q (d + 1) (p ++ [false]) where
  sub := by rcases hsub with hsub | hsub <;> rw [subAt_snoc_of_eq hsub] <;> rfl
  wf := hwf
  fvΦ := h.fvΦ
  bound v hv := by
    rcases boundAlong_snoc_of_not_quant false hv with hv | ⟨χ, hχ⟩
    · have := h.bound v hv
      omega
    · rcases hsub with hsub | hsub <;> rw [hsub] at hχ <;> simp at hχ <;> omega
  fv v hv := by
    by_cases hvx : v = x
    · subst hvx
      simp
    · rw [Function.update_of_ne hvx]
      have := h.fv v (hfv ⟨hv, hvx⟩)
      omega
  ar X hX := h.ar X (hfrv hX)
  hRef X hX := by
    have hl : ∀ L, ∀ χ : SCL.Formula τ ℕ, ∀ y, (Formula.ex y χ).isLabelOf L = false ∧
        (Formula.all y χ).isLabelOf L = false := fun _ _ _ => ⟨rfl, rfl⟩
    rcases hsub with hsub | hsub
    · rw [ref_snoc_of_not_label hsub (hl _ _ _).1]
      exact h.hRef X (hfrv hX)
    · rw [ref_snoc_of_not_label hsub (hl _ _ _).2]
      exact h.hRef X (hfrv hX)
  lab X hX := by have := h.lab X (hfrv hX); omega
  lt X hX v hv := by have := h.lt X (hfrv hX) v hv; omega

theorem Inv.lfp {X : ℕ} {xs us : List ℕ} {φ : Fml τ} (h : Inv b Φ Γ (.lfp X xs φ us) σ κ Q d p) :
    Inv b Φ (Function.update Γ X (some xs.length)) φ (updL σ xs (fresh b d xs.length))
      (Function.update κ X (d, fresh b d xs.length)) (Function.update Q X (p ++ apath xs.length))
      (d + xs.length + 1) (p ++ apath xs.length ++ [false]) := by
  obtain ⟨hnd, hlen, hwf⟩ := h.wf
  have hsub : Φ.subAt p = some (assign (fresh b d xs.length) (us.map σ)
      (.label d (compile b φ (updL σ xs (fresh b d xs.length))
        (Function.update κ X (d, fresh b d xs.length)) (d + xs.length + 1)))) := h.sub
  have hlen' : (fresh b d xs.length).length = (us.map σ).length := by simp [hlen]
  have hlab := subAt_assign_append hsub hlen'
  rw [length_fresh] at hlab
  have hl : ∀ Y ∈ φ.frv, Y ≠ X → (κ Y).1 < d := fun Y hY hYX => h.lab Y ⟨hY, hYX⟩
  exact {
    sub := by rw [subAt_snoc_of_eq hlab]; rfl
    wf := hwf
    fvΦ := h.fvΦ
    bound := fun v hv => by
      rcases boundAlong_snoc_of_not_quant false hv with hv | ⟨χ, hχ⟩
      · have := boundAlong_assign _ _ _ _ hsub hlen'
        rw [length_fresh] at this
        rcases this hv with hv | hv
        · have := h.bound v hv
          omega
        · have := (mem_fresh.1 hv).2
          omega
      · rw [hlab] at hχ
        simp at hχ
    fv := fun v hv => by
      by_cases hvx : v ∈ xs
      · have := (mem_fresh.1 (updL_mem σ (t := fresh b d xs.length) (by simp) hvx hnd)).2
        omega
      · rw [updL_of_not_mem σ xs _ hvx]
        have := h.fv v (Or.inl ⟨hv, hvx⟩)
        omega
    ar := fun Y hY => by
      by_cases hYX : Y = X
      · subst hYX
        simp
      · rw [Function.update_of_ne hYX, Function.update_of_ne hYX]
        exact h.ar Y ⟨hY, hYX⟩
    hRef := fun Y hY => by
      by_cases hYX : Y = X
      · subst hYX
        simp only [Function.update_self]
        exact ref_snoc_of_label hlab false
      · simp only [Function.update_of_ne hYX]
        rw [ref_snoc_of_not_label hlab (by simp [isLabelOf]; have := hl Y hY hYX; omega),
          ← length_fresh b d xs.length, ref_assign _ _ _ _ hsub hlen']
        exact h.hRef Y ⟨hY, hYX⟩
    lab := fun Y hY => by
      by_cases hYX : Y = X
      · subst hYX
        simp
      · simp only [Function.update_of_ne hYX]
        have := hl Y hY hYX
        omega
    lt := fun Y hY v hv => by
      by_cases hYX : Y = X
      · subst hYX
        simp only [Function.update_self] at hv
        have := (mem_fresh.1 hv).2
        omega
      · simp only [Function.update_of_ne hYX] at hv
        have := h.lt Y ⟨hY, hYX⟩ v hv
        omega }

end Inv

/-! ### Correctness -/

section Correct

variable {A : Type u} (I : τ.Interp A) {b : ℕ} {Φ : SCL.Formula τ ℕ}

/-- The valuation `ρ` is below what the game gives to the free relation variables. -/
def HypA (φ : Fml τ) (κ : ℕ → ℕ × List ℕ) (Q : ℕ → List Bool) (ρ : ℕ → List A → Prop)
    (s : ℕ → A) : Prop :=
  ∀ X ∈ φ.frv, ∀ t : List A, t.length = (κ X).2.length → ρ X t →
    (⟨Q X, updL s (κ X).2 t, true⟩ : Pos ℕ A) ∈ (arena I Φ).attr .ver

/-- The valuation `ρ` is above what stages below `α` give to the free relation variables. -/
def HypS (φ : Fml τ) (κ : ℕ → ℕ × List ℕ) (Q : ℕ → List Bool) (α : Ordinal.{u})
    (ρ : ℕ → List A → Prop) (s : ℕ → A) : Prop :=
  ∀ X ∈ φ.frv, ∀ t : List A, t.length = (κ X).2.length → ∀ β < α,
    (⟨Q X, updL s (κ X).2 t, true⟩ : Pos ℕ A) ∈ (arena I Φ).stage .ver β → ρ X t

variable {I}

theorem HypA.congr {φ : Fml τ} {κ : ℕ → ℕ × List ℕ} {Q : ℕ → List Bool} {ρ : ℕ → List A → Prop}
    {s s' : ℕ → A} {N : ℕ} (hQ : ∀ X ∈ φ.frv, ∀ v ∈ boundAlong Φ (Q X), v < N)
    (hΦ : ∀ v ∈ Φ.freeVars, v < N) (hs : ∀ v < N, s v = s' v)
    (hA : HypA I (Φ := Φ) φ κ Q ρ s) : HypA I (Φ := Φ) φ κ Q ρ s' :=
  fun X hX t ht hρ => mem_attr_of_agree I
    (agree_of_lt true (hQ X hX) hΦ (updL_agree s s' (κ X).2 t hs)) (hA X hX t ht hρ)

theorem HypS.congr {φ : Fml τ} {κ : ℕ → ℕ × List ℕ} {Q : ℕ → List Bool} {α : Ordinal.{u}}
    {ρ : ℕ → List A → Prop} {s s' : ℕ → A} {N : ℕ}
    (hQ : ∀ X ∈ φ.frv, ∀ v ∈ boundAlong Φ (Q X), v < N)
    (hΦ : ∀ v ∈ Φ.freeVars, v < N) (hs : ∀ v < N, s v = s' v)
    (hS : HypS I (Φ := Φ) φ κ Q α ρ s) : HypS I (Φ := Φ) φ κ Q α ρ s' :=
  fun X hX t ht β hβ hmem => hS X hX t ht β hβ (mem_stage_of_agree I
    (agree_of_lt true (hQ X hX) hΦ fun v hv => (updL_agree s s' (κ X).2 t hs v hv).symm) β hmem)

theorem HypS.mono {φ : Fml τ} {κ : ℕ → ℕ × List ℕ} {Q : ℕ → List Bool} {α α' : Ordinal.{u}}
    {ρ : ℕ → List A → Prop} {s : ℕ → A} (h : α' ≤ α) (hS : HypS I (Φ := Φ) φ κ Q α ρ s) :
    HypS I (Φ := Φ) φ κ Q α' ρ s :=
  fun X hX t ht β hβ => hS X hX t ht β (hβ.trans_le h)

theorem update_lt {s : ℕ → A} {N : ℕ} (a : A) : ∀ v < N, s v = Function.update s N a v :=
  fun v hv => (Function.update_of_ne (by omega) _ _).symm

theorem sat_ex_congr {φ : Fml τ} {x : ℕ} {σ : ℕ → ℕ} {N : ℕ} (hfv : ∀ v ∈ φ.fv \ {x}, σ v < N)
    (s : ℕ → A) (a : A) :
    ∀ v ∈ φ.fv, Function.update (s ∘ σ) x a v = (Function.update s N a ∘ Function.update σ x N) v := by
  intro v hv
  by_cases hvx : v = x
  · subst hvx
    simp
  · simp only [Function.comp_apply, Function.update_of_ne hvx]
    rw [Function.update_of_ne (by have := hfv v ⟨hv, hvx⟩; omega)]

/-- **Completeness.** A true formula gives a winning position. -/
theorem compile_complete : ∀ (φ : Fml τ) {Γ σ κ Q d p}, Inv b Φ Γ φ σ κ Q d p →
    ∀ (ρ : ℕ → List A → Prop) (s : ℕ → A), HypA I (Φ := Φ) φ κ Q ρ s →
      φ.Sat I ρ (s ∘ σ) → (⟨p, s, true⟩ : Pos ℕ A) ∈ (arena I Φ).attr .ver := by
  intro φ
  induction φ with
  | lit pos R ys =>
    intro Γ σ κ Q d p h ρ s _ hs
    cases pos
    · have hsub : Φ.subAt p = some (.neg (.rel R (σ ∘ ys))) := h.sub
      refine (mem_attr_iff_sat I Φ _ p hsub trivial s true).2 ?_
      exact iff_of_true (fun h' => absurd (hs.1 h') (by decide)) rfl
    · have hsub : Φ.subAt p = some (.rel R (σ ∘ ys)) := h.sub
      refine (mem_attr_iff_sat I Φ _ p hsub trivial s true).2 ?_
      exact iff_of_true (hs.2 rfl) rfl
  | eq pos x y =>
    intro Γ σ κ Q d p h ρ s _ hs
    cases pos
    · have hsub : Φ.subAt p = some (.neg (.eq (σ x) (σ y))) := h.sub
      refine (mem_attr_iff_sat I Φ _ p hsub trivial s true).2 ?_
      exact iff_of_true (fun h' => absurd (hs.1 h') (by decide)) rfl
    · have hsub : Φ.subAt p = some (.eq (σ x) (σ y)) := h.sub
      refine (mem_attr_iff_sat I Φ _ p hsub trivial s true).2 ?_
      exact iff_of_true (hs.2 rfl) rfl
  | tt =>
    intro Γ σ κ Q d p h ρ s _ _
    have hsub : Φ.subAt p = some (trueF (b + d)) := h.sub
    refine (mem_attr_iff_sat I Φ _ p hsub trivial s true).2 ?_
    exact iff_of_true (fun _ => rfl) rfl
  | ff =>
    intro Γ σ κ Q d p h ρ s _ hs
    exact hs.elim
  | and φ ψ ih₁ ih₂ =>
    intro Γ σ κ Q d p h ρ s hA hs
    have hsub : Φ.subAt p = some (.conj (compile b φ σ κ d) (compile b ψ σ κ d)) := h.sub
    refine (mem_attr_conj I hsub s .ver).2 (Or.inr ⟨by decide, fun c => ?_⟩)
    cases c
    · exact ih₁ (h.child (φ := φ) (c := false) rfl (fun _ _ => ⟨nofun, nofun⟩) (fun _ => rfl)
        h.wf.1 Set.subset_union_left Set.subset_union_left) ρ s
        (fun X hX => hA X (Or.inl hX)) hs.1
    · exact ih₂ (h.child (φ := ψ) (c := true) rfl (fun _ _ => ⟨nofun, nofun⟩) (fun _ => rfl)
        h.wf.2 Set.subset_union_right Set.subset_union_right) ρ s
        (fun X hX => hA X (Or.inr hX)) hs.2
  | or φ ψ ih₁ ih₂ =>
    intro Γ σ κ Q d p h ρ s hA hs
    have hsub : Φ.subAt p = some (.disj (compile b φ σ κ d) (compile b ψ σ κ d)) := h.sub
    rcases hs with hs | hs
    · refine (mem_attr_disj I hsub s .ver).2 (Or.inl ⟨rfl, false, ?_⟩)
      exact ih₁ (h.child (φ := φ) (c := false) rfl (fun _ _ => ⟨nofun, nofun⟩) (fun _ => rfl)
        h.wf.1 Set.subset_union_left Set.subset_union_left) ρ s
        (fun X hX => hA X (Or.inl hX)) hs
    · refine (mem_attr_disj I hsub s .ver).2 (Or.inl ⟨rfl, true, ?_⟩)
      exact ih₂ (h.child (φ := ψ) (c := true) rfl (fun _ _ => ⟨nofun, nofun⟩) (fun _ => rfl)
        h.wf.2 Set.subset_union_right Set.subset_union_right) ρ s
        (fun X hX => hA X (Or.inr hX)) hs
  | ex x φ ih =>
    intro Γ σ κ Q d p h ρ s hA hs
    obtain ⟨a, ha⟩ := hs
    have hsub : Φ.subAt p = some (.ex (b + d)
        (compile b φ (Function.update σ x (b + d)) κ (d + 1))) := h.sub
    refine (mem_attr_ex I hsub s .ver).2 (Or.inl ⟨rfl, a, ?_⟩)
    refine ih (h.quant (Or.inl hsub) h.wf subset_rfl subset_rfl) ρ _
      (HypA.congr h.boundQ h.fvΦ' (update_lt a) hA) ?_
    exact (Fml.sat_congr I φ (sat_ex_congr h.fv s a) (fun _ _ => rfl)).1 ha
  | all x φ ih =>
    intro Γ σ κ Q d p h ρ s hA hs
    have hsub : Φ.subAt p = some (.all (b + d)
        (compile b φ (Function.update σ x (b + d)) κ (d + 1))) := h.sub
    refine (mem_attr_quant (o := .fal) I hsub s .ver).2 (Or.inr ⟨by decide, fun a => ?_⟩)
    refine ih (h.quant (Or.inr hsub) h.wf subset_rfl subset_rfl) ρ _
      (HypA.congr h.boundQ h.fvΦ' (update_lt a) hA) ?_
    exact (Fml.sat_congr I φ (sat_ex_congr h.fv s a) (fun _ _ => rfl)).1 (hs a)
  | rvar X ys =>
    intro Γ σ κ Q d p h ρ s hA hs
    have hX : X ∈ (Fml.rvar X ys : Fml τ).frv := Set.mem_singleton X
    have hlen : (κ X).2.length = ys.length := by
      have h1 := h.ar X hX
      have h2 : Γ X = some ys.length := h.wf
      rw [h1] at h2
      exact Option.some.inj h2
    have hsub : Φ.subAt p = some (assign (fresh b d ys.length) (ys.map σ)
        (assign (κ X).2 (fresh b d ys.length) (.claim (κ X).1))) := h.sub
    have hd₁ : ∀ x ∈ fresh b d ys.length, x ∉ ys.map σ := by
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
      have := (mem_fresh.1 hx).1
      have := h.fv y hy
      omega
    have hd₂ : ∀ x ∈ (κ X).2, x ∉ fresh b d ys.length := by
      intro x hx hx'
      have := (mem_fresh.1 hx').1
      have := h.lt X hX x hx
      omega
    have hl₁ : (fresh b d ys.length).length = (ys.map σ).length := by simp
    have hl₂ : (κ X).2.length = (fresh b d ys.length).length := by simp [hlen]
    refine assign_attr I _ _ _ p s hsub hl₁ hd₁ ?_
    have hsub₂ := subAt_assign_append hsub hl₁
    refine assign_attr I _ _ _ _ _ hsub₂ hl₂ hd₂ ?_
    have hsub₃ := subAt_assign_append hsub₂ hl₂
    have hr : ref Φ (κ X).1 (p ++ apath (fresh b d ys.length).length ++ apath (κ X).2.length) =
        some (Q X) := by
      rw [ref_assign _ _ _ _ hsub₂ hl₂, ref_assign _ _ _ _ hsub hl₁]
      exact h.hRef X hX
    refine (mem_attr_claim I hsub₃ hr _ true .ver).2 ?_
    have hmap : (fresh b d ys.length).map (updL s (fresh b d ys.length) ((ys.map σ).map s)) =
        ys.map (s ∘ σ) := by
      rw [updL_map s _ _ (nodup_fresh _ _ _) (by simp)]
      simp [List.map_map]
    rw [hmap]
    refine mem_attr_of_agree I (agree_of_lt true (h.boundQ X hX) h.fvΦ' ?_)
      (hA X hX _ (by simp [hlen]) hs)
    intro v hv
    by_cases hvx : v ∈ (κ X).2
    · exact updL_indep _ _ _ _ (by simp [hlen]) hvx
    · rw [updL_of_not_mem _ _ _ hvx, updL_of_not_mem _ _ _ hvx, updL_of_not_mem]
      intro hvw
      have := (mem_fresh.1 hvw).1
      omega
  | lfp X xs φ us ih =>
    intro Γ σ κ Q d p h ρ s hA hs
    obtain ⟨hnd, hlen, -⟩ := h.wf
    have hsub : Φ.subAt p = some (assign (fresh b d xs.length) (us.map σ)
        (.label d (compile b φ (updL σ xs (fresh b d xs.length))
          (Function.update κ X (d, fresh b d xs.length)) (d + xs.length + 1)))) := h.sub
    have hl₁ : (fresh b d xs.length).length = (us.map σ).length := by simp [hlen]
    have hd₁ : ∀ x ∈ fresh b d xs.length, x ∉ us.map σ := by
      intro x hx hx'
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx'
      have := (mem_fresh.1 hx).1
      have := h.fv u (Or.inr hu)
      omega
    have hlab := subAt_assign_append hsub hl₁
    rw [length_fresh] at hlab
    refine assign_attr I _ _ _ p s hsub hl₁ hd₁ ?_
    rw [length_fresh]
    have h' := h.lfp
    let P : List A → Prop := fun t => t.length = xs.length ∧
      (⟨p ++ apath xs.length, updL s (fresh b d xs.length) t, true⟩ : Pos ℕ A) ∈
        (arena I Φ).attr .ver
    have key : P (us.map (s ∘ σ)) := by
      refine Fml.lfpF_least (P := P) ?_ ((Fml.sat_lfp_iff I X xs φ ρ (s ∘ σ) us).1 hs)
      intro t hop
      obtain ⟨ht, hsat⟩ := hop
      refine ⟨ht, ?_⟩
      refine (mem_attr_label I hlab _ true .ver).2 ?_
      refine ih h' (Function.update ρ X P) (updL s (fresh b d xs.length) t) ?_ ?_
      · intro Y hY t' ht' hρ
        by_cases hYX : Y = X
        · subst hYX
          simp only [Function.update_self] at hρ ht' ⊢
          rw [updL_updL _ _ _ _ (by simpa using ht')]
          exact hρ.2
        · simp only [Function.update_of_ne hYX] at hρ ht' ⊢
          refine mem_attr_of_agree I (agree_of_lt true (h.boundQ Y ⟨hY, hYX⟩) h.fvΦ' ?_)
            (hA Y ⟨hY, hYX⟩ t' ht' hρ)
          refine updL_agree _ _ _ _ (fun v hv => ?_)
          refine (updL_of_not_mem _ _ _ fun hv' => ?_).symm
          have := (mem_fresh.1 hv').1
          omega
      · refine (Fml.sat_congr I φ (fun v hv => ?_) (fun _ _ => rfl)).1 hsat
        refine (updL_comp_updL s σ t hnd (nodup_fresh _ _ _) (by simp) ht fun hvx hv' => ?_).symm
        have := (mem_fresh.1 hv').1
        have := h.fv v (Or.inl ⟨hv, hvx⟩)
        omega
    have hm : (us.map σ).map s = us.map (s ∘ σ) := by simp [List.map_map]
    rw [hm]
    exact key.2

/-- **Soundness.** A position in stage `α` gives a true formula. -/
theorem compile_sound : ∀ (φ : Fml τ) {Γ σ κ Q d p}, Inv b Φ Γ φ σ κ Q d p →
    ∀ (α : Ordinal.{u}) (ρ : ℕ → List A → Prop) (s : ℕ → A), HypS I (Φ := Φ) φ κ Q α ρ s →
      (⟨p, s, true⟩ : Pos ℕ A) ∈ (arena I Φ).stage .ver α → φ.Sat I ρ (s ∘ σ) := by
  intro φ
  induction φ with
  | lit pos R ys =>
    intro Γ σ κ Q d p h α ρ s _ hmem
    have hW := (arena I Φ).stage_subset_attr .ver α hmem
    cases pos
    · have hsub : Φ.subAt p = some (.neg (.rel R (σ ∘ ys))) := h.sub
      have := (mem_attr_iff_sat I Φ _ p hsub trivial s true).1 hW
      exact iff_of_false (fun h' => this.2 rfl h') (by decide)
    · have hsub : Φ.subAt p = some (.rel R (σ ∘ ys)) := h.sub
      have := (mem_attr_iff_sat I Φ _ p hsub trivial s true).1 hW
      exact iff_of_true (this.2 rfl) rfl
  | eq pos x y =>
    intro Γ σ κ Q d p h α ρ s _ hmem
    have hW := (arena I Φ).stage_subset_attr .ver α hmem
    cases pos
    · have hsub : Φ.subAt p = some (.neg (.eq (σ x) (σ y))) := h.sub
      have := (mem_attr_iff_sat I Φ _ p hsub trivial s true).1 hW
      exact iff_of_false (fun h' => this.2 rfl h') (by decide)
    · have hsub : Φ.subAt p = some (.eq (σ x) (σ y)) := h.sub
      have := (mem_attr_iff_sat I Φ _ p hsub trivial s true).1 hW
      exact iff_of_true (this.2 rfl) rfl
  | tt =>
    intro Γ σ κ Q d p h α ρ s _ _
    trivial
  | ff =>
    intro Γ σ κ Q d p h α ρ s _ hmem
    have hW := (arena I Φ).stage_subset_attr .ver α hmem
    have hsub : Φ.subAt p = some (.neg (trueF (b + d))) := h.sub
    have := (mem_attr_iff_sat I Φ _ p hsub trivial s true).1 hW
    exact (this.2 rfl) fun _ => rfl
  | and φ ψ ih₁ ih₂ =>
    intro Γ σ κ Q d p h α ρ s hS hmem
    have hsub : Φ.subAt p = some (.conj (compile b φ σ κ d) (compile b ψ σ κ d)) := h.sub
    obtain ⟨β, hβ, hall⟩ := stage_conj I hsub hmem
    exact ⟨ih₁ (h.child (φ := φ) (c := false) rfl (fun _ _ => ⟨nofun, nofun⟩) (fun _ => rfl)
        h.wf.1 Set.subset_union_left Set.subset_union_left) β ρ s
        (fun X hX => (hS.mono hβ.le) X (Or.inl hX)) (hall false),
      ih₂ (h.child (φ := ψ) (c := true) rfl (fun _ _ => ⟨nofun, nofun⟩) (fun _ => rfl)
        h.wf.2 Set.subset_union_right Set.subset_union_right) β ρ s
        (fun X hX => (hS.mono hβ.le) X (Or.inr hX)) (hall true)⟩
  | or φ ψ ih₁ ih₂ =>
    intro Γ σ κ Q d p h α ρ s hS hmem
    have hsub : Φ.subAt p = some (.disj (compile b φ σ κ d) (compile b ψ σ κ d)) := h.sub
    obtain ⟨β, hβ, c, hc⟩ := stage_disj I hsub hmem
    cases c
    · exact Or.inl (ih₁ (h.child (φ := φ) (c := false) rfl (fun _ _ => ⟨nofun, nofun⟩)
        (fun _ => rfl) h.wf.1 Set.subset_union_left Set.subset_union_left) β ρ s
        (fun X hX => (hS.mono hβ.le) X (Or.inl hX)) hc)
    · exact Or.inr (ih₂ (h.child (φ := ψ) (c := true) rfl (fun _ _ => ⟨nofun, nofun⟩)
        (fun _ => rfl) h.wf.2 Set.subset_union_right Set.subset_union_right) β ρ s
        (fun X hX => (hS.mono hβ.le) X (Or.inr hX)) hc)
  | ex x φ ih =>
    intro Γ σ κ Q d p h α ρ s hS hmem
    have hsub : Φ.subAt p = some (.ex (b + d)
        (compile b φ (Function.update σ x (b + d)) κ (d + 1))) := h.sub
    obtain ⟨β, hβ, a, hmem'⟩ := stage_ex I hsub hmem
    have hsat := ih (h.quant (Or.inl hsub) h.wf subset_rfl subset_rfl) β ρ _
      (HypS.congr h.boundQ h.fvΦ' (update_lt a) (hS.mono hβ.le)) hmem'
    exact ⟨a, (Fml.sat_congr I φ (sat_ex_congr h.fv s a) (fun _ _ => rfl)).2 hsat⟩
  | all x φ ih =>
    intro Γ σ κ Q d p h α ρ s hS hmem
    have hsub : Φ.subAt p = some (.all (b + d)
        (compile b φ (Function.update σ x (b + d)) κ (d + 1))) := h.sub
    obtain ⟨β, hβ, hall⟩ := stage_all I hsub hmem
    intro a
    have hsat := ih (h.quant (Or.inr hsub) h.wf subset_rfl subset_rfl) β ρ _
      (HypS.congr h.boundQ h.fvΦ' (update_lt a) (hS.mono hβ.le)) (hall a)
    exact (Fml.sat_congr I φ (sat_ex_congr h.fv s a) (fun _ _ => rfl)).2 hsat
  | rvar X ys =>
    intro Γ σ κ Q d p h α ρ s hS hmem
    have hX : X ∈ (Fml.rvar X ys : Fml τ).frv := Set.mem_singleton X
    have hlen : (κ X).2.length = ys.length := by
      have h1 := h.ar X hX
      have h2 : Γ X = some ys.length := h.wf
      rw [h1] at h2
      exact Option.some.inj h2
    have hsub : Φ.subAt p = some (assign (fresh b d ys.length) (ys.map σ)
        (assign (κ X).2 (fresh b d ys.length) (.claim (κ X).1))) := h.sub
    have hd₁ : ∀ x ∈ fresh b d ys.length, x ∉ ys.map σ := by
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
      have := (mem_fresh.1 hx).1
      have := h.fv y hy
      omega
    have hd₂ : ∀ x ∈ (κ X).2, x ∉ fresh b d ys.length := by
      intro x hx hx'
      have := (mem_fresh.1 hx').1
      have := h.lt X hX x hx
      omega
    have hl₁ : (fresh b d ys.length).length = (ys.map σ).length := by simp
    have hl₂ : (κ X).2.length = (fresh b d ys.length).length := by simp [hlen]
    obtain ⟨α₁, hα₁, hmem₁⟩ := assign_stage I _ _ _ p s α hsub hl₁ hd₁ hmem
    have hsub₂ := subAt_assign_append hsub hl₁
    obtain ⟨α₂, hα₂, hmem₂⟩ := assign_stage I _ _ _ _ _ α₁ hsub₂ hl₂ hd₂ hmem₁
    have hsub₃ := subAt_assign_append hsub₂ hl₂
    have hr : ref Φ (κ X).1 (p ++ apath (fresh b d ys.length).length ++ apath (κ X).2.length) =
        some (Q X) := by
      rw [ref_assign _ _ _ _ hsub₂ hl₂, ref_assign _ _ _ _ hsub hl₁]
      exact h.hRef X hX
    obtain ⟨β, hβ, hmem₃⟩ := stage_unique I (fun e => by simp only [Move, hsub₃, hr]; exact Iff.rfl)
      hmem₂
    have hmap : (fresh b d ys.length).map (updL s (fresh b d ys.length) ((ys.map σ).map s)) =
        ys.map (s ∘ σ) := by
      rw [updL_map s _ _ (nodup_fresh _ _ _) (by simp)]
      simp [List.map_map]
    rw [hmap] at hmem₃
    refine hS X hX _ (by simp [hlen]) β (hβ.trans_le (hα₂.trans hα₁)) ?_
    refine mem_stage_of_agree I (agree_of_lt true (h.boundQ X hX) h.fvΦ' ?_) β hmem₃
    intro v hv
    by_cases hvx : v ∈ (κ X).2
    · exact updL_indep _ _ _ _ (by simp [hlen]) hvx
    · rw [updL_of_not_mem _ _ _ hvx, updL_of_not_mem _ _ _ hvx, updL_of_not_mem]
      intro hvw
      have := (mem_fresh.1 hvw).1
      omega
  | lfp X xs φ us ih =>
    intro Γ σ κ Q d p h α ρ s hS hmem
    obtain ⟨hnd, hlen, -⟩ := h.wf
    have hsub : Φ.subAt p = some (assign (fresh b d xs.length) (us.map σ)
        (.label d (compile b φ (updL σ xs (fresh b d xs.length))
          (Function.update κ X (d, fresh b d xs.length)) (d + xs.length + 1)))) := h.sub
    have hl₁ : (fresh b d xs.length).length = (us.map σ).length := by simp [hlen]
    have hd₁ : ∀ x ∈ fresh b d xs.length, x ∉ us.map σ := by
      intro x hx hx'
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx'
      have := (mem_fresh.1 hx).1
      have := h.fv u (Or.inr hu)
      omega
    have hlab := subAt_assign_append hsub hl₁
    rw [length_fresh] at hlab
    obtain ⟨α₁, hα₁, hmem₁⟩ := assign_stage I _ _ _ p s α hsub hl₁ hd₁ hmem
    rw [length_fresh] at hmem₁
    have h' := h.lfp
    have key : ∀ γ : Ordinal.{u}, γ ≤ α → ∀ t : List A, t.length = xs.length →
        (⟨p ++ apath xs.length, updL s (fresh b d xs.length) t, true⟩ : Pos ℕ A) ∈
          (arena I Φ).stage .ver γ → Fml.lfpF I X xs φ ρ (s ∘ σ) t := by
      intro γ
      induction γ using WellFoundedLT.induction with
      | ind γ IHγ =>
        intro hγ t ht hmemγ
        obtain ⟨γ', hγ', hmem'⟩ := stage_unique I
          (c' := ⟨p ++ apath xs.length ++ [false], updL s (fresh b d xs.length) t, true⟩)
          (fun e => by simp only [Move, hlab]) hmemγ
        have hsat := ih h' γ' (Function.update ρ X (Fml.lfpF I X xs φ ρ (s ∘ σ)))
          (updL s (fresh b d xs.length) t) ?_ hmem'
        · refine Fml.lfpF_pre (And.intro ht ?_)
          refine (Fml.sat_congr I φ (fun v hv => ?_) (fun _ _ => rfl)).2 hsat
          refine (updL_comp_updL s σ t hnd (nodup_fresh _ _ _) (by simp) ht
            fun hvx hv' => ?_).symm
          have := (mem_fresh.1 hv').1
          have := h.fv v (Or.inl ⟨hv, hvx⟩)
          omega
        · intro Y hY t' ht' β hβ hmemβ
          by_cases hYX : Y = X
          · subst hYX
            simp only [Function.update_self] at ht' hmemβ ⊢
            rw [updL_updL _ _ _ _ (by simpa using ht')] at hmemβ
            exact IHγ β (hβ.trans hγ') ((hβ.trans hγ').le.trans hγ) t' (by simpa using ht') hmemβ
          · simp only [Function.update_of_ne hYX] at ht' hmemβ ⊢
            refine hS Y ⟨hY, hYX⟩ t' ht' β ((hβ.trans hγ').trans_le hγ) ?_
            refine mem_stage_of_agree I (agree_of_lt true (h.boundQ Y ⟨hY, hYX⟩) h.fvΦ' ?_) β hmemβ
            refine updL_agree _ _ _ _ (fun v hv => ?_)
            refine updL_of_not_mem _ _ _ fun hv' => ?_
            have := (mem_fresh.1 hv').1
            omega
    have hm : (us.map σ).map s = us.map (s ∘ σ) := by simp [List.map_map]
    rw [hm] at hmem₁
    exact (Fml.sat_lfp_iff I X xs φ ρ (s ∘ σ) us).2
      (key α₁ hα₁ _ (by simp [hlen]) hmem₁)

end Correct

/-! ### The whole translation -/

theorem Fml.WF.frv_isSome {φ : Fml τ} :
    ∀ {Γ : ℕ → Option ℕ}, φ.WF Γ → ∀ X ∈ φ.frv, (Γ X).isSome := by
  induction φ with
  | lit => intro Γ _ X hX; simp [Fml.frv] at hX
  | eq => intro Γ _ X hX; simp [Fml.frv] at hX
  | tt => intro Γ _ X hX; simp [Fml.frv] at hX
  | ff => intro Γ _ X hX; simp [Fml.frv] at hX
  | and φ ψ ih₁ ih₂ =>
    intro Γ h X hX
    rcases hX with hX | hX
    · exact ih₁ h.1 X hX
    · exact ih₂ h.2 X hX
  | or φ ψ ih₁ ih₂ =>
    intro Γ h X hX
    rcases hX with hX | hX
    · exact ih₁ h.1 X hX
    · exact ih₂ h.2 X hX
  | ex x φ ih => intro Γ h X hX; exact ih h X hX
  | all x φ ih => intro Γ h X hX; exact ih h X hX
  | rvar Y ys =>
    intro Γ h X hX
    have hXY : X = Y := hX
    subst hXY
    have h' : Γ X = some ys.length := h
    simp [h']
  | lfp Y xs φ us ih =>
    intro Γ h X hX
    have := ih h.2.2 X hX.1
    rwa [Function.update_of_ne hX.2] at this

theorem Fml.mem_vars_of_mem_fv {φ : Fml τ} : ∀ {v : ℕ}, v ∈ φ.fv → v ∈ φ.vars := by
  induction φ with
  | lit pos R ys =>
    intro v hv
    obtain ⟨i, rfl⟩ := hv
    simp [Fml.vars]
  | eq pos x y =>
    intro v hv
    rcases hv with rfl | rfl <;> simp [Fml.vars]
  | tt => intro v hv; simp [Fml.fv] at hv
  | ff => intro v hv; simp [Fml.fv] at hv
  | and φ ψ ih₁ ih₂ =>
    intro v hv
    rcases hv with hv | hv
    · exact List.mem_append_left _ (ih₁ hv)
    · exact List.mem_append_right _ (ih₂ hv)
  | or φ ψ ih₁ ih₂ =>
    intro v hv
    rcases hv with hv | hv
    · exact List.mem_append_left _ (ih₁ hv)
    · exact List.mem_append_right _ (ih₂ hv)
  | ex x φ ih => intro v hv; exact List.mem_cons_of_mem _ (ih hv.1)
  | all x φ ih => intro v hv; exact List.mem_cons_of_mem _ (ih hv.1)
  | rvar X ys => intro v hv; exact hv
  | lfp X xs φ us ih =>
    intro v hv
    rcases hv with ⟨hv, _⟩ | hv
    · exact List.mem_append_left _ (List.mem_append_right _ (ih hv))
    · exact List.mem_append_right _ hv

theorem le_sum_of_mem' : ∀ {l : List ℕ} {v : ℕ}, v ∈ l → v ≤ l.sum
  | _ :: l, v, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := le_sum_of_mem' h
      simp only [List.sum_cons]
      omega

theorem freeVars_compile (b : ℕ) {φ : Fml τ} : ∀ {Γ : ℕ → Option ℕ} (σ : ℕ → ℕ)
    (κ : ℕ → ℕ × List ℕ) (d : ℕ), φ.WF Γ → (compile b φ σ κ d).freeVars ⊆ σ '' φ.fv := by
  induction φ with
  | lit pos R ys =>
    intro Γ σ κ d _ v hv
    cases pos
    · obtain ⟨i, rfl⟩ := hv
      exact ⟨ys i, ⟨i, rfl⟩, rfl⟩
    · obtain ⟨i, rfl⟩ := hv
      exact ⟨ys i, ⟨i, rfl⟩, rfl⟩
  | eq pos x y =>
    intro Γ σ κ d _ v hv
    cases pos
    · rcases hv with rfl | rfl
      · exact ⟨x, Or.inl rfl, rfl⟩
      · exact ⟨y, Or.inr rfl, rfl⟩
    · rcases hv with rfl | rfl
      · exact ⟨x, Or.inl rfl, rfl⟩
      · exact ⟨y, Or.inr rfl, rfl⟩
  | tt => intro Γ σ κ d _ v hv; simp [compile, trueF, freeVars] at hv
  | ff => intro Γ σ κ d _ v hv; simp [compile, trueF, freeVars] at hv
  | and φ ψ ih₁ ih₂ =>
    intro Γ σ κ d h v hv
    rcases hv with hv | hv
    · exact Set.image_mono Set.subset_union_left (ih₁ σ κ d h.1 hv)
    · exact Set.image_mono Set.subset_union_right (ih₂ σ κ d h.2 hv)
  | or φ ψ ih₁ ih₂ =>
    intro Γ σ κ d h v hv
    rcases hv with hv | hv
    · exact Set.image_mono Set.subset_union_left (ih₁ σ κ d h.1 hv)
    · exact Set.image_mono Set.subset_union_right (ih₂ σ κ d h.2 hv)
  | ex x φ ih =>
    intro Γ σ κ d h v hv
    obtain ⟨hv, hvb⟩ := hv
    obtain ⟨w, hw, rfl⟩ := ih _ κ (d + 1) h hv
    by_cases hwx : w = x
    · subst hwx
      exact absurd (by simp) hvb
    · exact ⟨w, ⟨hw, hwx⟩, (Function.update_of_ne hwx _ _).symm⟩
  | all x φ ih =>
    intro Γ σ κ d h v hv
    obtain ⟨hv, hvb⟩ := hv
    obtain ⟨w, hw, rfl⟩ := ih _ κ (d + 1) h hv
    by_cases hwx : w = x
    · subst hwx
      exact absurd (by simp) hvb
    · exact ⟨w, ⟨hw, hwx⟩, (Function.update_of_ne hwx _ _).symm⟩
  | rvar X ys =>
    intro Γ σ κ d _ v hv
    rcases freeVars_assign_of_length _ _ _ (by simp) hv with hv | ⟨hv, hvf⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
      exact ⟨y, hy, rfl⟩
    · rcases freeVars_assign _ _ _ hv with hv | hv
      · exact absurd hv hvf
      · exact hv.elim
  | lfp X xs φ us ih =>
    intro Γ σ κ d h v hv
    obtain ⟨hnd, hlen, hwf⟩ := h
    rcases freeVars_assign_of_length _ _ _ (by simp [hlen]) hv with hv | ⟨hv, hvf⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      exact ⟨u, Or.inr hu, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := ih _ _ _ hwf hv
      by_cases hwx : w ∈ xs
      · exact absurd (updL_mem σ (by simp) hwx hnd) hvf
      · refine ⟨w, Or.inl ⟨hw, hwx⟩, ?_⟩
        rw [updL_of_not_mem σ xs _ hwx]

/-- **PF ≤ SCL.** A well-formed positive formula without free relation variables and its
translation agree in every structure under every assignment. -/
theorem holds_toSCL {A : Type u} (I : τ.Interp A) {φ : Fml τ} (hφ : φ.WF (fun _ => none))
    (ρ : ℕ → List A → Prop) (s : ℕ → A) : SCL.Holds I φ.toSCL s ↔ φ.Sat I ρ s := by
  have hfrv : ∀ X ∈ φ.frv, False := fun X hX => by simpa using hφ.frv_isSome X hX
  have hb : ∀ v ∈ φ.fv, v < φ.vars.sum + 1 :=
    fun v hv => Nat.lt_succ_of_le (le_sum_of_mem' (Fml.mem_vars_of_mem_fv hv))
  have hInv : Inv (φ.vars.sum + 1) φ.toSCL (fun _ => none) φ id (fun _ => (0, []))
      (fun _ => []) 0 [] := {
    sub := rfl
    wf := hφ
    fvΦ := fun v hv => by
      obtain ⟨w, hw, rfl⟩ := freeVars_compile _ id _ 0 hφ hv
      exact hb w hw
    bound := fun v ⟨r, hr, hne, _⟩ => absurd (List.prefix_nil.1 hr) hne
    fv := fun v hv => hb v hv
    ar := fun X hX => (hfrv X hX).elim
    hRef := fun X hX => (hfrv X hX).elim
    lab := fun X hX => (hfrv X hX).elim
    lt := fun X hX => (hfrv X hX).elim }
  rw [holds_iff_mem_attr]
  constructor
  · intro hmem
    obtain ⟨α, hα⟩ := (arena I φ.toSCL).exists_mem_stage hmem
    exact compile_sound (I := I) φ hInv α ρ s (fun X hX => (hfrv X hX).elim) hα
  · intro hsat
    exact compile_complete (I := I) φ hInv ρ s (fun X hX => (hfrv X hX).elim) hsat

theorem len_assign_le : ∀ (xs ys : List ℕ) (θ : SCL.Formula τ ℕ),
    (assign xs ys θ).len ≤ 6 * ys.length + θ.len
  | [], _, θ => by simp [assign]
  | _ :: _, [], θ => by simp [assign]
  | x :: xs, y :: ys, θ => by
    have := len_assign_le xs ys θ
    simp only [assign, Formula.len, List.length_cons]
    omega

theorem len_compile (b : ℕ) {φ : Fml τ} :
    ∀ (σ : ℕ → ℕ) (κ : ℕ → ℕ × List ℕ) (d : ℕ), (compile b φ σ κ d).len ≤ 12 * φ.len := by
  induction φ with
  | lit pos R ys => intro σ κ d; cases pos <;> simp [compile, Formula.len, Fml.len] <;> omega
  | eq pos x y => intro σ κ d; cases pos <;> simp [compile, Formula.len, Fml.len]
  | tt => intro σ κ d; simp [compile, trueF, Formula.len, Fml.len]
  | ff => intro σ κ d; simp [compile, trueF, Formula.len, Fml.len]
  | and φ ψ ih₁ ih₂ =>
    intro σ κ d
    have := ih₁ σ κ d
    have := ih₂ σ κ d
    simp only [compile, Formula.len, Fml.len]
    omega
  | or φ ψ ih₁ ih₂ =>
    intro σ κ d
    have := ih₁ σ κ d
    have := ih₂ σ κ d
    simp only [compile, Formula.len, Fml.len]
    omega
  | ex x φ ih =>
    intro σ κ d
    have := ih (Function.update σ x (b + d)) κ (d + 1)
    simp only [compile, Formula.len, Fml.len]
    omega
  | all x φ ih =>
    intro σ κ d
    have := ih (Function.update σ x (b + d)) κ (d + 1)
    simp only [compile, Formula.len, Fml.len]
    omega
  | rvar X ys =>
    intro σ κ d
    have h1 := len_assign_le (fresh b d ys.length) (ys.map σ)
      (assign (κ X).2 (fresh b d ys.length) (.claim (κ X).1 : SCL.Formula τ ℕ))
    have h2 := len_assign_le (κ X).2 (fresh b d ys.length) (.claim (κ X).1 : SCL.Formula τ ℕ)
    simp only [compile, Fml.len, List.length_map, length_fresh, Formula.len] at h1 h2 ⊢
    omega
  | lfp X xs φ us ih =>
    intro σ κ d
    have h1 := len_assign_le (fresh b d xs.length) (us.map σ)
      (.label d (compile b φ (updL σ xs (fresh b d xs.length))
        (Function.update κ X (d, fresh b d xs.length)) (d + xs.length + 1)))
    have h2 := ih (updL σ xs (fresh b d xs.length)) (Function.update κ X (d, fresh b d xs.length))
      (d + xs.length + 1)
    simp only [compile, Fml.len, List.length_map, Formula.len] at h1 ⊢
    omega

/-- The translation has linear size. -/
theorem len_toSCL (φ : Fml τ) : φ.toSCL.len ≤ 12 * φ.len := len_compile _ _ _ _

end PF

end Dissertation
