import Dissertation.UGF1.Dag

/-!
# UGF₁ (manuscript 005): the tree structures and the Trace lemma

Section `int:sec:lower` of 005 separates, for each word `w ∈ {R,S}^ℓ`, two structures `A_w`
and `B_w` over the common vocabulary `σ₀ = {R, S, P, Q}`:

* both consist of two copies of the full binary tree `T_ℓ` of depth `ℓ`, whose vertices are the
  words of length `≤ ℓ` (`Addr ℓ`; `false` stands for `R`, `true` for `S`), with `R, S` the tree
  edges;
* `P` marks the root of the first copy in `A_w` and the root of the second copy in `B_w`; `Q`
  marks the vertex `w` of the second copy in both.

`treeI` builds these structures over the vocabulary `τL` of the lower bound; `priv` interprets
the private symbols, which are empty in `IA` and `IB`.

**Lemma `int:lem:trace`** (`trace_lemma`): if `θ` is a GF sentence over `σ₀` of size `s`, then
`A_w` and `B_w` disagree on `θ` for at most `s³` words `w`, and if they disagree for some `w` then
`ℓ ≤ 2 qr(θ)`. 005 states the lemma for UGF₁. The proof uses only that `θ` is guarded and that
`σ₀` is binary, so the formal statement assumes only `θ.IsGF`.

The proof follows 005's Steps 1–4.
* Traces (`Mv`, `tapp`): sequences of the movements `R, S, R⁻¹, S⁻¹, id`, which act as partial
  bijections on addresses (`tapp_inv`).
* `trs U Γ χ` (Step 2): the traces of the occurrences of the atom `U ∈ {P, Q}` in `χ`, when the
  free variables of `χ` have the traces `Γ`. A guard that introduces a variable appends its
  movement (`gmv`). Closed blocks contribute nothing, since Step 1 replaces them by constants.
* `sim` (Step 3): suppose that from the address `v` no `P`-trace reaches the root (`k = false`)
  or no `Q`-trace reaches `w` (`k = true`). Then evaluation in `A_w` at copy `c` agrees with
  evaluation in `B_w` at copy `c` (resp. `1 - c`).
* `top_sim`, `trace_core` (Steps 1 and 4): a minimal distinguishing closed subformula is a block
  `η`. Some address `v` has a `P`-trace `p` of `η` with `p(v) = ε` and a `Q`-trace `q` with
  `q(v) = w`. Then `w = q(p⁻¹(ε))` lies in the set `cand ℓ θ` of at most `s³` candidates.

**Not yet author-audited.**
-/

namespace Dissertation

namespace UGF

open Fml

open scoped Classical

/-! ### Subformulas -/

section General

variable {σ : Vocab} {V : Type}


theorem size_le_of_mem_subF : ∀ {θ χ : Fml σ V}, χ ∈ θ.subF → χ.size ≤ θ.size
  | rel R xs, χ, h => by
    simp only [subF, Finset.mem_singleton] at h
    subst h
    exact le_rfl
  | eq x y, χ, h => by
    simp only [subF, Finset.mem_singleton] at h
    subst h
    exact le_rfl
  | neg φ, χ, h => by
    simp only [subF, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact le_rfl
    · have := size_le_of_mem_subF h
      simp only [size]
      omega
  | conj φ ψ, χ, h => by
    simp only [subF, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact le_rfl
    · have := size_le_of_mem_subF h
      simp only [size]
      omega
    · have := size_le_of_mem_subF h
      simp only [size]
      omega
  | ex ys φ, χ, h => by
    simp only [subF, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact le_rfl
    · have := size_le_of_mem_subF h
      simp only [size]
      omega

theorem size_lt_of_mem_subF_ne {θ χ : Fml σ V} (h : χ ∈ θ.subF) (hne : χ ≠ θ) :
    χ.size < θ.size := by
  cases θ with
  | rel R xs =>
    simp only [subF, Finset.mem_singleton] at h
    exact absurd h hne
  | eq x y =>
    simp only [subF, Finset.mem_singleton] at h
    exact absurd h hne
  | neg φ =>
    simp only [subF, Finset.mem_insert] at h
    rcases h with h | h
    · exact absurd h hne
    · have := size_le_of_mem_subF h
      simp only [size]
      omega
  | conj φ ψ =>
    simp only [subF, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · exact absurd h hne
    · have := size_le_of_mem_subF h
      simp only [size]
      omega
    · have := size_le_of_mem_subF h
      simp only [size]
      omega
  | ex ys φ =>
    simp only [subF, Finset.mem_insert] at h
    rcases h with h | h
    · exact absurd h hne
    · have := size_le_of_mem_subF h
      simp only [size]
      omega

theorem qr_le_of_mem_subF : ∀ {θ χ : Fml σ V}, χ ∈ θ.subF → χ.qr ≤ θ.qr
  | rel R xs, χ, h => by
    simp only [subF, Finset.mem_singleton] at h
    subst h
    exact le_rfl
  | eq x y, χ, h => by
    simp only [subF, Finset.mem_singleton] at h
    subst h
    exact le_rfl
  | neg φ, χ, h => by
    simp only [subF, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact le_rfl
    · have := qr_le_of_mem_subF h
      simp only [qr]
      exact this
  | conj φ ψ, χ, h => by
    simp only [subF, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact le_rfl
    · have := qr_le_of_mem_subF h
      simp only [qr]
      omega
    · have := qr_le_of_mem_subF h
      simp only [qr]
      omega
  | ex ys φ, χ, h => by
    simp only [subF, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact le_rfl
    · have := qr_le_of_mem_subF h
      simp only [qr]
      omega

theorem isGF_ex_inv [DecidableEq V] {ys : Finset V} {φ : Fml σ V} (h : (ex ys φ).IsGF) :
    ∃ α ψ, φ = conj α ψ ∧ α.IsAtomic ∧ ψ.IsGF ∧ ψ.freeVars ⊆ α.freeVars ∧ ys ⊆ α.freeVars := by
  cases h with
  | ex hα hψ h1 h2 => exact ⟨_, _, rfl, hα, hψ, h1, h2⟩

theorem isGF_of_atomic [DecidableEq V] {α : Fml σ V} (h : α.IsAtomic) : α.IsGF := by
  cases α with
  | rel R xs => exact .rel R xs
  | eq x y => exact .eq x y
  | _ => exact h.elim

/-- A closed block is true iff its matrix is satisfiable. -/
theorem sat_closed_block [DecidableEq V] {A : Type} {I : σ.Interp A} {ys : Finset V}
    {φ : Fml σ V} (h : φ.freeVars ⊆ ys) (s : V → A) :
    Sat I (ex ys φ) s ↔ ∃ s1, Sat I φ s1 := by
  simp only [sat_ex]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨_, ht⟩
  · rintro ⟨s1, h1⟩
    refine ⟨s1, (sat_congr φ fun z hz => ?_).2 h1⟩
    simp [upd, h hz]

end General

/-! ### The vocabulary of the lower bound -/

/-- The relation symbols of 005 §`int:subsec:counter`: the common symbols `R, S` (binary) and
`P, Q` (unary), the private unary symbols `M, B_i, C_i` of `φ_m`, and the private unary symbols
`M', B'_i, C'_i` of `ξ_m`. -/
inductive LSym : Type
  | R | S | P | Q | M | M' | B (i : ℕ) | C (i : ℕ) | B' (i : ℕ) | C' (i : ℕ)
  deriving DecidableEq

/-- Arities: `R, S` are binary, every other symbol is unary. -/
def LSym.ar : LSym → ℕ
  | .R => 2
  | .S => 2
  | _ => 1

theorem LSym.ar_pos (T : LSym) : 0 < T.ar := by
  cases T <;> simp [LSym.ar]

/-- The vocabulary of the lower bound. -/
abbrev τL : Vocab := ⟨LSym, LSym.ar⟩

/-- The common vocabulary `σ₀ = {R, S, P, Q}`. -/
def σ0 : Set LSym := {LSym.R, LSym.S, LSym.P, LSym.Q}

theorem fv_rel_two {T : LSym} (hT : T.ar = 2) (xs : Fin (τL.arity T) → ℕ) :
    (rel T xs : Fml τL ℕ).freeVars =
      {xs ⟨0, by change 0 < T.ar; omega⟩, xs ⟨1, by change 1 < T.ar; omega⟩} := by
  ext z
  simp only [freeVars, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    have : i < 2 := by change i < T.ar at hi; omega
    rcases i with _ | _ | i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩

theorem fv_rel_one {T : LSym} (hT : T.ar = 1) (xs : Fin (τL.arity T) → ℕ) :
    (rel T xs : Fml τL ℕ).freeVars = {xs ⟨0, T.ar_pos⟩} := by
  ext z
  simp only [freeVars, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    have : i = 0 := by change i < T.ar at hi; omega
    subst this
    rfl
  · rintro rfl
    exact ⟨_, rfl⟩

theorem fv_rel_ne_empty (T : LSym) (xs : Fin (τL.arity T) → ℕ) :
    (rel T xs : Fml τL ℕ).freeVars ≠ ∅ := by
  intro h
  have : xs ⟨0, T.ar_pos⟩ ∈ (rel T xs : Fml τL ℕ).freeVars := by
    simp only [freeVars, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨_, rfl⟩
  rw [h] at this
  simp at this

/-! ### The structures `A_w` and `B_w` -/

/-- The vertices of `T_ℓ`: words over `{R, S}` of length at most `ℓ` (`false` is `R`, `true` is
`S`). -/
abbrev Addr (ℓ : ℕ) := {u : List Bool // u.length ≤ ℓ}

/-- Two disjoint copies of `T_ℓ`; the copy `false` is 005's copy `0`, the copy `true` its `1`. -/
abbrev Dm (ℓ : ℕ) := Bool × Addr ℓ

/-- The tree edge labeled `b` (`false` is `R`, `true` is `S`), inside each copy. -/
def edge {ℓ : ℕ} (b : Bool) (e e' : Dm ℓ) : Prop := e'.1 = e.1 ∧ e'.2.1 = e.2.1 ++ [b]

/-- The tree structures: `R, S` are the tree edges, `P` marks the root of the copy `pc`, `Q`
marks the vertex `w` of the copy `true`, and `priv` interprets the private symbols. -/
def treeI (ℓ : ℕ) (pc : Bool) (w : List Bool) (priv : LSym → Dm ℓ → Prop) :
    τL.Interp (Dm ℓ)
  | .R => fun t => edge false (t ⟨0, by decide⟩) (t ⟨1, by decide⟩)
  | .S => fun t => edge true (t ⟨0, by decide⟩) (t ⟨1, by decide⟩)
  | .P => fun t => (t ⟨0, by decide⟩).1 = pc ∧ (t ⟨0, by decide⟩).2.1 = []
  | .Q => fun t => (t ⟨0, by decide⟩).1 = true ∧ (t ⟨0, by decide⟩).2.1 = w
  | U => fun t => priv U (t ⟨0, U.ar_pos⟩)

/-- **`A_w`**: `P` marks the root of the first copy. -/
def IA (ℓ : ℕ) (w : List Bool) : τL.Interp (Dm ℓ) := treeI ℓ false w fun _ _ => False

/-- **`B_w`**: `P` marks the root of the second copy. -/
def IB (ℓ : ℕ) (w : List Bool) : τL.Interp (Dm ℓ) := treeI ℓ true w fun _ _ => False

/-- The root of the first copy. -/
def e0 (ℓ : ℕ) : Dm ℓ := (false, ⟨[], Nat.zero_le _⟩)

/-- `A_w` and `B_w` disagree on the sentence `θ`. -/
def Dist (ℓ : ℕ) (w : List Bool) (θ : Fml τL ℕ) : Prop :=
  ¬ (Sat (IA ℓ w) θ (fun _ => e0 ℓ) ↔ Sat (IB ℓ w) θ (fun _ => e0 ℓ))

/-- The words of length `ℓ` over `{R, S}`. -/
noncomputable def words (ℓ : ℕ) : Finset (List Bool) :=
  Finset.univ.image (List.ofFn : (Fin ℓ → Bool) → List Bool)

theorem card_words (ℓ : ℕ) : (words ℓ).card = 2 ^ ℓ := by
  unfold words
  rw [Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem length_of_mem_words {ℓ : ℕ} {w : List Bool} (h : w ∈ words ℓ) : w.length = ℓ := by
  obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 h
  exact List.length_ofFn

/-! ### Traces -/

/-- The movements `R, S` (`fwd`), `R⁻¹, S⁻¹` (`bwd`) and `id` (`stay`). -/
inductive Mv : Type
  | fwd (b : Bool)
  | bwd (b : Bool)
  | stay
  deriving DecidableEq

/-- A movement as a partial map on the addresses of `T_ℓ`. -/
def Mv.app (ℓ : ℕ) : Mv → List Bool → Option (List Bool)
  | .fwd b, u => if u.length < ℓ then some (u ++ [b]) else none
  | .bwd b, u => if u.getLast? = some b then some u.dropLast else none
  | .stay, u => some u

/-- The inverse movement. -/
def Mv.inv : Mv → Mv
  | .fwd b => .bwd b
  | .bwd b => .fwd b
  | .stay => .stay

/-- A trace, applied from left to right. -/
def tapp (ℓ : ℕ) : List Mv → List Bool → Option (List Bool)
  | [], u => some u
  | m :: p, u => (m.app ℓ u).bind (tapp ℓ p)

/-- The inverse trace. -/
def tinv (p : List Mv) : List Mv := (p.map Mv.inv).reverse

theorem Mv.app_len {ℓ : ℕ} {m : Mv} {u u' : List Bool} (h : m.app ℓ u = some u') :
    u.length ≤ u'.length + 1 ∧ u'.length ≤ u.length + 1 ∧ (u.length ≤ ℓ → u'.length ≤ ℓ) := by
  cases m with
  | fwd b =>
    simp only [Mv.app] at h
    by_cases h1 : u.length < ℓ
    · rw [ite_eq_left h1, Option.some.injEq] at h
      subst h
      simp only [List.length_append, List.length_singleton]
      omega
    · rw [ite_eq_right h1] at h
      exact absurd h (by simp)
  | bwd b =>
    simp only [Mv.app] at h
    by_cases h1 : u.getLast? = some b
    · rw [ite_eq_left h1, Option.some.injEq] at h
      subst h
      cases u with
      | nil => simp at h1
      | cons a l =>
        simp only [List.length_dropLast, List.length_cons]
        omega
    · rw [ite_eq_right h1] at h
      exact absurd h (by simp)
  | stay =>
    simp only [Mv.app, Option.some.injEq] at h
    subst h
    omega

theorem Mv.app_inv {ℓ : ℕ} {m : Mv} {u u' : List Bool} (hu : u.length ≤ ℓ)
    (h : m.app ℓ u = some u') : m.inv.app ℓ u' = some u := by
  cases m with
  | fwd b =>
    simp only [Mv.app] at h
    by_cases h1 : u.length < ℓ
    · rw [ite_eq_left h1, Option.some.injEq] at h
      subst h
      simp [Mv.inv, Mv.app]
    · rw [ite_eq_right h1] at h
      exact absurd h (by simp)
  | bwd b =>
    simp only [Mv.app] at h
    by_cases h1 : u.getLast? = some b
    · rw [ite_eq_left h1, Option.some.injEq] at h
      subst h
      have e := List.dropLast_append_getLast? b h1
      cases u with
      | nil => simp at h1
      | cons a l =>
        simp only [Mv.inv, Mv.app]
        rw [ite_eq_left (by simp only [List.length_dropLast, List.length_cons] at hu ⊢; omega), e]
    · rw [ite_eq_right h1] at h
      exact absurd h (by simp)
  | stay =>
    simp only [Mv.app, Option.some.injEq] at h
    subst h
    rfl

theorem tapp_append (ℓ : ℕ) : ∀ (p q : List Mv) (u : List Bool),
    tapp ℓ (p ++ q) u = (tapp ℓ p u).bind (tapp ℓ q)
  | [], q, u => by simp [tapp]
  | m :: p, q, u => by
    simp only [List.cons_append, tapp, Option.bind_assoc]
    congr 1
    funext u1
    exact tapp_append ℓ p q u1

theorem tapp_len {ℓ : ℕ} : ∀ (p : List Mv) {u u' : List Bool}, tapp ℓ p u = some u' →
    u.length ≤ u'.length + p.length ∧ u'.length ≤ u.length + p.length ∧
      (u.length ≤ ℓ → u'.length ≤ ℓ)
  | [], u, u', h => by
    simp only [tapp, Option.some.injEq] at h
    subst h
    simp
  | m :: p, u, u', h => by
    simp only [tapp] at h
    cases h1 : m.app ℓ u with
    | none =>
      rw [h1] at h
      simp at h
    | some u1 =>
      rw [h1, Option.bind_some] at h
      obtain ⟨a1, a2, a3⟩ := Mv.app_len h1
      obtain ⟨b1, b2, b3⟩ := tapp_len p h
      simp only [List.length_cons]
      exact ⟨by omega, by omega, fun hu => b3 (a3 hu)⟩

/-- Traces are partial bijections: `p⁻¹` undoes `p`. -/
theorem tapp_inv {ℓ : ℕ} : ∀ (p : List Mv) {u u' : List Bool}, u.length ≤ ℓ →
    tapp ℓ p u = some u' → tapp ℓ (tinv p) u' = some u
  | [], u, u', _, h => by
    simp only [tapp, Option.some.injEq] at h
    subst h
    simp [tinv, tapp]
  | m :: p, u, u', hu, h => by
    simp only [tapp] at h
    cases h1 : m.app ℓ u with
    | none =>
      rw [h1] at h
      simp at h
    | some u1 =>
      rw [h1, Option.bind_some] at h
      have hu1 := (Mv.app_len h1).2.2 hu
      have e : tinv (m :: p) = tinv p ++ [m.inv] := by simp [tinv]
      rw [e, tapp_append, tapp_inv p hu1 h, Option.bind_some]
      simp only [tapp, Mv.app_inv hu h1, Option.bind_some]

/-! ### The traces of the atoms of a formula -/

/-- For a binary guard `α` and a variable `z` of `α`: the other variable of `α`, and the
movement that leads from it to `z`. -/
def gmv : Fml τL ℕ → ℕ → ℕ × Mv
  | rel .R xs, z => if xs ⟨1, by decide⟩ = z then (xs ⟨0, by decide⟩, .fwd false)
      else (xs ⟨1, by decide⟩, .bwd false)
  | rel .S xs, z => if xs ⟨1, by decide⟩ = z then (xs ⟨0, by decide⟩, .fwd true)
      else (xs ⟨1, by decide⟩, .bwd true)
  | eq a b, z => if b = z then (a, .stay) else (b, .stay)
  | _, z => (z, .stay)

/-- The guard of a block matrix `α ∧ ψ`. -/
def guardOf : Fml τL ℕ → Fml τL ℕ
  | conj α _ => α
  | _ => eq 0 0

/-- The traces inside a block `∃ys(α ∧ ψ)`: a quantified variable `z` gets the trace of the other
variable of the guard, followed by the movement of the guard. -/
def extC (Γ : ℕ → List Mv) (ys : Finset ℕ) (φ : Fml τL ℕ) (z : ℕ) : List Mv :=
  if z ∈ ys then Γ (gmv (guardOf φ) z).1 ++ [(gmv (guardOf φ) z).2] else Γ z

/-- **Step 2**: the traces of the occurrences of the unary atom `U` in `χ`, when the free
variables of `χ` have the traces `Γ`. Closed blocks are skipped: Step 1 replaces them by truth
constants. -/
noncomputable def trs (U : LSym) : (ℕ → List Mv) → Fml τL ℕ → List (List Mv)
  | Γ, rel T xs => if T = U then (List.finRange (τL.arity T)).map (Γ ∘ xs) else []
  | _, eq _ _ => []
  | Γ, neg φ => trs U Γ φ
  | Γ, conj φ ψ => trs U Γ φ ++ trs U Γ ψ
  | Γ, ex ys φ => if (ex ys φ).freeVars = ∅ then [] else trs U (extC Γ ys φ) φ

/-- The first variable of an atom: the initial element of an outer block. -/
def initV : Fml τL ℕ → ℕ
  | rel T xs => xs ⟨0, T.ar_pos⟩
  | eq a _ => a
  | _ => 0

/-- The traces of the variables of a closed block `∃ys(α ∧ ψ)`: the empty trace for the first
variable of the guard, and the movement of the guard for the other one. -/
def topC (ys : Finset ℕ) (α : Fml τL ℕ) (z : ℕ) : List Mv :=
  if z ∈ ys ∧ z ≠ initV α then [(gmv α z).2] else []

/-- The `U`-traces of a closed block, from its initial element. -/
noncomputable def topTr (U : LSym) : Fml τL ℕ → List (List Mv)
  | ex ys (conj α ψ) => trs U (topC ys α) (conj α ψ)
  | _ => []

/-- **Step 4**: the candidate words `q(p⁻¹(ε))`, for the subformulas `η` and the pairs of a
`P`-trace `p` and a `Q`-trace `q` of `η`. -/
noncomputable def cand (ℓ : ℕ) (θ : Fml τL ℕ) : Finset (Option (List Bool)) :=
  θ.subF.biUnion fun η => ((topTr .P η).toFinset ×ˢ (topTr .Q η).toFinset).image
    fun pq => (tapp ℓ (tinv pq.1) []).bind (tapp ℓ pq.2)

theorem length_trs_le (U : LSym) : ∀ (Γ : ℕ → List Mv) (χ : Fml τL ℕ),
    (trs U Γ χ).length ≤ χ.size
  | Γ, rel T xs => by
    simp only [trs, size]
    split_ifs
    · simp only [List.length_map, List.length_finRange]
      omega
    · simp
  | Γ, eq a b => by simp [trs]
  | Γ, neg φ => by
    have := length_trs_le U Γ φ
    simp only [trs, size]
    omega
  | Γ, conj φ ψ => by
    have h1 := length_trs_le U Γ φ
    have h2 := length_trs_le U Γ ψ
    simp only [trs, size, List.length_append]
    omega
  | Γ, ex ys φ => by
    have := length_trs_le U (extC Γ ys φ) φ
    simp only [trs, size]
    split_ifs
    · simp
    · omega

theorem length_le_of_mem_trs (U : LSym) : ∀ (Γ : ℕ → List Mv) (L : ℕ),
    (∀ z, (Γ z).length ≤ L) → ∀ (χ : Fml τL ℕ), ∀ p ∈ trs U Γ χ, p.length ≤ L + χ.qr
  | Γ, L, hΓ, rel T xs, p, hp => by
    simp only [trs] at hp
    split_ifs at hp
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
      have := hΓ (xs i)
      simp only [qr, Function.comp_apply]
      omega
    · simp at hp
  | Γ, L, hΓ, eq a b, p, hp => by simp [trs] at hp
  | Γ, L, hΓ, neg φ, p, hp => by
    simp only [trs] at hp
    have := length_le_of_mem_trs U Γ L hΓ φ p hp
    simp only [qr]
    omega
  | Γ, L, hΓ, conj φ ψ, p, hp => by
    simp only [trs, List.mem_append] at hp
    simp only [qr]
    rcases hp with hp | hp
    · have := length_le_of_mem_trs U Γ L hΓ φ p hp
      omega
    · have := length_le_of_mem_trs U Γ L hΓ ψ p hp
      omega
  | Γ, L, hΓ, ex ys φ, p, hp => by
    simp only [trs] at hp
    split_ifs at hp
    · simp at hp
    · have hΓ' : ∀ z, (extC Γ ys φ z).length ≤ L + ys.card := by
        intro z
        unfold extC
        split_ifs with hz
        · simp only [List.length_append, List.length_singleton]
          have := hΓ (gmv (guardOf φ) z).1
          have := Finset.card_pos.2 ⟨z, hz⟩
          omega
        · have := hΓ z
          omega
      have := length_le_of_mem_trs U (extC Γ ys φ) (L + ys.card) hΓ' φ p hp
      simp only [qr]
      omega

theorem length_topTr_le (U : LSym) (η : Fml τL ℕ) : (topTr U η).length ≤ η.size := by
  match η with
  | ex ys (conj α ψ) =>
    have := length_trs_le U (topC ys α) (conj α ψ)
    simp only [topTr, size] at this ⊢
    omega
  | rel _ _ => simp [topTr]
  | eq _ _ => simp [topTr]
  | neg _ => simp [topTr]
  | conj _ _ => simp [topTr]
  | ex _ (rel _ _) => simp [topTr]
  | ex _ (eq _ _) => simp [topTr]
  | ex _ (neg _) => simp [topTr]
  | ex _ (ex _ _) => simp [topTr]

theorem length_le_of_mem_topTr (U : LSym) {η : Fml τL ℕ} {p : List Mv} (h : p ∈ topTr U η) :
    p.length ≤ η.qr := by
  match η, h with
  | ex ys (conj α ψ), h =>
    have hC : ∀ z, (topC ys α z).length ≤ ys.card := by
      intro z
      unfold topC
      split_ifs with hz
      · simp only [List.length_singleton]
        exact Finset.card_pos.2 ⟨z, hz.1⟩
      · simp
    have := length_le_of_mem_trs U (topC ys α) ys.card hC (conj α ψ) p h
    simp only [qr] at this ⊢
    omega
  | rel _ _, h => simp [topTr] at h
  | eq _ _, h => simp [topTr] at h
  | neg _, h => simp [topTr] at h
  | conj _ _, h => simp [topTr] at h
  | ex _ (rel _ _), h => simp [topTr] at h
  | ex _ (eq _ _), h => simp [topTr] at h
  | ex _ (neg _), h => simp [topTr] at h
  | ex _ (ex _ _), h => simp [topTr] at h

/-- **Step 4, counting**: at most `s³` candidate words. -/
theorem card_cand_le (ℓ : ℕ) (θ : Fml τL ℕ) : (cand ℓ θ).card ≤ θ.size ^ 3 := by
  unfold cand
  refine Finset.card_biUnion_le.trans ?_
  have h1 : ∀ η ∈ θ.subF, (((topTr .P η).toFinset ×ˢ (topTr .Q η).toFinset).image
      fun pq => (tapp ℓ (tinv pq.1) []).bind (tapp ℓ pq.2)).card ≤ θ.size * θ.size := by
    intro η hη
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    have hs := size_le_of_mem_subF hη
    exact Nat.mul_le_mul ((List.toFinset_card_le _).trans ((length_topTr_le _ η).trans hs))
      ((List.toFinset_card_le _).trans ((length_topTr_le _ η).trans hs))
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [Nat.nsmul_eq_mul]
  have := card_subF_le θ
  calc θ.subF.card * (θ.size * θ.size) ≤ θ.size * (θ.size * θ.size) :=
        Nat.mul_le_mul_right _ this
    _ = θ.size ^ 3 := by ring

/-! ### Step 3: matching the initial elements -/

/-- Keep (`k = false`) or exchange (`k = true`) the two copies. -/
def fl {ℓ : ℕ} (k : Bool) (e : Dm ℓ) : Dm ℓ := (e.1 ^^ k, e.2)

theorem fl_fl {ℓ : ℕ} (k : Bool) (e : Dm ℓ) : fl k (fl k e) = e := by
  simp [fl]

theorem fl_inj {ℓ : ℕ} {k : Bool} {e e' : Dm ℓ} : fl k e = fl k e' ↔ e = e' := by
  constructor
  · intro h
    rw [← fl_fl k e, h, fl_fl]
  · rintro rfl
    rfl

theorem xor_cancel {a b k : Bool} (h : (a ^^ k) = (b ^^ k)) : a = b := by
  cases a <;> cases b <;> cases k <;> simp_all

theorem edge_fl {ℓ : ℕ} {b k : Bool} {e e' : Dm ℓ} :
    edge b (fl k e) (fl k e') ↔ edge b e e' := by
  simp only [edge, fl]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨xor_cancel h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1], h2⟩

theorem fl_comp_upd {ℓ : ℕ} (k : Bool) (ys : Finset ℕ) (t s : ℕ → Dm ℓ) :
    fl k ∘ upd ys t s = upd ys (fl k ∘ t) (fl k ∘ s) := by
  funext z
  by_cases h : z ∈ ys <;> simp [upd, h]

/-- The free variables in `X` take values in the copy `c`, at the addresses their traces reach
from `v`. -/
def Inv {ℓ : ℕ} (Γ : ℕ → List Mv) (c : Bool) (v : List Bool) (s : ℕ → Dm ℓ)
    (X : Finset ℕ) : Prop :=
  ∀ z ∈ X, (s z).1 = c ∧ tapp ℓ (Γ z) v = some (s z).2.1

theorem initV_mem {α : Fml τL ℕ} (hα : α.IsAtomic) : initV α ∈ α.freeVars := by
  cases α with
  | rel T xs =>
    simp only [initV, freeVars, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨_, rfl⟩
  | eq a b => simp [initV, freeVars]
  | _ => exact hα.elim

/-- **Guards are deterministic**: if a guard over `σ₀` holds, the value of a variable of it is
reached from the value of the other variable by the movement `gmv`. -/
theorem guard_spec {α : Fml τL ℕ} (hα : α.IsAtomic) (hσ : α.syms ⊆ σ0) {x z : ℕ}
    (hx : x ∈ α.freeVars) (hz : z ∈ α.freeVars) (hxz : x ≠ z) :
    (gmv α z).1 = x ∧ ∀ {ℓ : ℕ} {pc : Bool} {w : List Bool} {priv : LSym → Dm ℓ → Prop}
      {s : ℕ → Dm ℓ}, Sat (treeI ℓ pc w priv) α s →
        (s z).1 = (s x).1 ∧ (gmv α z).2.app ℓ (s x).2.1 = some (s z).2.1 := by
  cases α with
  | rel T xs =>
    have hT : T ∈ σ0 := hσ (Set.mem_singleton T)
    simp only [σ0, Set.mem_insert_iff, Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · rw [fv_rel_two (by decide)] at hx hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hz
      rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
      · exact absurd rfl hxz
      · refine ⟨by simp [gmv], fun {ℓ pc w priv s} h => ?_⟩
        obtain ⟨e1, e2⟩ : edge false (s (xs ⟨0, by decide⟩)) (s (xs ⟨1, by decide⟩)) := h
        have hl := (s (xs ⟨1, by decide⟩)).2.2
        rw [e2, List.length_append, List.length_singleton] at hl
        refine ⟨e1, ?_⟩
        have hg : gmv (rel LSym.R xs) (xs ⟨1, by decide⟩) = (xs ⟨0, by decide⟩, .fwd false) := by
          simp [gmv]
        rw [hg]
        show (if (s (xs ⟨0, by decide⟩)).2.1.length < ℓ then
          some ((s (xs ⟨0, by decide⟩)).2.1 ++ [false]) else none) = some (s (xs ⟨1, by decide⟩)).2.1
        rw [ite_eq_left (Nat.lt_of_succ_le hl), e2]
      · have hne : xs ⟨1, by decide⟩ ≠ xs ⟨0, by decide⟩ := hxz
        refine ⟨by simp [gmv, hne], fun {ℓ pc w priv s} h => ?_⟩
        obtain ⟨e1, e2⟩ : edge false (s (xs ⟨0, by decide⟩)) (s (xs ⟨1, by decide⟩)) := h
        refine ⟨e1.symm, ?_⟩
        simp only [gmv, ite_eq_right hne, Mv.app]
        rw [e2, List.getLast?_concat, ite_eq_left rfl, List.dropLast_concat]
      · exact absurd rfl hxz
    · rw [fv_rel_two (by decide)] at hx hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hz
      rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
      · exact absurd rfl hxz
      · refine ⟨by simp [gmv], fun {ℓ pc w priv s} h => ?_⟩
        obtain ⟨e1, e2⟩ : edge true (s (xs ⟨0, by decide⟩)) (s (xs ⟨1, by decide⟩)) := h
        have hl := (s (xs ⟨1, by decide⟩)).2.2
        rw [e2, List.length_append, List.length_singleton] at hl
        refine ⟨e1, ?_⟩
        have hg : gmv (rel LSym.S xs) (xs ⟨1, by decide⟩) = (xs ⟨0, by decide⟩, .fwd true) := by
          simp [gmv]
        rw [hg]
        show (if (s (xs ⟨0, by decide⟩)).2.1.length < ℓ then
          some ((s (xs ⟨0, by decide⟩)).2.1 ++ [true]) else none) = some (s (xs ⟨1, by decide⟩)).2.1
        rw [ite_eq_left (Nat.lt_of_succ_le hl), e2]
      · have hne : xs ⟨1, by decide⟩ ≠ xs ⟨0, by decide⟩ := hxz
        refine ⟨by simp [gmv, hne], fun {ℓ pc w priv s} h => ?_⟩
        obtain ⟨e1, e2⟩ : edge true (s (xs ⟨0, by decide⟩)) (s (xs ⟨1, by decide⟩)) := h
        refine ⟨e1.symm, ?_⟩
        simp only [gmv, ite_eq_right hne, Mv.app]
        rw [e2, List.getLast?_concat, ite_eq_left rfl, List.dropLast_concat]
      · exact absurd rfl hxz
    · rw [fv_rel_one rfl] at hx hz
      simp only [Finset.mem_singleton] at hx hz
      exact absurd (hx.trans hz.symm) hxz
    · rw [fv_rel_one rfl] at hx hz
      simp only [Finset.mem_singleton] at hx hz
      exact absurd (hx.trans hz.symm) hxz
  | eq a b =>
    simp only [freeVars, Finset.mem_insert, Finset.mem_singleton] at hx hz
    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
    · exact absurd rfl hxz
    · refine ⟨by simp [gmv], fun {ℓ pc w priv s} h => ?_⟩
      have h' : s x = s z := h
      simp [gmv, Mv.app, h']
    · have hne : x ≠ z := hxz
      refine ⟨by simp [gmv, hne], fun {ℓ pc w priv s} h => ?_⟩
      have h' : s z = s x := h
      simp [gmv, Mv.app, h', hne]
    · exact absurd rfl hxz
  | _ => exact hα.elim

/-- **Step 3**: at the address `v`, keeping the copies is sound if no `P`-trace reaches the root
(`k = false`), and exchanging them is sound if no `Q`-trace reaches `w` (`k = true`). -/
theorem sim {ℓ : ℕ} {w : List Bool} (v : List Bool) (k : Bool) (χ : Fml τL ℕ) :
    ∀ (Γ : ℕ → List Mv), χ.IsGF → χ.syms ⊆ σ0 →
      (∀ η ∈ χ.subF, η.freeVars = ∅ → ∀ s, (Sat (IA ℓ w) η s ↔ Sat (IB ℓ w) η s)) →
      (k = false → ∀ p ∈ trs .P Γ χ, tapp ℓ p v ≠ some []) →
      (k = true → ∀ q ∈ trs .Q Γ χ, tapp ℓ q v ≠ some w) →
      ∀ (c : Bool) (s : ℕ → Dm ℓ), Inv Γ c v s χ.freeVars →
        (Sat (IA ℓ w) χ s ↔ Sat (IB ℓ w) χ (fl k ∘ s)) := by
  induction χ with
  | rel T xs =>
    intro Γ _ hσ _ hP hQ c s hinv
    have hT : T ∈ σ0 := hσ (Set.mem_singleton T)
    simp only [σ0, Set.mem_insert_iff, Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · show edge false (s (xs ⟨0, by decide⟩)) (s (xs ⟨1, by decide⟩)) ↔
        edge false (fl k (s (xs ⟨0, by decide⟩))) (fl k (s (xs ⟨1, by decide⟩)))
      exact edge_fl.symm
    · show edge true (s (xs ⟨0, by decide⟩)) (s (xs ⟨1, by decide⟩)) ↔
        edge true (fl k (s (xs ⟨0, by decide⟩))) (fl k (s (xs ⟨1, by decide⟩)))
      exact edge_fl.symm
    · have hz : xs ⟨0, by decide⟩ ∈ (rel LSym.P xs : Fml τL ℕ).freeVars := by
        rw [fv_rel_one rfl]
        exact Finset.mem_singleton_self _
      obtain ⟨h1, h2⟩ := hinv _ hz
      have hmem : Γ (xs ⟨0, by decide⟩) ∈ trs .P Γ (rel LSym.P xs) := by
        simp only [trs]
        exact List.mem_map.2 ⟨⟨0, by decide⟩, List.mem_finRange _, rfl⟩
      show ((s (xs ⟨0, by decide⟩)).1 = false ∧ (s (xs ⟨0, by decide⟩)).2.1 = []) ↔
        ((fl k (s (xs ⟨0, by decide⟩))).1 = true ∧ (fl k (s (xs ⟨0, by decide⟩))).2.1 = [])
      cases k
      · have hne := hP rfl _ hmem
        rw [h2] at hne
        have : (s (xs ⟨0, by decide⟩)).2.1 ≠ [] := fun h => hne (by rw [h])
        simp only [fl, this, and_false]
      · simp only [fl]
        cases (s (xs ⟨0, by decide⟩)).1 <;> simp
    · have hz : xs ⟨0, by decide⟩ ∈ (rel LSym.Q xs : Fml τL ℕ).freeVars := by
        rw [fv_rel_one rfl]
        exact Finset.mem_singleton_self _
      obtain ⟨h1, h2⟩ := hinv _ hz
      have hmem : Γ (xs ⟨0, by decide⟩) ∈ trs .Q Γ (rel LSym.Q xs) := by
        simp only [trs]
        exact List.mem_map.2 ⟨⟨0, by decide⟩, List.mem_finRange _, rfl⟩
      show ((s (xs ⟨0, by decide⟩)).1 = true ∧ (s (xs ⟨0, by decide⟩)).2.1 = w) ↔
        ((fl k (s (xs ⟨0, by decide⟩))).1 = true ∧ (fl k (s (xs ⟨0, by decide⟩))).2.1 = w)
      cases k
      · simp [fl]
      · have hne := hQ rfl _ hmem
        rw [h2] at hne
        have : (s (xs ⟨0, by decide⟩)).2.1 ≠ w := fun h => hne (by rw [h])
        simp only [fl, this, and_false]
  | eq a b =>
    intro Γ _ _ _ _ _ c s _
    show s a = s b ↔ fl k (s a) = fl k (s b)
    exact fl_inj.symm
  | neg φ ih =>
    intro Γ hgf hσ hag hP hQ c s hinv
    have hgf' : φ.IsGF := by cases hgf; assumption
    simp only [trs] at hP hQ
    simp only [freeVars] at hinv
    simp only [sat_neg]
    rw [ih Γ hgf' hσ (fun η hη => hag η (by simp only [subF]; exact Finset.mem_insert_of_mem hη))
      hP hQ c s hinv]
  | conj φ ψ ih1 ih2 =>
    intro Γ hgf hσ hag hP hQ c s hinv
    obtain ⟨hg1, hg2⟩ : φ.IsGF ∧ ψ.IsGF := by
      cases hgf
      exact ⟨‹_›, ‹_›⟩
    simp only [trs, List.mem_append] at hP hQ
    simp only [freeVars] at hinv
    simp only [sat_conj]
    rw [ih1 Γ hg1 (fun T hT => hσ (Or.inl hT))
        (fun η hη => hag η (by simp only [subF, Finset.mem_insert, Finset.mem_union]; tauto))
        (fun hk p hp => hP hk p (Or.inl hp)) (fun hk q hq => hQ hk q (Or.inl hq)) c s
        (fun z hz => hinv z (Finset.mem_union_left _ hz)),
      ih2 Γ hg2 (fun T hT => hσ (Or.inr hT))
        (fun η hη => hag η (by simp only [subF, Finset.mem_insert, Finset.mem_union]; tauto))
        (fun hk p hp => hP hk p (Or.inr hp)) (fun hk q hq => hQ hk q (Or.inr hq)) c s
        (fun z hz => hinv z (Finset.mem_union_right _ hz))]
  | ex ys φ ih =>
    intro Γ hgf hσ hag hP hQ c s hinv
    by_cases hcl : (ex ys φ).freeVars = ∅
    · rw [hag _ (self_mem_subF _) hcl s]
      exact sat_of_sentence hcl _ _
    · simp only [trs, ite_eq_right hcl] at hP hQ
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hcl
      obtain ⟨α, ψ, rfl, hα, hψ, hψα, hys⟩ := isGF_ex_inv hgf
      have hfv : (ex ys (conj α ψ)).freeVars = α.freeVars \ ys := by
        simp only [freeVars, Finset.union_eq_left.2 hψα]
      have hfvb : (conj α ψ).freeVars = α.freeVars := by
        simp only [freeVars, Finset.union_eq_left.2 hψα]
      rw [hfv] at hinv hx
      obtain ⟨hxα, hxy⟩ := Finset.mem_sdiff.1 hx
      have hσα : α.syms ⊆ σ0 := fun T hT => hσ (Or.inl hT)
      have hkey : ∀ s1 : ℕ → Dm ℓ, (∀ z, z ∉ ys → s1 z = s z) →
          (∀ z ∈ ys, z ∈ α.freeVars → (s1 z).1 = (s1 x).1 ∧
            (gmv α z).2.app ℓ (s1 x).2.1 = some (s1 z).2.1) →
          Inv (extC Γ ys (conj α ψ)) c v s1 (conj α ψ).freeVars := by
        intro s1 hout hin z hz
        rw [hfvb] at hz
        by_cases hzy : z ∈ ys
        · have hxz : x ≠ z := fun h => hxy (h ▸ hzy)
          have hg := (guard_spec hα hσα hxα hz hxz).1
          obtain ⟨e1, e2⟩ := hin z hzy hz
          obtain ⟨i1, i2⟩ := hinv x (Finset.mem_sdiff.2 ⟨hxα, hxy⟩)
          have hsx : s1 x = s x := hout x hxy
          refine ⟨by rw [e1, hsx, i1], ?_⟩
          simp only [extC, ite_eq_left hzy, guardOf, hg]
          rw [tapp_append, i2, Option.bind_some, ← hsx]
          simp only [tapp]
          rw [e2, Option.bind_some]
        · have hzx : z ∈ α.freeVars \ ys := Finset.mem_sdiff.2 ⟨hz, hzy⟩
          obtain ⟨i1, i2⟩ := hinv z hzx
          simp only [extC, ite_eq_right hzy]
          rw [hout z hzy]
          exact ⟨i1, i2⟩
      have ih' := ih (extC Γ ys (conj α ψ)) (.conj (isGF_of_atomic hα) hψ) hσ
        (fun η hη => hag η (by simp only [subF]; exact Finset.mem_insert_of_mem hη)) hP hQ c
      simp only [sat_ex]
      constructor
      · rintro ⟨t, ht⟩
        have hα1 : Sat (IA ℓ w) α (upd ys t s) := (sat_conj.1 ht).1
        have hinv1 := hkey (upd ys t s) (fun z hz => upd_of_not_mem hz)
          (fun z hzy hz => (guard_spec hα hσα hxα hz (fun h => hxy (h ▸ hzy))).2 hα1)
        refine ⟨fl k ∘ t, ?_⟩
        rw [← fl_comp_upd]
        exact (ih' _ hinv1).1 ht
      · rintro ⟨t, ht⟩
        have he : fl k ∘ upd ys (fl k ∘ t) s = upd ys t (fl k ∘ s) := by
          rw [fl_comp_upd]
          congr 1
          funext z
          simp [fl_fl]
        rw [← he] at ht
        have hα1 : Sat (IB ℓ w) α (fl k ∘ upd ys (fl k ∘ t) s) := (sat_conj.1 ht).1
        have hinv1 := hkey (upd ys (fl k ∘ t) s) (fun z hz => upd_of_not_mem hz)
          (fun z hzy hz => by
            obtain ⟨g1, g2⟩ := (guard_spec hα hσα hxα hz (fun h => hxy (h ▸ hzy))).2 hα1
            simp only [Function.comp_apply, fl] at g1 g2
            exact ⟨xor_cancel g1, g2⟩)
        exact ⟨fl k ∘ t, (ih' _ hinv1).2 ht⟩

/-- **Step 3 for the outer block**: if no address `v` has both a `P`-trace reaching the root and a
`Q`-trace reaching `w`, a closed block whose proper closed subformulas agree on `A_w` and `B_w`
agrees on them too. -/
theorem top_sim {ℓ : ℕ} {w : List Bool} {ys : Finset ℕ} {α ψ : Fml τL ℕ}
    (hgf : (ex ys (conj α ψ)).IsGF) (hσ : (ex ys (conj α ψ)).syms ⊆ σ0)
    (hcl : (ex ys (conj α ψ)).freeVars = ∅)
    (hag : ∀ η ∈ (conj α ψ).subF, η.freeVars = ∅ → ∀ s,
      (Sat (IA ℓ w) η s ↔ Sat (IB ℓ w) η s))
    (hw : ∀ v : List Bool, v.length ≤ ℓ → ∀ p ∈ topTr .P (ex ys (conj α ψ)),
      ∀ q ∈ topTr .Q (ex ys (conj α ψ)), tapp ℓ p v = some [] → tapp ℓ q v ≠ some w)
    (s : ℕ → Dm ℓ) :
    Sat (IA ℓ w) (ex ys (conj α ψ)) s ↔ Sat (IB ℓ w) (ex ys (conj α ψ)) s := by
  obtain ⟨α', ψ', he, hα, hψ, hψα, hys⟩ := isGF_ex_inv hgf
  obtain ⟨rfl, rfl⟩ := Fml.conj.inj he
  have hfv : (conj α ψ).freeVars = α.freeVars := by
    simp only [freeVars, Finset.union_eq_left.2 hψα]
  have hαys : α.freeVars ⊆ ys := by
    have h0 : (ex ys (conj α ψ)).freeVars = α.freeVars \ ys := by
      simp only [freeVars, Finset.union_eq_left.2 hψα]
    rw [h0] at hcl
    exact Finset.sdiff_eq_empty_iff_subset.1 hcl
  have hσα : α.syms ⊆ σ0 := fun T hT => hσ (Or.inl hT)
  have ha : initV α ∈ α.freeVars := initV_mem hα
  have hgfb : (conj α ψ).IsGF := .conj (isGF_of_atomic hα) hψ
  have hσb : (conj α ψ).syms ⊆ σ0 := hσ
  -- the choice of the matching at the address `v`
  have hk : ∀ v : List Bool, v.length ≤ ℓ →
      ((decide (∃ p ∈ topTr .P (ex ys (conj α ψ)), tapp ℓ p v = some [])) = false →
        ∀ p ∈ trs .P (topC ys α) (conj α ψ), tapp ℓ p v ≠ some []) ∧
      ((decide (∃ p ∈ topTr .P (ex ys (conj α ψ)), tapp ℓ p v = some [])) = true →
        ∀ q ∈ trs .Q (topC ys α) (conj α ψ), tapp ℓ q v ≠ some w) := by
    intro v hv
    constructor
    · intro h p hp hpv
      have : decide (∃ p ∈ topTr .P (ex ys (conj α ψ)), tapp ℓ p v = some []) = true :=
        decide_eq_true ⟨p, hp, hpv⟩
      rw [this] at h
      exact Bool.noConfusion h
    · intro h q hq hqv
      obtain ⟨p, hp, hpv⟩ := of_decide_eq_true h
      exact hw v hv p hp q hq hpv hqv
  -- the invariant at the initial element
  have hinv0 : ∀ s1 : ℕ → Dm ℓ, (∀ z ∈ α.freeVars, z ≠ initV α → (s1 z).1 = (s1 (initV α)).1 ∧
      (gmv α z).2.app ℓ (s1 (initV α)).2.1 = some (s1 z).2.1) →
      Inv (topC ys α) (s1 (initV α)).1 (s1 (initV α)).2.1 s1 (conj α ψ).freeVars := by
    intro s1 h z hz
    rw [hfv] at hz
    by_cases hza : z = initV α
    · rw [hza]
      refine ⟨rfl, ?_⟩
      simp [topC, tapp]
    · obtain ⟨g1, g2⟩ := h z hz hza
      refine ⟨g1, ?_⟩
      simp only [topC, ite_eq_left (And.intro (hαys hz) hza), tapp]
      rw [g2, Option.bind_some]
  rw [sat_closed_block (by rw [hfv]; exact hαys) s, sat_closed_block (by rw [hfv]; exact hαys) s]
  constructor
  · rintro ⟨s1, h1⟩
    obtain ⟨hk1, hk2⟩ := hk _ (s1 (initV α)).2.2
    have hinv := hinv0 s1 fun z hz hza =>
      (guard_spec hα hσα ha hz (Ne.symm hza)).2 (sat_conj.1 h1).1
    exact ⟨_, (sim _ _ (conj α ψ) (topC ys α) hgfb hσb hag hk1 hk2 _ s1 hinv).1 h1⟩
  · rintro ⟨s2, h2⟩
    obtain ⟨hk1, hk2⟩ := hk _ (s2 (initV α)).2.2
    set k := decide (∃ p ∈ topTr .P (ex ys (conj α ψ)), tapp ℓ p (s2 (initV α)).2.1 = some [])
    have he : fl k ∘ (fl k ∘ s2) = s2 := by
      funext z
      simp [fl_fl]
    have hinv := hinv0 (fl k ∘ s2) fun z hz hza => by
      obtain ⟨g1, g2⟩ := (guard_spec hα hσα ha hz (Ne.symm hza)).2 (sat_conj.1 h2).1
      simp only [Function.comp_apply, fl]
      exact ⟨by rw [g1], g2⟩
    have := sim (s2 (initV α)).2.1 k (conj α ψ) (topC ys α) hgfb hσb hag hk1 hk2 _ _ hinv
    rw [he] at this
    exact ⟨_, this.2 h2⟩

/-- **Steps 1 and 4**: a distinguishing closed subformula yields a candidate `P`/`Q`-trace pair
for `w`, and the two traces together are at least as long as `w`. -/
theorem trace_core {ℓ : ℕ} {w : List Bool} (hwl : w.length = ℓ) {θ : Fml τL ℕ}
    (hθ : θ.IsGF) (hσ : θ.syms ⊆ σ0) : ∀ n : ℕ, ∀ η ∈ θ.subF, η.size ≤ n →
      η.freeVars = ∅ → (∃ s, ¬ (Sat (IA ℓ w) η s ↔ Sat (IB ℓ w) η s)) →
        some w ∈ cand ℓ θ ∧ ℓ ≤ 2 * θ.qr := by
  intro n
  induction n with
  | zero =>
    intro η _ hη
    have := size_pos η
    omega
  | succ n ih =>
    intro η hηθ hηn hcl hdist
    by_cases hmin : ∃ η' ∈ η.subF, η' ≠ η ∧ η'.freeVars = ∅ ∧
        ∃ s, ¬ (Sat (IA ℓ w) η' s ↔ Sat (IB ℓ w) η' s)
    · obtain ⟨η', hη', hne, hcl', hd'⟩ := hmin
      exact ih η' (subF_subset_of_mem hηθ hη')
        (by have := size_lt_of_mem_subF_ne hη' hne; omega) hcl' hd'
    · push Not at hmin
      obtain ⟨s, hs⟩ := hdist
      have hgf : η.IsGF := hθ.of_mem_sub (mem_subF.1 hηθ)
      have hση : η.syms ⊆ σ0 := (syms_subset_of_mem_sub (mem_subF.1 hηθ)).trans hσ
      cases η with
      | rel T xs => exact absurd hcl (fv_rel_ne_empty T xs)
      | eq a b => exact absurd hcl (by simp [freeVars])
      | neg φ =>
        have hφ : φ ∈ (neg φ).subF := by
          simp only [subF]
          exact Finset.mem_insert_of_mem (self_mem_subF φ)
        have hne : φ ≠ neg φ := fun h => by
          have := congrArg Fml.size h
          simp only [size] at this
          omega
        exact absurd (by simp only [sat_neg]; rw [hmin φ hφ hne hcl s]) hs
      | conj φ ψ =>
        have hcl' : φ.freeVars = ∅ ∧ ψ.freeVars = ∅ := by
          simpa [freeVars, Finset.union_eq_empty] using hcl
        have hφ : φ ∈ (conj φ ψ).subF := by
          simp only [subF, Finset.mem_insert, Finset.mem_union]
          exact Or.inr (Or.inl (self_mem_subF φ))
        have hψ : ψ ∈ (conj φ ψ).subF := by
          simp only [subF, Finset.mem_insert, Finset.mem_union]
          exact Or.inr (Or.inr (self_mem_subF ψ))
        have hne1 : φ ≠ conj φ ψ := fun h => by
          have := congrArg Fml.size h
          simp only [size] at this
          omega
        have hne2 : ψ ≠ conj φ ψ := fun h => by
          have := congrArg Fml.size h
          simp only [size] at this
          omega
        exact absurd (by
          simp only [sat_conj]
          rw [hmin φ hφ hne1 hcl'.1 s, hmin ψ hψ hne2 hcl'.2 s]) hs
      | ex ys φ =>
        obtain ⟨α, ψ, rfl, -, -, -, -⟩ := isGF_ex_inv hgf
        have hex : ∃ v : List Bool, v.length ≤ ℓ ∧ ∃ p ∈ topTr .P (ex ys (conj α ψ)),
            ∃ q ∈ topTr .Q (ex ys (conj α ψ)), tapp ℓ p v = some [] ∧ tapp ℓ q v = some w := by
          by_contra hne
          push Not at hne
          refine hs (top_sim hgf hση hcl (fun η' hη' hcl' => ?_) hne s)
          have h1 : η' ∈ (ex ys (conj α ψ)).subF := by
            simp only [subF]
            exact Finset.mem_insert_of_mem hη'
          have h2 : η' ≠ ex ys (conj α ψ) := fun h => by
            have := size_le_of_mem_subF hη'
            rw [h] at this
            simp only [size] at this
            omega
          exact hmin η' h1 h2 hcl'
        obtain ⟨v, hv, p, hp, q, hq, hpv, hqv⟩ := hex
        constructor
        · refine Finset.mem_biUnion.2 ⟨_, hηθ, Finset.mem_image.2 ⟨(p, q),
            Finset.mem_product.2 ⟨List.mem_toFinset.2 hp, List.mem_toFinset.2 hq⟩, ?_⟩⟩
          simp only
          rw [tapp_inv p hv hpv, Option.bind_some, hqv]
        · have hpl := length_le_of_mem_topTr _ hp
          have hql := length_le_of_mem_topTr _ hq
          have h1 := (tapp_len p hpv).1
          have h2 := (tapp_len q hqv).2.1
          have h3 := qr_le_of_mem_subF hηθ
          simp only [List.length_nil] at h1
          omega

/-- **005, Lemma `int:lem:trace`**: for a GF sentence `θ` over `σ₀` of size `s`, the structures
`A_w` and `B_w` disagree on `θ` for at most `s³` words `w ∈ {R,S}^ℓ`, and if they disagree for
some `w` then `qr(θ) ≥ ℓ / 2`. -/
theorem trace_lemma {ℓ : ℕ} {θ : Fml τL ℕ} (hθ : θ.IsGF) (hs : θ.IsSentence)
    (hσ : θ.syms ⊆ σ0) :
    ((words ℓ).filter fun w => Dist ℓ w θ).card ≤ θ.size ^ 3 ∧
      ∀ w ∈ words ℓ, Dist ℓ w θ → ℓ ≤ 2 * θ.qr := by
  have hc : ∀ w ∈ words ℓ, Dist ℓ w θ → some w ∈ cand ℓ θ ∧ ℓ ≤ 2 * θ.qr := fun w hw hd =>
    trace_core (length_of_mem_words hw) hθ hσ θ.size θ (self_mem_subF θ) le_rfl hs ⟨_, hd⟩
  refine ⟨?_, fun w hw hd => (hc w hw hd).2⟩
  refine le_trans ?_ (card_cand_le ℓ θ)
  refine Finset.card_le_card_of_injOn some (fun w hw => ?_) (fun a _ b _ h => Option.some.inj h)
  obtain ⟨hw, hd⟩ := Finset.mem_filter.1 hw
  exact (hc w hw hd).1

end UGF

end Dissertation
