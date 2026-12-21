import Dissertation.SCL.Bounded.Defs
import Dissertation.PF.Defs

/-!
# Lazy evaluation of `∀SO` formulas (manuscript 012, Lemma `ord:uso`, abstract part)

Let `Ψ = ∀X̄ θ` with `θ` first order. This file proves that `Ψ` holds iff the Verifier wins a game
with restarts whose positions are *histories*: lists of records `(key, value)`. Histories are lists
here; `Sim.lean` codes them as elements of a well-order.

A round evaluates `θ` from the initial assignment `s₀` (`RW`).
* The Verifier chooses at `∨` and `∃` in positive polarity, and at `∧` and `∀` in negative polarity.
* At the other connectives the Falsifier chooses, and the choice is recorded under the key
  `keyN π regs`: the path `π` of the node and the values `regs` of the quantified variables. A choice
  that contradicts a recorded one loses at once (`Conf`).
* At a first-order literal the round ends. The Verifier wins if the literal is true; otherwise the
  game restarts with the current history.
* At a literal `Xᵢ(ȳ)` the Verifier wins if the history records the value that makes it true.
  Otherwise the opposite value is recorded under `keyX i ȳ` and the game restarts.

The Verifier wins iff the empty history lies in the least fixed point of the round operator (`lfpP`).
`lazy_iff`: on a countable domain with two distinct elements `z ≠ o` (which encode bits), this holds
iff `θ` is true under every interpretation of `X̄`.

* If `θ` is false under `P`, the Falsifier answers by `P` and by a positional falsifying strategy
  (`fc`). Every history it produces stays outside the fixed point (`round_fal`).
* If `θ` is true under every `P` but the Verifier does not win, the Falsifier survives every round
  (`round_trap`). In round `k` the Verifier plays the `k`-th finite sequence of choices. The
  Falsifier's answers never conflict, so they define `P` and a strategy `σ`. The Verifier's winning
  play against `σ` in `θ(P)` (`win`) is played in some round, and there it reaches a literal that the
  history makes false: a contradiction.

**Reorganization.** The manuscript Skolemizes the complement `∃X̄ ¬θ`, and the Falsifier supplies
truth values and function values. Here the Falsifier's first-order choices are recorded instead,
under keys made of the node and the registers. This makes its strategy positional and replaces the
Skolem functions. As in the manuscript, the Verifier loses an infinite play.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace Bounded

namespace Lazy

open SCL SCL.Formula

variable {A : Type u}

/-! ### Keys and records -/

section Keys

variable (z o : A)

/-- A bit as an element. -/
def valB : Bool → A
  | false => z
  | true => o

open Classical in
/-- The truth value of a proposition as an element. -/
noncomputable def valP (p : Prop) : A := if p then o else z

/-- The one-hot code of `i < n`. -/
def onehot (n : ℕ) (i : Fin n) : List A := List.ofFn fun j : Fin n => if j = i then o else z

/-- The key of a choice of the Falsifier at the node at path `π`, with registers `regs`. -/
def keyN (π : List Bool) (regs : List A) : List A := z :: (π.map (valB z o) ++ regs)

/-- The key of the atom `Xᵢ(ȳ)`. -/
def keyX {n : ℕ} (i : Fin n) (l : List A) : List A := o :: (onehot z o n i ++ l)

variable {z o}

theorem valB_injective (h : z ≠ o) : Function.Injective (valB z o) := by
  intro a b hab
  cases a <;> cases b
  · rfl
  · exact absurd hab h
  · exact absurd hab.symm h
  · rfl

theorem valP_eq_valB {p : Prop} {b : Bool} (h : p ↔ b = true) : valP z o p = valB z o b := by
  cases b <;> simp_all [valP, valB]

theorem onehot_injective (h : z ≠ o) (n : ℕ) : Function.Injective (onehot z o n) := by
  intro i j hij
  by_contra hne
  have := congrFun (List.ofFn_injective hij) i
  rw [ite_eq_left rfl, ite_eq_right hne] at this
  exact h this.symm

theorem keyN_inj (h : z ≠ o) {π π' : List Bool} {regs regs' : List A}
    (hl : regs.length = regs'.length) (he : keyN z o π regs = keyN z o π' regs') :
    π = π' ∧ regs = regs' := by
  unfold keyN at he
  have he' := (List.cons.inj he).2
  have hlen : (π.map (valB z o)).length = (π'.map (valB z o)).length := by
    have := congrArg List.length he'
    simp only [List.length_append, List.length_map] at this ⊢
    omega
  obtain ⟨h1, h2⟩ := List.append_inj he' hlen
  exact ⟨List.map_injective_iff.2 (valB_injective h) h1, h2⟩

theorem keyX_inj (h : z ≠ o) {n : ℕ} {i i' : Fin n} {l l' : List A}
    (he : keyX z o i l = keyX z o i' l') : i = i' ∧ l = l' := by
  unfold keyX at he
  obtain ⟨h1, h2⟩ := List.append_inj (List.cons.inj he).2 (by simp [onehot])
  exact ⟨onehot_injective h n h1, h2⟩

theorem keyN_ne_keyX (h : z ≠ o) {n : ℕ} (π : List Bool) (regs : List A) (i : Fin n)
    (l : List A) : keyN z o π regs ≠ keyX z o i l := fun he => h (List.cons.inj he).1

end Keys

/-- A record: a key and a value. -/
abbrev Rec (A : Type u) := List A × A

/-- The history `H` records a value other than `v` under the key `κ`. -/
def Conf (H : List (Rec A)) (κ : List A) (v : A) : Prop := ∃ w, (κ, w) ∈ H ∧ w ≠ v

/-- Every key has at most one recorded value. -/
def CF (H : List (Rec A)) : Prop := ∀ κ v w, (κ, v) ∈ H → (κ, w) ∈ H → v = w

theorem cf_nil : CF ([] : List (Rec A)) := fun _ _ _ h => absurd h List.not_mem_nil

theorem cf_cons {H : List (Rec A)} {κ : List A} {v : A} (hH : CF H) (hc : ¬ Conf H κ v) :
    CF ((κ, v) :: H) := by
  have key : ∀ w, (κ, w) ∈ H → w = v := fun w hw => by
    by_contra hne
    exact hc ⟨w, hw, hne⟩
  intro κ' a b ha hb
  rw [List.mem_cons] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · rw [Prod.mk.injEq] at ha hb
    rw [ha.2, hb.2]
  · rw [Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    exact (key b hb).symm
  · rw [Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact key a ha
  · exact hH κ' a b ha hb

theorem iff_not_bool {p : Prop} {b : Bool} (h : ¬ (p ↔ b = true)) : p ↔ (!b) = true := by
  cases b <;> simp_all

theorem not_iff_not_bool {p : Prop} {b : Bool} (h : ¬ (¬ p ↔ b = true)) : ¬ (p ↔ (!b) = true) := by
  cases b <;> simp_all

theorem iff_neg_bool {p : Prop} {b : Bool} (h : ¬ p ↔ b = true) : p ↔ (!b) = true := by
  cases b <;> simp_all

/-! ### Quantified variables -/

section Vars

variable {τ : Vocab}

/-- The quantified variables of a formula. -/
def qvars : Formula τ ℕ → List ℕ
  | .neg φ => qvars φ
  | .conj φ ψ => qvars φ ++ qvars ψ
  | .disj φ ψ => qvars φ ++ qvars ψ
  | .ex x φ => x :: qvars φ
  | .all x φ => x :: qvars φ
  | .label _ φ => qvars φ
  | _ => []

/-- Every quantified variable lies in `vars`. -/
def BoundIn (vars : List ℕ) : Formula τ ℕ → Prop
  | .neg φ => BoundIn vars φ
  | .conj φ ψ => BoundIn vars φ ∧ BoundIn vars ψ
  | .disj φ ψ => BoundIn vars φ ∧ BoundIn vars ψ
  | .ex x φ => x ∈ vars ∧ BoundIn vars φ
  | .all x φ => x ∈ vars ∧ BoundIn vars φ
  | .label _ φ => BoundIn vars φ
  | _ => True

theorem boundIn_of_subset {vars : List ℕ} :
    ∀ φ : Formula τ ℕ, (∀ x ∈ qvars φ, x ∈ vars) → BoundIn vars φ
  | .rel _ _, _ => trivial
  | .eq _ _, _ => trivial
  | .claim _, _ => trivial
  | .neg φ, h => boundIn_of_subset φ h
  | .conj φ ψ, h => ⟨boundIn_of_subset φ fun x hx => h x (List.mem_append_left _ hx),
      boundIn_of_subset ψ fun x hx => h x (List.mem_append_right _ hx)⟩
  | .disj φ ψ, h => ⟨boundIn_of_subset φ fun x hx => h x (List.mem_append_left _ hx),
      boundIn_of_subset ψ fun x hx => h x (List.mem_append_right _ hx)⟩
  | .ex x φ, h => ⟨h x List.mem_cons_self,
      boundIn_of_subset φ fun y hy => h y (List.mem_cons_of_mem _ hy)⟩
  | .all x φ, h => ⟨h x List.mem_cons_self,
      boundIn_of_subset φ fun y hy => h y (List.mem_cons_of_mem _ hy)⟩
  | .label _ φ, h => boundIn_of_subset φ h

theorem boundIn_qvars (φ : Formula τ ℕ) : BoundIn (qvars φ) φ :=
  boundIn_of_subset φ fun _ h => h

end Vars

theorem updL_map_apply : ∀ (vars : List ℕ) (t s : ℕ → A) (v : ℕ),
    PF.updL t vars (vars.map s) v = if v ∈ vars then s v else t v
  | [], t, s, v => by simp
  | x :: xs, t, s, v => by
    rw [List.map_cons, PF.updL_cons_cons, updL_map_apply xs]
    by_cases hv : v ∈ xs
    · simp [hv]
    · by_cases hvx : v = x
      · subst hvx
        simp [hv]
      · simp [hv, hvx]

theorem updL_map_self (vars : List ℕ) (t s : ℕ → A) (h : ∀ v, v ∉ vars → s v = t v) :
    PF.updL t vars (vars.map s) = s := by
  funext v
  rw [updL_map_apply]
  split_ifs with hv
  · rfl
  · exact (h v hv).symm

/-! ### The least fixed point of a predicate transformer -/

/-- The least fixed point of `F`: the intersection of all predicates closed under `F`. -/
def lfpP {X : Type u} (F : (X → Prop) → X → Prop) (x : X) : Prop :=
  ∀ Q : X → Prop, (∀ y, F Q y → Q y) → Q x

theorem lfpP_least {X : Type u} {F : (X → Prop) → X → Prop} {Q : X → Prop}
    (hQ : ∀ y, F Q y → Q y) {x : X} (h : lfpP F x) : Q x :=
  h Q hQ

theorem lfpP_pre {X : Type u} {F : (X → Prop) → X → Prop}
    (hF : ∀ Q Q' : X → Prop, (∀ y, Q y → Q' y) → ∀ y, F Q y → F Q' y) {x : X}
    (h : F (lfpP F) x) : lfpP F x :=
  fun Q hQ => hQ x (hF _ _ (fun _ hy => hy Q hQ) x h)

/-! ### The game -/

section Game

variable {τ : Vocab} {n : ℕ} {ar : Fin n → ℕ} (I : τ.Interp A) (vars : List ℕ) (z o : A)

/-- **One round** of the lazy game at the node `φ` (path `π`, polarity `pol`), under the
assignment `s`, with history `H`. A restart with history `H'` is `Q H'`. -/
def RW (Q : List (Rec A) → Prop) :
    Formula (τ.extN ar) ℕ → Bool → List Bool → (ℕ → A) → List (Rec A) → Prop
  | .rel (.inl R) xs, pol, _, s, H => (I R (s ∘ xs) ↔ pol = true) ∨ Q H
  | .rel (.inr i) xs, pol, _, s, H =>
      Conf H (keyX z o i (List.ofFn (s ∘ xs))) (valB z o !pol) ∨
        Q ((keyX z o i (List.ofFn (s ∘ xs)), valB z o !pol) :: H)
  | .eq x y, pol, _, s, H => (s x = s y ↔ pol = true) ∨ Q H
  | .neg φ, pol, π, s, H => RW Q φ (!pol) (π ++ [false]) s H
  | .conj φ ψ, true, π, s, H =>
      (Conf H (keyN z o π (vars.map s)) z ∨
          RW Q φ true (π ++ [false]) s ((keyN z o π (vars.map s), z) :: H)) ∧
        (Conf H (keyN z o π (vars.map s)) o ∨
          RW Q ψ true (π ++ [true]) s ((keyN z o π (vars.map s), o) :: H))
  | .conj φ ψ, false, π, s, H =>
      RW Q φ false (π ++ [false]) s H ∨ RW Q ψ false (π ++ [true]) s H
  | .disj φ ψ, true, π, s, H =>
      RW Q φ true (π ++ [false]) s H ∨ RW Q ψ true (π ++ [true]) s H
  | .disj φ ψ, false, π, s, H =>
      (Conf H (keyN z o π (vars.map s)) z ∨
          RW Q φ false (π ++ [false]) s ((keyN z o π (vars.map s), z) :: H)) ∧
        (Conf H (keyN z o π (vars.map s)) o ∨
          RW Q ψ false (π ++ [true]) s ((keyN z o π (vars.map s), o) :: H))
  | .ex x φ, true, π, s, H => ∃ a, RW Q φ true (π ++ [false]) (Function.update s x a) H
  | .ex x φ, false, π, s, H => ∀ a, Conf H (keyN z o π (vars.map s)) a ∨
      RW Q φ false (π ++ [false]) (Function.update s x a) ((keyN z o π (vars.map s), a) :: H)
  | .all x φ, true, π, s, H => ∀ a, Conf H (keyN z o π (vars.map s)) a ∨
      RW Q φ true (π ++ [false]) (Function.update s x a) ((keyN z o π (vars.map s), a) :: H)
  | .all x φ, false, π, s, H => ∃ a, RW Q φ false (π ++ [false]) (Function.update s x a) H
  | .claim _, pol, _, _, H => (False ↔ pol = true) ∨ Q H
  | .label _ φ, pol, π, s, H => RW Q φ pol (π ++ [false]) s H

theorem rw_mono {Q Q' : List (Rec A) → Prop} (hQ : ∀ H, Q H → Q' H) :
    ∀ (φ : Formula (τ.extN ar) ℕ) (pol : Bool) (π : List Bool) (s : ℕ → A) (H : List (Rec A)),
      RW I vars z o Q φ pol π s H → RW I vars z o Q' φ pol π s H
  | .rel (.inl R) xs, pol, π, s, H, h => by
    simp only [RW] at h ⊢
    exact h.imp_right (hQ H)
  | .rel (.inr i) xs, pol, π, s, H, h => by
    simp only [RW] at h ⊢
    exact h.imp_right (hQ _)
  | .eq x y, pol, π, s, H, h => by
    simp only [RW] at h ⊢
    exact h.imp_right (hQ H)
  | .neg φ, pol, π, s, H, h => rw_mono hQ φ _ _ s H h
  | .conj φ ψ, true, π, s, H, h => by
    simp only [RW] at h ⊢
    exact ⟨h.1.imp_right (rw_mono hQ φ _ _ s _), h.2.imp_right (rw_mono hQ ψ _ _ s _)⟩
  | .conj φ ψ, false, π, s, H, h => by
    simp only [RW] at h ⊢
    exact h.imp (rw_mono hQ φ _ _ s H) (rw_mono hQ ψ _ _ s H)
  | .disj φ ψ, true, π, s, H, h => by
    simp only [RW] at h ⊢
    exact h.imp (rw_mono hQ φ _ _ s H) (rw_mono hQ ψ _ _ s H)
  | .disj φ ψ, false, π, s, H, h => by
    simp only [RW] at h ⊢
    exact ⟨h.1.imp_right (rw_mono hQ φ _ _ s _), h.2.imp_right (rw_mono hQ ψ _ _ s _)⟩
  | .ex x φ, true, π, s, H, h => by
    simp only [RW] at h ⊢
    exact h.imp fun a => rw_mono hQ φ _ _ _ H
  | .ex x φ, false, π, s, H, h => by
    simp only [RW] at h ⊢
    exact fun a => (h a).imp_right (rw_mono hQ φ _ _ _ _)
  | .all x φ, true, π, s, H, h => by
    simp only [RW] at h ⊢
    exact fun a => (h a).imp_right (rw_mono hQ φ _ _ _ _)
  | .all x φ, false, π, s, H, h => by
    simp only [RW] at h ⊢
    exact h.imp fun a => rw_mono hQ φ _ _ _ H
  | .claim _, pol, π, s, H, h => by
    simp only [RW] at h ⊢
    exact h.imp_right (hQ H)
  | .label _ φ, pol, π, s, H, h => rw_mono hQ φ _ _ s H h

/-- The round operator at the root. -/
def Op (θ : Formula (τ.extN ar) ℕ) (s₀ : ℕ → A) (Q : List (Rec A) → Prop) (H : List (Rec A)) :
    Prop :=
  RW I vars z o Q θ true [] s₀ H

theorem op_mono (θ : Formula (τ.extN ar) ℕ) (s₀ : ℕ → A) :
    ∀ Q Q' : List (Rec A) → Prop, (∀ H, Q H → Q' H) → ∀ H,
      Op I vars z o θ s₀ Q H → Op I vars z o θ s₀ Q' H :=
  fun _ _ h H => rw_mono I vars z o h θ true [] s₀ H

/-! ### Plays against a fixed strategy -/

/-- The end of a round. -/
inductive Leaf (A : Type u)
  /-- A first-order literal, with its truth value for the Verifier. -/
  | fo (t : Prop)
  /-- The literal `Xᵢ(ȳ)` (if `pol`) or `¬Xᵢ(ȳ)`, where `κ` is the key of `Xᵢ(ȳ)`. -/
  | xl (κ : List A) (pol : Bool)

/-- The Verifier's choice of a disjunct. -/
def headB : List (A ⊕ Bool) → Bool
  | .inr b :: _ => b
  | _ => false

/-- The Verifier's choice of a witness. -/
def headA (d : A) : List (A ⊕ Bool) → A
  | .inl a :: _ => a
  | _ => d

open Classical in
/-- The round in which the Verifier makes the choices `e` and the Falsifier follows `σ`. -/
noncomputable def run (σ : List A → A) :
    List (A ⊕ Bool) → Formula (τ.extN ar) ℕ → Bool → List Bool → (ℕ → A) → Leaf A
  | _, .rel (.inl R) xs, pol, _, s => .fo (I R (s ∘ xs) ↔ pol = true)
  | _, .rel (.inr i) xs, pol, _, s => .xl (keyX z o i (List.ofFn (s ∘ xs))) pol
  | _, .eq x y, pol, _, s => .fo (s x = s y ↔ pol = true)
  | e, .neg φ, pol, π, s => run σ e φ (!pol) (π ++ [false]) s
  | e, .conj φ ψ, true, π, s =>
      if σ (keyN z o π (vars.map s)) = o then run σ e ψ true (π ++ [true]) s
      else run σ e φ true (π ++ [false]) s
  | e, .conj φ ψ, false, π, s =>
      if headB e then run σ e.tail ψ false (π ++ [true]) s
      else run σ e.tail φ false (π ++ [false]) s
  | e, .disj φ ψ, true, π, s =>
      if headB e then run σ e.tail ψ true (π ++ [true]) s
      else run σ e.tail φ true (π ++ [false]) s
  | e, .disj φ ψ, false, π, s =>
      if σ (keyN z o π (vars.map s)) = o then run σ e ψ false (π ++ [true]) s
      else run σ e φ false (π ++ [false]) s
  | e, .ex x φ, true, π, s =>
      run σ e.tail φ true (π ++ [false]) (Function.update s x (headA z e))
  | e, .ex x φ, false, π, s =>
      run σ e φ false (π ++ [false]) (Function.update s x (σ (keyN z o π (vars.map s))))
  | e, .all x φ, true, π, s =>
      run σ e φ true (π ++ [false]) (Function.update s x (σ (keyN z o π (vars.map s))))
  | e, .all x φ, false, π, s =>
      run σ e.tail φ false (π ++ [false]) (Function.update s x (headA z e))
  | _, .claim _, pol, _, _ => .fo (False ↔ pol = true)
  | e, .label _ φ, pol, π, s => run σ e φ pol (π ++ [false]) s

/-- The round ended in a restart: a false first-order literal, or a literal `Xᵢ(ȳ)` whose falsity
is recorded in `H`. -/
def Bad (H : List (Rec A)) : Leaf A → Prop
  | .fo t => ¬ t
  | .xl κ pol => (κ, valB z o !pol) ∈ H

/-- The round ended in a literal that is true when `Xᵢ(ȳ)` means "`(keyX i ȳ, o)` lies in `U`". -/
def Good (o : A) (U : Set (Rec A)) : Leaf A → Prop
  | .fo t => t
  | .xl κ pol => ((κ, o) ∈ U ↔ pol = true)

/-- **A round the Verifier does not win.** For any choices `e` of the Verifier, the Falsifier
extends the history to a conflict-free `H'` outside `Q`, and the play of `e` against any strategy
that follows `H'` ends in a restart. -/
theorem round_trap (hzo : z ≠ o) {Q : List (Rec A) → Prop} :
    ∀ (φ : Formula (τ.extN ar) ℕ) (pol : Bool) (π : List Bool) (s : ℕ → A) (H : List (Rec A)),
      CF H → ¬ RW I vars z o Q φ pol π s H → ∀ e : List (A ⊕ Bool), ∃ H' : List (Rec A),
        (∀ r ∈ H, r ∈ H') ∧ CF H' ∧ ¬ Q H' ∧
        ∀ σ : List A → A, (∀ κ v, (κ, v) ∈ H' → σ κ = v) →
          Bad z o H' (run I vars z o σ e φ pol π s)
  | .rel (.inl R) xs, pol, π, s, H, hcf, hn, e => by
    simp only [RW, not_or] at hn
    exact ⟨H, fun _ h => h, hcf, hn.2, fun _ _ => hn.1⟩
  | .rel (.inr i) xs, pol, π, s, H, hcf, hn, e => by
    simp only [RW, not_or] at hn
    exact ⟨_, fun _ h => List.mem_cons_of_mem _ h, cf_cons hcf hn.1, hn.2,
      fun _ _ => List.mem_cons_self⟩
  | .eq x y, pol, π, s, H, hcf, hn, e => by
    simp only [RW, not_or] at hn
    exact ⟨H, fun _ h => h, hcf, hn.2, fun _ _ => hn.1⟩
  | .neg φ, pol, π, s, H, hcf, hn, e => round_trap hzo φ (!pol) (π ++ [false]) s H hcf hn e
  | .conj φ ψ, true, π, s, H, hcf, hn, e => by
    simp only [RW, not_and_or, not_or] at hn
    rcases hn with ⟨hc, hr⟩ | ⟨hc, hr⟩
    · obtain ⟨H', hsub, hcf', hq, hbad⟩ :=
        round_trap hzo φ true (π ++ [false]) s _ (cf_cons hcf hc) hr e
      refine ⟨H', fun r hr' => hsub r (List.mem_cons_of_mem _ hr'), hcf', hq, fun σ hσ => ?_⟩
      have hk : σ (keyN z o π (vars.map s)) = z := hσ _ _ (hsub _ List.mem_cons_self)
      have hk' : σ (keyN z o π (vars.map s)) ≠ o := by rw [hk]; exact hzo
      simp only [run, ite_eq_right hk']
      exact hbad σ hσ
    · obtain ⟨H', hsub, hcf', hq, hbad⟩ :=
        round_trap hzo ψ true (π ++ [true]) s _ (cf_cons hcf hc) hr e
      refine ⟨H', fun r hr' => hsub r (List.mem_cons_of_mem _ hr'), hcf', hq, fun σ hσ => ?_⟩
      have hk : σ (keyN z o π (vars.map s)) = o := hσ _ _ (hsub _ List.mem_cons_self)
      simp only [run, ite_eq_left hk]
      exact hbad σ hσ
  | .conj φ ψ, false, π, s, H, hcf, hn, e => by
    simp only [RW, not_or] at hn
    by_cases hb : headB e = true
    · obtain ⟨H', hsub, hcf', hq, hbad⟩ := round_trap hzo ψ false (π ++ [true]) s H hcf hn.2 e.tail
      exact ⟨H', hsub, hcf', hq, fun σ hσ => by simpa only [run, ite_eq_left hb] using hbad σ hσ⟩
    · obtain ⟨H', hsub, hcf', hq, hbad⟩ := round_trap hzo φ false (π ++ [false]) s H hcf hn.1 e.tail
      exact ⟨H', hsub, hcf', hq, fun σ hσ => by simpa only [run, ite_eq_right hb] using hbad σ hσ⟩
  | .disj φ ψ, true, π, s, H, hcf, hn, e => by
    simp only [RW, not_or] at hn
    by_cases hb : headB e = true
    · obtain ⟨H', hsub, hcf', hq, hbad⟩ := round_trap hzo ψ true (π ++ [true]) s H hcf hn.2 e.tail
      exact ⟨H', hsub, hcf', hq, fun σ hσ => by simpa only [run, ite_eq_left hb] using hbad σ hσ⟩
    · obtain ⟨H', hsub, hcf', hq, hbad⟩ := round_trap hzo φ true (π ++ [false]) s H hcf hn.1 e.tail
      exact ⟨H', hsub, hcf', hq, fun σ hσ => by simpa only [run, ite_eq_right hb] using hbad σ hσ⟩
  | .disj φ ψ, false, π, s, H, hcf, hn, e => by
    simp only [RW, not_and_or, not_or] at hn
    rcases hn with ⟨hc, hr⟩ | ⟨hc, hr⟩
    · obtain ⟨H', hsub, hcf', hq, hbad⟩ :=
        round_trap hzo φ false (π ++ [false]) s _ (cf_cons hcf hc) hr e
      refine ⟨H', fun r hr' => hsub r (List.mem_cons_of_mem _ hr'), hcf', hq, fun σ hσ => ?_⟩
      have hk : σ (keyN z o π (vars.map s)) = z := hσ _ _ (hsub _ List.mem_cons_self)
      have hk' : σ (keyN z o π (vars.map s)) ≠ o := by rw [hk]; exact hzo
      simp only [run, ite_eq_right hk']
      exact hbad σ hσ
    · obtain ⟨H', hsub, hcf', hq, hbad⟩ :=
        round_trap hzo ψ false (π ++ [true]) s _ (cf_cons hcf hc) hr e
      refine ⟨H', fun r hr' => hsub r (List.mem_cons_of_mem _ hr'), hcf', hq, fun σ hσ => ?_⟩
      have hk : σ (keyN z o π (vars.map s)) = o := hσ _ _ (hsub _ List.mem_cons_self)
      simp only [run, ite_eq_left hk]
      exact hbad σ hσ
  | .ex x φ, true, π, s, H, hcf, hn, e => by
    simp only [RW, not_exists] at hn
    exact round_trap hzo φ true (π ++ [false]) _ H hcf (hn (headA z e)) e.tail
  | .ex x φ, false, π, s, H, hcf, hn, e => by
    simp only [RW, not_forall, not_or] at hn
    obtain ⟨a, hc, hr⟩ := hn
    obtain ⟨H', hsub, hcf', hq, hbad⟩ :=
      round_trap hzo φ false (π ++ [false]) _ _ (cf_cons hcf hc) hr e
    refine ⟨H', fun r hr' => hsub r (List.mem_cons_of_mem _ hr'), hcf', hq, fun σ hσ => ?_⟩
    have hk : σ (keyN z o π (vars.map s)) = a := hσ _ _ (hsub _ List.mem_cons_self)
    simp only [run, hk]
    exact hbad σ hσ
  | .all x φ, true, π, s, H, hcf, hn, e => by
    simp only [RW, not_forall, not_or] at hn
    obtain ⟨a, hc, hr⟩ := hn
    obtain ⟨H', hsub, hcf', hq, hbad⟩ :=
      round_trap hzo φ true (π ++ [false]) _ _ (cf_cons hcf hc) hr e
    refine ⟨H', fun r hr' => hsub r (List.mem_cons_of_mem _ hr'), hcf', hq, fun σ hσ => ?_⟩
    have hk : σ (keyN z o π (vars.map s)) = a := hσ _ _ (hsub _ List.mem_cons_self)
    simp only [run, hk]
    exact hbad σ hσ
  | .all x φ, false, π, s, H, hcf, hn, e => by
    simp only [RW, not_exists] at hn
    exact round_trap hzo φ false (π ++ [false]) _ H hcf (hn (headA z e)) e.tail
  | .claim _, pol, π, s, H, hcf, hn, e => by
    simp only [RW, not_or] at hn
    exact ⟨H, fun _ h => h, hcf, hn.2, fun _ _ => hn.1⟩
  | .label _ φ, pol, π, s, H, hcf, hn, e => round_trap hzo φ pol (π ++ [false]) s H hcf hn e

/-- **The Verifier's winning plays.** If the literals `Xᵢ(ȳ)` are read off `U`, then against any
strategy `σ` some choices of the Verifier reach a true literal from every node she wins. -/
theorem win {U : Set (Rec A)} {σ : List A → A} {P : ∀ i, (Fin (ar i) → A) → Prop}
    (hP : ∀ i ys, P i ys ↔ (keyX z o i (List.ofFn ys), o) ∈ U) :
    ∀ (φ : Formula (τ.extN ar) ℕ) (pol : Bool) (π : List Bool) (s : ℕ → A),
      (φ.Sat (I.extN P) s ↔ pol = true) → ∃ e, Good o U (run I vars z o σ e φ pol π s)
  | .rel (.inl R) xs, pol, π, s, h => ⟨[], h⟩
  | .rel (.inr i) xs, pol, π, s, h => ⟨[], (hP i (s ∘ xs)).symm.trans h⟩
  | .eq x y, pol, π, s, h => ⟨[], h⟩
  | .neg φ, pol, π, s, h => win hP φ (!pol) (π ++ [false]) s (iff_neg_bool h)
  | .conj φ ψ, true, π, s, h => by
    have h' : φ.Sat (I.extN P) s ∧ ψ.Sat (I.extN P) s := h.2 rfl
    by_cases hσ : σ (keyN z o π (vars.map s)) = o
    · obtain ⟨e, he⟩ := win hP ψ true (π ++ [true]) s (iff_of_true h'.2 rfl)
      exact ⟨e, by simpa only [run, ite_eq_left hσ] using he⟩
    · obtain ⟨e, he⟩ := win hP φ true (π ++ [false]) s (iff_of_true h'.1 rfl)
      exact ⟨e, by simpa only [run, ite_eq_right hσ] using he⟩
  | .conj φ ψ, false, π, s, h => by
    have h' : ¬ (φ.Sat (I.extN P) s ∧ ψ.Sat (I.extN P) s) := fun h'' => Bool.false_ne_true (h.1 h'')
    by_cases h1 : φ.Sat (I.extN P) s
    · obtain ⟨e, he⟩ := win hP ψ false (π ++ [true]) s
        (iff_of_false (fun h2 => h' ⟨h1, h2⟩) Bool.false_ne_true)
      exact ⟨.inr true :: e, he⟩
    · obtain ⟨e, he⟩ := win hP φ false (π ++ [false]) s (iff_of_false h1 Bool.false_ne_true)
      exact ⟨.inr false :: e, he⟩
  | .disj φ ψ, true, π, s, h => by
    have h' : φ.Sat (I.extN P) s ∨ ψ.Sat (I.extN P) s := h.2 rfl
    by_cases h1 : φ.Sat (I.extN P) s
    · obtain ⟨e, he⟩ := win hP φ true (π ++ [false]) s (iff_of_true h1 rfl)
      exact ⟨.inr false :: e, he⟩
    · obtain ⟨e, he⟩ := win hP ψ true (π ++ [true]) s (iff_of_true (h'.resolve_left h1) rfl)
      exact ⟨.inr true :: e, he⟩
  | .disj φ ψ, false, π, s, h => by
    have h' : ¬ (φ.Sat (I.extN P) s ∨ ψ.Sat (I.extN P) s) := fun h'' => Bool.false_ne_true (h.1 h'')
    by_cases hσ : σ (keyN z o π (vars.map s)) = o
    · obtain ⟨e, he⟩ := win hP ψ false (π ++ [true]) s
        (iff_of_false (fun h2 => h' (Or.inr h2)) Bool.false_ne_true)
      exact ⟨e, by simpa only [run, ite_eq_left hσ] using he⟩
    · obtain ⟨e, he⟩ := win hP φ false (π ++ [false]) s
        (iff_of_false (fun h2 => h' (Or.inl h2)) Bool.false_ne_true)
      exact ⟨e, by simpa only [run, ite_eq_right hσ] using he⟩
  | .ex x φ, true, π, s, h => by
    obtain ⟨a, ha⟩ : ∃ a, φ.Sat (I.extN P) (Function.update s x a) := h.2 rfl
    obtain ⟨e, he⟩ := win hP φ true (π ++ [false]) _ (iff_of_true ha rfl)
    exact ⟨.inl a :: e, he⟩
  | .ex x φ, false, π, s, h => by
    have h' : ∀ a, ¬ φ.Sat (I.extN P) (Function.update s x a) :=
      fun a ha => Bool.false_ne_true (h.1 ⟨a, ha⟩)
    obtain ⟨e, he⟩ := win hP φ false (π ++ [false]) _
      (iff_of_false (h' (σ (keyN z o π (vars.map s)))) Bool.false_ne_true)
    exact ⟨e, he⟩
  | .all x φ, true, π, s, h => by
    have h' : ∀ a, φ.Sat (I.extN P) (Function.update s x a) := h.2 rfl
    obtain ⟨e, he⟩ := win hP φ true (π ++ [false]) _
      (iff_of_true (h' (σ (keyN z o π (vars.map s)))) rfl)
    exact ⟨e, he⟩
  | .all x φ, false, π, s, h => by
    have h' : ¬ ∀ a, φ.Sat (I.extN P) (Function.update s x a) :=
      fun h'' => Bool.false_ne_true (h.1 h'')
    obtain ⟨a, ha⟩ := not_forall.1 h'
    obtain ⟨e, he⟩ := win hP φ false (π ++ [false]) _ (iff_of_false ha Bool.false_ne_true)
    exact ⟨.inl a :: e, he⟩
  | .claim _, pol, π, s, h => ⟨[], h⟩
  | .label _ φ, pol, π, s, h => win hP φ pol (π ++ [false]) s h

/-! ### If `θ` is false under some `P` -/

section Fal

variable (θ : Formula (τ.extN ar) ℕ) (s₀ : ℕ → A) (P : ∀ i, (Fin (ar i) → A) → Prop)

open Classical in
/-- The canonical choice of the Falsifier against `θ(P)` at the node `φ` under `s`. -/
noncomputable def fcAt : Formula (τ.extN ar) ℕ → (ℕ → A) → A
  | .conj φ _, s => if φ.Sat (I.extN P) s then o else z
  | .disj φ _, s => if φ.Sat (I.extN P) s then z else o
  | .all x φ, s => if h : ∃ a, ¬ φ.Sat (I.extN P) (Function.update s x a) then h.choose else z
  | .ex x φ, s => if h : ∃ a, φ.Sat (I.extN P) (Function.update s x a) then h.choose else z
  | _, _ => z

/-- The canonical choice at the node at path `π`, when the quantified variables have the values
`regs` and the others those of `s₀`. -/
noncomputable def fc (π : List Bool) (regs : List A) : A :=
  match θ.subAt π with
  | some φ => fcAt I z o P φ (PF.updL s₀ vars regs)
  | none => z

/-- A record agrees with `P` and with the canonical choices of the Falsifier. -/
def Fact (r : Rec A) : Prop :=
  (∀ π regs, regs.length = vars.length → r.1 = keyN z o π regs →
      r.2 = fc I vars z o θ s₀ P π regs) ∧
    ∀ (i : Fin n) (ys : Fin (ar i) → A), r.1 = keyX z o i (List.ofFn ys) → r.2 = valP z o (P i ys)

variable {I vars z o θ s₀ P}

theorem fc_eq {π : List Bool} {φ : Formula (τ.extN ar) ℕ} (hsub : θ.subAt π = some φ)
    {s : ℕ → A} (hs : ∀ v, v ∉ vars → s v = s₀ v) :
    fc I vars z o θ s₀ P π (vars.map s) = fcAt I z o P φ s := by
  simp only [fc, hsub, updL_map_self vars s₀ s hs]

theorem fal_rec (hzo : z ≠ o) {π : List Bool} {s : ℕ → A} {H : List (Rec A)}
    (hinv : ∀ r ∈ H, Fact I vars z o θ s₀ P r) :
    ¬ Conf H (keyN z o π (vars.map s)) (fc I vars z o θ s₀ P π (vars.map s)) ∧
      ∀ r ∈ (keyN z o π (vars.map s), fc I vars z o θ s₀ P π (vars.map s)) :: H,
        Fact I vars z o θ s₀ P r := by
  refine ⟨fun ⟨w, hw, hne⟩ => hne ((hinv _ hw).1 π _ (by simp) rfl), ?_⟩
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · refine ⟨fun π' regs' hl he => ?_, fun i ys he => absurd he (keyN_ne_keyX hzo _ _ _ _)⟩
    obtain ⟨rfl, rfl⟩ := keyN_inj hzo (by simp [hl]) he
    rfl
  · exact hinv r hr

theorem fal_recX (hzo : z ≠ o) {i : Fin n} {ys : Fin (ar i) → A} {H : List (Rec A)}
    (hinv : ∀ r ∈ H, Fact I vars z o θ s₀ P r) :
    ¬ Conf H (keyX z o i (List.ofFn ys)) (valP z o (P i ys)) ∧
      ∀ r ∈ (keyX z o i (List.ofFn ys), valP z o (P i ys)) :: H, Fact I vars z o θ s₀ P r := by
  refine ⟨fun ⟨w, hw, hne⟩ => hne ((hinv _ hw).2 i ys rfl), ?_⟩
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · refine ⟨fun π' regs' _ he => absurd he.symm (keyN_ne_keyX hzo _ _ _ _), fun i' ys' he => ?_⟩
    obtain ⟨rfl, hl⟩ := keyX_inj hzo he
    obtain rfl := List.ofFn_injective hl
    rfl
  · exact hinv r hr

/-- Updating a quantified variable keeps the other variables at their values in `s₀`. -/
theorem agree_update {s : ℕ → A} (hs : ∀ v, v ∉ vars → s v = s₀ v) {x : ℕ} (hx : x ∈ vars)
    (a : A) : ∀ v, v ∉ vars → Function.update s x a v = s₀ v := fun v hv => by
  rw [Function.update_of_ne (show v ≠ x from fun h => hv (h ▸ hx))]
  exact hs v hv

/-- **The Falsifier's rounds.** From a node that the Verifier loses in `θ(P)`, with a history of
true records, the Verifier neither wins the round nor restarts with a history of true records. -/
theorem round_fal (hzo : z ≠ o) :
    ∀ (φ : Formula (τ.extN ar) ℕ) (pol : Bool) (π : List Bool) (s : ℕ → A) (H : List (Rec A)),
      θ.subAt π = some φ → BoundIn vars φ → (∀ v, v ∉ vars → s v = s₀ v) →
      ¬ (φ.Sat (I.extN P) s ↔ pol = true) → (∀ r ∈ H, Fact I vars z o θ s₀ P r) →
      ¬ RW I vars z o (fun H => ¬ ∀ r ∈ H, Fact I vars z o θ s₀ P r) φ pol π s H
  | .rel (.inl R) xs, pol, π, s, H, _, _, _, hn, hinv => by
    simp only [RW, not_or, not_not]
    exact ⟨hn, hinv⟩
  | .rel (.inr i) xs, pol, π, s, H, _, _, _, hn, hinv => by
    have hv : valB z o (!pol) = valP z o (P i (s ∘ xs)) :=
      (valP_eq_valB (p := P i (s ∘ xs)) (iff_not_bool hn)).symm
    obtain ⟨hc, hinv'⟩ := fal_recX (ys := s ∘ xs) hzo hinv
    simp only [RW, not_or, not_not]
    rw [hv]
    exact ⟨hc, hinv'⟩
  | .eq x y, pol, π, s, H, _, _, _, hn, hinv => by
    simp only [RW, not_or, not_not]
    exact ⟨hn, hinv⟩
  | .neg φ, pol, π, s, H, hsub, hb, hs, hn, hinv =>
    round_fal hzo φ (!pol) (π ++ [false]) s H ((subAt_snoc_of_eq hsub false).trans rfl) hb hs
      (not_iff_not_bool hn) hinv
  | .conj φ ψ, true, π, s, H, hsub, hb, hs, hn, hinv => by
    have hn' : ¬ (φ.Sat (I.extN P) s ∧ ψ.Sat (I.extN P) s) := fun h => hn (iff_of_true h rfl)
    obtain ⟨hc, hinv'⟩ := fal_rec (π := π) (s := s) hzo hinv
    rw [fc_eq hsub hs] at hc hinv'
    simp only [RW, not_and_or, not_or]
    by_cases h1 : φ.Sat (I.extN P) s
    · have hv : fcAt I z o P (.conj φ ψ) s = o := ite_eq_left h1
      rw [hv] at hc hinv'
      exact Or.inr ⟨hc, round_fal hzo ψ true (π ++ [true]) s _
        ((subAt_snoc_of_eq hsub true).trans rfl) hb.2 hs (fun h => hn' ⟨h1, h.2 rfl⟩) hinv'⟩
    · have hv : fcAt I z o P (.conj φ ψ) s = z := ite_eq_right h1
      rw [hv] at hc hinv'
      exact Or.inl ⟨hc, round_fal hzo φ true (π ++ [false]) s _
        ((subAt_snoc_of_eq hsub false).trans rfl) hb.1 hs (fun h => h1 (h.2 rfl)) hinv'⟩
  | .conj φ ψ, false, π, s, H, hsub, hb, hs, hn, hinv => by
    have hn' : φ.Sat (I.extN P) s ∧ ψ.Sat (I.extN P) s := by
      by_contra h
      exact hn (iff_of_false h Bool.false_ne_true)
    simp only [RW, not_or]
    exact ⟨round_fal hzo φ false (π ++ [false]) s H ((subAt_snoc_of_eq hsub false).trans rfl)
        hb.1 hs (fun h => Bool.false_ne_true (h.1 hn'.1)) hinv,
      round_fal hzo ψ false (π ++ [true]) s H ((subAt_snoc_of_eq hsub true).trans rfl)
        hb.2 hs (fun h => Bool.false_ne_true (h.1 hn'.2)) hinv⟩
  | .disj φ ψ, true, π, s, H, hsub, hb, hs, hn, hinv => by
    have hn' : ¬ φ.Sat (I.extN P) s ∧ ¬ ψ.Sat (I.extN P) s :=
      ⟨fun h => hn (iff_of_true (Or.inl h) rfl), fun h => hn (iff_of_true (Or.inr h) rfl)⟩
    simp only [RW, not_or]
    exact ⟨round_fal hzo φ true (π ++ [false]) s H ((subAt_snoc_of_eq hsub false).trans rfl)
        hb.1 hs (fun h => hn'.1 (h.2 rfl)) hinv,
      round_fal hzo ψ true (π ++ [true]) s H ((subAt_snoc_of_eq hsub true).trans rfl)
        hb.2 hs (fun h => hn'.2 (h.2 rfl)) hinv⟩
  | .disj φ ψ, false, π, s, H, hsub, hb, hs, hn, hinv => by
    have hn' : φ.Sat (I.extN P) s ∨ ψ.Sat (I.extN P) s := by
      by_contra h
      exact hn (iff_of_false h Bool.false_ne_true)
    obtain ⟨hc, hinv'⟩ := fal_rec (π := π) (s := s) hzo hinv
    rw [fc_eq hsub hs] at hc hinv'
    simp only [RW, not_and_or, not_or]
    by_cases h1 : φ.Sat (I.extN P) s
    · have hv : fcAt I z o P (.disj φ ψ) s = z := ite_eq_left h1
      rw [hv] at hc hinv'
      exact Or.inl ⟨hc, round_fal hzo φ false (π ++ [false]) s _
        ((subAt_snoc_of_eq hsub false).trans rfl) hb.1 hs
        (fun h => Bool.false_ne_true (h.1 h1)) hinv'⟩
    · have hv : fcAt I z o P (.disj φ ψ) s = o := ite_eq_right h1
      rw [hv] at hc hinv'
      exact Or.inr ⟨hc, round_fal hzo ψ false (π ++ [true]) s _
        ((subAt_snoc_of_eq hsub true).trans rfl) hb.2 hs
        (fun h => Bool.false_ne_true (h.1 (hn'.resolve_left h1))) hinv'⟩
  | .ex x φ, true, π, s, H, hsub, hb, hs, hn, hinv => by
    intro h
    simp only [RW] at h
    obtain ⟨a, ha⟩ := h
    exact round_fal hzo φ true (π ++ [false]) _ H ((subAt_snoc_of_eq hsub false).trans rfl)
      hb.2 (agree_update hs hb.1 a) (fun h' => hn (iff_of_true ⟨a, h'.2 rfl⟩ rfl)) hinv ha
  | .ex x φ, false, π, s, H, hsub, hb, hs, hn, hinv => by
    have hn' : ∃ a, φ.Sat (I.extN P) (Function.update s x a) := by
      by_contra h
      exact hn (iff_of_false h Bool.false_ne_true)
    obtain ⟨hc, hinv'⟩ := fal_rec (π := π) (s := s) hzo hinv
    have hv : fcAt I z o P (.ex x φ) s = hn'.choose := dite_eq_left hn'
    rw [fc_eq hsub hs, hv] at hc hinv'
    intro h
    simp only [RW] at h
    rcases h hn'.choose with h | h
    · exact hc h
    · exact round_fal hzo φ false (π ++ [false]) _ _ ((subAt_snoc_of_eq hsub false).trans rfl)
        hb.2 (agree_update hs hb.1 _) (fun h' => Bool.false_ne_true (h'.1 hn'.choose_spec))
        hinv' h
  | .all x φ, true, π, s, H, hsub, hb, hs, hn, hinv => by
    have hn' : ∃ a, ¬ φ.Sat (I.extN P) (Function.update s x a) := by
      by_contra h
      exact hn (iff_of_true (fun a => not_not.1 (not_exists.1 h a)) rfl)
    obtain ⟨hc, hinv'⟩ := fal_rec (π := π) (s := s) hzo hinv
    have hv : fcAt I z o P (.all x φ) s = hn'.choose := dite_eq_left hn'
    rw [fc_eq hsub hs, hv] at hc hinv'
    intro h
    simp only [RW] at h
    rcases h hn'.choose with h | h
    · exact hc h
    · exact round_fal hzo φ true (π ++ [false]) _ _ ((subAt_snoc_of_eq hsub false).trans rfl)
        hb.2 (agree_update hs hb.1 _) (fun h' => hn'.choose_spec (h'.2 rfl)) hinv' h
  | .all x φ, false, π, s, H, hsub, hb, hs, hn, hinv => by
    have hn' : ∀ a, φ.Sat (I.extN P) (Function.update s x a) := by
      by_contra h
      exact hn (iff_of_false h Bool.false_ne_true)
    intro h
    simp only [RW] at h
    obtain ⟨a, ha⟩ := h
    exact round_fal hzo φ false (π ++ [false]) _ H ((subAt_snoc_of_eq hsub false).trans rfl)
      hb.2 (agree_update hs hb.1 a) (fun h' => Bool.false_ne_true (h'.1 (hn' a))) hinv ha
  | .claim _, pol, π, s, H, _, _, _, hn, hinv => by
    simp only [RW, not_or, not_not]
    exact ⟨hn, hinv⟩
  | .label _ φ, pol, π, s, H, hsub, hb, hs, hn, hinv =>
    round_fal hzo φ pol (π ++ [false]) s H ((subAt_snoc_of_eq hsub false).trans rfl) hb hs hn hinv

end Fal
/-! ### The lazy game decides `∀X̄ θ` -/

variable {I vars z o}

theorem not_lfp_of_false (hzo : z ≠ o) {θ : Formula (τ.extN ar) ℕ} (hb : BoundIn vars θ)
    {s₀ : ℕ → A} {P : ∀ i, (Fin (ar i) → A) → Prop} (hP : ¬ θ.Sat (I.extN P) s₀) :
    ¬ lfpP (Op I vars z o θ s₀) [] := by
  intro h
  have := lfpP_least (Q := fun H => ¬ ∀ r ∈ H, Fact I vars z o θ s₀ P r)
    (fun H hH hinv => round_fal hzo θ true [] s₀ H rfl hb (fun _ _ => rfl)
      (fun h' => hP (h'.2 rfl)) hinv hH) h
  exact this fun r hr => absurd hr List.not_mem_nil

theorem lfp_of_forall [Countable A] (hzo : z ≠ o) {θ : Formula (τ.extN ar) ℕ} {s₀ : ℕ → A}
    (h : ∀ P : ∀ i, (Fin (ar i) → A) → Prop, θ.Sat (I.extN P) s₀) :
    lfpP (Op I vars z o θ s₀) [] := by
  classical
  by_contra hn
  set L := lfpP (Op I vars z o θ s₀) with hL
  have key : ∀ H : List (Rec A), CF H ∧ ¬ L H → ∀ e : List (A ⊕ Bool), ∃ H' : List (Rec A),
      ((∀ r ∈ H, r ∈ H') ∧ CF H' ∧ ¬ L H') ∧
      ∀ σ : List A → A, (∀ κ v, (κ, v) ∈ H' → σ κ = v) →
        Bad z o H' (run I vars z o σ e θ true [] s₀) := by
    intro H hH e
    have hnr : ¬ RW I vars z o L θ true [] s₀ H :=
      fun h' => hH.2 (lfpP_pre (op_mono I vars z o θ s₀) h')
    obtain ⟨H', h1, h2, h3, h4⟩ := round_trap I vars z o hzo θ true [] s₀ H hH.1 hnr e
    exact ⟨H', ⟨h1, h2, h3⟩, h4⟩
  choose! nxt hnxt using key
  obtain ⟨f, hf⟩ := exists_surjective_nat (List (A ⊕ Bool))
  let sq : ℕ → List (Rec A) := fun k => Nat.rec [] (fun k H => nxt H (f k)) k
  have hsq : ∀ k, sq (k + 1) = nxt (sq k) (f k) := fun k => rfl
  have inv : ∀ k, CF (sq k) ∧ ¬ L (sq k) := by
    intro k
    induction k with
    | zero => exact ⟨cf_nil, hn⟩
    | succ k ih =>
      rw [hsq]
      exact (hnxt _ ih (f k)).1.2
  have mono : ∀ j k, j ≤ k → ∀ r ∈ sq j, r ∈ sq k := by
    intro j k hjk
    induction hjk with
    | refl => exact fun r hr => hr
    | step _ ih => exact fun r hr => (hnxt _ (inv _) (f _)).1.1 r (ih r hr)
  let U : Set (Rec A) := {r | ∃ k, r ∈ sq k}
  have cfU : ∀ κ v w, (κ, v) ∈ U → (κ, w) ∈ U → v = w := by
    rintro κ v w ⟨j, hj⟩ ⟨k, hk⟩
    exact (inv (max j k)).1 κ v w (mono j _ (le_max_left _ _) _ hj)
      (mono k _ (le_max_right _ _) _ hk)
  have : Nonempty A := ⟨z⟩
  let σ : List A → A := fun κ => Classical.epsilon fun v => (κ, v) ∈ U
  have hσ : ∀ κ v, (κ, v) ∈ U → σ κ = v :=
    fun κ v hv => cfU κ _ v (Classical.epsilon_spec (p := fun v => (κ, v) ∈ U) ⟨v, hv⟩) hv
  obtain ⟨e, he⟩ := win I vars z o (U := U) (σ := σ)
    (P := fun i ys => (keyX z o i (List.ofFn ys), o) ∈ U) (fun _ _ => Iff.rfl) θ true [] s₀
    (iff_of_true (h _) rfl)
  obtain ⟨k, rfl⟩ := hf e
  have hbad := (hnxt _ (inv k) (f k)).2 σ (fun κ v hv => hσ κ v ⟨k + 1, hv⟩)
  generalize run I vars z o σ (f k) θ true [] s₀ = l at he hbad
  cases l with
  | fo t => exact hbad he
  | xl κ pol =>
    have hmem : (κ, valB z o !pol) ∈ U := ⟨k + 1, hbad⟩
    cases pol with
    | true => exact hzo (cfU κ _ _ hmem (he.2 rfl))
    | false => exact Bool.false_ne_true (he.1 hmem)

/-- **Lemma `ord:uso`, abstract form.** On a countable domain with two distinct elements, the
Verifier wins the lazy game from the empty history iff `θ` holds under every interpretation of the
relation variables. -/
theorem lazy_iff [Countable A] (hzo : z ≠ o) {θ : Formula (τ.extN ar) ℕ} (hb : BoundIn vars θ)
    (s₀ : ℕ → A) :
    lfpP (Op I vars z o θ s₀) [] ↔ ∀ P : ∀ i, (Fin (ar i) → A) → Prop, θ.Sat (I.extN P) s₀ :=
  ⟨fun h _ => by_contra fun hP => not_lfp_of_false hzo hb hP h, lfp_of_forall hzo⟩

end Game

end Lazy

end Bounded

end Dissertation
