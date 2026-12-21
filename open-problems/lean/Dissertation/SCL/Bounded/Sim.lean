import Dissertation.SCL.Bounded.Pairing
import Dissertation.SCL.Bounded.Lazy

/-!
# Simulating `∀SO` by a fixed point (manuscript 012, Lemma `ord:uso`)

On a countable infinite well-order whose type lies in `Codes`, every `∀SO` formula `∀X̄ θ` is
equivalent to an SCL formula. This is part (d) of `CodingSim`, and `codingSim` proves all of
`CodingSim`. The proof codes the lazy game of `Lazy.lean` in the order.

* `lcode`: the empty list is coded by the least element, and `a :: l` by `pr a (lcode l)`. A record
  `(κ, v)` is coded as the list `κ ++ [v]`, and a history as the list of the codes of its records
  (`hcode`). Since `pr` is injective and never gives the least element, codes can be decoded.
* `listF`, `consF`, `confF`: positive formulas for "`c` codes the list of the values of `x̄`",
  "`h'` codes the history `cur` extended by a record" and "the history `cur` records another value
  under a key" (`Lazy.Conf`). `confF` is a fixed point that walks along the list.
* `roundF` translates a round (`Lazy.RW`) node by node. A restart is the relation variable `1`
  applied to the code of the new history. A fresh variable first holds the Falsifier's value for
  `x`; the value is recorded and then copied into `x`. So the key reads the registers as they were
  before the quantifier, as in `Lazy.RW`.
* `simF`: for some `z ≠ o`, the code of the empty history lies in the least fixed point of
  `roundF`. In a fixed point, the variables other than the fixed-point variable keep the values they
  have where the fixed point is evaluated. So every restart begins from the initial assignment, as
  in `Lazy.Op` (`lfp_transfer`).

`roundF` visits every node of `θ` once, and each visit adds `O(|θ|)` symbols (the keys). By
inspection `simF` has size `O(|θ|²)`, and `toSCL` is linear (`PF.len_toSCL`). The quadratic bound
for `simF` is not formalized.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

namespace Bounded

namespace Sim

open PF PF.Fml Ordinal Lazy

/-! ### Variables of a formula -/

section VarsLt

variable {τ : Vocab}

/-- Every variable of the formula (free or bound) is below `off`. -/
def VarsLt (off : ℕ) : SCL.Formula τ ℕ → Prop
  | .rel _ xs => ∀ i, xs i < off
  | .eq x y => x < off ∧ y < off
  | .neg φ => VarsLt off φ
  | .conj φ ψ => VarsLt off φ ∧ VarsLt off ψ
  | .disj φ ψ => VarsLt off φ ∧ VarsLt off ψ
  | .ex x φ => x < off ∧ VarsLt off φ
  | .all x φ => x < off ∧ VarsLt off φ
  | .claim _ => True
  | .label _ φ => VarsLt off φ

theorem varsLt_mono {off off' : ℕ} (h : off ≤ off') :
    ∀ φ : SCL.Formula τ ℕ, VarsLt off φ → VarsLt off' φ
  | .rel _ _, hφ => fun i => lt_of_lt_of_le (hφ i) h
  | .eq _ _, hφ => ⟨lt_of_lt_of_le hφ.1 h, lt_of_lt_of_le hφ.2 h⟩
  | .neg φ, hφ => varsLt_mono h φ hφ
  | .conj φ ψ, hφ => ⟨varsLt_mono h φ hφ.1, varsLt_mono h ψ hφ.2⟩
  | .disj φ ψ, hφ => ⟨varsLt_mono h φ hφ.1, varsLt_mono h ψ hφ.2⟩
  | .ex _ φ, hφ => ⟨lt_of_lt_of_le hφ.1 h, varsLt_mono h φ hφ.2⟩
  | .all _ φ, hφ => ⟨lt_of_lt_of_le hφ.1 h, varsLt_mono h φ hφ.2⟩
  | .claim _, _ => trivial
  | .label _ φ, hφ => varsLt_mono h φ hφ

theorem exists_varsLt : ∀ φ : SCL.Formula τ ℕ, ∃ off, VarsLt off φ
  | .rel _ xs => ⟨Finset.univ.sup xs + 1, fun i => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))⟩
  | .eq x y => ⟨max x y + 1, by simp only [VarsLt]; omega⟩
  | .neg φ => exists_varsLt φ
  | .conj φ ψ => by
    obtain ⟨a, ha⟩ := exists_varsLt φ
    obtain ⟨b, hb⟩ := exists_varsLt ψ
    exact ⟨max a b, varsLt_mono (le_max_left a b) φ ha, varsLt_mono (le_max_right a b) ψ hb⟩
  | .disj φ ψ => by
    obtain ⟨a, ha⟩ := exists_varsLt φ
    obtain ⟨b, hb⟩ := exists_varsLt ψ
    exact ⟨max a b, varsLt_mono (le_max_left a b) φ ha, varsLt_mono (le_max_right a b) ψ hb⟩
  | .ex x φ => by
    obtain ⟨a, ha⟩ := exists_varsLt φ
    exact ⟨max (x + 1) a, by omega, varsLt_mono (le_max_right _ a) φ ha⟩
  | .all x φ => by
    obtain ⟨a, ha⟩ := exists_varsLt φ
    exact ⟨max (x + 1) a, by omega, varsLt_mono (le_max_right _ a) φ ha⟩
  | .claim _ => ⟨0, trivial⟩
  | .label _ φ => exists_varsLt φ

theorem qvars_lt {off : ℕ} : ∀ φ : SCL.Formula τ ℕ, VarsLt off φ → ∀ x ∈ qvars φ, x < off
  | .rel _ _, _, _, hx => absurd hx List.not_mem_nil
  | .eq _ _, _, _, hx => absurd hx List.not_mem_nil
  | .neg φ, hφ, x, hx => qvars_lt φ hφ x hx
  | .conj φ ψ, hφ, x, hx => (List.mem_append.1 hx).elim (qvars_lt φ hφ.1 x) (qvars_lt ψ hφ.2 x)
  | .disj φ ψ, hφ, x, hx => (List.mem_append.1 hx).elim (qvars_lt φ hφ.1 x) (qvars_lt ψ hφ.2 x)
  | .ex _ φ, hφ, x, hx => (List.mem_cons.1 hx).elim (fun h => h ▸ hφ.1) (qvars_lt φ hφ.2 x)
  | .all _ φ, hφ, x, hx => (List.mem_cons.1 hx).elim (fun h => h ▸ hφ.1) (qvars_lt φ hφ.2 x)
  | .claim _, _, _, hx => absurd hx List.not_mem_nil
  | .label _ φ, hφ, x, hx => qvars_lt φ hφ x hx

end VarsLt

theorem map_update_of_lt {A : Type u} (s : ℕ → A) {l : List ℕ} {t : ℕ} (h : ∀ x ∈ l, x < t)
    (a : A) : l.map (Function.update s t a) = l.map s :=
  List.map_congr_left fun x hx => Function.update_of_ne (h x hx).ne _ _

theorem update_succ_apply {A : Type u} (S : ℕ → A) (t : ℕ) (a c : A) :
    Function.update (Function.update S t a) (t + 1) c t = a := by
  rw [Function.update_of_ne (by omega), Function.update_self]

/-! ### Codes of lists -/

section Codes

variable {A : Type} (r : A → A → Prop) [IsWellOrder A r] [Nonempty A]

/-- The least element. -/
noncomputable def least : A :=
  (IsWellOrder.wf : WellFounded r).min Set.univ Set.univ_nonempty

/-- The code of a list: `[] ↦ ⊥` and `a :: l ↦ pr a (lcode l)`. -/
noncomputable def lcode : List A → A
  | [] => least r
  | a :: l => pr r a (lcode l)

/-- The code of a record `(κ, v)`: the code of `κ ++ [v]`. -/
noncomputable def rcode (R : Rec A) : A := lcode r (R.1 ++ [R.2])

/-- The code of a history: the code of the list of the codes of its records. -/
noncomputable def hcode (H : List (Rec A)) : A := lcode r (H.map (rcode r))

variable {r}

theorem least_min (w : A) : ¬ r w (least r) := WellFounded.not_lt_min _ _ (Set.mem_univ w)

theorem eq_least {b : A} (hb : ∀ w, ¬ r w b) : b = least r := by
  rcases trichotomous_of r b (least r) with h | h | h
  · exact absurd h (least_min b)
  · exact h
  · exact absurd h (hb _)

theorem lcode_cons (a : A) (l : List A) : lcode r (a :: l) = pr r a (lcode r l) := rfl

theorem hcode_nil : hcode r ([] : List (Rec A)) = least r := rfl

theorem hcode_cons (R : Rec A) (H : List (Rec A)) :
    hcode r (R :: H) = pr r (rcode r R) (hcode r H) := rfl

theorem lcode_injective (hC : Codes (type r)) : Function.Injective (lcode r) := by
  intro l l' h
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons a l' => exact absurd h.symm (pr_ne_least hC a (lcode r l') least_min)
  | cons a l ih =>
    cases l' with
    | nil => exact absurd h (pr_ne_least hC a (lcode r l) least_min)
    | cons a' l' =>
      rw [lcode_cons, lcode_cons] at h
      obtain ⟨rfl, h2⟩ := pr_inj hC h
      rw [ih h2]

theorem rcode_injective (hC : Codes (type r)) : Function.Injective (rcode r) := fun R R' h => by
  obtain ⟨h1, h2⟩ := List.append_inj' (lcode_injective hC h) rfl
  exact Prod.ext h1 (List.singleton_inj.1 h2)

end Codes

/-! ### Formulas for codes -/

/-- `c` is the least element. -/
def botF (c w : ℕ) : Fml ordVocab := .all w (.lit false () ![w, c])

/-- `c` codes the list of the values of `xs`. The variables from `tmp` on are scratch. -/
def listF : ℕ → List ℕ → ℕ → Fml ordVocab
  | c, [], tmp => botF c tmp
  | c, x :: xs, tmp => .ex tmp (.and (PrF c x tmp (tmp + 1)) (listF tmp xs (tmp + 1)))

/-- `h'` codes the history `cur` extended by the record `(ks, v)`. -/
def consF (h' : ℕ) (ks : List ℕ) (v cur tmp : ℕ) : Fml ordVocab :=
  .ex tmp (.and (listF tmp (ks ++ [v]) (tmp + 1)) (PrF h' tmp cur (tmp + 1)))

/-- One step of `confF` at the list `tmp`: its head is a record `(ks, w)` with `w ≠ v`, or its tail
lies in the relation variable `2`. -/
def confBody (ks : List ℕ) (v tmp : ℕ) : Fml ordVocab :=
  .ex (tmp + 1) (.ex (tmp + 2) (.and (PrF tmp (tmp + 1) (tmp + 2) (tmp + 3))
    (.or (.ex (tmp + 3) (.and (.eq false (tmp + 3) v)
        (listF (tmp + 1) (ks ++ [tmp + 3]) (tmp + 4))))
      (.rvar 2 [tmp + 2]))))

/-- The history coded by `cur` records a value other than `v` under the key `ks`. -/
def confF (ks : List ℕ) (v cur tmp : ℕ) : Fml ordVocab :=
  .lfp 2 [tmp] (confBody ks v tmp) [cur]

/-- The Falsifier plays `v` at the key `ks`: this conflicts with the history `cur`, or `cont` holds
when `tmp` codes the extended history. -/
def recF (ks : List ℕ) (v cur tmp : ℕ) (cont : Fml ordVocab) : Fml ordVocab :=
  .or (confF ks v cur tmp) (.ex tmp (.and (consF tmp ks v cur (tmp + 1)) cont))

theorem wf_listF (Γ : ℕ → Option ℕ) : ∀ (c : ℕ) (xs : List ℕ) (tmp : ℕ), (listF c xs tmp).WF Γ
  | _, [], _ => trivial
  | _, _ :: xs, _ => ⟨wf_PrF _ _ _ _ Γ, wf_listF Γ _ xs _⟩

theorem wf_recF (ks : List ℕ) (v cur tmp : ℕ) {cont : Fml ordVocab} {Γ : ℕ → Option ℕ}
    (h : cont.WF Γ) : (recF ks v cur tmp cont).WF Γ :=
  ⟨⟨List.nodup_singleton _, rfl, wf_PrF _ _ _ _ _, ⟨trivial, wf_listF _ _ _ _⟩, by simp [Fml.WF]⟩,
    ⟨wf_listF _ _ _ _, wf_PrF _ _ _ _ _⟩, h⟩

/-! ### Semantics of the code formulas -/

section Sem

variable {A : Type} {r : A → A → Prop} [IsWellOrder A r] [Nonempty A] (hC : Codes (type r))
  (ρ : ℕ → List A → Prop)

theorem sat_botF {c w : ℕ} (h : c ≠ w) (s : ℕ → A) :
    (botF c w).Sat (ordInterp r) ρ s ↔ s c = least r := by
  have e : (botF c w).Sat (ordInterp r) ρ s ↔ ∀ a, ¬ r a (s c) := by
    simp [botF, Fml.Sat, ordInterp, Function.update_of_ne h]
  rw [e]
  exact ⟨eq_least, fun h' a => by rw [h']; exact least_min a⟩

include hC in
theorem sat_listF : ∀ (xs : List ℕ) (c tmp : ℕ) (s : ℕ → A), c < tmp → (∀ x ∈ xs, x < tmp) →
    ((listF c xs tmp).Sat (ordInterp r) ρ s ↔ s c = lcode r (xs.map s))
  | [], c, tmp, s, hc, _ => sat_botF ρ hc.ne s
  | x :: xs, c, tmp, s, hc, hx => by
    have hxt : x < tmp := hx x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y < tmp := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have e1 : ∀ a, (PrF c x tmp (tmp + 1)).Sat (ordInterp r) ρ (Function.update s tmp a) ↔
        s c = pr r (s x) a := fun a => by
      rw [sat_PrF hC ρ _ (Nat.lt_succ_of_lt hc) (Nat.lt_succ_of_lt hxt) (Nat.lt_succ_self tmp),
        Function.update_self, Function.update_of_ne hc.ne, Function.update_of_ne hxt.ne]
    have e2 : ∀ a, (listF tmp xs (tmp + 1)).Sat (ordInterp r) ρ (Function.update s tmp a) ↔
        a = lcode r (xs.map s) := fun a => by
      rw [sat_listF xs tmp (tmp + 1) _ (Nat.lt_succ_self tmp)
        (fun y hy => Nat.lt_succ_of_lt (hxs y hy)), Function.update_self, map_update_of_lt s hxs]
    show (∃ a, _ ∧ _) ↔ _
    simp only [e1, e2, List.map_cons, lcode_cons]
    exact ⟨fun ⟨a, h1, h2⟩ => by subst h2; exact h1, fun h => ⟨_, h, rfl⟩⟩

include hC in
theorem sat_consF {h' : ℕ} {ks : List ℕ} {v cur tmp : ℕ} (hh : h' < tmp) (hk : ∀ k ∈ ks, k < tmp)
    (hv : v < tmp) (hcur : cur < tmp) (s : ℕ → A) :
    (consF h' ks v cur tmp).Sat (ordInterp r) ρ s ↔
      s h' = pr r (rcode r (ks.map s, s v)) (s cur) := by
  have hkv : ∀ y ∈ ks ++ [v], y < tmp := fun y hy => by
    rcases List.mem_append.1 hy with hy | hy
    · exact hk y hy
    · rw [List.mem_singleton.1 hy]; exact hv
  have e1 : ∀ a, (listF tmp (ks ++ [v]) (tmp + 1)).Sat (ordInterp r) ρ (Function.update s tmp a) ↔
      a = rcode r (ks.map s, s v) := fun a => by
    rw [sat_listF hC ρ _ _ _ _ (Nat.lt_succ_self tmp) (fun y hy => Nat.lt_succ_of_lt (hkv y hy)),
      Function.update_self, map_update_of_lt s hkv]
    simp [rcode]
  have e2 : ∀ a, (PrF h' tmp cur (tmp + 1)).Sat (ordInterp r) ρ (Function.update s tmp a) ↔
      s h' = pr r a (s cur) := fun a => by
    rw [sat_PrF hC ρ _ (Nat.lt_succ_of_lt hh) (Nat.lt_succ_self tmp) (Nat.lt_succ_of_lt hcur),
      Function.update_self, Function.update_of_ne hh.ne, Function.update_of_ne hcur.ne]
  show (∃ a, _ ∧ _) ↔ _
  simp only [e1, e2]
  exact ⟨fun ⟨a, h1, h2⟩ => by subst h1; exact h2, fun h => ⟨_, rfl, h⟩⟩

include hC in
theorem sat_confBody {ks : List ℕ} {v tmp : ℕ} (hk : ∀ k ∈ ks, k < tmp) (hv : v < tmp)
    (s : ℕ → A) (c : A) :
    (confBody ks v tmp).Sat (ordInterp r) ρ (Function.update s tmp c) ↔
      ∃ a b, c = pr r a b ∧ ((∃ w, w ≠ s v ∧ a = rcode r (ks.map s, w)) ∨ ρ 2 [b]) := by
  have hl : ∀ y ∈ ks ++ [tmp + 3], y < tmp + 4 := fun y hy => by
    rcases List.mem_append.1 hy with hy | hy
    · have := hk y hy; omega
    · rw [List.mem_singleton.1 hy]; omega
  simp only [confBody, Fml.Sat]
  refine exists_congr fun a => exists_congr fun b => ?_
  rw [sat_PrF hC ρ _ (by omega : tmp < tmp + 3) (by omega : tmp + 1 < tmp + 3)
    (by omega : tmp + 2 < tmp + 3)]
  refine and_congr (by simp) (or_congr (exists_congr fun w => ?_) (by simp))
  rw [sat_listF hC ρ _ _ _ _ (by omega : tmp + 1 < tmp + 4) hl]
  have hlo : ∀ x < tmp, Function.update (Function.update (Function.update
      (Function.update s tmp c) (tmp + 1) a) (tmp + 2) b) (tmp + 3) w x = s x := fun x hx => by
    rw [Function.update_of_ne (show x ≠ tmp + 3 by omega),
      Function.update_of_ne (show x ≠ tmp + 2 by omega),
      Function.update_of_ne (show x ≠ tmp + 1 by omega), Function.update_of_ne (show x ≠ tmp by omega)]
  rw [List.map_append, List.map_congr_left fun x hx => hlo x (hk x hx), hlo v hv]
  simp [rcode]

include hC in
theorem sat_confF {ks : List ℕ} {v cur tmp : ℕ} (hk : ∀ k ∈ ks, k < tmp) (hv : v < tmp)
    (s : ℕ → A) (H : List (Rec A)) (hs : s cur = hcode r H) :
    (confF ks v cur tmp).Sat (ordInterp r) ρ s ↔ Conf H (ks.map s) (s v) := by
  show lfpF (ordInterp r) 2 [tmp] (confBody ks v tmp) ρ s [s cur] ↔ _
  rw [hs]
  clear hs
  induction H with
  | nil =>
    rw [lfpF_iff]
    refine iff_of_false (fun h => ?_) (fun ⟨w, hw, _⟩ => List.not_mem_nil hw)
    obtain ⟨a, b, hab, -⟩ := (sat_confBody hC _ hk hv s _).1 h.2
    exact pr_ne_least hC a b least_min hab.symm
  | cons R H ih =>
    rw [lfpF_iff]
    refine (and_iff_right rfl).trans ((sat_confBody hC _ hk hv s _).trans ?_)
    rw [Function.update_self, hcode_cons]
    constructor
    · rintro ⟨a, b, hab, h⟩
      obtain ⟨rfl, rfl⟩ := pr_inj hC hab
      rcases h with ⟨w, hw, he⟩ | h
      · exact ⟨w, by rw [rcode_injective hC he]; exact List.mem_cons_self, hw⟩
      · obtain ⟨w, hw, hne⟩ := ih.1 h
        exact ⟨w, List.mem_cons_of_mem _ hw, hne⟩
    · rintro ⟨w, hw, hne⟩
      refine ⟨rcode r R, hcode r H, rfl, ?_⟩
      rcases List.mem_cons.1 hw with h | h
      · exact Or.inl ⟨w, hne, by rw [h]⟩
      · exact Or.inr (ih.2 ⟨w, h, hne⟩)

include hC in
theorem sat_recF {ks : List ℕ} {v cur tmp : ℕ} (hk : ∀ k ∈ ks, k < tmp) (hv : v < tmp)
    (hcur : cur < tmp) (cont : Fml ordVocab) (s : ℕ → A) (H : List (Rec A))
    (hs : s cur = hcode r H) :
    (recF ks v cur tmp cont).Sat (ordInterp r) ρ s ↔ Conf H (ks.map s) (s v) ∨
      cont.Sat (ordInterp r) ρ (Function.update s tmp (hcode r ((ks.map s, s v) :: H))) := by
  have hc : ∀ a, (consF tmp ks v cur (tmp + 1)).Sat (ordInterp r) ρ (Function.update s tmp a) ↔
      a = hcode r ((ks.map s, s v) :: H) := fun a => by
    rw [sat_consF hC ρ (Nat.lt_succ_self _) (fun k hk' => Nat.lt_succ_of_lt (hk k hk'))
      (Nat.lt_succ_of_lt hv) (Nat.lt_succ_of_lt hcur), Function.update_self, map_update_of_lt s hk,
      Function.update_of_ne hv.ne, Function.update_of_ne hcur.ne, hs, hcode_cons]
  refine or_congr (sat_confF hC ρ hk hv s H hs) ?_
  show (∃ a, _ ∧ _) ↔ _
  simp only [hc]
  exact ⟨fun ⟨a, h1, h2⟩ => by subst h1; exact h2, fun h => ⟨_, rfl, h⟩⟩

omit [IsWellOrder A r] [Nonempty A] in
theorem sat_assign {x y : ℕ} (hxy : x ≠ y) (φ : Fml ordVocab) (S : ℕ → A) :
    (Fml.ex x (.and (.eq true x y) φ)).Sat (ordInterp r) ρ S ↔
      φ.Sat (ordInterp r) ρ (Function.update S x (S y)) := by
  simp only [Fml.Sat, Function.update_self, Function.update_of_ne hxy.symm, iff_true]
  exact ⟨fun ⟨b, hb, h⟩ => by subst hb; exact h, fun h => ⟨_, rfl, h⟩⟩

end Sem

/-! ### The translation of a round -/

section Round

variable {n : ℕ} {ar : Fin n → ℕ}

/-- The variable holding the bit `b`: `off` holds `z`, and `off + 1` holds `o`. -/
def bv (off : ℕ) : Bool → ℕ
  | false => off
  | true => off + 1

/-- The variables of the key `keyN π regs`. -/
def kN (off : ℕ) (vars : List ℕ) (π : List Bool) : List ℕ := off :: (π.map (bv off) ++ vars)

/-- The variables of the key `keyX i ȳ`. -/
def kX (off : ℕ) (i : Fin n) (ys : List ℕ) : List ℕ :=
  (off + 1) :: (List.ofFn (fun j : Fin n => bv off (decide (j = i))) ++ ys)

/-- A claim (claims are false) in polarity `pol`. -/
def claimF : Bool → Fml ordVocab
  | true => .ff
  | false => .tt

/-- **The translation of a round** at the node `φ` with polarity `pol` and path `π`. The variables
of `θ` are below `off`, the variables `off` and `off + 1` hold `z` and `o`, `cur` holds the code of
the history, and the variables from `fr` on are free. -/
def roundF (off : ℕ) (vars : List ℕ) :
    SCL.Formula (ordVocab.extN ar) ℕ → Bool → List Bool → ℕ → ℕ → Fml ordVocab
  | .rel (.inl R) xs, pol, _, cur, _ => .or (.lit pol R xs) (.rvar 1 [cur])
  | .rel (.inr i) xs, pol, _, cur, fr =>
      recF (kX off i (List.ofFn xs)) (bv off !pol) cur fr (.rvar 1 [fr])
  | .eq x y, pol, _, cur, _ => .or (.eq pol x y) (.rvar 1 [cur])
  | .neg φ, pol, π, cur, fr => roundF off vars φ (!pol) (π ++ [false]) cur fr
  | .conj φ ψ, true, π, cur, fr =>
      .and (recF (kN off vars π) off cur fr (roundF off vars φ true (π ++ [false]) fr (fr + 1)))
        (recF (kN off vars π) (off + 1) cur fr (roundF off vars ψ true (π ++ [true]) fr (fr + 1)))
  | .conj φ ψ, false, π, cur, fr =>
      .or (roundF off vars φ false (π ++ [false]) cur fr)
        (roundF off vars ψ false (π ++ [true]) cur fr)
  | .disj φ ψ, true, π, cur, fr =>
      .or (roundF off vars φ true (π ++ [false]) cur fr)
        (roundF off vars ψ true (π ++ [true]) cur fr)
  | .disj φ ψ, false, π, cur, fr =>
      .and (recF (kN off vars π) off cur fr (roundF off vars φ false (π ++ [false]) fr (fr + 1)))
        (recF (kN off vars π) (off + 1) cur fr (roundF off vars ψ false (π ++ [true]) fr (fr + 1)))
  | .ex x φ, true, π, cur, fr => .ex x (roundF off vars φ true (π ++ [false]) cur fr)
  | .ex x φ, false, π, cur, fr =>
      .all fr (recF (kN off vars π) fr cur (fr + 1)
        (.ex x (.and (.eq true x fr) (roundF off vars φ false (π ++ [false]) (fr + 1) (fr + 2)))))
  | .all x φ, true, π, cur, fr =>
      .all fr (recF (kN off vars π) fr cur (fr + 1)
        (.ex x (.and (.eq true x fr) (roundF off vars φ true (π ++ [false]) (fr + 1) (fr + 2)))))
  | .all x φ, false, π, cur, fr => .ex x (roundF off vars φ false (π ++ [false]) cur fr)
  | .claim _, pol, _, cur, _ => .or (claimF pol) (.rvar 1 [cur])
  | .label _ φ, pol, π, cur, fr => roundF off vars φ pol (π ++ [false]) cur fr

theorem wf_roundF (off : ℕ) (vars : List ℕ) {Γ : ℕ → Option ℕ} (hΓ : Γ 1 = some 1) :
    ∀ (φ : SCL.Formula (ordVocab.extN ar) ℕ) (pol : Bool) (π : List Bool) (cur fr : ℕ),
      (roundF off vars φ pol π cur fr).WF Γ
  | .rel (.inl _) _, _, _, _, _ => ⟨trivial, hΓ⟩
  | .rel (.inr _) _, _, _, _, _ => wf_recF _ _ _ _ hΓ
  | .eq _ _, _, _, _, _ => ⟨trivial, hΓ⟩
  | .neg φ, _, _, _, _ => wf_roundF off vars hΓ φ _ _ _ _
  | .conj φ ψ, true, _, _, _ => ⟨wf_recF _ _ _ _ (wf_roundF off vars hΓ φ _ _ _ _),
      wf_recF _ _ _ _ (wf_roundF off vars hΓ ψ _ _ _ _)⟩
  | .conj φ ψ, false, _, _, _ => ⟨wf_roundF off vars hΓ φ _ _ _ _, wf_roundF off vars hΓ ψ _ _ _ _⟩
  | .disj φ ψ, true, _, _, _ => ⟨wf_roundF off vars hΓ φ _ _ _ _, wf_roundF off vars hΓ ψ _ _ _ _⟩
  | .disj φ ψ, false, _, _, _ => ⟨wf_recF _ _ _ _ (wf_roundF off vars hΓ φ _ _ _ _),
      wf_recF _ _ _ _ (wf_roundF off vars hΓ ψ _ _ _ _)⟩
  | .ex _ φ, true, _, _, _ => wf_roundF off vars hΓ φ _ _ _ _
  | .ex _ φ, false, _, _, _ => wf_recF _ _ _ _ ⟨trivial, wf_roundF off vars hΓ φ _ _ _ _⟩
  | .all _ φ, true, _, _, _ => wf_recF _ _ _ _ ⟨trivial, wf_roundF off vars hΓ φ _ _ _ _⟩
  | .all _ φ, false, _, _, _ => wf_roundF off vars hΓ φ _ _ _ _
  | .claim _, true, _, _, _ => ⟨trivial, hΓ⟩
  | .claim _, false, _, _, _ => ⟨trivial, hΓ⟩
  | .label _ φ, _, _, _, _ => wf_roundF off vars hΓ φ _ _ _ _

theorem bv_lt (off : ℕ) (b : Bool) : bv off b < off + 2 := by cases b <;> simp [bv]

theorem kN_lt {off : ℕ} {vars : List ℕ} (hvars : ∀ x ∈ vars, x < off) (π : List Bool) {t : ℕ}
    (ht : off + 2 ≤ t) : ∀ k ∈ kN off vars π, k < t := by
  intro k hk
  simp only [kN, List.mem_cons, List.mem_append, List.mem_map] at hk
  rcases hk with rfl | ⟨b, -, rfl⟩ | hk
  · omega
  · have := bv_lt off b; omega
  · have := hvars k hk; omega

theorem kX_lt {off : ℕ} (i : Fin n) {k : ℕ} {xs : Fin k → ℕ} (hxs : ∀ j, xs j < off) {t : ℕ}
    (ht : off + 2 ≤ t) : ∀ y ∈ kX off i (List.ofFn xs), y < t := by
  intro y hy
  simp only [kX, List.mem_cons, List.mem_append, List.mem_ofFn] at hy
  rcases hy with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · omega
  · have := bv_lt off (decide (j = i)); omega
  · have := hxs j; omega

section Agree

variable {A : Type} {off : ℕ} {z o : A} {S s : ℕ → A}

/-- The assignment `S` of the formula agrees with the assignment `s` of the game below `off`, and
holds `z` and `o` at `off` and `off + 1`. -/
structure Agree (off : ℕ) (z o : A) (S s : ℕ → A) : Prop where
  hz : S off = z
  ho : S (off + 1) = o
  lt : ∀ v < off, S v = s v

theorem Agree.update_hi (h : Agree off z o S s) {t : ℕ} (ht : off + 2 ≤ t) (c : A) :
    Agree off z o (Function.update S t c) s :=
  ⟨by rw [Function.update_of_ne (by omega)]; exact h.hz,
    by rw [Function.update_of_ne (by omega)]; exact h.ho,
    fun v hv => by rw [Function.update_of_ne (by omega)]; exact h.lt v hv⟩

theorem Agree.update_lo (h : Agree off z o S s) {x : ℕ} (hx : x < off) (a : A) :
    Agree off z o (Function.update S x a) (Function.update s x a) :=
  ⟨by rw [Function.update_of_ne (by omega)]; exact h.hz,
    by rw [Function.update_of_ne (by omega)]; exact h.ho,
    fun v hv => by
      by_cases hvx : v = x
      · subst hvx; simp
      · rw [Function.update_of_ne hvx, Function.update_of_ne hvx]; exact h.lt v hv⟩

theorem Agree.bit (h : Agree off z o S s) (b : Bool) : S (bv off b) = valB z o b := by
  cases b
  · exact h.hz
  · exact h.ho

theorem Agree.keyN_eq (h : Agree off z o S s) {vars : List ℕ} (hvars : ∀ x ∈ vars, x < off)
    (π : List Bool) : (kN off vars π).map S = keyN z o π (vars.map s) := by
  have e1 : (π.map (bv off)).map S = π.map (valB z o) := by
    rw [List.map_map]
    exact List.map_congr_left fun b _ => h.bit b
  have e2 : vars.map S = vars.map s := List.map_congr_left fun x hx => h.lt x (hvars x hx)
  simp only [kN, keyN, List.map_cons, List.map_append, e1, e2, h.hz]

theorem Agree.keyX_eq (h : Agree off z o S s) (i : Fin n) {k : ℕ} {xs : Fin k → ℕ}
    (hxs : ∀ j, xs j < off) : (kX off i (List.ofFn xs)).map S = keyX z o i (List.ofFn (s ∘ xs)) := by
  have e1 : (List.ofFn fun j : Fin n => bv off (decide (j = i))).map S = onehot z o n i := by
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun j => ?_)
    simp only [Function.comp_apply, h.bit]
    by_cases hj : j = i <;> simp [hj, valB]
  have e2 : (List.ofFn xs).map S = List.ofFn (s ∘ xs) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => h.lt _ (hxs j))
  simp only [kX, keyX, List.map_cons, List.map_append, e1, e2, h.ho]

end Agree

section RoundSem

variable {A : Type} {r : A → A → Prop} [IsWellOrder A r] [Nonempty A] (hC : Codes (type r))
  (ρ : ℕ → List A → Prop)

include hC in
/-- **A round, translated.** If the assignments agree and `cur` codes `H`, the translation holds iff
the Verifier wins the round of `Lazy.RW` in which a restart with `H'` means that the relation
variable `1` contains the code of `H'`. -/
theorem sat_roundF {off : ℕ} {vars : List ℕ} (hvars : ∀ x ∈ vars, x < off) {z o : A} :
    ∀ (φ : SCL.Formula (ordVocab.extN ar) ℕ) (pol : Bool) (π : List Bool) (cur fr : ℕ)
      (S s : ℕ → A) (H : List (Rec A)), VarsLt off φ → off + 2 ≤ cur → cur < fr →
      Agree off z o S s → S cur = hcode r H →
      ((roundF off vars φ pol π cur fr).Sat (ordInterp r) ρ S ↔
        RW (ordInterp r) vars z o (fun H' => ρ 1 [hcode r H']) φ pol π s H)
  | .rel (.inl R) xs, pol, π, cur, fr, S, s, H, hφ, _, _, hI, hS => by
    have e : S ∘ xs = s ∘ xs := funext fun j => hI.lt _ (hφ j)
    simp only [roundF, RW, Fml.Sat, List.map_cons, List.map_nil, hS]
    exact or_congr (iff_congr (Iff.of_eq (congrArg (ordInterp r R) e)) Iff.rfl) Iff.rfl
  | .rel (.inr i) xs, pol, π, cur, fr, S, s, H, hφ, h1, h2, hI, hS => by
    simp only [roundF, RW]
    rw [sat_recF hC ρ (kX_lt i hφ (by omega)) (by have := bv_lt off (!pol); omega) h2 _ S H hS,
      hI.keyX_eq i hφ, hI.bit]
    simp only [Fml.Sat, List.map_cons, List.map_nil, Function.update_self]
  | .eq x y, pol, π, cur, fr, S, s, H, hφ, _, _, hI, hS => by
    simp only [roundF, RW, Fml.Sat, List.map_cons, List.map_nil, hI.lt x hφ.1, hI.lt y hφ.2, hS]
  | .neg φ, pol, π, cur, fr, S, s, H, hφ, h1, h2, hI, hS => by
    simp only [roundF, RW]
    exact sat_roundF hvars φ _ _ cur fr S s H hφ h1 h2 hI hS
  | .conj φ ψ, true, π, cur, fr, S, s, H, hφ, h1, h2, hI, hS => by
    simp only [roundF, RW, Fml.Sat]
    rw [sat_recF hC ρ (kN_lt hvars π (by omega)) (by omega) h2 _ S H hS,
      sat_recF hC ρ (kN_lt hvars π (by omega)) (by omega) h2 _ S H hS, hI.keyN_eq hvars π, hI.hz, hI.ho]
    exact and_congr
      (or_congr_right (sat_roundF hvars φ true _ fr (fr + 1) _ s _ hφ.1 (by omega) (by omega)
        (hI.update_hi (by omega) _) (by simp)))
      (or_congr_right (sat_roundF hvars ψ true _ fr (fr + 1) _ s _ hφ.2 (by omega) (by omega)
        (hI.update_hi (by omega) _) (by simp)))
  | .conj φ ψ, false, π, cur, fr, S, s, H, hφ, h1, h2, hI, hS => by
    simp only [roundF, RW, Fml.Sat]
    exact or_congr (sat_roundF hvars φ false _ cur fr S s H hφ.1 h1 h2 hI hS)
      (sat_roundF hvars ψ false _ cur fr S s H hφ.2 h1 h2 hI hS)
  | .disj φ ψ, true, π, cur, fr, S, s, H, hφ, h1, h2, hI, hS => by
    simp only [roundF, RW, Fml.Sat]
    exact or_congr (sat_roundF hvars φ true _ cur fr S s H hφ.1 h1 h2 hI hS)
      (sat_roundF hvars ψ true _ cur fr S s H hφ.2 h1 h2 hI hS)
  | .disj φ ψ, false, π, cur, fr, S, s, H, hφ, h1, h2, hI, hS => by
    simp only [roundF, RW, Fml.Sat]
    rw [sat_recF hC ρ (kN_lt hvars π (by omega)) (by omega) h2 _ S H hS,
      sat_recF hC ρ (kN_lt hvars π (by omega)) (by omega) h2 _ S H hS, hI.keyN_eq hvars π, hI.hz, hI.ho]
    exact and_congr
      (or_congr_right (sat_roundF hvars φ false _ fr (fr + 1) _ s _ hφ.1 (by omega) (by omega)
        (hI.update_hi (by omega) _) (by simp)))
      (or_congr_right (sat_roundF hvars ψ false _ fr (fr + 1) _ s _ hφ.2 (by omega) (by omega)
        (hI.update_hi (by omega) _) (by simp)))
  | .ex x φ, true, π, cur, fr, S, s, H, hφ, h1, h2, hI, hS => by
    obtain ⟨hx, hφ⟩ := hφ
    simp only [roundF, RW, Fml.Sat]
    exact exists_congr fun a => sat_roundF hvars φ true _ cur fr _ _ H hφ h1 h2 (hI.update_lo hx a)
      (by rw [Function.update_of_ne (by omega)]; exact hS)
  | .ex x φ, false, π, cur, fr, S, s, H, hφ, h1, h2, hI, hS => by
    obtain ⟨hx, hφ⟩ := hφ
    simp only [roundF, RW, Fml.Sat]
    refine forall_congr' fun a => ?_
    have hS' : Function.update S fr a cur = hcode r H := by
      rw [Function.update_of_ne (by omega)]; exact hS
    rw [sat_recF hC ρ (kN_lt hvars π (by omega)) (Nat.lt_succ_self fr) (by omega) _ _ H hS',
      map_update_of_lt S (kN_lt hvars π (by omega)), Function.update_self, hI.keyN_eq hvars π]
    refine or_congr_right ?_
    rw [sat_assign ρ (by omega : x ≠ fr), update_succ_apply]
    exact sat_roundF hvars φ false _ (fr + 1) (fr + 2) _ _ _ hφ (by omega) (by omega)
      (((hI.update_hi (by omega) a).update_hi (by omega) _).update_lo hx a)
      (by rw [Function.update_of_ne (by omega), Function.update_self])
  | .all x φ, true, π, cur, fr, S, s, H, hφ, h1, h2, hI, hS => by
    obtain ⟨hx, hφ⟩ := hφ
    simp only [roundF, RW, Fml.Sat]
    refine forall_congr' fun a => ?_
    have hS' : Function.update S fr a cur = hcode r H := by
      rw [Function.update_of_ne (by omega)]; exact hS
    rw [sat_recF hC ρ (kN_lt hvars π (by omega)) (Nat.lt_succ_self fr) (by omega) _ _ H hS',
      map_update_of_lt S (kN_lt hvars π (by omega)), Function.update_self, hI.keyN_eq hvars π]
    refine or_congr_right ?_
    rw [sat_assign ρ (by omega : x ≠ fr), update_succ_apply]
    exact sat_roundF hvars φ true _ (fr + 1) (fr + 2) _ _ _ hφ (by omega) (by omega)
      (((hI.update_hi (by omega) a).update_hi (by omega) _).update_lo hx a)
      (by rw [Function.update_of_ne (by omega), Function.update_self])
  | .all x φ, false, π, cur, fr, S, s, H, hφ, h1, h2, hI, hS => by
    obtain ⟨hx, hφ⟩ := hφ
    simp only [roundF, RW, Fml.Sat]
    exact exists_congr fun a => sat_roundF hvars φ false _ cur fr _ _ H hφ h1 h2 (hI.update_lo hx a)
      (by rw [Function.update_of_ne (by omega)]; exact hS)
  | .claim _, true, π, cur, fr, S, s, H, _, _, _, _, hS => by
    simp [roundF, RW, claimF, Fml.Sat, hS]
  | .claim _, false, π, cur, fr, S, s, H, _, _, _, _, _ => by
    simp [roundF, RW, claimF, Fml.Sat]
  | .label _ φ, pol, π, cur, fr, S, s, H, hφ, h1, h2, hI, hS => by
    simp only [roundF, RW]
    exact sat_roundF hvars φ pol _ cur fr S s H hφ h1 h2 hI hS

/-! ### The fixed point -/

/-- **The simulation of `∀X̄ θ`.** The variables of `θ` are below `off`, and `vars` contains its
quantified variables. -/
def simF (off : ℕ) (vars : List ℕ) (θ : SCL.Formula (ordVocab.extN ar) ℕ) : Fml ordVocab :=
  .ex off (.ex (off + 1) (.and (.eq false off (off + 1)) (.ex (off + 2)
    (.and (botF (off + 2) (off + 3))
      (.lfp 1 [off + 2] (roundF off vars θ true [] (off + 2) (off + 3)) [off + 2])))))

omit [IsWellOrder A r] [Nonempty A] in
theorem wf_simF (off : ℕ) (vars : List ℕ) (θ : SCL.Formula (ordVocab.extN ar) ℕ) :
    (simF off vars θ).WF (fun _ => none) :=
  ⟨trivial, trivial, List.nodup_singleton _, rfl, wf_roundF off vars (by simp) θ _ _ _ _⟩

include hC in
/-- **The fixed point is the least fixed point of the round operator** (`Lazy.Op`), read through
the codes of histories. -/
theorem lfp_transfer {off : ℕ} {vars : List ℕ} (hvars : ∀ x ∈ vars, x < off)
    {θ : SCL.Formula (ordVocab.extN ar) ℕ} (hθ : VarsLt off θ) {z o : A} {S₀ s : ℕ → A}
    (hI : Agree off z o S₀ s) (H : List (Rec A)) :
    lfpF (ordInterp r) 1 [off + 2] (roundF off vars θ true [] (off + 2) (off + 3)) ρ S₀
        [hcode r H] ↔ lfpP (Op (ordInterp r) vars z o θ s) H := by
  have key : ∀ (P : List A → Prop) (H : List (Rec A)),
      opF (ordInterp r) 1 [off + 2] (roundF off vars θ true [] (off + 2) (off + 3)) ρ S₀ P
          [hcode r H] ↔ Op (ordInterp r) vars z o θ s (fun H' => P [hcode r H']) H := by
    intro P H
    have h := sat_roundF hC (Function.update ρ 1 P) hvars θ true [] (off + 2) (off + 3)
      (Function.update S₀ (off + 2) (hcode r H)) s H hθ le_rfl (Nat.lt_succ_self _)
      (hI.update_hi le_rfl _) (Function.update_self _ _ _)
    simp only [Function.update_self] at h
    exact ⟨fun h' => h.1 h'.2, fun h' => ⟨rfl, h.2 h'⟩⟩
  constructor
  · intro h
    refine lfpF_least (P := fun t => ∀ H, t = [hcode r H] → lfpP (Op (ordInterp r) vars z o θ s) H)
      ?_ h H rfl
    intro t ht H' he
    subst he
    exact lfpP_pre (op_mono _ _ _ _ θ s)
      (op_mono _ _ _ _ θ s _ _ (fun H'' h'' => h'' H'' rfl) H' ((key _ H').1 ht))
  · intro h
    exact lfpP_least (Q := fun H => lfpF (ordInterp r) 1 [off + 2]
      (roundF off vars θ true [] (off + 2) (off + 3)) ρ S₀ [hcode r H])
      (fun H' h' => lfpF_pre ((key _ H').2 h')) h

include hC in
/-- **Lemma `ord:uso`.** On a countable infinite well-order whose type lies in `Codes`, `simF`
holds iff `θ` holds under every interpretation of the relation variables. -/
theorem sat_simF [Countable A] [Infinite A] {off : ℕ} {vars : List ℕ}
    (hvars : ∀ x ∈ vars, x < off) {θ : SCL.Formula (ordVocab.extN ar) ℕ} (hθ : VarsLt off θ)
    (hb : BoundIn vars θ) (s : ℕ → A) :
    (simF off vars θ).Sat (ordInterp r) ρ s ↔
      ∀ P : ∀ i, (Fin (ar i) → A) → Prop, θ.Sat ((ordInterp r).extN P) s := by
  have init : ∀ z o : A, Agree off z o (Function.update (Function.update s off z) (off + 1) o) s :=
    fun z o => ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
      Function.update_self _ _ _,
      fun v hv => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]⟩
  constructor
  · rintro ⟨z, o, hne, b, hbot, hl⟩
    have hzo : z ≠ o := fun h => Bool.false_ne_true (hne.1 (by
      rw [(init z o).hz, (init z o).ho]; exact h))
    rw [sat_botF ρ (by omega), Function.update_self] at hbot
    subst hbot
    have hI := (init z o).update_hi (le_refl (off + 2)) (least r)
    have hl' : lfpF (ordInterp r) 1 [off + 2] (roundF off vars θ true [] (off + 2) (off + 3)) ρ
        (Function.update (Function.update (Function.update s off z) (off + 1) o) (off + 2)
          (least r)) [hcode r []] := by
      have := (sat_lfp_iff _ _ _ _ _ _ _).1 hl
      rwa [List.map_cons, List.map_nil, Function.update_self] at this
    exact (lazy_iff hzo hb s).1 ((lfp_transfer hC ρ hvars hθ hI []).1 hl')
  · intro h
    obtain ⟨z, o, hzo⟩ := exists_pair_ne A
    have hI := (init z o).update_hi (le_refl (off + 2)) (least r)
    refine ⟨z, o, iff_of_false (by rw [(init z o).hz, (init z o).ho]; exact hzo)
      Bool.false_ne_true, least r, (sat_botF ρ (by omega) _).2 (Function.update_self _ _ _), ?_⟩
    refine (sat_lfp_iff _ _ _ _ _ _ _).2 ?_
    rw [List.map_cons, List.map_nil, Function.update_self]
    exact (lfp_transfer hC ρ hvars hθ hI []).2 ((lazy_iff hzo hb s).2 h)

end RoundSem

end Round

/-! ### `CodingSim` -/

/-- **Lemmas `ord:coding` and `ord:uso`.** -/
theorem codingSim : CodingSim := by
  refine ⟨Codes, ⟨notCodesF.toSCL, fun A _ r _ s => ?_⟩, fun _ h => omega_le_of_codes h,
    fun _ hω hcl => codes_of_closed hω hcl, fun Ψ => ?_⟩
  · rw [holds_toSCL (ordInterp r) wf_notCodesF (fun _ _ => False) s]
    exact sat_notCodesF r _ s
  · obtain ⟨off, hoff⟩ := exists_varsLt Ψ.θ
    refine ⟨(simF off (qvars Ψ.θ) Ψ.θ).toSCL, fun A r _ s _ _ hC => ?_⟩
    rw [holds_toSCL (ordInterp r) (wf_simF off (qvars Ψ.θ) Ψ.θ) (fun _ _ => False) s]
    exact sat_simF hC _ (qvars_lt Ψ.θ hoff) hoff (boundIn_qvars Ψ.θ) s

end Sim

end Bounded

end Dissertation
