import Mathlib.Computability.Primrec.List

/-!
# Small helpers for primitive recursion
-/

set_option linter.unusedSectionVars false

namespace CQC.PrimHelp

open Primrec

variable {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]

theorem primrecRel_mem [DecidableEq β] : PrimrecRel (fun (b : β) (l : List β) => b ∈ l) := by
  have : PrimrecPred fun p : β × List β => p.2.idxOf p.1 < p.2.length :=
    Primrec.nat_lt.comp (Primrec.list_idxOf.comp Primrec.fst Primrec.snd)
      (Primrec.list_length.comp Primrec.snd)
  exact this.of_eq fun p => List.idxOf_lt_length_iff

theorem primrec_list_all {l : α → List β} {p : α → β → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec fun a => (l a).all (p a) := by
  refine (Primrec.list_foldr (f := l) (g := fun _ => true)
    (h := fun a (q : β × Bool) => p a q.1 && q.2) hl (Primrec.const true)
    (Primrec.and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons b t ih => simp [List.all_cons, ih]

theorem primrec_list_any {l : α → List β} {p : α → β → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec fun a => (l a).any (p a) := by
  refine (Primrec.list_foldr (f := l) (g := fun _ => false)
    (h := fun a (q : β × Bool) => p a q.1 || q.2) hl (Primrec.const false)
    (Primrec.or.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons b t ih => simp [List.any_cons, ih]

theorem primrec_countP {l : α → List β} {p : α → β → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec fun a => (l a).countP (p a) := by
  refine (Primrec.list_foldr (f := l) (g := fun _ => 0)
    (h := fun a (q : β × ℕ) => if p a q.1 = true then q.2 + 1 else q.2) hl (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.const true)) (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons b t ih =>
    simp only [List.foldr_cons, ih, List.countP_cons]
    split_ifs <;> simp_all

omit [Primcodable β] in
/-- A flat map over a constant list of primitive recursive functions. -/
theorem primrec_flatMap_const (K : List β) {f : α → β → List σ}
    (hf : ∀ b ∈ K, Primrec fun a => f a b) : Primrec fun a => K.flatMap (f a) := by
  induction K with
  | nil => exact Primrec.const []
  | cons b K ih =>
    simp only [List.flatMap_cons]
    exact Primrec.list_append.comp (hf b (List.mem_cons_self ..))
      (ih fun b' hb' => hf b' (List.mem_cons_of_mem _ hb'))

omit [Primcodable β] in
/-- A map over a constant list of primitive recursive functions. -/
theorem primrec_map_const (K : List β) {f : α → β → σ}
    (hf : ∀ b ∈ K, Primrec fun a => f a b) : Primrec fun a => K.map (f a) := by
  induction K with
  | nil => exact Primrec.const []
  | cons b K ih =>
    simp only [List.map_cons]
    exact Primrec.list_cons.comp (hf b (List.mem_cons_self ..))
      (ih fun b' hb' => hf b' (List.mem_cons_of_mem _ hb'))

theorem primrec_replicate {n : α → ℕ} {x : α → β} (hn : Primrec n) (hx : Primrec x) :
    Primrec fun a => List.replicate (n a) (x a) := by
  refine (Primrec.list_map (Primrec.list_range.comp hn) (hx.comp Primrec.fst).to₂).of_eq
    fun a => ?_
  simp [List.map_const']

end CQC.PrimHelp
