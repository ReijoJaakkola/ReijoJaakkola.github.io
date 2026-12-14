import CQC.Final.ConcRed

/-!
# The concrete reduction is primitive recursive

`primrec_cred : Primrec cred`.
-/

set_option linter.unusedSectionVars false

namespace CQC

namespace Conc

open Primrec PrimHelp

variable {α : Type} [Primcodable α]

theorem primrec_filter {β : Type} [Primcodable β] {l : α → List β} {p : α → β → Bool}
    (hl : Primrec l) (hp : Primrec₂ p) : Primrec fun a => (l a).filter (p a) := by
  refine (Primrec.listFilterMap hl (Primrec.cond hp (Primrec.option_some.comp Primrec.snd)
    (Primrec.const none)).to₂).of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons b t ih =>
    rw [List.filterMap_cons, List.filter_cons, ← ih]
    cases p a b <;> rfl

/-! ### Symbol codes -/

theorem pr_sL {f : α → ℕ} (hf : Primrec f) : Primrec fun a => sL (f a) :=
  Primrec.fst.comp (Primrec.unpair.comp hf)
theorem pr_sH {f : α → ℕ} (hf : Primrec f) : Primrec fun a => sH (f a) :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hf)))
theorem pr_sLf {f : α → ℕ} (hf : Primrec f) : Primrec fun a => sLf (f a) :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
    (Primrec.snd.comp (Primrec.unpair.comp hf)))))
theorem pr_sRf {f : α → ℕ} (hf : Primrec f) : Primrec fun a => sRf (f a) :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hf)))))))
theorem pr_sP {f : α → ℕ} (hf : Primrec f) : Primrec fun a => sP (f a) :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hf)))))))

theorem pr_pair {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => Nat.pair (f a) (g a) := Primrec₂.natPair.comp hf hg

theorem pr_mkS {f₁ f₂ f₃ f₄ f₅ : α → ℕ} (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃)
    (h₄ : Primrec f₄) (h₅ : Primrec f₅) :
    Primrec fun a => mkS (f₁ a) (f₂ a) (f₃ a) (f₄ a) (f₅ a) :=
  pr_pair h₁ (pr_pair h₂ (pr_pair h₃ (pr_pair h₄ h₅)))

theorem pr_add {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a + g a :=
  Primrec.nat_add.comp hf hg
theorem pr_sub {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a - g a :=
  Primrec.nat_sub.comp hf hg
theorem pr_mul {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a * g a :=
  Primrec.nat_mul.comp hf hg
theorem pr_mod {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a % g a :=
  Primrec.nat_mod.comp hf hg

theorem pr_decide_eq {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => decide (f a = g a) := (Primrec.eq.comp hf hg).decide
theorem pr_decide_lt {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => decide (f a < g a) := (Primrec.nat_lt.comp hf hg).decide
theorem pr_decide_le {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => decide (f a ≤ g a) := (Primrec.nat_le.comp hf hg).decide
theorem pr_and {f g : α → Bool} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a && g a :=
  Primrec.and.comp hf hg
theorem pr_or {f g : α → Bool} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a || g a :=
  Primrec.or.comp hf hg
theorem pr_not {f : α → Bool} (hf : Primrec f) : Primrec fun a => !f a := Primrec.not.comp hf
theorem pr_toNat {f : α → Bool} (hf : Primrec f) : Primrec fun a => (f a).toNat :=
  (Primrec.dom_bool Bool.toNat).comp hf
theorem pr_ite {f g : α → ℕ} {p : α → Prop} [DecidablePred p] (hp : PrimrecPred p) (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => if p a then f a else g a := Primrec.ite hp hf hg

/-! ### The machine on codes -/

section MCodePrim

variable {c : α → MCode} (hc : Primrec c)
include hc

theorem pr_c1 : Primrec fun a => (c a).1 := Primrec.fst.comp hc
theorem pr_c2 : Primrec fun a => (c a).2.1 := Primrec.fst.comp (Primrec.snd.comp hc)
theorem pr_c3 : Primrec fun a => (c a).2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hc))
theorem pr_c4 : Primrec fun a => (c a).2.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc)))
theorem pr_c5 : Primrec fun a => (c a).2.2.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc))))
theorem pr_c6 : Primrec fun a => (c a).2.2.2.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc))))

theorem pr_cBlank : Primrec fun a => cBlank (c a) :=
  pr_mod (pr_c3 hc) (Primrec.succ.comp (pr_c2 hc))
theorem pr_cStart : Primrec fun a => cStart (c a) :=
  pr_mod (pr_c4 hc) (Primrec.succ.comp (pr_c1 hc))

variable {q x : α → ℕ} (hq : Primrec q) (hx : Primrec x)
include hq hx

theorem pr_cT : Primrec fun a => cT (c a) (q a) (x a) :=
  (Primrec.list_getD _).comp (pr_c6 hc) (pr_add (pr_mul hq (Primrec.succ.comp (pr_c2 hc))) hx)
theorem pr_cDq : Primrec fun a => cDq (c a) (q a) (x a) :=
  pr_mod (Primrec.fst.comp (pr_cT hc hq hx)) (Primrec.succ.comp (pr_c1 hc))
theorem pr_cDa : Primrec fun a => cDa (c a) (q a) (x a) :=
  pr_mod (Primrec.fst.comp (Primrec.snd.comp (pr_cT hc hq hx))) (Primrec.succ.comp (pr_c2 hc))
theorem pr_cDm : Primrec fun a => cDm (c a) (q a) (x a) :=
  Primrec.snd.comp (Primrec.snd.comp (pr_cT hc hq hx))

end MCodePrim

theorem pr_cHalt {c : α → MCode} {q : α → ℕ} (hc : Primrec c) (hq : Primrec q) :
    Primrec fun a => cHalt (c a) (q a) := (Primrec.list_getD false).comp (pr_c5 hc) hq

theorem pr_cLU {c : α → MCode} {l x r : α → ℕ × ℕ} (hc : Primrec c) (hl : Primrec l)
    (hx : Primrec x) (hr : Primrec r) : Primrec fun a => cLU (c a) (l a) (x a) (r a) := by
  unfold cLU
  have hx1 := Primrec.fst.comp hx
  have hx2 := Primrec.snd.comp hx
  have hl1 := Primrec.fst.comp hl
  have hl2 := Primrec.snd.comp hl
  have hr1 := Primrec.fst.comp hr
  have hr2 := Primrec.snd.comp hr
  have hxq := pr_sub hx2 (Primrec.const 1)
  have hlq := pr_sub hl2 (Primrec.const 1)
  have hrq := pr_sub hr2 (Primrec.const 1)
  refine Primrec.ite (Primrec.eq.comp hx2 (Primrec.const 0)).not ?_ ?_
  · exact Primrec.pair (pr_cDa hc hxq hx1) (Primrec.ite (Primrec.eq.comp (pr_cDm hc hxq hx1)
      (Primrec.const 1)) (Primrec.succ.comp (pr_cDq hc hxq hx1)) (Primrec.const 0))
  · refine Primrec.pair hx1 ?_
    refine Primrec.ite (Primrec.eq.comp hl2 (Primrec.const 0)).not ?_ ?_
    · exact Primrec.ite (Primrec.nat_le.comp (Primrec.const 2) (pr_cDm hc hlq hl1))
        (Primrec.succ.comp (pr_cDq hc hlq hl1)) (Primrec.const 0)
    · refine Primrec.ite (Primrec.eq.comp hr2 (Primrec.const 0)).not ?_ (Primrec.const 0)
      exact Primrec.ite (Primrec.eq.comp (pr_cDm hc hrq hr1) (Primrec.const 0))
        (Primrec.succ.comp (pr_cDq hc hrq hr1)) (Primrec.const 0)

theorem pr_cNb {c : α → MCode} {u : α → List ℕ} {k : α → ℕ} (hc : Primrec c) (hu : Primrec u)
    (hk : Primrec k) : Primrec fun a => cNb (c a) (u a) (k a) := by
  unfold cNb
  have hg := (Primrec.list_getD 0).comp hu (pr_sub hk (Primrec.const 2))
  exact Primrec.ite (PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 2) hk)
    (Primrec.nat_lt.comp (pr_sub hk (Primrec.const 2)) (Primrec.list_length.comp hu)))
    (Primrec.pair (pr_sL hg) (pr_sH hg)) (Primrec.pair (pr_cBlank hc) (Primrec.const 0))

theorem pr_cOut {c : α → MCode} {u : α → List ℕ} {b : α → ℕ} (hc : Primrec c) (hu : Primrec u)
    (hb : Primrec b) : Primrec fun a => cOut (c a) (u a) (b a) := by
  unfold cOut
  have hlu := pr_cLU hc (pr_cNb hc hu hb) (pr_cNb hc hu (Primrec.succ.comp hb))
    (pr_cNb hc hu (pr_add hb (Primrec.const 2)))
  exact pr_mkS (Primrec.fst.comp hlu) (Primrec.snd.comp hlu)
    (pr_toNat (pr_decide_eq hb (Primrec.const 0)))
    (pr_toNat (PrimrecPred.and (Primrec.eq.comp hb (Primrec.const 2))
      (Primrec.eq.comp (Primrec.list_length.comp hu) (Primrec.const 1))).decide)
    (Primrec.const 0)

theorem pr_cLiveB {c : α → MCode} {n : α → ℕ} (hc : Primrec c) (hn : Primrec n) :
    Primrec fun a => cLiveB (c a) (n a) := by
  unfold cLiveB
  exact pr_and (Primrec.eq.comp (pr_sH hn) (Primrec.const 0)).not.decide
    (pr_not (pr_cHalt hc (pr_sub (pr_sH hn) (Primrec.const 1))))

section Valid

variable {c : α → MCode} {u : α → List ℕ} {b : α → ℕ} (hc : Primrec c) (hu : Primrec u)
  (hb : Primrec b)
include hc hu hb

theorem pr_v1 : Primrec fun a => decide (1 ≤ (u a).length) :=
  pr_decide_le (Primrec.const 1) (Primrec.list_length.comp hu)
theorem pr_v2 : Primrec fun a => decide ((u a).length ≤ b a + 1) :=
  pr_decide_le (Primrec.list_length.comp hu) (Primrec.succ.comp hb)
theorem pr_v3 : Primrec fun a => decide (b a ≤ 2) := pr_decide_le hb (Primrec.const 2)
theorem pr_v4 : Primrec fun a => (u a).all (fun n => decide (sP n = 15)) :=
  primrec_list_all hu (pr_decide_eq (pr_sP Primrec.snd) (Primrec.const 15)).to₂
theorem pr_v5 : Primrec fun a => (u a).all (fun n => decide (sH n = 0) || cLiveB (c a) n) :=
  primrec_list_all hu (pr_or (pr_decide_eq (pr_sH Primrec.snd) (Primrec.const 0))
    (pr_cLiveB (hc.comp Primrec.fst) Primrec.snd)).to₂
theorem pr_v6 : Primrec fun a => decide ((u a).countP (fun n => decide (sH n ≠ 0)) ≤ 1) := by
  have h : Primrec₂ fun (_ : α) (n : ℕ) => decide (sH n ≠ 0) :=
    ((Primrec.eq.comp (pr_sH Primrec.snd) (Primrec.const 0)).not.decide).to₂
  exact pr_decide_le (primrec_countP hu h) (Primrec.const 1)
theorem pr_v7 : Primrec fun a => (List.range (u a).length).all
    (fun r => !decide (sLf ((u a).getD r 0) = 1) || decide (r = 0)) := by
  refine primrec_list_all (Primrec.list_range.comp (Primrec.list_length.comp hu)) ?_
  exact (pr_or (pr_not (pr_decide_eq (pr_sLf ((Primrec.list_getD 0).comp (hu.comp Primrec.fst)
    Primrec.snd)) (Primrec.const 1))) (pr_decide_eq Primrec.snd (Primrec.const 0))).to₂
theorem pr_v8 : Primrec fun a => (List.range (u a).length).all
    (fun r => !decide (sRf ((u a).getD r 0) = 1) || decide (r + 1 = (u a).length)) := by
  refine primrec_list_all (Primrec.list_range.comp (Primrec.list_length.comp hu)) ?_
  exact (pr_or (pr_not (pr_decide_eq (pr_sRf ((Primrec.list_getD 0).comp (hu.comp Primrec.fst)
    Primrec.snd)) (Primrec.const 1))) (pr_decide_eq (Primrec.succ.comp Primrec.snd)
      ((Primrec.list_length.comp hu).comp Primrec.fst))).to₂
theorem pr_v9 : Primrec fun a => !decide (b a < 2) || decide (sLf ((u a).getD 0 0) = 1) :=
  pr_or (pr_not (pr_decide_lt hb (Primrec.const 2)))
    (pr_decide_eq (pr_sLf ((Primrec.list_getD 0).comp hu (Primrec.const 0))) (Primrec.const 1))
theorem pr_v10 : Primrec fun a => !decide ((u a).length < b a + 1) ||
    decide (sRf ((u a).getD ((u a).length - 1) 0) = 1) :=
  pr_or (pr_not (pr_decide_lt (Primrec.list_length.comp hu) (Primrec.succ.comp hb)))
    (pr_decide_eq (pr_sRf ((Primrec.list_getD 0).comp hu (pr_sub (Primrec.list_length.comp hu)
      (Primrec.const 1)))) (Primrec.const 1))

theorem pr_cValidB : Primrec fun a => cValidB (c a) (u a) (b a) :=
  (pr_and (pr_and (pr_and (pr_and (pr_and (pr_and (pr_and (pr_and (pr_and (pr_v1 hc hu hb)
    (pr_v2 hc hu hb)) (pr_v3 hc hu hb)) (pr_v4 hc hu hb)) (pr_v5 hc hu hb)) (pr_v6 hc hu hb))
    (pr_v7 hc hu hb)) (pr_v8 hc hu hb)) (pr_v9 hc hu hb)) (pr_v10 hc hu hb)).of_eq fun a => rfl

end Valid

/-! ### Symbols, words and rules -/

theorem primrec_cSyms : Primrec cSyms := by
  unfold cSyms
  refine primrec_filter (Primrec.list_range.comp (pr_mkS (Primrec.succ.comp (pr_c2 .id))
    (pr_add (pr_c1 .id) (Primrec.const 2)) (Primrec.const 2) (Primrec.const 2)
    (Primrec.const 16))) ?_
  unfold cSymOK
  refine (PrimrecPred.and (Primrec.nat_lt.comp (pr_sL Primrec.snd)
    (Primrec.succ.comp (pr_c2 Primrec.fst))) (PrimrecPred.and (Primrec.nat_lt.comp
      (pr_sH Primrec.snd) (pr_add (pr_c1 Primrec.fst) (Primrec.const 2)))
      (PrimrecPred.and (Primrec.nat_lt.comp (pr_sLf Primrec.snd) (Primrec.const 2))
        (PrimrecPred.and (Primrec.nat_lt.comp (pr_sRf Primrec.snd) (Primrec.const 2))
          (Primrec.nat_lt.comp (pr_sP Primrec.snd) (Primrec.const 16)))))).decide.to₂

theorem primrec_cWords : Primrec cWords := by
  unfold cWords
  have hs := primrec_cSyms
  refine Primrec.list_append.comp (Primrec.list_append.comp ?_ ?_) ?_
  · exact Primrec.list_map hs (Primrec.list_cons.comp Primrec.snd (Primrec.const [])).to₂
  · refine Primrec.list_flatMap hs ?_
    exact Primrec.list_map (hs.comp Primrec.fst) (Primrec.list_cons.comp
      (Primrec.snd.comp Primrec.fst) (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to₂
  · refine Primrec.list_flatMap hs ?_
    refine Primrec.list_flatMap (hs.comp Primrec.fst) ?_
    exact Primrec.list_map (hs.comp (Primrec.fst.comp Primrec.fst)) (Primrec.list_cons.comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.list_cons.comp
        (Primrec.snd.comp Primrec.fst) (Primrec.list_cons.comp Primrec.snd
          (Primrec.const [])))).to₂

theorem pr_incP {f : α → ℕ} (hf : Primrec f) : Primrec fun a => incP (f a) :=
  pr_mkS (pr_sL hf) (pr_sH hf) (pr_sLf hf) (pr_sRf hf)
    (pr_mod (Primrec.succ.comp (pr_sP hf)) (Primrec.const 16))

theorem primrec_crules : Primrec crules := by
  unfold crules phaseC stepC
  refine Primrec.list_append.comp ?_ ?_
  · refine Primrec.list_map (primrec_filter primrec_cSyms
      (pr_decide_lt (pr_sP Primrec.snd) (Primrec.const 15)).to₂) ?_
    exact (Primrec.pair (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
      (Primrec.pair (Primrec.const 0) (pr_incP Primrec.snd))).to₂
  · refine Primrec.list_flatMap primrec_cWords ?_
    refine Primrec.list_map (primrec_filter (Primrec.const (List.range 3))
      (pr_cValidB (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
        Primrec.snd).to₂) ?_
    exact (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.pair Primrec.snd
      (pr_cOut (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂

theorem primrec_liveSyms : Primrec liveSyms := by
  unfold liveSyms
  exact primrec_filter primrec_cSyms (pr_cLiveB Primrec.fst Primrec.snd).to₂

theorem primrec_cInit : Primrec cInit := by
  unfold cInit
  exact pr_mkS (pr_cBlank .id) (Primrec.succ.comp (pr_cStart .id)) (Primrec.const 1)
    (Primrec.const 1) (Primrec.const 0)

/-! ### The form -/

theorem pr_oD (i : Idx) {s r : α → ℕ} (hs : Primrec s) (hr : Primrec r) :
    Primrec fun a => oD i (s a) (r a) :=
  pr_pair (Primrec.const 4) (pr_pair (Primrec.const _) (pr_pair hs hr))

theorem pr_list2 {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => [f a, g a] :=
  Primrec.list_cons.comp hf (Primrec.list_cons.comp hg (Primrec.const []))

theorem pr_list3 {f g h : α → ℕ} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => [f a, g a, h a] :=
  Primrec.list_cons.comp hf (pr_list2 hg hh)

theorem pr_single {β : Type} [Primcodable β] {f : α → β} (hf : Primrec f) : Primrec fun a => [f a] :=
  Primrec.list_cons.comp hf (Primrec.const [])

theorem primrec_c2pos (k : Code2) : Primrec fun s => c2pos s k := by
  cases k with
  | D1 r i => exact pr_single (pr_list2 (pr_oD i .id (Primrec.const _)) (Primrec.const _))
  | D2 r i j =>
    simp only [c2pos]
    split_ifs
    · exact pr_single (pr_list3 (pr_oD j .id (Primrec.const _)) (Primrec.const _)
        (pr_oD i .id (Primrec.const _)))
    · exact Primrec.const _
  | D3 r i j =>
    simp only [c2pos]
    split_ifs
    · exact pr_single (pr_list3 (pr_oD i .id (Primrec.const _)) (Primrec.const _)
        (pr_oD j .id (Primrec.const _)))
    · exact Primrec.const _
  | D4 r i j =>
    simp only [c2pos]
    split_ifs
    · exact pr_single (pr_list3 (pr_oD j .id (Primrec.const _)) (Primrec.const _)
        (pr_oD i .id (Primrec.const _)))
    · exact Primrec.const _

theorem primrec_c2neg (k : Code2) : Primrec fun s => c2neg s k := by
  cases k with
  | D1 r i => exact Primrec.const _
  | D2 r i j =>
    simp only [c2neg]
    split_ifs
    · exact pr_single (pr_list2 (Primrec.const _) (pr_oD i .id (Primrec.const _)))
    · exact Primrec.const _
  | D3 r i j =>
    simp only [c2neg]
    split_ifs
    · exact pr_single (pr_list2 (Primrec.const _) (pr_oD j .id (Primrec.const _)))
    · exact Primrec.const _
  | D4 r i j =>
    simp only [c2neg]
    split_ifs
    · exact pr_single (pr_list2 (Primrec.const _) (pr_oD i .id (Primrec.const _)))
    · exact Primrec.const _

theorem cBu_eq (i : Idx) : ∀ (u : List ℕ) (k : ℕ), cBu i u k =
    (List.range u.length).flatMap fun r =>
      [oD (Idx.pl i) (u.getD r 0) (k + r), oD (Idx.mi i) (u.getD r 0) (k + r)]
  | [], _ => rfl
  | s :: u, k => by
    rw [cBu, cBu_eq i u (k + 1), List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, List.cons_append,
      List.nil_append]
    refine congrArg _ (congrArg _ (congrArg (fun f => List.flatMap f _) (funext fun r => ?_)))
    simp only [Nat.succ_eq_add_one, show k + (r + 1) = k + 1 + r by omega]

theorem pr_cBu (i : Idx) {u : α → List ℕ} {k : α → ℕ} (hu : Primrec u) (hk : Primrec k) :
    Primrec fun a => cBu i (u a) (k a) := by
  simp only [cBu_eq]
  refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.list_length.comp hu)) ?_
  have hg := (Primrec.list_getD 0).comp (hu.comp Primrec.fst) Primrec.snd
  have hkr := pr_add (hk.comp Primrec.fst) Primrec.snd
  exact (pr_list2 (pr_oD _ hg hkr) (pr_oD _ hg hkr)).to₂

theorem primrec_rulePos (i : Idx) : Primrec (rulePos i) := by
  unfold rulePos
  exact pr_single (Primrec.list_cons.comp (pr_oD i (Primrec.snd.comp Primrec.snd)
    (Primrec.fst.comp Primrec.snd)) (Primrec.list_cons.comp (Primrec.const _)
      (pr_cBu i Primrec.fst (Primrec.const 0))))

theorem primrec_ruleNeg (i : Idx) : Primrec (ruleNeg i) := by
  unfold ruleNeg
  exact pr_single (Primrec.list_cons.comp (Primrec.const _) (pr_cBu i Primrec.fst (Primrec.const 0)))

theorem primrec_livePos (i : Idx) : Primrec (livePos i) := by
  unfold livePos
  exact pr_single (Primrec.list_cons.comp (Primrec.const _) (Primrec.list_cons.comp
    (Primrec.const _) (Primrec.list_cons.comp (Primrec.const _) (Primrec.list_cons.comp
      (Primrec.const _) (pr_list2 (pr_oD _ .id (Primrec.const 0)) (pr_oD _ .id (Primrec.const 0)))))))

theorem primrec_liveNeg (i : Idx) : Primrec (liveNeg i) := by
  unfold liveNeg
  exact pr_single (Primrec.list_cons.comp (Primrec.const _) (Primrec.list_cons.comp
    (Primrec.const _) (pr_list2 (pr_oD _ .id (Primrec.const 0)) (pr_oD _ .id (Primrec.const 0)))))

theorem primrec_dP : Primrec dP := by
  unfold dP
  refine Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.const _) ?_) ?_) ?_
  · refine Primrec.list_flatMap primrec_cSyms ?_
    exact (primrec_flatMap_const K2 fun k _ => (primrec_c2pos k).comp Primrec.snd).to₂
  · refine primrec_flatMap_const KI fun i _ => ?_
    exact Primrec.list_flatMap primrec_crules ((primrec_rulePos i).comp Primrec.snd).to₂
  · refine primrec_flatMap_const KI fun i _ => ?_
    exact Primrec.list_flatMap primrec_liveSyms ((primrec_livePos i).comp Primrec.snd).to₂

theorem primrec_dN : Primrec dN := by
  unfold dN
  refine Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.const _) ?_) ?_) ?_
  · refine Primrec.list_flatMap primrec_cSyms ?_
    exact (primrec_flatMap_const K2 fun k _ => (primrec_c2neg k).comp Primrec.snd).to₂
  · refine primrec_flatMap_const KI fun i _ => ?_
    exact Primrec.list_flatMap primrec_crules ((primrec_ruleNeg i).comp Primrec.snd).to₂
  · refine primrec_flatMap_const KI fun i _ => ?_
    exact Primrec.list_flatMap primrec_liveSyms ((primrec_liveNeg i).comp Primrec.snd).to₂

theorem primrec_lP : Primrec lP := by
  unfold lP
  refine primrec_flatMap_const KI fun i _ => ?_
  exact pr_single (pr_list2 (Primrec.const _) (pr_oD i primrec_cInit (Primrec.const 0)))

theorem primrec_lN : Primrec lN := by
  unfold lN
  refine primrec_flatMap_const KI fun i _ => ?_
  exact pr_single (pr_single (pr_oD i primrec_cInit (Primrec.const 0)))

theorem primrec_cP : Primrec cP := by
  unfold cP
  exact Primrec.list_append.comp (Primrec.list_flatMap primrec_dP
    (primrec_replicate (Primrec.const _) Primrec.snd).to₂) primrec_lN

theorem primrec_cN : Primrec cN := by
  unfold cN
  exact Primrec.list_append.comp (Primrec.list_flatMap primrec_dN
    (primrec_replicate (Primrec.const _) Primrec.snd).to₂) primrec_lP

/-! ### The reduction -/

theorem primrec_sortDedup : Primrec sortDedup := by
  unfold sortDedup
  refine primrec_filter (Primrec.list_range.comp (Primrec.succ.comp ?_)) ?_
  · exact Primrec.list_foldr Primrec.id (Primrec.const 0)
      (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  · exact (primrecRel_mem.comp Primrec.snd Primrec.fst).decide.to₂

theorem primrec_cco : Primrec cco := by
  unfold cco
  exact primrec_sortDedup.comp (Primrec.list_flatten.comp (Primrec.list_append.comp primrec_cP
    primrec_cN))

theorem primrec_posSet : Primrec₂ posSet := by
  show Primrec fun p : List ℕ × List ℕ => posSet p.1 p.2
  unfold posSet
  refine primrec_filter (β := ℕ) (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp
    Primrec.fst))) ?_
  have hlen : Primrec fun q : (List ℕ × List ℕ) × ℕ => q.1.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)
  refine (PrimrecPred.or (Primrec.eq.comp Primrec.snd hlen) (PrimrecPred.and
    (Primrec.nat_lt.comp Primrec.snd hlen) (primrecRel_mem.comp ((Primrec.list_getD 0).comp
      (Primrec.fst.comp Primrec.fst) Primrec.snd) (Primrec.snd.comp Primrec.fst)))).decide.to₂

theorem primrec_negSet : Primrec₂ negSet := by
  show Primrec fun p : List ℕ × List ℕ => negSet p.1 p.2
  unfold negSet
  refine primrec_filter (β := ℕ) (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp
    Primrec.fst))) ?_
  have hlen : Primrec fun q : (List ℕ × List ℕ) × ℕ => q.1.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)
  refine (PrimrecPred.and (Primrec.nat_lt.comp Primrec.snd hlen)
    (primrecRel_mem.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.snd.comp Primrec.fst))).decide.to₂

theorem pr_cQ1_comp {n : α → ℕ} {S T : α → List (List ℕ)} (hn : Primrec n) (hS : Primrec S)
    (hT : Primrec T) : Primrec fun a => cQ1 (n a) (S a) (T a) :=
  primrec_cQ1.comp (Primrec.pair hn (Primrec.pair hS hT))

theorem pr_cQ2_comp {n : α → ℕ} {S T : α → List (List ℕ)} (hn : Primrec n) (hS : Primrec S)
    (hT : Primrec T) : Primrec fun a => cQ2 (n a) (S a) (T a) :=
  primrec_cQ2.comp (Primrec.pair hn (Primrec.pair hS hT))

theorem primrec_cS : Primrec fun c : MCode => (cP c).map (posSet (cco c)) := by
  have hS' : Primrec₂ fun (c : MCode) (l : List ℕ) => posSet (cco c) l :=
    primrec_posSet.comp (primrec_cco.comp Primrec.fst) Primrec.snd
  exact Primrec.list_map primrec_cP hS'

theorem primrec_cT : Primrec fun c : MCode => (cN c).map (negSet (cco c)) := by
  have hT' : Primrec₂ fun (c : MCode) (l : List ℕ) => negSet (cco c) l :=
    primrec_negSet.comp (primrec_cco.comp Primrec.fst) Primrec.snd
  exact Primrec.list_map primrec_cN hT'

theorem primrec_cn : Primrec fun c : MCode => (cco c).length + 1 :=
  Primrec.succ.comp (Primrec.list_length.comp primrec_cco)

/-- **The reduction is primitive recursive.** -/
theorem primrec_cred : Primrec cred :=
  Primrec.pair (pr_cQ1_comp primrec_cn primrec_cS primrec_cT)
    (pr_cQ2_comp primrec_cn primrec_cS primrec_cT)

end Conc

end CQC
