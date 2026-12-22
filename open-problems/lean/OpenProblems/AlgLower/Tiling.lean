import OpenProblems.AlgLower.GridModel
import OpenProblems.AlgLower.LargeTerm

/-!
# The source problem and the tiling formulas of the lower bound

The lower bound of Theorem `alg:thm:exact` (manuscript, Section "From a grid to decision-time
hardness") is a reduction from a bounded tiling problem on a square of side `exp4 m`. This file
defines that source problem and the formulas of the reduction.

* `TilingInst`: an instance consists of the parameter `m` (in unary), a number `d` of tiles,
  horizontal and vertical compatibility tables, the tiles allowed in the left column, in the right
  column and on the bottom row after the initial word, the accepting tiles, and an initial word
  `init`. `TilingInst.YesAt x k` says that the `k × k` square (columns `i`, rows `j`) has a tiling
  that respects the tables, starts with `init` on the bottom row, and has an accepting tile in the
  top row; `TilingInst.Yes x` is `YesAt x (exp4 x.m)`. No claim about the complexity of this
  problem is made here.
* `tileSys x`: the tile formulas. Every element of `V` carries one tile (`tile a`); the tables are
  checked on the steps `Hor` and `Ver`; the bottom-row positions `bot i` (`i < |init|`) are
  defined from the corner by iterated horizontal steps; the auxiliary unary symbol `lateS` marks
  the rest of the bottom row.
* `tileSys_iff`: the meaning of `tileSys x` in a structure, as the conditions of `TileAx`.
* `red x`: the term `out (largeSys x.m ++ gridSys ++ tileSys x)`, with its syntactic properties:
  it uses only the operations of `GRA(s, E, ¬, C, ∩, ∃)`, its predicates have arity at most `5`,
  and its size is at most `240000 · (m + 2)² + 60000 · (d + 1)² + 60000 · |init| + 12000007`.
  The tile formulas alone use at most two variables (`tileSys_scoped_le`), so they compile to a
  term of maximum arity two (`tile_predArity`).
-/

namespace OpenProblems

open Dissertation

namespace AlgLower

open GRA

/-- **The source problem**: a bounded tiling problem on a square of side `exp4 m`. The number `m`
is part of the input in unary. -/
structure TilingInst where
  /-- The square has side `exp4 m`. -/
  m : ℕ
  /-- The number of tiles. -/
  d : ℕ
  /-- Horizontal compatibility: `hor a b` allows `b` directly right of `a`. -/
  hor : Fin d → Fin d → Bool
  /-- Vertical compatibility: `ver a b` allows `b` directly above `a`. -/
  ver : Fin d → Fin d → Bool
  /-- The tiles allowed in the left column. -/
  left : Fin d → Bool
  /-- The tiles allowed in the right column. -/
  right : Fin d → Bool
  /-- The tiles allowed on the bottom row after the initial word. -/
  rest : Fin d → Bool
  /-- The accepting tiles. -/
  acc : Fin d → Bool
  /-- The initial word on the bottom row. -/
  init : List (Fin d)

namespace TilingInst

/-- `x` tiles the `k × k` square: `t i j` is the tile in column `i` and row `j`. -/
def YesAt (x : TilingInst) (k : ℕ) : Prop :=
  x.init.length ≤ k ∧ ∃ t : Fin k → Fin k → Fin x.d,
    (∀ i i' j : Fin k, (i' : ℕ) = i + 1 → x.hor (t i j) (t i' j) = true) ∧
    (∀ i j j' : Fin k, (j' : ℕ) = j + 1 → x.ver (t i j) (t i j') = true) ∧
    (∀ i j : Fin k, (i : ℕ) = 0 → x.left (t i j) = true) ∧
    (∀ i j : Fin k, (i : ℕ) + 1 = k → x.right (t i j) = true) ∧
    (∀ i j : Fin k, (j : ℕ) = 0 → ∀ h : (i : ℕ) < x.init.length, t i j = x.init[(i : ℕ)]) ∧
    (∀ i j : Fin k, (j : ℕ) = 0 → x.init.length ≤ i → x.rest (t i j) = true) ∧
    ∃ i j : Fin k, (j : ℕ) + 1 = k ∧ x.acc (t i j) = true

/-- **The yes-instances**: `x` tiles the square of side `exp4 x.m`. -/
def Yes (x : TilingInst) : Prop := x.YesAt (exp4 x.m)

end TilingInst

/-! ### The tile formulas -/

/-- The tile `a` at variable `i`. -/
abbrev tl (a i : ℕ) : Fm voc := ra (.tile a) i

/-- The auxiliary unary symbol marking the bottom row after the initial word. -/
abbrev lateS : Sym := .pr 40 0 1

/-- Every element of `V` carries a tile `a < d`. -/
def txEx (d : ℕ) : Fm voc :=
  .all (.imp (ra .V 0) (.disj ((List.range d).map (fun a => tl a 0))))

/-- No element carries both `a` and `b`. -/
def txUq (a b : ℕ) : Fm voc := .all (.neg (.and (tl a 0) (tl b 0)))

/-- `b` does not follow `a` horizontally. -/
def txHor (a b : ℕ) : Fm voc := .all (.all (.imp (ra .Hor 1) (.neg (.and (tl a 0) (tl b 1)))))

/-- `b` does not follow `a` vertically. -/
def txVer (a b : ℕ) : Fm voc := .all (.all (.imp (ra .Ver 1) (.neg (.and (tl a 0) (tl b 1)))))

/-- `a` is not in the left column. -/
def txLeft (a : ℕ) : Fm voc :=
  .all (.imp (.and (ra .V 0) (.neg (.ex (rs .Hor 1)))) (.neg (tl a 0)))

/-- `a` is not in the right column. -/
def txRight (a : ℕ) : Fm voc :=
  .all (.imp (.and (ra .V 0) (.neg (.ex (ra .Hor 1)))) (.neg (tl a 0)))

/-- `bot 0` is the corner: an element of `V` without horizontal or vertical predecessor. -/
def txBot0 : Fm voc :=
  .all (.iff (ra (.bot 0) 0)
    (.and (ra .V 0) (.and (.neg (.ex (rs .Hor 1))) (.neg (.ex (rs .Ver 1))))))

/-- `bot (i + 1)` is the horizontal successor of `bot i`. -/
def txBotS (i : ℕ) : Fm voc :=
  .all (.iff (ra (.bot (i + 1)) 0) (.ex (.and (ra (.bot i) 1) (rs .Hor 1))))

/-- Position `i` of the bottom row carries the tile `a`. -/
def txInit (i a : ℕ) : Fm voc := .all (.imp (ra (.bot i) 0) (tl a 0))

/-- The last position `n - 1` of the initial word exists. -/
def txLast (n : ℕ) : Fm voc := if n = 0 then .tt else .ex (ra (.bot (n - 1)) 0)

/-- The first position after the initial word is marked by `lateS`. -/
def txLate0 (n : ℕ) : Fm voc :=
  if n = 0 then .all (.imp (ra (.bot 0) 0) (ra lateS 0))
  else .all (.imp (.ex (.and (ra (.bot (n - 1)) 1) (rs .Hor 1))) (ra lateS 0))

/-- The mark `lateS` is closed under horizontal steps. -/
def txLateS : Fm voc := .all (.imp (.ex (.and (ra lateS 1) (rs .Hor 1))) (ra lateS 0))

/-- `a` does not carry the mark `lateS`. -/
def txRest (a : ℕ) : Fm voc := .all (.imp (ra lateS 0) (.neg (tl a 0)))

/-- Some element of the top row carries a tile of `L`. -/
def txAcc (L : List ℕ) : Fm voc :=
  .ex (.and (ra .V 0) (.and (.neg (.ex (ra .Ver 1))) (.disj (L.map (fun a => tl a 0)))))

/-- The conjunction of the formulas `f a` (`a ∈ L`) whose flag `c a` is `false`. -/
def fam {α : Type} (L : List α) (c : α → Bool) (f : α → Fm voc) : Fm voc :=
  .conj (L.map (fun a => if c a then .tt else f a))

/-- **The tile formulas** of the instance `x`. -/
def tileSys (x : TilingInst) : List (Fm voc) :=
  [txEx x.d,
   fam (List.finRange x.d ×ˢ List.finRange x.d) (fun p => decide (p.1 = p.2))
     (fun p => txUq p.1 p.2),
   fam (List.finRange x.d ×ˢ List.finRange x.d) (fun p => x.hor p.1 p.2)
     (fun p => txHor p.1 p.2),
   fam (List.finRange x.d ×ˢ List.finRange x.d) (fun p => x.ver p.1 p.2)
     (fun p => txVer p.1 p.2),
   fam (List.finRange x.d) x.left (fun a => txLeft a),
   fam (List.finRange x.d) x.right (fun a => txRight a),
   txBot0,
   fam (List.range (x.init.length - 1)) (fun _ => false) txBotS,
   fam (List.finRange x.init.length) (fun _ => false) (fun i => txInit i (x.init.get i)),
   txLast x.init.length,
   txLate0 x.init.length,
   txLateS,
   fam (List.finRange x.d) x.rest (fun a => txRest a),
   txAcc (((List.finRange x.d).filter (fun a => x.acc a)).map Fin.val)]

/-! ### Meaning -/

section Sem

variable {β : Type} {J : LInterp voc β}

theorem holds_fam {α : Type} {L : List α} {c : α → Bool} {f : α → Fm voc} {l : List β} :
    (fam L c f).Holds J l ↔ ∀ a ∈ L, c a = false → (f a).Holds J l := by
  simp only [fam, Fm.holds_conj, List.mem_map]
  constructor
  · intro h a ha hc
    have := h _ ⟨a, ha, rfl⟩
    simpa [hc] using this
  · rintro h _ ⟨a, ha, rfl⟩
    cases hc : c a
    · simpa [hc] using h a ha hc
    · simp

theorem holds_txEx {d : ℕ} :
    (txEx d).Holds J [] ↔ ∀ y, J .V [y] → ∃ a < d, J (.tile a) [y] := by
  simp [txEx]

theorem holds_txUq {a b : ℕ} :
    (txUq a b).Holds J [] ↔ ∀ y, J (.tile a) [y] → ¬ J (.tile b) [y] := by
  simp [txUq]

theorem holds_txHor {a b : ℕ} :
    (txHor a b).Holds J [] ↔ ∀ y z, J .Hor [y, z] → J (.tile a) [y] → ¬ J (.tile b) [z] := by
  simp [txHor]

theorem holds_txVer {a b : ℕ} :
    (txVer a b).Holds J [] ↔ ∀ y z, J .Ver [y, z] → J (.tile a) [y] → ¬ J (.tile b) [z] := by
  simp [txVer]

theorem holds_txLeft {a : ℕ} :
    (txLeft a).Holds J [] ↔ ∀ y, J .V [y] → (∀ z, ¬ J .Hor [z, y]) → ¬ J (.tile a) [y] := by
  simp [txLeft]

theorem holds_txRight {a : ℕ} :
    (txRight a).Holds J [] ↔ ∀ y, J .V [y] → (∀ z, ¬ J .Hor [y, z]) → ¬ J (.tile a) [y] := by
  simp [txRight]

theorem holds_txBot0 :
    txBot0.Holds J [] ↔
      ∀ y, J (.bot 0) [y] ↔ J .V [y] ∧ (∀ z, ¬ J .Hor [z, y]) ∧ ∀ z, ¬ J .Ver [z, y] := by
  simp [txBot0]

theorem holds_txBotS {i : ℕ} :
    (txBotS i).Holds J [] ↔ ∀ y, J (.bot (i + 1)) [y] ↔ ∃ z, J (.bot i) [z] ∧ J .Hor [z, y] := by
  simp [txBotS]

theorem holds_txInit {i a : ℕ} :
    (txInit i a).Holds J [] ↔ ∀ y, J (.bot i) [y] → J (.tile a) [y] := by
  simp [txInit]

theorem holds_txLast {n : ℕ} :
    (txLast n).Holds J [] ↔ (n ≠ 0 → ∃ y, J (.bot (n - 1)) [y]) := by
  unfold txLast
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

theorem holds_txLate0 {n : ℕ} :
    (txLate0 n).Holds J [] ↔
      (n = 0 → ∀ y, J (.bot 0) [y] → J lateS [y]) ∧
        (n ≠ 0 → ∀ y z, J (.bot (n - 1)) [z] → J .Hor [z, y] → J lateS [y]) := by
  unfold txLate0
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

theorem holds_txLateS :
    txLateS.Holds J [] ↔ ∀ y z, J lateS [z] → J .Hor [z, y] → J lateS [y] := by
  simp [txLateS]

theorem holds_txRest {a : ℕ} :
    (txRest a).Holds J [] ↔ ∀ y, J lateS [y] → ¬ J (.tile a) [y] := by
  simp [txRest]

theorem holds_txAcc {L : List ℕ} :
    (txAcc L).Holds J [] ↔
      ∃ y, J .V [y] ∧ (∀ z, ¬ J .Ver [y, z]) ∧ ∃ a ∈ L, J (.tile a) [y] := by
  simp [txAcc]

/-- The meaning of the tile formulas. -/
structure TileAx (J : LInterp voc β) (x : TilingInst) : Prop where
  ex : ∀ y, J .V [y] → ∃ a < x.d, J (.tile a) [y]
  uq : ∀ a b : Fin x.d, a ≠ b → ∀ y, J (.tile a) [y] → ¬ J (.tile b) [y]
  hor : ∀ a b : Fin x.d, x.hor a b = false →
    ∀ y z, J .Hor [y, z] → J (.tile a) [y] → ¬ J (.tile b) [z]
  ver : ∀ a b : Fin x.d, x.ver a b = false →
    ∀ y z, J .Ver [y, z] → J (.tile a) [y] → ¬ J (.tile b) [z]
  left : ∀ a : Fin x.d, x.left a = false →
    ∀ y, J .V [y] → (∀ z, ¬ J .Hor [z, y]) → ¬ J (.tile a) [y]
  right : ∀ a : Fin x.d, x.right a = false →
    ∀ y, J .V [y] → (∀ z, ¬ J .Hor [y, z]) → ¬ J (.tile a) [y]
  bot0 : ∀ y, J (.bot 0) [y] ↔ J .V [y] ∧ (∀ z, ¬ J .Hor [z, y]) ∧ ∀ z, ¬ J .Ver [z, y]
  botS : ∀ i, i < x.init.length - 1 →
    ∀ y, J (.bot (i + 1)) [y] ↔ ∃ z, J (.bot i) [z] ∧ J .Hor [z, y]
  init : ∀ i : Fin x.init.length, ∀ y, J (.bot i) [y] → J (.tile (x.init.get i)) [y]
  last : x.init.length ≠ 0 → ∃ y, J (.bot (x.init.length - 1)) [y]
  late0 : x.init.length = 0 → ∀ y, J (.bot 0) [y] → J lateS [y]
  late1 : x.init.length ≠ 0 →
    ∀ y z, J (.bot (x.init.length - 1)) [z] → J .Hor [z, y] → J lateS [y]
  lateH : ∀ y z, J lateS [z] → J .Hor [z, y] → J lateS [y]
  rest : ∀ a : Fin x.d, x.rest a = false → ∀ y, J lateS [y] → ¬ J (.tile a) [y]
  acc : ∃ y, J .V [y] ∧ (∀ z, ¬ J .Ver [y, z]) ∧ ∃ a : Fin x.d, x.acc a = true ∧ J (.tile a) [y]

theorem mem_pairs {d : ℕ} (a b : Fin d) : (a, b) ∈ List.finRange d ×ˢ List.finRange d :=
  List.mem_product.2 ⟨List.mem_finRange a, List.mem_finRange b⟩

/-- **The meaning of `tileSys`.** -/
theorem tileSys_iff (x : TilingInst) : (∀ φ ∈ tileSys x, φ.Holds J []) ↔ TileAx J x := by
  simp only [tileSys, List.forall_mem_cons]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -⟩
    obtain ⟨h11a, h11b⟩ := holds_txLate0.1 h11
    obtain ⟨y, hy, hyz, a0, ha0, hya⟩ := holds_txAcc.1 h14
    obtain ⟨a, ha1, rfl⟩ := List.mem_map.1 ha0
    have ha' : x.acc a = true := (List.mem_filter.1 ha1).2
    exact
      { ex := holds_txEx.1 h1
        uq := fun a b hab =>
          holds_txUq.1 (holds_fam.1 h2 (a, b) (mem_pairs a b) (by simpa using hab))
        hor := fun a b hab => holds_txHor.1 (holds_fam.1 h3 (a, b) (mem_pairs a b) hab)
        ver := fun a b hab => holds_txVer.1 (holds_fam.1 h4 (a, b) (mem_pairs a b) hab)
        left := fun a ha => holds_txLeft.1 (holds_fam.1 h5 a (List.mem_finRange a) ha)
        right := fun a ha => holds_txRight.1 (holds_fam.1 h6 a (List.mem_finRange a) ha)
        bot0 := holds_txBot0.1 h7
        botS := fun i hi => holds_txBotS.1 (holds_fam.1 h8 i (List.mem_range.2 hi) rfl)
        init := fun i => holds_txInit.1 (holds_fam.1 h9 i (List.mem_finRange i) rfl)
        last := holds_txLast.1 h10
        late0 := h11a
        late1 := h11b
        lateH := holds_txLateS.1 h12
        rest := fun a ha => holds_txRest.1 (holds_fam.1 h13 a (List.mem_finRange a) ha)
        acc := ⟨y, hy, hyz, a, ha', hya⟩ }
  · intro h
    refine ⟨holds_txEx.2 h.ex,
      holds_fam.2 (fun p _ hp => holds_txUq.2 (h.uq p.1 p.2 (by simpa using hp))),
      holds_fam.2 (fun p _ hp => holds_txHor.2 (h.hor p.1 p.2 hp)),
      holds_fam.2 (fun p _ hp => holds_txVer.2 (h.ver p.1 p.2 hp)),
      holds_fam.2 (fun a _ ha => holds_txLeft.2 (h.left a ha)),
      holds_fam.2 (fun a _ ha => holds_txRight.2 (h.right a ha)),
      holds_txBot0.2 h.bot0,
      holds_fam.2 (fun i hi _ => holds_txBotS.2 (h.botS i (List.mem_range.1 hi))),
      holds_fam.2 (fun i _ _ => holds_txInit.2 (h.init i)), holds_txLast.2 h.last,
      holds_txLate0.2 ⟨h.late0, h.late1⟩, holds_txLateS.2 h.lateH,
      holds_fam.2 (fun a _ ha => holds_txRest.2 (h.rest a ha)), holds_txAcc.2 ?_, by simp⟩
    obtain ⟨y, hy, hyz, a, ha, hya⟩ := h.acc
    exact ⟨y, hy, hyz, a,
      List.mem_map.2 ⟨a, List.mem_filter.2 ⟨List.mem_finRange a, by simpa using ha⟩, rfl⟩, hya⟩

end Sem

/-! ### Scoping -/

theorem scoped_fam {α : Type} {N : ℕ} {L : List α} {c : α → Bool} {f : α → Fm voc}
    (h : ∀ a ∈ L, (f a).Scoped N 0) : (fam L c f).Scoped N 0 := by
  unfold fam
  rw [scoped_conj]
  refine ⟨by omega, ?_⟩
  intro φ hφ
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hφ
  split
  · exact scoped_tt.2 (by omega)
  · exact h a ha

/-- Every tile formula is closed and uses at most two variables. -/
theorem tileSys_scoped_le (x : TilingInst) {N : ℕ} (hN : 2 ≤ N) :
    ∀ φ ∈ tileSys x, φ.Scoped N 0 := by
  have h1 : 1 ≤ N := by omega
  intro φ hφ
  simp only [tileSys, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [txEx, scoped_disj, Sym.ar, h1]
  · exact scoped_fam (fun _ _ => by simp [txUq, Sym.ar]; omega)
  · exact scoped_fam (fun _ _ => by simp [txHor, Sym.ar]; omega)
  · exact scoped_fam (fun _ _ => by simp [txVer, Sym.ar]; omega)
  · exact scoped_fam (fun _ _ => by simp [txLeft, Sym.ar]; omega)
  · exact scoped_fam (fun _ _ => by simp [txRight, Sym.ar]; omega)
  · simp [txBot0, Sym.ar]; omega
  · exact scoped_fam (fun _ _ => by simp [txBotS, Sym.ar]; omega)
  · exact scoped_fam (fun _ _ => by simp [txInit, Sym.ar]; omega)
  · unfold txLast
    split
    · simp
    · simp [Sym.ar, h1]
  · unfold txLate0; split <;> simp [Sym.ar] <;> omega
  · simp [txLateS, Sym.ar]; omega
  · exact scoped_fam (fun _ _ => by simp [txRest, Sym.ar]; omega)
  · simp [txAcc, scoped_disj, Sym.ar, h1, hN]

/-- Every tile formula is closed and uses at most five variables. -/
theorem tileSys_scoped (x : TilingInst) : ∀ φ ∈ tileSys x, φ.Scoped 5 0 :=
  tileSys_scoped_le x (by omega)

/-- The tile formulas alone compile to a term of maximum arity two. -/
theorem tile_predArity (x : TilingInst) : PredArityLe 2 (out (tileSys x)) :=
  predArityLe_out (tileSys_scoped_le x le_rfl)

/-! ### Symbols -/

/-- The symbols private to the tile formulas: the tiles, the bottom-row positions and the
symbols `pr 40 j a` (of which only `lateS` is used). -/
def IsTileSym : Sym → Prop
  | .tile _ | .bot _ => True
  | .pr t _ _ => t = 40
  | _ => False

/-- The symbols of `tileSys`: its private symbols and the grid symbols `V`, `Hor`, `Ver`. -/
def TileIn (s : Sym) : Prop := IsTileSym s ∨ s = .V ∨ s = .Hor ∨ s = .Ver

theorem symIn_fam {α : Type} {P : Sym → Prop} {L : List α} {c : α → Bool} {f : α → Fm voc}
    (h : ∀ a ∈ L, (f a).SymIn P) : (fam L c f).SymIn P := by
  unfold fam
  rw [symIn_conj]
  intro φ hφ
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hφ
  split
  · trivial
  · exact h a ha

/-- The tile formulas use only tile symbols and `V`, `Hor`, `Ver`. -/
theorem tileSys_symIn (x : TilingInst) : ∀ φ ∈ tileSys x, φ.SymIn TileIn := by
  intro φ hφ
  simp only [tileSys, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [txEx, symIn_disj, TileIn, IsTileSym]
  · exact symIn_fam (fun _ _ => by simp [txUq, TileIn, IsTileSym])
  · exact symIn_fam (fun _ _ => by simp [txHor, TileIn, IsTileSym])
  · exact symIn_fam (fun _ _ => by simp [txVer, TileIn, IsTileSym])
  · exact symIn_fam (fun _ _ => by simp [txLeft, TileIn, IsTileSym])
  · exact symIn_fam (fun _ _ => by simp [txRight, TileIn, IsTileSym])
  · simp [txBot0, TileIn, IsTileSym]
  · exact symIn_fam (fun _ _ => by simp [txBotS, TileIn, IsTileSym])
  · exact symIn_fam (fun _ _ => by simp [txInit, TileIn, IsTileSym])
  · unfold txLast; split <;> simp [TileIn, IsTileSym]
  · unfold txLate0; split <;> simp [TileIn, IsTileSym]
  · simp [txLateS, TileIn, IsTileSym]
  · exact symIn_fam (fun _ _ => by simp [txRest, TileIn, IsTileSym])
  · simp [txAcc, symIn_disj, TileIn, IsTileSym]

theorem large_not_grid {s : Sym} (h : IsLargeSym s) : ¬ IsGridSym s := by
  cases s <;> simp_all [IsLargeSym, IsGridSym]
  omega

theorem large_not_tile {s : Sym} (h : IsLargeSym s) : ¬ IsTileSym s := by
  cases s <;> simp_all [IsLargeSym, IsTileSym]
  omega

theorem grid_not_tile {s : Sym} (h : GridIn s) : ¬ IsTileSym s := by
  rcases h with h | rfl
  · cases s <;> simp_all [IsGridSym, IsTileSym]
    omega
  · simp [IsTileSym]

/-! ### Size -/

theorem fsize_map_le {α : Type} {g : α → Fm voc} {s : ℕ} :
    ∀ {L : List α}, (∀ a ∈ L, (g a).size ≤ s) → fsize (L.map g) ≤ L.length * s
  | [], _ => by simp
  | a :: L, h => by
    have h1 := h a (by simp)
    have h2 := fsize_map_le (L := L) (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, fsize_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem size_fam_le {α : Type} {L : List α} {c : α → Bool} {f : α → Fm voc} {s : ℕ}
    (h : ∀ a ∈ L, (f a).size ≤ s) : (fam L c f).size ≤ L.length * (s + 2) + 1 := by
  unfold fam
  rw [size_conj, List.length_map]
  have h1 : fsize (L.map (fun a => if c a then (Fm.tt : Fm voc) else f a)) ≤ L.length * (s + 1) :=
    fsize_map_le (fun a ha => by
      have := h a ha
      split
      · show 1 ≤ s + 1
        omega
      · omega)
  have h2 : L.length * (s + 2) = L.length * (s + 1) + L.length := by ring
  omega

theorem size_disj_tl (L : List ℕ) :
    (Fm.disj (L.map (fun a => tl a 0))).size = 5 * L.length + 2 := by
  rw [size_disj, List.length_map]
  have : fsize (L.map (fun a => tl a 0)) = L.length := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      have : (tl a 0).size = 1 := rfl
      simp only [List.map_cons, fsize_cons, ih, List.length_cons]
      omega
  omega

/-- The tile formulas have size quadratic in the number of tiles and linear in the length of the
initial word. -/
theorem fsize_tileSys (x : TilingInst) :
    fsize (tileSys x) ≤ 100 * (x.d + 1) ^ 2 + 100 * x.init.length := by
  have hp : (List.finRange x.d ×ˢ List.finRange x.d).length = x.d * x.d := by
    rw [List.length_product, List.length_finRange]
  have e1 := size_fam_le (L := List.finRange x.d ×ˢ List.finRange x.d)
    (c := fun p => decide (p.1 = p.2)) (f := fun p => txUq p.1 p.2) (s := 7)
    (fun _ _ => by simp [txUq, Fm.all, Fm.size])
  have e2 := size_fam_le (L := List.finRange x.d ×ˢ List.finRange x.d)
    (c := fun p => x.hor p.1 p.2) (f := fun p => txHor p.1 p.2) (s := 14)
    (fun _ _ => by simp [txHor, Fm.all, Fm.imp, Fm.size])
  have e3 := size_fam_le (L := List.finRange x.d ×ˢ List.finRange x.d)
    (c := fun p => x.ver p.1 p.2) (f := fun p => txVer p.1 p.2) (s := 14)
    (fun _ _ => by simp [txVer, Fm.all, Fm.imp, Fm.size])
  have e4 := size_fam_le (L := List.finRange x.d) (c := x.left) (f := fun a => txLeft a) (s := 13)
    (fun _ _ => by simp [txLeft, Fm.all, Fm.imp, Fm.size])
  have e5 := size_fam_le (L := List.finRange x.d) (c := x.right) (f := fun a => txRight a)
    (s := 13) (fun _ _ => by simp [txRight, Fm.all, Fm.imp, Fm.size])
  have e6 := size_fam_le (L := List.range (x.init.length - 1)) (c := fun _ => false) (f := txBotS)
    (s := 20) (fun _ _ => by simp [txBotS, Fm.all, Fm.iff, Fm.imp, Fm.size])
  have e7 := size_fam_le (L := List.finRange x.init.length) (c := fun _ => false)
    (f := fun i => txInit i (x.init.get i)) (s := 8)
    (fun _ _ => by simp [txInit, Fm.all, Fm.imp, Fm.size])
  have e8 := size_fam_le (L := List.finRange x.d) (c := x.rest) (f := fun a => txRest a) (s := 9)
    (fun _ _ => by simp [txRest, Fm.all, Fm.imp, Fm.size])
  have e9 : (txLast x.init.length).size ≤ 2 := by
    unfold txLast; split <;> simp [Fm.size]
  have e10 : (txLate0 x.init.length).size ≤ 11 := by
    unfold txLate0; split <;> simp [Fm.all, Fm.imp, Fm.size]
  have hacc : (((List.finRange x.d).filter (fun a => x.acc a)).map Fin.val).length ≤ x.d := by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (List.length_finRange).le
  have e11 := size_disj_tl (((List.finRange x.d).filter (fun a => x.acc a)).map Fin.val)
  have e12 := size_disj_tl (List.range x.d)
  rw [List.length_range] at e12
  rw [hp] at e1 e2 e3
  rw [List.length_finRange] at e4 e5 e7 e8
  rw [List.length_range] at e6
  simp only [tileSys, fsize_cons, fsize_nil, txEx, txBot0, txLateS, txAcc, Fm.all, Fm.imp, Fm.iff,
    Fm.size, e11, e12]
  have hsq : (x.d + 1) ^ 2 = x.d * x.d + 2 * x.d + 1 := by ring
  generalize x.d * x.d = D2 at *
  omega

/-! ### The reduction -/

/-- The formulas of the reduction: the cardinality formulas, the grid formulas and the tile
formulas. -/
def redSys (x : TilingInst) : List (Fm voc) := largeSys x.m ++ gridSys ++ tileSys x

theorem redSys_scoped (x : TilingInst) : ∀ φ ∈ redSys x, φ.Scoped 5 0 := by
  intro φ hφ
  simp only [redSys, List.mem_append] at hφ
  rcases hφ with (h | h) | h
  · exact largeSys_scoped x.m φ h
  · exact gridSys_scoped φ h
  · exact tileSys_scoped x φ h

/-- **The reduction** of the lower bound of Theorem `alg:thm:exact`: the term of the algebra
built from a tiling instance. -/
def red (x : TilingInst) : Term (ext voc) := out (redSys x)

/-- The reduction produces terms of `GRA(s, E, ¬, C, ∩, ∃)`. -/
theorem red_uses (x : TilingInst) : (red x).Uses Alg.algOps := uses_out _

/-- The reduction produces terms of maximum arity five. -/
theorem red_predArity (x : TilingInst) : PredArityLe 5 (red x) :=
  predArityLe_out (redSys_scoped x)

/-- **The size bound of the reduction**: polynomial in the parameter `m` (given in unary), the
number `d` of tiles and the length of the initial word. -/
theorem red_size (x : TilingInst) :
    (red x).size ≤
      240000 * (x.m + 2) ^ 2 + 60000 * (x.d + 1) ^ 2 + 60000 * x.init.length + 12000007 := by
  have h0 := size_out (redSys_scoped x)
  have h1 := fsize_largeSys x.m
  have h2 := fsize_gridSys
  have h3 := fsize_tileSys x
  unfold red
  simp only [redSys, fsize, List.map_append, List.sum_append] at h0 h1 h2 h3 ⊢
  omega

end AlgLower

end OpenProblems
