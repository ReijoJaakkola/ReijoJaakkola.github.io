import OpenProblems.AlgLower.TilingSound

/-!
# Completeness of the tile formulas and correctness of the reduction

The direction "yes-instance ⇒ satisfiable" of the lower bound of Theorem `alg:thm:exact`
(manuscript, Subsection "From a grid to decision-time hardness"), and the resulting correctness
of the reduction.

* `tileM`: on a `k × k` grid `π`, the tile symbols read off a tiling `t`; all other symbols keep
  their meaning.
* `tile_complete`: if `x` tiles the `k × k` square, the tile formulas hold in `tileM`.
* `red_complete`: if `x` is a yes-instance, then `red x` has a finite model. The model is built
  on `LE m ⊕ Fin (gridN (exp4 m))` from the model of Lemma `alg:lem:large` (`lm_model`), the grid
  of Lemma `alg:lem:grid` (`grid_complete`) and `tileM`.
* `red_correct`: `red x` is satisfiable if and only if `x` is a yes-instance; `red_correct_fin`:
  the same for finite satisfiability.
* `red_spec`: the syntactic properties of `red x` (`red_uses`, `red_predArity`, `red_size`)
  together with `red_correct`.
-/

namespace OpenProblems

open Dissertation

namespace AlgLower

open GRA

/-- The unary relation of a predicate. -/
def unaryOf {β : Type} (P : β → Prop) : List β → Prop
  | [y] => P y
  | _ => False

section Model

variable {β : Type} (J : LInterp voc β) {k : ℕ} (π : {x // J .V [x]} ≃ Fin k × Fin k) (n : ℕ)
  {d : ℕ} (t : Fin k → Fin k → Fin d)

/-- The tile of an element of the grid. -/
def tileP (a : ℕ) (y : β) : Prop :=
  ∃ hy : J .V [y], ((t (π ⟨y, hy⟩).1 (π ⟨y, hy⟩).2 : Fin d) : ℕ) = a

/-- The element of row `0` in column `i`. -/
def botP (i : ℕ) (y : β) : Prop :=
  ∃ hy : J .V [y], ((π ⟨y, hy⟩).1 : ℕ) = i ∧ ((π ⟨y, hy⟩).2 : ℕ) = 0

/-- The elements of row `0` from column `n` on. -/
def lateP (y : β) : Prop :=
  ∃ hy : J .V [y], n ≤ ((π ⟨y, hy⟩).1 : ℕ) ∧ ((π ⟨y, hy⟩).2 : ℕ) = 0

/-- The tile symbols read off a tiling `t` of the grid `π`: `tile a` holds at the elements
carrying the tile `a`, `bot i` at the element of row `0` in column `i`, and the mark `lateS` on
row `0` from column `n` on. All other symbols keep their meaning in `J`. -/
def tileM : LInterp voc β := fun s =>
  match s with
  | .tile a => unaryOf (tileP J π t a)
  | .bot i => unaryOf (botP J π i)
  | .pr u j a => if u = 40 then unaryOf (lateP J π n) else J (.pr u j a)
  | s => J s

/-- `tileM` changes only tile symbols. -/
theorem tileM_agree (s : Sym) (hs : ¬ IsTileSym s) : tileM J π n t s = J s := by
  cases s with
  | pr u j a => exact ite_eq_right hs
  | _ => first | rfl | exact absurd trivial hs

variable {J π n t}

theorem tM_tile {a : ℕ} {y : β} : tileM J π n t (.tile a) [y] ↔ tileP J π t a y := Iff.rfl

theorem tM_bot {i : ℕ} {y : β} : tileM J π n t (.bot i) [y] ↔ botP J π i y := Iff.rfl

theorem tM_late {y : β} : tileM J π n t lateS [y] ↔ lateP J π n y := by
  have e : tileM J π n t lateS = unaryOf (lateP J π n) := ite_eq_left rfl
  rw [e]
  rfl

theorem tM_tile_V {a : ℕ} {y : β} (h : tileM J π n t (.tile a) [y]) : J .V [y] := (tM_tile.1 h).1

theorem tM_bot_V {i : ℕ} {y : β} (h : tileM J π n t (.bot i) [y]) : J .V [y] := (tM_bot.1 h).1

theorem tM_late_V {y : β} (h : tileM J π n t lateS [y]) : J .V [y] := (tM_late.1 h).1

theorem tM_tile_gpt {a : ℕ} (i j : Fin k) :
    tileM J π n t (.tile a) [gpt π i j] ↔ (t i j : ℕ) = a := by
  rw [tM_tile]
  constructor
  · rintro ⟨hy, h⟩
    simpa only [gpt_coord] using h
  · intro h
    exact ⟨gpt_V i j, by simpa only [gpt_coord] using h⟩

theorem tM_bot_gpt {i0 : ℕ} (i j : Fin k) :
    tileM J π n t (.bot i0) [gpt π i j] ↔ (i : ℕ) = i0 ∧ (j : ℕ) = 0 := by
  rw [tM_bot]
  constructor
  · rintro ⟨hy, h⟩
    simpa only [gpt_coord] using h
  · intro h
    exact ⟨gpt_V i j, by simpa only [gpt_coord] using h⟩

theorem tM_late_gpt (i j : Fin k) :
    tileM J π n t lateS [gpt π i j] ↔ n ≤ (i : ℕ) ∧ (j : ℕ) = 0 := by
  rw [tM_late]
  constructor
  · rintro ⟨hy, h⟩
    simpa only [gpt_coord] using h
  · intro h
    exact ⟨gpt_V i j, by simpa only [gpt_coord] using h⟩

end Model

section Complete

variable {β : Type} {J : LInterp voc β} {k : ℕ} {π : {x // J .V [x]} ≃ Fin k × Fin k}
  (hg : GridOn J k π)
include hg

/-- **Completeness of the tile formulas**: a tiling of the `k × k` square gives a model of the
tile formulas on the grid. -/
theorem tile_complete {x : TilingInst} (h : x.YesAt k) :
    ∃ t : Fin k → Fin k → Fin x.d, TileAx (tileM J π x.init.length t) x := by
  obtain ⟨hn, t, hhor, hver, hleft, hright, hinit, hrest, hacc⟩ := h
  refine ⟨t, ?_⟩
  exact
    { ex := fun y hy => by
        obtain ⟨i, j, rfl⟩ := gpt_surj (π := π) hy
        exact ⟨t i j, (t i j).isLt, (tM_tile_gpt i j).2 rfl⟩
      uq := fun a b hab y ha hb => by
        obtain ⟨i, j, rfl⟩ := gpt_surj (π := π) (tM_tile_V ha)
        have h1 := (tM_tile_gpt i j).1 ha
        have h2 := (tM_tile_gpt i j).1 hb
        exact hab (Fin.ext (h1.symm.trans h2))
      hor := fun a b hab y z hyz ha hb => by
        obtain ⟨i, j, rfl⟩ := gpt_surj (π := π) (tM_tile_V ha)
        obtain ⟨i', j', rfl⟩ := gpt_surj (π := π) (tM_tile_V hb)
        obtain ⟨h1, hj⟩ := (gpt_hor hg _ _ _ _).1 hyz
        subst j'
        have ea : a = t i j := Fin.ext ((tM_tile_gpt i j).1 ha).symm
        have eb : b = t i' j := Fin.ext ((tM_tile_gpt i' j).1 hb).symm
        rw [ea, eb, hhor i i' j h1] at hab
        exact Bool.noConfusion hab
      ver := fun a b hab y z hyz ha hb => by
        obtain ⟨i, j, rfl⟩ := gpt_surj (π := π) (tM_tile_V ha)
        obtain ⟨i', j', rfl⟩ := gpt_surj (π := π) (tM_tile_V hb)
        obtain ⟨hi, h1⟩ := (gpt_ver hg _ _ _ _).1 hyz
        subst i'
        have ea : a = t i j := Fin.ext ((tM_tile_gpt i j).1 ha).symm
        have eb : b = t i j' := Fin.ext ((tM_tile_gpt i j').1 hb).symm
        rw [ea, eb, hver i j j' h1] at hab
        exact Bool.noConfusion hab
      left := fun a ha y hy hpred htile => by
        obtain ⟨i, j, rfl⟩ := gpt_surj (π := π) hy
        have hi := (gpt_noHorPred hg i j).1 hpred
        have ea : a = t i j := Fin.ext ((tM_tile_gpt i j).1 htile).symm
        rw [ea, hleft i j hi] at ha
        exact Bool.noConfusion ha
      right := fun a ha y hy hsucc htile => by
        obtain ⟨i, j, rfl⟩ := gpt_surj (π := π) hy
        have hi := (gpt_noHorSucc hg i j).1 hsucc
        have ea : a = t i j := Fin.ext ((tM_tile_gpt i j).1 htile).symm
        rw [ea, hright i j hi] at ha
        exact Bool.noConfusion ha
      bot0 := fun y => by
        constructor
        · intro hb
          obtain ⟨i, j, rfl⟩ := gpt_surj (π := π) (tM_bot_V hb)
          obtain ⟨h1, h2⟩ := (tM_bot_gpt i j).1 hb
          exact ⟨gpt_V i j, (gpt_noHorPred hg i j).2 h1, (gpt_noVerPred hg i j).2 h2⟩
        · rintro ⟨hy, h1, h2⟩
          obtain ⟨i, j, rfl⟩ := gpt_surj (π := π) hy
          exact (tM_bot_gpt i j).2 ⟨(gpt_noHorPred hg i j).1 h1, (gpt_noVerPred hg i j).1 h2⟩
      botS := fun i0 _ y => by
        constructor
        · intro hb
          obtain ⟨i, j, rfl⟩ := gpt_surj (π := π) (tM_bot_V hb)
          obtain ⟨h1, h2⟩ := (tM_bot_gpt i j).1 hb
          have := i.isLt
          exact ⟨gpt π ⟨i0, by omega⟩ j, (tM_bot_gpt _ _).2 ⟨rfl, h2⟩,
            (gpt_hor hg _ _ _ _).2 ⟨h1, rfl⟩⟩
        · rintro ⟨z, hz, hzy⟩
          obtain ⟨i, j, rfl⟩ := gpt_surj (π := π) (tM_bot_V hz)
          obtain ⟨i', j', rfl⟩ := gpt_surj (π := π) (hg.horV _ _ hzy).2
          obtain ⟨h1, h2⟩ := (tM_bot_gpt i j).1 hz
          obtain ⟨h3, rfl⟩ := (gpt_hor hg _ _ _ _).1 hzy
          exact (tM_bot_gpt _ _).2 ⟨by omega, h2⟩
      init := fun i y hb => by
        obtain ⟨iv, hiv⟩ := i
        obtain ⟨a, b, rfl⟩ := gpt_surj (π := π) (tM_bot_V hb)
        obtain ⟨h1, h2⟩ := (tM_bot_gpt a b).1 hb
        have h1' : (a : ℕ) = iv := h1
        subst h1'
        apply (tM_tile_gpt a b).2
        rw [hinit a b h2 hiv]
        rfl
      last := fun hn0 =>
        ⟨gpt π ⟨x.init.length - 1, by omega⟩ ⟨0, by omega⟩, (tM_bot_gpt _ _).2 ⟨rfl, rfl⟩⟩
      late0 := fun hn0 y hb => by
        obtain ⟨a, b, rfl⟩ := gpt_surj (π := π) (tM_bot_V hb)
        obtain ⟨h1, h2⟩ := (tM_bot_gpt a b).1 hb
        exact (tM_late_gpt a b).2 ⟨by omega, h2⟩
      late1 := fun hn0 y z hz hzy => by
        obtain ⟨a, b, rfl⟩ := gpt_surj (π := π) (tM_bot_V hz)
        obtain ⟨a', b', rfl⟩ := gpt_surj (π := π) (hg.horV _ _ hzy).2
        obtain ⟨h1, h2⟩ := (tM_bot_gpt a b).1 hz
        obtain ⟨h3, rfl⟩ := (gpt_hor hg _ _ _ _).1 hzy
        exact (tM_late_gpt _ _).2 ⟨by omega, h2⟩
      lateH := fun y z hz hzy => by
        obtain ⟨a, b, rfl⟩ := gpt_surj (π := π) (tM_late_V hz)
        obtain ⟨a', b', rfl⟩ := gpt_surj (π := π) (hg.horV _ _ hzy).2
        obtain ⟨h1, h2⟩ := (tM_late_gpt a b).1 hz
        obtain ⟨h3, rfl⟩ := (gpt_hor hg _ _ _ _).1 hzy
        exact (tM_late_gpt _ _).2 ⟨by omega, h2⟩
      rest := fun a ha y hl htile => by
        obtain ⟨i, j, rfl⟩ := gpt_surj (π := π) (tM_late_V hl)
        obtain ⟨h1, h2⟩ := (tM_late_gpt i j).1 hl
        have ea : a = t i j := Fin.ext ((tM_tile_gpt i j).1 htile).symm
        rw [ea, hrest i j h2 h1] at ha
        exact Bool.noConfusion ha
      acc := by
        obtain ⟨i, j, hj, hac⟩ := hacc
        exact ⟨gpt π i j, gpt_V i j, (gpt_noVerSucc hg i j).2 hj, t i j, hac,
          (tM_tile_gpt i j).2 rfl⟩ }

end Complete

/-- **The reduction is complete**: if `x` is a yes-instance, then `red x` has a finite model. -/
theorem red_complete {x : TilingInst} (h : x.Yes) : FinSat (red x) := by
  have hk : 0 < exp4 x.m := by rw [exp4_eq]; exact Nat.two_pow_pos _
  have hJ0 : LargeModel (lmJ (m := x.m) (β := LE x.m ⊕ Fin (gridN (exp4 x.m))) (ι := Sum.inl)
      Sum.inl_injective) x.m := lm_model _
  obtain ⟨hAf, hAc⟩ := large_card hJ0
  obtain ⟨J1, hJ1a, hJ1⟩ := grid_complete hk hAf hAc Sum.inr Sum.inr_injective
  have hJ1L : LargeModel J1 x.m := fun φ hφ =>
    (Fm.holds_congr (fun s hs => (hJ1a s (large_not_grid hs)).symm) φ
      (largeSys_symIn x.m φ hφ) []).1 (hJ0 φ hφ)
  have hA1 := hJ1a .A (by simp [IsGridSym])
  have hAf1 : Finite {a // J1 .A [a]} := by rw [hA1]; exact hAf
  have hAc1 : Nat.card {a // J1 .A [a]} = exp4 x.m := by rw [hA1]; exact hAc
  obtain ⟨π, hg⟩ := grid_sound hAf1 hAc1 hJ1
  obtain ⟨t, ht⟩ := tile_complete hg h
  apply (finSat_out_iff (redSys_scoped x)).2
  refine ⟨LE x.m ⊕ Fin (gridN (exp4 x.m)), ⟨Sum.inl (LE.ip 0 (Nat.two_pow_pos _))⟩,
    inferInstance, tileM J1 π x.init.length t, ?_⟩
  intro φ hφ
  simp only [redSys, List.mem_append] at hφ
  rcases hφ with (hφ | hφ) | hφ
  · exact (Fm.holds_congr (fun s hs => (tileM_agree J1 π _ t s (large_not_tile hs)).symm) φ
      (largeSys_symIn x.m φ hφ) []).1 (hJ1L φ hφ)
  · exact (Fm.holds_congr (fun s hs => (tileM_agree J1 π _ t s (grid_not_tile hs)).symm) φ
      (gridSys_symIn φ hφ) []).1 (hJ1 φ hφ)
  · exact (tileSys_iff x).2 ht φ hφ

/-- **Correctness of the reduction** (lower bound of Theorem `alg:thm:exact`): the term `red x`
of `GRA(s, E, ¬, C, ∩, ∃)` is satisfiable if and only if `x` is a yes-instance of the tiling
problem. -/
theorem red_correct (x : TilingInst) : Sat (red x) ↔ x.Yes := by
  constructor
  · exact red_sound
  · intro h
    obtain ⟨A, hA, _, I, l, hI⟩ := red_complete h
    exact ⟨A, hA, I, l, hI⟩

/-- The same reduction is correct for finite satisfiability. -/
theorem red_correct_fin (x : TilingInst) : FinSat (red x) ↔ x.Yes := by
  constructor
  · rintro ⟨A, hA, _, I, l, hI⟩
    exact red_sound ⟨A, hA, I, l, hI⟩
  · exact red_complete

/-- **The lower bound of Theorem `alg:thm:exact`**, collected: `red x` is a term of
`GRA(s, E, ¬, C, ∩, ∃)` of maximum arity five and of size polynomial in `m` (in unary), the number
of tiles and the length of the initial word, and it is satisfiable if and only if `x` is a
yes-instance. -/
theorem red_spec (x : TilingInst) :
    (red x).Uses Alg.algOps ∧ PredArityLe 5 (red x) ∧
      (red x).size ≤
        240000 * (x.m + 2) ^ 2 + 60000 * (x.d + 1) ^ 2 + 60000 * x.init.length + 12000007 ∧
      (Sat (red x) ↔ x.Yes) :=
  ⟨red_uses x, red_predArity x, red_size x, red_correct x⟩

end AlgLower

end OpenProblems
