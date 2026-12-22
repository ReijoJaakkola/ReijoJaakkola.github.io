import OpenProblems.AlgLower.Tiling

/-!
# Soundness of the tile formulas

The direction "satisfiable ⇒ yes-instance" of the lower bound of Theorem `alg:thm:exact`
(manuscript, Subsection "From a grid to decision-time hardness").

* `tile_sound`: if `V` is a `k × k` grid (`GridOn`) and the tile formulas of an instance `x` hold,
  then `x` tiles the `k × k` square. The bottom-row positions `bot i` are the elements of row `0`
  in column `i` (`bot_spec`), the mark `lateS` covers the rest of row `0` (`late_spec`), and the
  boundaries of the grid are the elements without horizontal or vertical neighbours.
* `red_sound`: every model of the reduction term `red x`, finite or infinite, yields a tiling of
  the square of side `exp4 x.m`, by Lemma `alg:lem:large` (`large_card`), Lemma `alg:lem:grid`
  (`grid_sound`) and `tile_sound`.
-/

namespace OpenProblems

open Dissertation

namespace AlgLower

open GRA

section Points

variable {β : Type} {J : LInterp voc β} {k : ℕ}

/-- The element of the grid in column `i` and row `j`. -/
def gpt (π : {x // J .V [x]} ≃ Fin k × Fin k) (i j : Fin k) : β := (π.symm (i, j)).1

variable {π : {x // J .V [x]} ≃ Fin k × Fin k}

theorem gpt_V (i j : Fin k) : J .V [gpt π i j] := (π.symm (i, j)).2

theorem gpt_surj {y : β} (hy : J .V [y]) : ∃ i j, y = gpt π i j :=
  ⟨(π ⟨y, hy⟩).1, (π ⟨y, hy⟩).2, by simp [gpt]⟩

theorem gpt_coord (i j : Fin k) (hy : J .V [gpt π i j]) : π ⟨gpt π i j, hy⟩ = (i, j) := by
  simp [gpt]

variable (hg : GridOn J k π)
include hg

theorem gpt_hor (i j i' j' : Fin k) :
    J .Hor [gpt π i j, gpt π i' j'] ↔ (i' : ℕ) = i + 1 ∧ j' = j := by
  simpa [gpt] using hg.hor (π.symm (i, j)) (π.symm (i', j'))

theorem gpt_ver (i j i' j' : Fin k) :
    J .Ver [gpt π i j, gpt π i' j'] ↔ i' = i ∧ (j' : ℕ) = j + 1 := by
  simpa [gpt] using hg.ver (π.symm (i, j)) (π.symm (i', j'))

theorem gpt_noHorPred (i j : Fin k) : (∀ z, ¬ J .Hor [z, gpt π i j]) ↔ (i : ℕ) = 0 := by
  constructor
  · intro h
    by_contra hi
    exact h (gpt π ⟨i - 1, by omega⟩ j)
      ((gpt_hor hg _ _ _ _).2 ⟨show (i : ℕ) = (i : ℕ) - 1 + 1 by omega, rfl⟩)
  · intro hi z hz
    obtain ⟨i0, j0, rfl⟩ := gpt_surj (π := π) (hg.horV _ _ hz).1
    have := ((gpt_hor hg _ _ _ _).1 hz).1
    omega

theorem gpt_noHorSucc (i j : Fin k) : (∀ z, ¬ J .Hor [gpt π i j, z]) ↔ (i : ℕ) + 1 = k := by
  constructor
  · intro h
    by_contra hi
    have := i.isLt
    exact h (gpt π ⟨i + 1, by omega⟩ j) ((gpt_hor hg _ _ _ _).2 ⟨rfl, rfl⟩)
  · intro hi z hz
    obtain ⟨i0, j0, rfl⟩ := gpt_surj (π := π) (hg.horV _ _ hz).2
    have := ((gpt_hor hg _ _ _ _).1 hz).1
    have := i0.isLt
    omega

theorem gpt_noVerPred (i j : Fin k) : (∀ z, ¬ J .Ver [z, gpt π i j]) ↔ (j : ℕ) = 0 := by
  constructor
  · intro h
    by_contra hj
    exact h (gpt π i ⟨j - 1, by omega⟩)
      ((gpt_ver hg _ _ _ _).2 ⟨rfl, show (j : ℕ) = (j : ℕ) - 1 + 1 by omega⟩)
  · intro hj z hz
    obtain ⟨i0, j0, rfl⟩ := gpt_surj (π := π) (hg.verV _ _ hz).1
    have := ((gpt_ver hg _ _ _ _).1 hz).2
    omega

theorem gpt_noVerSucc (i j : Fin k) : (∀ z, ¬ J .Ver [gpt π i j, z]) ↔ (j : ℕ) + 1 = k := by
  constructor
  · intro h
    by_contra hj
    have := j.isLt
    exact h (gpt π i ⟨j + 1, by omega⟩) ((gpt_ver hg _ _ _ _).2 ⟨rfl, rfl⟩)
  · intro hj z hz
    obtain ⟨i0, j0, rfl⟩ := gpt_surj (π := π) (hg.verV _ _ hz).2
    have := ((gpt_ver hg _ _ _ _).1 hz).2
    have := j0.isLt
    omega

end Points

section Sound

variable {β : Type} {J : LInterp voc β} {k : ℕ} {π : {x // J .V [x]} ≃ Fin k × Fin k}
  {x : TilingInst} (hg : GridOn J k π) (hx : TileAx J x)
include hg hx

/-- The bottom-row positions: `bot i` (for `i < |init|`, and for `i = 0`) is the element of row `0`
in column `i`. -/
theorem bot_spec (i : ℕ) (hi : i ≤ x.init.length - 1) :
    (∀ y, J (.bot i) [y] → J .V [y]) ∧
      ∀ a b : Fin k, J (.bot i) [gpt π a b] ↔ (a : ℕ) = i ∧ (b : ℕ) = 0 := by
  induction i with
  | zero =>
    refine ⟨fun y hy => ((hx.bot0 y).1 hy).1, fun a b => ?_⟩
    rw [hx.bot0, gpt_noHorPred hg, gpt_noVerPred hg]
    exact ⟨fun h => h.2, fun h => ⟨gpt_V a b, h⟩⟩
  | succ i ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hS := hx.botS i (by omega)
    refine ⟨fun y hy => ?_, fun a b => ?_⟩
    · obtain ⟨z, -, hz⟩ := (hS y).1 hy
      exact (hg.horV _ _ hz).2
    · rw [hS]
      constructor
      · rintro ⟨z, hz1, hz2⟩
        obtain ⟨i0, j0, rfl⟩ := gpt_surj (π := π) (ih1 _ hz1)
        obtain ⟨h1, h2⟩ := (ih2 i0 j0).1 hz1
        obtain ⟨h3, rfl⟩ := (gpt_hor hg _ _ _ _).1 hz2
        omega
      · rintro ⟨h1, h2⟩
        have := a.isLt
        exact ⟨gpt π ⟨i, by omega⟩ b, (ih2 _ _).2 ⟨rfl, h2⟩,
          (gpt_hor hg _ _ _ _).2 ⟨h1, rfl⟩⟩

/-- The mark `lateS` holds on row `0` from column `|init|` on. -/
theorem late_spec (i : ℕ) (hi : x.init.length ≤ i) :
    ∀ a b : Fin k, (a : ℕ) = i → (b : ℕ) = 0 → J lateS [gpt π a b] := by
  induction i, hi using Nat.le_induction with
  | base =>
    intro a b ha hb
    by_cases hn : x.init.length = 0
    · apply hx.late0 hn
      exact ((bot_spec hg hx 0 (Nat.zero_le _)).2 a b).2 ⟨by omega, hb⟩
    · have := a.isLt
      apply hx.late1 hn _ (gpt π ⟨x.init.length - 1, by omega⟩ b)
      · exact ((bot_spec hg hx _ le_rfl).2 _ _).2 ⟨rfl, hb⟩
      · exact (gpt_hor hg _ _ _ _).2 ⟨show (a : ℕ) = x.init.length - 1 + 1 by omega, rfl⟩
  | succ i hi ih =>
    intro a b ha hb
    have := a.isLt
    apply hx.lateH _ (gpt π ⟨i, by omega⟩ b)
    · exact ih ⟨i, by omega⟩ b rfl hb
    · exact (gpt_hor hg _ _ _ _).2 ⟨ha, rfl⟩

/-- **Soundness of the tile formulas**: on a `k × k` grid, the tile formulas of `x` describe a
tiling of the `k × k` square. -/
theorem tile_sound : x.YesAt k := by
  have hex : ∀ i j : Fin k, ∃ a : Fin x.d, J (.tile a) [gpt π i j] := fun i j => by
    obtain ⟨a, ha, h⟩ := hx.ex _ (gpt_V i j)
    exact ⟨⟨a, ha⟩, h⟩
  choose t ht using hex
  have huq : ∀ i j (a : Fin x.d), J (.tile a) [gpt π i j] → a = t i j := fun i j a h => by
    by_contra hne
    exact hx.uq a (t i j) hne _ h (ht i j)
  have hn : x.init.length ≤ k := by
    by_cases h0 : x.init.length = 0
    · omega
    · obtain ⟨y, hy⟩ := hx.last h0
      obtain ⟨a, b, rfl⟩ := gpt_surj (π := π) ((bot_spec hg hx _ le_rfl).1 _ hy)
      have := ((bot_spec hg hx _ le_rfl).2 a b).1 hy
      have := a.isLt
      omega
  refine ⟨hn, t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i i' j hi
    by_contra h
    exact hx.hor _ _ (by simpa using h) _ _ ((gpt_hor hg i j i' j).2 ⟨hi, rfl⟩) (ht i j) (ht i' j)
  · intro i j j' hj
    by_contra h
    exact hx.ver _ _ (by simpa using h) _ _ ((gpt_ver hg i j i j').2 ⟨rfl, hj⟩) (ht i j) (ht i j')
  · intro i j hi
    by_contra h
    exact hx.left _ (by simpa using h) _ (gpt_V i j) ((gpt_noHorPred hg i j).2 hi) (ht i j)
  · intro i j hi
    by_contra h
    exact hx.right _ (by simpa using h) _ (gpt_V i j) ((gpt_noHorSucc hg i j).2 hi) (ht i j)
  · intro i j hj hi
    have hb := ((bot_spec hg hx i (by omega)).2 i j).2 ⟨rfl, hj⟩
    simpa using (huq i j _ (hx.init ⟨i, hi⟩ _ hb)).symm
  · intro i j hj hi
    by_contra h
    exact hx.rest _ (by simpa using h) _ (late_spec hg hx i hi i j rfl hj) (ht i j)
  · obtain ⟨y, hy, hyz, a, ha, hya⟩ := hx.acc
    obtain ⟨i, j, rfl⟩ := gpt_surj (π := π) hy
    refine ⟨i, j, (gpt_noVerSucc hg i j).1 hyz, ?_⟩
    rw [← huq i j a hya]
    exact ha

end Sound

/-- **The reduction is sound**: if `red x` is satisfiable, in a finite or an infinite structure,
then `x` is a yes-instance. -/
theorem red_sound {x : TilingInst} (h : Sat (red x)) : x.Yes := by
  obtain ⟨A, _, J, hJ⟩ := (sat_out_iff (redSys_scoped x)).1 h
  have hL : LargeModel J x.m := fun φ hφ => hJ φ (by simp [redSys, hφ])
  obtain ⟨hAf, hAc⟩ := large_card hL
  obtain ⟨π, hg⟩ := grid_sound hAf hAc (fun φ hφ => hJ φ (by simp [redSys, hφ]))
  exact tile_sound hg ((tileSys_iff x).1 (fun φ hφ => hJ φ (by simp [redSys, hφ])))

end AlgLower

end OpenProblems
