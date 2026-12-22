# Plan: discharge `NegClosedFin` (010 unconditional)

**Done 2026-12-18**: `Complement.negClosedFin`, `Determined.determined_equivalent` (no hypothesis),
only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). STATUS.md describes the result; this note is the design record.

## Route

The manuscript's paragraph "Complementing verifiability" goes through LFP (Theorem 4.21,
Immerman's normal form). We do not formalize LFP¹. We prove the statement `NegClosedFin τ`
directly, by Immerman–Moschovakis **stage comparison** inside SCL, realized with the race of
`Games/Race.lean` and the sentence machinery of `SCL/Determined/Construction.lean`, `Lift.lean`.
The manuscript's route is replaced, not verified (record this in STATUS).

## Semantics (ordinal stages, as built: `Games/Stages.lean`)

`G = arena I φ`, `S_a = (arena I φ).stage .ver a` (`S_0 = ∅`, `S_{a+1} = cpre S_a`), `W = attr ver`.
`ρ(x)` = least `a` with `x ∈ S_a`; positions of `W` enter at successor stages
(`exists_exact_stage`).

Race from `([x, y], t)`; component `false` keeps roles, component `true` is reversed.
**Quantitative race lemma** `race_wins_stage k a` (proved): component `k` at `x ∈ cpre S_a`,
component `!k` inactive or at `y ∉ S_a` (if `t = k`) / `y ∉ cpre S_a` (if `t = !k`) ⇒
`flipIf k ver` wins. In rank terms, with `x` in component `false`, `y` in `true`:

* `t = false`: Verifier wins if `ρ(x) ≤ ρ(y)` (`x ∈ W`); Falsifier wins if `ρ(y) < ρ(x)` (`y ∈ W`).
* `t = true`:  Verifier wins if `ρ(x) < ρ(y)` (`x ∈ W`); Falsifier wins if `ρ(y) ≤ ρ(x)` (`y ∈ W`).

`ψ_big` (on structures with two distinct elements), blocks `β0`, `β1` of outer variables:

    NoAcc ∨ ⋁_c ∃β0 [ Closed_c ∧ RaceF(c, root, true, β0, β0) ]
    Closed_c = ⋀_{c'} ∀β1 [ RaceF(c', c, false, β1, β0) ∨ Third_{c'} ]

`Third_{c'}`: atom — the literal is not Verifier-true; Verifier node — every successor `y'` has
`RaceF(c, d, true, β0, β1')`; Falsifier node — some successor does (`∀/∃` over a spare variable at
quantifier nodes, `β1' = update β1 x spare1`). `NoAcc`: no atom position is Verifier-true.

* Soundness (no finiteness): if `root ∈ W` then the `RaceF(c, root, true)` conjunct forces
  `x ∈ W`, `ρ(x) < ρ(root)`; `Closed_c` gives `cpre S_{ρ(x)} ⊆ S_{ρ(x)}`, so `W ⊆ S_{ρ(x)}`,
  contradiction. `NoAcc` gives `W = ∅`.
* Completeness (finite, φ false): pick `x ∈ W` of maximal rank (finitely many ranks: rank is
  invariant under agreement on `atomVars φ`, finitely many classes); then `W = S_{ρ(x)}` and every
  conjunct holds. `W = ∅` gives `NoAcc`.
* Only the lift of `010` (both players) is needed: Verifier wins `RaceF` ⇒ the race Falsifier does
  not win (via `lift .fal` + `not_mem_attr_opp`). No converse lift.

Variables: `K = nK φ φ`, `vb > atomVars φ`, outer blocks start at `B = K + 2 + 2 vb + 2` (above
`zr`, `orr`, the bits and `regList φ φ`).

One-element structures: `deltaC φ` (diagrams where `φ` fails), as in `Small.lean`.
`ψ = deltaC φ ∨ (two ∧ ψ_big)`.

## Lean pieces

1. `Games/Stages.lean` (done): stage facts, `stage_transfer`, `race_wins_stage`.
2. `SCL/Complement/Compose.lean` (done): `ref_append`, `LabelClosed`, `attr_shift`,
   `holds_conj/disj/ex/all` (+ lists).
3. `SCL/Complement/Race.lean` (done): `raceF`, stage congruence modulo `atomVars`, R1/R2.
4. `SCL/Complement/Defs.lean` (done): variable layout, `notAcc`, `third`, `closedF`, `noAcc`,
   `psiBig`, `deltaC`, `psi`, sentencehood.
5. `SCL/Complement/Main.lean` (done): soundness, completeness, `psi_correct`, `negClosedFin`,
   unconditional `determined_equivalent`.
