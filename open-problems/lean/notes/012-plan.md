# Plan: 012 / Q5 (least ordinal α with αSCL ⊄ SCL) and Theorem 4.21 (SCL ≡ LFP₁)

Source: `open-problems/preprints/SCL-Separating-Ordinal-December-14-2026/build/body.tex`
(website repo), dissertation pp. 85–88 (§4.1.1, Proposition 4.3), pp. 95–101 (Lemma 4.16,
Theorem 4.17, Theorem 4.21), slides `BoundednessInSCL.pdf` 13–14 and 29.

## Target: Part I only (no cited results)

Write `B_α` for "well-order of order type `< α`", `δ_SCL` / `δ_USO` for the least `α` such that
`B_α` is not definable on well-orders by an SCL sentence / a ∀SO (USO) sentence.

**Theorem (Part I).** The least `α` with `αSCL ≰ SCL` is `δ_SCL = δ_USO`; it is countable,
`> ω` and a limit.

* `δ_SCL ≤ δ_USO`: SCL ≤ ∀SO (dissertation Theorem 4.17; survival-region certificates).
* `δ_USO ≤ δ_SCL`: if `¬Φ` (Φ ESO) defined `B_δ` for `δ = δ_SCL`, then "every initial segment
  satisfies `C⁻ ∨ G_Φ`" would define `B_δ` in SCL (manuscript's `ord:reflectlower` argument with
  `ord:uso`, `ord:coding`; `C` holds on `δ` by `ord:arithmetic`).
* least separating ordinal `= δ_SCL`: `ord:cut`.

**Not formalized (author's decision 2026-12-20): Part II**, the manuscript's identification
`δ_USO = σ_lf` (least lightface Σ¹₁-reflecting ordinal). It needs the constructible hierarchy
and Aguilera–Pakhomov Lemma 23 (JLMS 107(3), 2023; arXiv:2109.11652 §6, p. 19, checked
verbatim 2026-12-18). STATUS.md must say that the manuscript's σ_lf statement depends on that
lemma and is not formalized, and that the formalized Part I uses no cited result.

## Definitions to audit

* `Arena.RankLT i v α` (`Games/StrategyRank.lean`, **done**): some winning positional strategy
  has a play tree (root `[v]`, leaves rank 0) of rank `< α`; `rankLT_iff_mem_stage`.
* `HoldsLT α I φ s` (αSCL truth, slides 13–14, 29).
* `BoundedLE α` (αSCL ≤ SCL): for every *finite* vocabulary (dissertation convention) and SCL
  formula `φ` there is `ψ` over the same vocabulary with `HoldsLT α I φ s ↔ Holds I ψ s` for all
  `A : Type`, `I`, `s`.
* `CutDefSCL α`, `CutDefUSO α` (sentences over `{<}`, all nonempty well-orders of every size),
  `δSCL`, `δUSO` (`sInf` of the failures).
* ESO / ∀SO sentences: finitely many relation variables + a first-order (claim-free, label-free)
  sentence over the extended vocabulary; full semantics.
* LFP₁ (`LFP1/Defs.lean`): first-order formulas and `[LFP_{X,x̄} φ](ū)` (φ first-order over
  `τ ∪ {X}`, positive in `X`, parameters allowed), closed under `∧ ∨ ∃ ∀`; least fixed point =
  intersection of pre-fixed points. Sizes count tuple lengths.

## Theorem 4.21, both directions, polynomial for each fixed finite vocabulary

* `PF`: positive formulas with nested fixed points and relation variables (Tarski semantics with
  a relation environment) — the workhorse for 012. `LFP₁ ↪ PF` (NNF of bodies).
* `PF ≤ SCL` (hence `LFP₁ ≤ SCL`): rename (`PF.clean`, Tarski level: binders distinct and fresh,
  arguments of `X(ȳ)` disjoint from `x̄`), then `[LFP_{X,x̄} φ](ū) ↦ ∃x̄(x̄ = ū ∧ X φ*)`,
  `X(ȳ) ↦ ∃x̄(x̄ = ȳ ∧ C_X)`, labels named by relation variables. Correctness by induction at an
  arbitrary path of the ambient sentence: completeness by pre-fixed points, soundness by stages;
  fresh-variable invariance via the `Agree` bisimulation (positions and stages). Linear size up
  to arities.
* `SCL ≤ LFP₁`: the dissertation's polynomial version — positions coded with two distinct
  elements `z ≠ o` (one-hot control bits, as in 010) and the variables of `φ` (as a list, not
  `0..max`); one LFP whose body is the disjunction of the axioms; `lfp = attractor` by two
  pre-fixed-point arguments. One-element structures: there every LFP₁ formula is first-order
  (an LFP atom equals its body with `X = ∅`), so use the dissertation's `Θ`: the disjunction of
  the diagrams of the one-element models of `φ` over the whole (finite) vocabulary — `2^|τ|`
  disjuncts, a constant for fixed `τ`. **No `syms φ` version (exponential in `|φ|`).**
* Size theorem: `size (tr φ) ≤ c_τ + p(size φ)` with an explicit polynomial `p` and `c_τ`
  depending only on `τ`; and linear-in-size (times max arity) for `LFP₁ → SCL`.

## 012 Part I, lemma by lemma

1. Rank recurrence (Prop. 4.3) and rank realization.
2. `ord:compare`: `L`, `S` as a simultaneous positive system → nested PF (Bekić, proved once).
3. Comparison arenas: root rank = order type; positive comparisons of interpreted well-orders.
4. `ord:interpret`: PF definitions of domain, equality, relations and complements; SCL →
   LFP₁ ⊆ PF, relativize (E-invariance by pre-fixed points), PF → SCL; nonempty domains.
5. `δ_SCL` exists (countably many sentences), `δ_SCL > ω`, limit.
6. `ord:cut` (⇒: rank quotient; ⇐: descending-chain sentence `χ`, `β ≤ r_χ(β) ≤ k·β + d`).
7. `ord:arithmetic`: definable cuts closed under `+`, `·`; `δ_SCL` closed.
8. `ord:coding`: pairing `p`, `m < p ≤ (m+1)³ + 1`, injective; `C` both polarities; lists.
9. `ord:uso`: `G_Φ` on countably infinite well-orders with `C`.
10. SCL ≤ ∀SO (Theorem 4.17, sentences; certificates as relations, one per control state).
11. `δ_SCL = δ_USO`; main theorem.

## Order of work

`Games/StrategyRank.lean` (done) → `LFP1/Defs.lean` (done) → PF, `PF ≤ SCL` (done) →
`SCL ≤ LFP₁` + sizes (done) → Theorem 4.21 (done 2026-12-20: `scl_equiv_lfp1`, quadratic and
linear bounds) → `SCL/Bounded/Defs.lean` + assembly `part1_of` from nine named lemmas (done
2026-12-21, commit 8bf23c6) → items 1–11. Commit at milestones (local only; never push without
asking).

### Milestone A (2026-12-21): discharge six of the nine lemmas

Proof devices chosen (all inside PF, then `toSCL`; no Bekić needed):

* **Templates are `lfp`-headed.** A PF definition used inside a translation is a function
  `args ↦ .lfp Z xs B args`. Its arguments are evaluated outside the binder, so instantiating
  at any variable list needs no renaming and no capture analysis. A non-recursive definition
  is a degenerate `lfp` whose body does not mention `Z` (`lfpF` of a constant operator).
* **Interpretation engine** (`PF/Interp.lean`, Lemma `ord:interpret`): `k`-dimensional, with
  parameters, domain/equality/relations given by templates for both polarities; variable `v`
  becomes the block `off + k·v + i`; `∃` is relativized by `D⁺`, `∀` by `D⁻`, `lfp` bodies are
  conjoined with `D⁺` of the bound tuple. Semantics: `Sat_A ψ* ↔ Sat_B ψ` for a surjection
  `π : D → B` respecting the templates; the `lfp` case is two pre-fixed-point arguments plus
  `sat_mono` (pullback of `lfp_B` = `lfp_A`).
* **Stage comparison, abstractly** (`Games/Compare.lean`): on any arena,
  `Ŝ(u,v) := u ∈ W ∧ v ∉ stage(rank u)` is the least fixed point of
  `Φ(T)(u,v) := u ∈ W ∧ v ∈ dcpre {v' | u ∈ cpre {u' | T(u',v')}}`, where `dcpre` is the
  opponent's one-step predecessor. `L(u,v) := u ∈ cpre {u' | Ŝ(u',v)}`. Uses `stage_succ`.
* **`dcpre` for the SCL arena by polarity flip**: `c ∈ dcpre Z ↔ flip c ∈ cpre (flip Z)`, so
  the dual step is FromSCL's `step` at the flipped node with `X` precomposed with the tag swap.
* `FiniteCuts`: `B_n` from `B_0 = ⊥` by `SuccCut`; `B_ω` by the first-order sentence "there
  is a greatest element and every non-least element has an immediate predecessor".
* `CutBackward`: `χ` of the manuscript; the visit at index `γ` has rank `f(γ)` with
  `γ ≤ f(γ) ≤ 6·γ + 4` (six moves per round), so `β ≤ r_χ(β) ≤ 6·β + 5`.

Files, in order: `SCL/Bounded/Count.lean` (`CountableFormulas`) → `PF/Interp.lean` →
`SCL/Bounded/Cuts.lean` (`SegmentTest`, `SuccCut`, `FiniteCuts`) → `SCL/Bounded/Chi.lean`
(`CutBackward`) → `Games/Compare.lean` + `SCL/Bounded/Compare.lean` + `SCL/Bounded/Forward.lean`
(`CutForward`). Milestone B: `CutArith`, `SCLtoUSO`, `CodingSim`.

**Milestone A done (2026-12-21).** As built, `CutForward` differs from the sketch above in two ways:

* `S` is defined by rank, `u ∈ W ∧ (v ∉ W ∨ rk u < rk v)` with `rk` the least stage index, and
  not by stages. Leastness is `Arena.slt_least`, by well-founded induction on `rk u`.
* `cpre_F` is not obtained by a polarity flip. It is the body of Theorem 4.21 in negation normal
  form at polarity `false`, with complemented relation atoms (`sat_nnfN`, from
  `Arena.mem_cpre_fal_iff`). The variables `≥ base φ` (tags and the outer tuple) stay frozen
  through the inner quantifiers (`QBelow`, `sat_nnf_frz`).

**Milestone B, first two lemmas (2026-12-21).** `SCLtoUSO` (`SCL/Bounded/USO.lean`) and `CutArith`
(`SCL/Bounded/OrdCmp.lean`, `SCL/Bounded/Arith.lean`) are proved. Differences from the list above:

* Item 10 is not Theorem 4.17 itself. Theorem 4.17 (p. 97) is about the `k`-variable fragments.
  Part I needs only the containment `SCL ≤ ∀SO` (Corollary 4.20, p. 99). It is proved by the route
  that the dissertation mentions after Corollary 4.20: Theorem 4.21, and least fixed points in
  `∀SO`. No certificates are used.
* Items 2–3, for two orders: interpreted well-orders are compared by the back-and-forth fixed
  point (`lfpF_iso`), not by `ord:compare` on comparison arenas.
* `CutArith` uses one one-dimensional template (`subT`) for segments, tails, the intervals `I`,
  `J` and the whole order, and a two-dimensional template (`prodT`) for `I × J`.

Remaining: `CodingSim` (items 8–9), then `Part1` without hypotheses. **Done on 2026-12-21** (see Milestone C).

### Milestone C: `CodingSim` (design, 2026-12-21)

`C ξ` := for every well-order `(B, <)` of type `ξ`: `ξ` is a successor limit and
`type(maxlex B) ≤ ξ`. Here `maxlex` orders pairs by the larger coordinate, then
lexicographically. It is the preimage of the lexicographic order on `Ordinal³` under
`a ↦ (max(typein a₁, typein a₂), typein a₁, typein a₂)`, so invariance under isomorphism is free.

* (a) `¬C`: "a greatest element exists" (first-order) ∨ `ltF(host, maxlexT)`, where `maxlexT` is a
  two-dimensional parameter-free template. The `maxlex` order is first-order:
  `below(a,b) ∨ (¬below(b,a) ∧ lex(a,b))`, with `below(a,b) := (a₁<b₁ ∨ a₁<b₂) ∧ (a₂<b₁ ∨ a₂<b₂)`.
  The invariance direction is needed once.
* (b) A successor limit is `≥ ω`.
* (c) The cubic bound: `typein_maxlex(a) ≤ c²·μ + c·x + y < c³` with `c = m + 1`, where `m` is
  the rank of the larger coordinate. The map is strictly monotone on pairs with max `≤ m`, so
  `typein ≤ f` by well-founded induction.
* (d) Pairing `pr x y` := the element of rank `typein_maxlex(x,y) + 1`. It is total by `C`
  (limit), injective, never least. Only its POSITIVE graph is needed:
  `∃u (u<z ∧ ∀w(¬u<w ∨ ¬w<z) ∧ isoF(host, maxlexT, off 0)[u,x,y])`.
  Lists: `consN rec h = pr c₁ (… (pr c_N h))`, empty list `⊥`. `ConfF(H, key, val)` is an lfp
  over the list code: `∃ cells, h' (h = consN(cells, h') ∧ ((key match ∧ last ≠ val) ∨ Y(h')))`.
  Game (lazy evaluation of `θ`, in NNF as a PF formula): one lfp `W(H)` over the history code.
  Its body `tr θ` is compositional. Literals: `lit ∨ W(H_d)`. `∨`, `∃`: Verifier.
  `∧`, `∀` at path `π`: `∀ value (ConfF(H_d, key(π), value) ∨ ∃H_{d+1} (Cons(H_{d+1},
  key(π)++[value], H_d) ∧ continue))`. An X-literal records the answer `¬pos` and then restarts:
  `ConfF(H_d, keyX, ¬pos) ∨ ∃H' (Cons(H', keyX++[¬pos], H_d) ∧ W(H'))`.
  `key(π) = tag(π) ++ regs`. The tag is one-hot over depth and X-slots, plus the path bits, all
  written with `z ≠ o`.
  Abstract correctness, by induction on `θ` with `RoundWin`:
  - Ψ false: take the canonical Falsifier choices (a function of the key) and an invariant
    `Inv(H)`; then `Inv(H) → H ∉ lfp`.
  - Ψ true: if `[] ∉ lfp`, the fixed point gives a trap. Run rounds `k = 0, 1, …` with Verifier
    following `e_k`, an enumeration of `List (A ⊕ Bool)` (`A` countable). Then `P` and `σ_F`
    from the union of the histories, a winning `θ`-play against `σ_F` with choices `e*`, and
    `e* = e_k` give a contradiction in round `k`. Use a deterministic `replay` and a per-round
    lemma by induction on `θ`.
  Files: `SCL/Bounded/Pairing.lean` → `Lists.lean` → `Lazy.lean` (abstract) → `Sim.lean`.

**Done (2026-12-21).** `Pairing.lean` (parts (a)–(c), `pr`, `PrF`), `Lazy.lean` (the game, `lazy_iff`)
and `Sim.lean` (codes, `roundF`, `lfp_transfer`, `sat_simF`, `codingSim`); `Part1.lean` proves `part1`
with no hypothesis. Deviations from the design above: `C` is "a limit, and `type ml ≤ ξ`" for all
`B` of type `ξ` (no NNF pass; polarity is carried); one generic record step `recF` serves every
Falsifier choice and every `X`-literal, so `Lists.lean` was folded into `Sim.lean`; the keys are
`z :: path bits ++ registers` and `o :: one-hot(i) ++ arguments`.