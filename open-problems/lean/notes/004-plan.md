# Plan: Q1 / manuscript 004 (UGF exponential model property) + the normal form (dissertation Lemma 2.27)

Sources:
- FoSSaCS: Jaakkola, "Uniform Guarded Fragments", arXiv 2110.03821 **v2**. Local text: scratchpad `fossacs.txt`. Definitions: §2.3 (GF), Def 2 (relative X-atom), Def 3 (uniform), Def 8 + Remark 3 (normal form), Lemma 6 (normal form lemma).
- Dissertation Ch. 2: Defs 2.4–2.6, Def 2.25, Remark 2.26, Lemma 2.27 (p. 53–54), polyadic-body step (p. 55).
- 004 cites "the uniform guarded fragment, as defined in [Jaakkola22]", so the FoSSaCS definitions are the formal target.

## Definitions (FoSSaCS, formalized literally)
- Vocabularies: FoSSaCS §2.1 has no constants, no functions, and no nullary relations. This becomes a hypothesis `∀ R, 0 < τ.arity R`.
- `Fml`: `rel R xs | eq x y | neg | conj | ex (ys : Finset V) φ`.
- GF: atoms; ¬, ∧; `ex ys (conj α ψ)` with `α` atomic, `Free ψ ⊆ Free α`, `ys ⊆ Free α` (reading "α(x̄)" as `Free α = x̄`).
- Subformulas: standard. For `ex ys (conj α ψ)` this gives FoSSaCS's Sf, since `conj α ψ` is a subformula.
- Relative X-atom (Def 2): in GF and (1) sentence, (2) one free variable, in X, (3) `x = y` with x, y ∈ X, (4) X-atom (rel with variable set X), or (5) `ex z (conj α ψ)` with free variables exactly X.
- Uniform (Def 3): every subformula ψ is a Boolean combination (inductive, by ¬/∧) of relative Free(ψ)-atoms.

## Normal form (dissertation Lemma 2.27), strengthened
The proof uses a direct translation parametrized by guesses `g` (bits for sentence ∃-occurrences), not the iterative procedure. Runs are the `g` with top-level Boolean value true.
- Non-sentence ∃-occurrence θ_p = ∃ȳ(α∧ψ): fresh `R_p` of arity |Free θ_p|.
  - Existential requirement: `∀x̄(R_p(x̄) → ∃ȳ(α ∧ flat ψ))`.
  - Universal requirement: `∀x̄(κ → (¬R_p(x̄) → ∀ȳ(α → ¬flat ψ)))`. If |Free θ_p| ≥ 2, κ is the enclosing guard; uniformity forces its free variables to equal Free θ_p. If |Free θ_p| = 1, κ is `x = x` (the dissertation's variant, p. 54).
- Sentence occurrence, guess true: `∃z λ_p(z)` and `∀y1(λ_p(y1) → ∃(ȳ∖y1)(α ∧ flat ψ))`.
- Sentence occurrence, guess false: `∀y1(y1=y1 → (y1=y1 → ∀(ȳ∖y1)(α → ¬flat ψ)))`.
- `flat` replaces ∃-leaves by `R_p(x̄)`, or by `u = u` / `¬u = u` for sentences. Here u is a *local* default variable: some free variable of the nearest Boolean ancestor that has one.
- Extra properties proved, which 004 needs:
  - Free α_i = x̄ and Free β_i = x̄ ∪ ȳ;
  - Free κ_j = x̄ and Free γ_j = x̄ ∪ ȳ;
  - x̄ non-empty, x̄ ∩ ȳ = ∅.
- **Located issue.** FoSSaCS Lemma 6's procedure uses the enclosing guard α′ also when θ has one free variable. Then Free κ_j ⊄ Free γ_j is possible, and 004's proof of the universal requirements (S ⊆ T) fails in that case. The dissertation's `x = x` variant avoids this. Def 8 itself does not guarantee the property.

## 004 model construction
- Fix A ⊨ φ' (the expansion). P = realized one-types, where a one-type is the set of symbols of φ' true on the diagonal.
- Template for π: nodes are duplicate-free lists of A-elements, starting `[c_π]`. A child is `U ++ new` for each instance (i, μ), where μ maps the outer variables onto the positions of U with exact image, the guard α_i holds in A, and the witness supplies new elements. Vertices are the non-empty prefixes of nodes, h(v) is the last element of v, and supports are the vertex sets of nodes.
- Number the noncentral vertices of all templates 1..L. Set `d_i = 2(L+1)²i + i²` and `M = 2d_L + 1`. The domain is B = P × ZMod M, and the block (π, a) maps v ↦ (type(h v), a + d_pos(v)).
- Tables: on a diagonal tuple, the one-type; on a support of size ≥ 2, copied from A if the support is the image of a node support of some block, false otherwise.
- Verify the T, E and U conjuncts as in the manuscript. The key lemmas are block injectivity, the one-point intersection of blocks (unique directed differences mod M), and transfer of uniform qf formulas by exact support.
- Size: |B| = |P|·M ≤ 2^{poly(|φ|)}, with an explicit polynomial.
