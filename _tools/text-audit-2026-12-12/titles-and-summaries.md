## Topic titles (changed)

| Page | Before | After |
| --- | --- | --- |
| quantitative-and-lyndon-interpolation | Quantitative and Lyndon interpolation | Uniform and Lyndon interpolation for the prefix fragment |

1 changed of 22

## Topic summaries (changed)

| Page | Before | After |
| --- | --- | --- |
| beth-definability-and-relativized-interpolation | Projective Beth definability and a guard-vocabulary-sensitive interpolation theorem for the ordered fragments. | Projective Beth definability fails for the fluted and forward fragments. For the guarded prefix and guarded forward fragments, Lyndon interpolation holds even when all quantifiers must be guarded by a fixed set of relation symbols. |
| complexity-of-counterfactual-explanations-and-differences | We study both explanation problems using propositional input and output formulas and distinguish the syntax of outputs and the representation of the size budget. | Two counterfactual explanation problems for propositional formulas are \(\Sigma_2^p\)-complete, except for arbitrary inputs with CNF outputs and a size budget written in binary, where they are NExpTime-complete. |
| craig-interpolation-in-the-uniform-one-dimensional-guarded-fragment | We investigate the ordinary and compressed size of Craig interpolants, their quantifier rank, and the cost of constructing them. Unbounded arity creates a separate circuit-complexity question. | Craig interpolants for the uniform one-dimensional guarded fragment have doubly exponential size, exponential quantifier rank and, for bounded arity, exponential DAG-size, and lower bounds of the same exponential height hold. For unbounded arity, the DAG-size question is tied to open problems in circuit complexity. |
| description-complexity-beyond-graphs | The logarithmic gap in the arbitrary fixed-vocabulary description bound is closed at every maximum arity at least two. | For every relational vocabulary of maximum arity \(r\ge2\), the shortest first-order sentence defining an \(n\)-element structure has size \(\Theta(n^r/\log n)\) in the worst case and on average. This closes a logarithmic gap left in [45]. |
| description-complexity-of-weighted-unary-structures | The leading term depends on the second-largest unary type multiplicity. A pointwise estimate yields a uniform expectation bound for weighted random structures. | The shortest first-order sentence defining a unary structure among structures of the same size has size \(3m\) up to lower-order terms, where \(m\) is the second-largest number of elements sharing a complete unary type. This gives the expected description size of random structures with weighted types. |
| determined-representations-over-finite-structures | We use a variant of interleaved reachability games to construct an equivalent SCL sentence whose evaluation games are determined. The source framework is static computation logic [39]. | On finite structures, every sentence of static computation logic (SCL) [38] is equivalent to one whose evaluation games are determined. The construction interleaves reachability games. |
| equational-axiomatization-of-general-relation-algebra | All valid identities of general relation algebra, a many-sorted algebra, can be derived from a uniform finite system of arity-indexed equation schemes. | General relation algebra is many-sorted, with one sort for each arity. All of its valid identities follow from finitely many arity-indexed equation schemes. |
| existentially-looping-two-variable-static-computation-logic | Rank-minimizing representatives give an exponential finite-model property and a tight complexity classification. | Satisfiability for the existentially looping two-variable fragment of static computation logic is NExpTime-complete. Choosing rank-minimizing representatives gives models of exponential size. |
| exponential-finite-models-for-the-uniform-guarded-fragment | Uniformity of relational atoms makes it possible to assemble finite witnesses by controlling their exact supports. This yields a singly exponential finite-model bound for the uniform guarded fragment. | Every satisfiable sentence of the uniform guarded fragment has a finite model of exponential size. The construction assembles finite witnesses by controlling the exact supports of relational atoms, which uniformity makes possible. |
| graph-description-complexity | The graph-description problem arises in the context of [46]. The near-optimal formula-size bound for all graphs follows from encoding the classical Lupanov rectangle decomposition in first-order syntax [4]. Its counting converse motivates the problem of deterministic hard graphs. | How long must a first-order sentence be to define a given graph up to isomorphism, in the sense of [45]? Encoding Lupanov’s rectangle decomposition [4] gives \(O(n^2/\log n)\) for every \(n\)-vertex graph, and almost all graphs need that much. Constructing such graphs explicitly would give strong Boolean circuit lower bounds. |
| homomorphisms-and-existential-definability | Positive existential preservation for two guarded fragments, and transfer of a fluted counterexample to the unguarded forward fragment. | Homomorphism preservation for the guarded prefix and guarded forward fragments, also over finite structures, and for the unguarded prefix fragment. For the unguarded forward fragment, Ding’s results on the fluted fragment transfer: homomorphism preservation holds, also over finite structures, and the Łoś–Tarski theorem fails. |
| interpolant-existence-with-a-unary-interface | A decidable restricted case of interpolant existence for the fluted and forward fragments. | For the equality-free fluted and forward fragments, which lack Craig interpolation, deciding whether two sentences have an interpolant is Tower-complete when their shared vocabulary is unary. |
| lyndon-interpolation-in-guarded-ordered-logic | A polarity-sensitive amalgamation theorem for the guarded prefix and guarded forward fragments. | Lyndon interpolation for the guarded prefix and guarded forward fragments: an interpolant exists that uses each shared predicate only with a sign it has in both sentences. The proof is a polarity-sensitive amalgamation. |
| minimum-equivalent-first-order-sentences | A complexity transfer theorem for general explainability in several first-order fragments. | Deciding whether a sentence has an equivalent sentence of at most a given size: the complexity for first-order logic and several of its fragments, obtained by transferring the complexity of satisfiability. |
| model-checking-for-ordered-logics | Adapted from the revised model-checking section of Bartosz Bednarczyk and Reijo Jaakkola; the attribution is retained. The analysis distinguishes matrix and list encodings. | The combined complexity of model checking for the prefix, suffix and infix ordered logics and their guarded versions, with structures given either as full truth tables or as lists of tuples. Adapted from the revised model-checking section by Bartosz Bednarczyk and Reijo Jaakkola. |
| preservation-in-guarded-ordered-logic | A substructure preservation theorem for the guarded prefix and guarded forward fragments, with attribution of subsequent results. | The Łoś–Tarski theorem for the guarded prefix and guarded forward fragments: a sentence is preserved under substructures if and only if it is equivalent to a universal sentence of the same fragment. Related preservation results were obtained independently by Yin. |
| quantitative-and-lyndon-interpolation | An explicit construction of uniform and polarity-sensitive interpolants for the equality-free prefix fragment, with an ordinary formula-size bound. | Uniform interpolants and Lyndon interpolants of exponential formula size for the equality-free prefix fragment of ordered first-order logic, by an explicit construction. |
| relation-algebra-without-cyclic-permutation | Removing a single operation from the full algebra changes both expressivity and the complexity of satisfiability. The argument establishes an exponential finite-model bound and a matching complexity lower bound. | Without cyclic permutation, satisfiability in general relation algebra is NExpTime-complete. Every satisfiable term has a model of exponential size, and hardness holds already without equality and swap. |
| satisfiability-of-polyadic-boolean-modal-logics | Permutations, complementation, equality and tuple counting are considered separately, so that fixed signatures and inputs with unbounded arities are not conflated. | Satisfiability of polyadic Boolean modal logic is ExpTime-complete when accessibility relations may be permuted and complemented, even with unbounded arities, and stays in ExpTime with equality and intersection over bounded signatures. It is NExpTime-complete with intersection when the arity is part of the input, and when successor tuples are counted. |
| satisfiability-of-the-ordered-algebraic-fragment | We establish a fourfold exponential complexity classification for unrestricted satisfiability, using arithmetic lower-bound gadgets and a quantitative realization theorem for profiles. The finite satisfiability problem is treated separately. | Satisfiability for the fragment \(\mathrm{GRA}(s,E,\neg,C,\cap,\exists)\) of general relation algebra is \(4\)-NExpTime-complete, and finite satisfiability is undecidable. The lower bound uses arithmetic gadgets, the upper bound a quantitative extension lemma for profiles. |
| sparse-relational-evaluation-and-counting | Polynomial evaluation without enumerating the ambient Cartesian power; an extension from ordinary polyadic multimodalities to binary-threshold counting. | Model checking in polynomial time on structures given as lists of tuples, without enumerating all tuples of the domain: for terms of general relation algebra without Cartesian product, and for polyadic modal logic with counting modalities whose thresholds are written in binary. |
| the-first-separating-ordinal-for-scl | An exact characterization in terms of parameter-free existential second-order reflection over the constructible hierarchy. | The least countable ordinal \(\alpha\) for which static computation logic (SCL) with Verifier’s winning rank bounded by \(\alpha\) is not expressible in unbounded SCL is the least lightface \(\Sigma^1_1\)-reflecting ordinal, defined by parameter-free existential second-order reflection over the constructible hierarchy. |

22 changed of 22

## Result titles (changed)

| Entry | Before | After |
| --- | --- | --- |
| r-rot-thm | Satisfiability is NExpTime-complete | Satisfiability without cyclic permutation is NExpTime-complete |
| r-mod-th-sign | Eliminating negation | Eliminating relation complement |
| r-mod-th-arity | Arity as part of the input | Intersection with arity in the input is NExpTime-complete |
| r-mod-th-count | Graded diamonds | Graded diamonds make satisfiability NExpTime-complete |
| r-new-lyndon | Lyndon interpolation, prefix fragment | Lyndon interpolation for the prefix fragment |
| r-res-guardlyndon | Lyndon interpolation, guarded ordered logic | Lyndon interpolation in guarded ordered logic |
| r-res-positivity | Positivity | Monotone sentences have positive equivalents |
| r-res-hompres | Homomorphism preservation | Homomorphism preservation in guarded ordered logic |
| r-loop-thm-main | Satisfiability is NExpTime-complete | Satisfiability of existentially looping \(\mathrm{SCL}^2\) is NExpTime-complete |
| r-exp-thm-main | Complexity classification | Complexity of counterfactual explanations |
| r-una-thm-weighted | Weighted type law | Expected description complexity of random unary structures |
| r-una-thm-det | Type multiplicities | The second-largest type multiplicity determines description complexity |
| r-new-polycomp | Description complexity \(\Theta(n^r/\log n)\) | Description complexity is \(\Theta(n^r/\log n)\) |

13 changed of 51

## Entries removed / added

removed: r-mc-thm-mc-list.html
added: none

Result statements changed: 44 of 51

## Section headings (changed)

- exponential-finite-models-for-the-uniform-guarded-fragment: 2 Finite centred templates -> 2 Finite centered templates
- homomorphisms-and-existential-definability: 5 Status of the original preservation question -> 5 Status of the Łoś–Tarski question
- interpolant-existence-with-a-unary-interface: 1 Complexity of the unary-interface interpolation problem -> 1 Complexity of the unary-interface interpolant-existence problem
- minimum-equivalent-first-order-sentences: 2 A small-domain consequence for prefix logic -> 2 A small-domain consequence for the prefix fragment

Pages with changed captions: 12

