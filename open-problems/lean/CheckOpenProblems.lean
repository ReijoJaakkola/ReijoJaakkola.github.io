import OpenProblems

/-! Axiom check for the `OpenProblems` library: every main result should depend only on
`propext`, `Classical.choice` and `Quot.sound`. Run with `lake env lean CheckOpenProblems.lean`. -/

#print axioms OpenProblems.NoCyclic.red_sat
#print axioms OpenProblems.NoCyclic.red_finSat
#print axioms OpenProblems.NoCyclic.red_size
#print axioms OpenProblems.NoCyclic.red_uses
#print axioms OpenProblems.Monadic.toCNF_sat
#print axioms OpenProblems.Monadic.toCNF_finSat
#print axioms OpenProblems.GRA.Term.holds_map_equiv
#print axioms OpenProblems.GRA.hasModelOfSize_of_fintype
#print axioms OpenProblems.GRA.Sim.swap
#print axioms OpenProblems.GRA.Sim.dup
#print axioms OpenProblems.Ord.core
#print axioms OpenProblems.Ord.transfer
#print axioms OpenProblems.Ord.thesis_6_13
#print axioms OpenProblems.Ord.SameType.swap
#print axioms OpenProblems.Ord.SameType.dup
#print axioms OpenProblems.Ord.lemma_6_9_literal_false
#print axioms OpenProblems.Ord.lemma_6_11
#print axioms OpenProblems.Ord.lemma_6_11_needs_nullary
#print axioms OpenProblems.AlgFinite.bijections
#print axioms OpenProblems.AlgFinite.bijections_finite
#print axioms OpenProblems.AlgFinite.red_correct
#print axioms OpenProblems.AlgFinite.red_finSat
#print axioms OpenProblems.AlgFinite.red_uses
#print axioms OpenProblems.AlgFinite.red_arity
#print axioms OpenProblems.AlgFinite.red_symsIn_arity_le
#print axioms OpenProblems.AlgFinite.red_size
