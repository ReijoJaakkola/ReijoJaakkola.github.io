module

public import FLTPA

@[expose] public section

/-!
# Axiom check

Not part of the library.  Build it with

```
lake env lean FLTPA/Check.lean
```

Every theorem below must report only Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).  In particular `sorryAx` must not appear:
its presence would mean something was left unproved.
-/

-- adequacy: the sentence `flt` says Fermat's Last Theorem on the standard model
#print axioms FLTPA.nat_models_flt_iff

-- exponentiation is pinned by its recursion equations in every model of `𝗜𝚺₁`
#print axioms FLTPA.pow_zero
#print axioms FLTPA.pow_succ
#print axioms FLTPA.eval_powDef
#print axioms FLTPA.pow_natCast

-- the height is functional, so `UniformHeightBound` is not a restatement of the conclusion
#print axioms FLTPA.Height.unique

-- the bridge from the note's syntactic Theorem 1.3 to the semantic form used here
#print axioms FLTPA.standard_of_provable_bound

-- unconditional: a proof either way settles Fermat's Last Theorem itself
#print axioms FLTPA.fermatLastTheorem_of_provable
#print axioms FLTPA.not_fermatLastTheorem_of_provable_not

-- the conditional main results
#print axioms FLTPA.decides_of_uniformBound
#print axioms FLTPA.decides_of_uniformBound_of_cube
#print axioms FLTPA.provable_of_uniformBound_of_cube
