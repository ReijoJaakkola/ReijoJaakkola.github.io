import Mathlib.Data.Fin.Basic

/-!
# Relational vocabularies and structures

The dissertation works with relational vocabularies throughout (cf. the footnote on p. 94). A
structure is a domain together with an interpretation of every relation symbol. Domains are
types; non-emptiness is assumed explicitly where a result needs it.

**Not yet author-audited.**
-/

universe u

namespace Dissertation

/-- A relational vocabulary: relation symbols with arities. -/
structure Vocab : Type 1 where
  /-- The relation symbols. -/
  Sym : Type
  /-- The arity of each symbol. -/
  arity : Sym → ℕ

/-- An interpretation of the vocabulary `τ` on the domain `A`. -/
abbrev Vocab.Interp (τ : Vocab) (A : Type u) : Type u :=
  ∀ R : τ.Sym, (Fin (τ.arity R) → A) → Prop

end Dissertation
