import Dissertation.SCL.Bounded.Sim
import Dissertation.SCL.Bounded.Chi
import Dissertation.SCL.Bounded.Forward
import Dissertation.SCL.Bounded.USO

/-!
# Part I of manuscript 012 (dissertation Q5)

`part1_of` (`Main.lean`) derives Part I from nine lemmas. All nine are proved:

* `finiteCuts`, `succCut`, `segmentTest` (`Cuts.lean`), `countableFormulas` (`Count.lean`);
* `cutForward` (`Forward.lean`), `cutBackward` (`Chi.lean`), `cutArith` (`Arith.lean`);
* `sclToUSO` (`USO.lean`), `codingSim` (`Pairing.lean`, `Lazy.lean`, `Sim.lean`).

So Part I holds with no hypothesis: the least `α` such that "well-order of type `< α`" is not
SCL-definable exists, is countable, is a limit above `ω`, and is also the least such `α` for `∀SO`.

Part II (the identification with `σ_lf`) uses the cited Aguilera–Pakhomov Lemma 23 and is not
formalized.

**Not yet author-audited** (see `STATUS.md` for the definitions to check).
-/

namespace Dissertation

namespace Bounded

/-- **Part I of manuscript 012**, with no hypothesis. -/
theorem part1 : Part1 :=
  part1_of finiteCuts succCut countableFormulas cutForward cutBackward cutArith sclToUSO segmentTest
    Sim.codingSim

end Bounded

end Dissertation