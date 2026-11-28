import Targets.HiggslessUpper
import N2Classification.Higgsless.Su2.Walk

/-!
# `HL_SU2_cover` (`su2_`): proved

Every flavor-free content of the `SU(2)` world (`A₁` class S of a closed surface, every degeneration
frame) has a certified Higgs-branch witness (`s2_hasWitness`, `Higgsless/Su2/*.lean`):
* hyper types `½(2)`, `½(2,2,2)`, `½(2,3)` (`su2_hyper_types`) and node types (`Su2Ctx.node`: two
  trifundamental legs; one leg and a handle `½(2,3) ⊕ ½(2)`; the triplet end of a handle);
* the GHZ configuration `λ(u⊗u⊗u + u'⊗u'⊗u')` on every trifundamental, with signs `+1` / `−1` at
  the first / second leg of each factor, and a fixed handle configuration (`s2Q`), placed through
  `QModel4` (`SO(4) = SU(2)×SU(2)`, branch `ub-so4`); F-flat (`s2_nodeFlat`);
* the walk `tr((J QᵀQ)²)` (Cayley hyperdeterminant) on one trifundamental is non-zero (`s2_walk`).
No hypothesis remains.
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue HU

theorem su2_cover : HL_SU2_cover := by
  intro fs c _ _ hpos _ _ hff _ hS
  exact Or.inr (s2_hasWitness hS hff hpos)

end Higgsless
end N2
