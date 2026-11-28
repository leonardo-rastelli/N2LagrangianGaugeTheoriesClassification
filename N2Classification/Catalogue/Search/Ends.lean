import N2Classification.Catalogue.Search.Branch

/-!
# The ends of the `SO(8) – USp(6)` trunk (CENSUS §3.5, C7/P5), by the verified enumerator

An end vertex of a label-`6` trunk is a label-`6` vertex whose trunk neighbour (its parent) has
label `6`; all its other neighbours have smaller labels (no plateau at the end vertex). Its state
is `so8End` (an `SO(8)` joined to the trunk `USp(6)` by the half-bifundamental: cost `12` at the
`SO(8)`) or `usp6End` (a `USp(6)` joined to the trunk `SO(8)`: cost `8`).

* `end_complete`: every end is found by `enum 16` (up to the order of children);
* `end_counts` (kernel): there are exactly `14` `SO(8)` ends and `54` `USp(6)` ends, as in the
  census (`so8Ends`, `usp6Ends` of `Catalogue/Data.lean`).
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

/-- An `SO(8)` end vertex below a trunk `USp(6)`. -/
def so8End : St := ⟨.fac (.D 4), 12, [(.V, .fac (.C 3), .F)], 6, false, false⟩
/-- A `USp(6)` end vertex below a trunk `SO(8)`. -/
def usp6End : St := ⟨.fac (.C 3), 8, [(.F, .fac (.D 4), .V)], 6, false, false⟩

theorem end_complete {st : St} (hst : st = so8End ∨ st = usp6End) {f : Nat} {t : RT}
    (h : Br f st t) : ∃ t' ∈ enum 16 st, SimF 16 t t' := by
  have : fuelB st < 16 := by rcases hst with rfl | rfl <;> decide
  exact enum_complete 16 st t (br_fuel f st t 16 h this)

set_option maxRecDepth 100000 in
/-- **The trunk ends** (kernel): `14` `SO(8)` ends and `54` `USp(6)` ends. -/
theorem end_counts : (enum 16 so8End).length = 14 ∧ (enum 16 usp6End).length = 54 := by
  decide +kernel

end Search
end Catalogue
end N2
