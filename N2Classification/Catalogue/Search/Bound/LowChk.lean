import N2Classification.Catalogue.Search.Bound.Defs
import N2Classification.Catalogue.Search.Chk14

/-! Kernel check of the entry states below generic parents of label `11 … 40` (75 parents). -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_low_chk : bnd_par.all bnd_chkP = true := by decide +kernel

end N2.Catalogue.Search
