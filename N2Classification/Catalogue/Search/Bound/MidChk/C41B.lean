import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `41`, root kind `B 21`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_41B : bnd_rootChkK 41 (.fac (.B 21)) = true := by decide +kernel

end N2.Catalogue.Search
