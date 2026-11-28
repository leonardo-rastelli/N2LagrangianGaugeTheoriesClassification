import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `41`, root kind `A 40`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_41A : bnd_rootChkK 41 (.fac (.A 40)) = true := by decide +kernel

end N2.Catalogue.Search
