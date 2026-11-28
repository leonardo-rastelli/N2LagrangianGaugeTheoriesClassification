import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `39`, root kind `A 38`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_39A : bnd_rootChkK 39 (.fac (.A 38)) = true := by decide +kernel

end N2.Catalogue.Search
