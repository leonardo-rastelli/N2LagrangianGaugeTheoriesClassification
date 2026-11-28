import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `28`, root kind `C 14`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_28C : bnd_rootChkK 28 (.fac (.C 14)) = true := by decide +kernel

end N2.Catalogue.Search
