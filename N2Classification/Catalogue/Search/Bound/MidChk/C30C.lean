import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `30`, root kind `C 15`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_30C : bnd_rootChkK 30 (.fac (.C 15)) = true := by decide +kernel

end N2.Catalogue.Search
