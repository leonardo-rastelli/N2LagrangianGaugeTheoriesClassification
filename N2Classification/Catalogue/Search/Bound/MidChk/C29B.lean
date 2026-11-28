import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `29`, root kind `B 15`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_29B : bnd_rootChkK 29 (.fac (.B 15)) = true := by decide +kernel

end N2.Catalogue.Search
