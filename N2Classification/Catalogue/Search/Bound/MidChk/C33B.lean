import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `33`, root kind `B 17`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_33B : bnd_rootChkK 33 (.fac (.B 17)) = true := by decide +kernel

end N2.Catalogue.Search
