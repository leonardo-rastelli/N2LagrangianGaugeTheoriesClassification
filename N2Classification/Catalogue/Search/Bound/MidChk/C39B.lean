import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `39`, root kind `B 20`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_39B : bnd_rootChkK 39 (.fac (.B 20)) = true := by decide +kernel

end N2.Catalogue.Search
