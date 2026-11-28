import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `27`, root kind `B 14`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_27B : bnd_rootChkK 27 (.fac (.B 14)) = true := by decide +kernel

end N2.Catalogue.Search
