import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `23`, root kind `B 12`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_23B : bnd_rootChkK 23 (.fac (.B 12)) = true := by decide +kernel

end N2.Catalogue.Search
