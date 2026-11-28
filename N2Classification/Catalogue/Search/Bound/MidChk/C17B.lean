import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `17`, root kind `B 9`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_17B : bnd_rootChkK 17 (.fac (.B 9)) = true := by decide +kernel

end N2.Catalogue.Search
