import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `35`, root kind `A 34`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_35A : bnd_rootChkK 35 (.fac (.A 34)) = true := by decide +kernel

end N2.Catalogue.Search
