import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `30`, root kind `A 29`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_30A : bnd_rootChkK 30 (.fac (.A 29)) = true := by decide +kernel

end N2.Catalogue.Search
