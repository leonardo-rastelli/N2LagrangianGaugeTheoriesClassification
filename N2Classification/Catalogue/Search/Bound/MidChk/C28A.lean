import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `28`, root kind `A 27`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_28A : bnd_rootChkK 28 (.fac (.A 27)) = true := by decide +kernel

end N2.Catalogue.Search
