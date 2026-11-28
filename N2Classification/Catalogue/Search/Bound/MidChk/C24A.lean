import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `24`, root kind `A 23`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_24A : bnd_rootChkK 24 (.fac (.A 23)) = true := by decide +kernel

end N2.Catalogue.Search
