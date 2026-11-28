import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `25`, root kind `A 24`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_25A : bnd_rootChkK 25 (.fac (.A 24)) = true := by decide +kernel

end N2.Catalogue.Search
