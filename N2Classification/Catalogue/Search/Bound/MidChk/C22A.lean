import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `22`, root kind `A 21`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_22A : bnd_rootChkK 22 (.fac (.A 21)) = true := by decide +kernel

end N2.Catalogue.Search
