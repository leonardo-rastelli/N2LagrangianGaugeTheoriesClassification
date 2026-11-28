import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `33`, root kind `A 32`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_33A : bnd_rootChkK 33 (.fac (.A 32)) = true := by decide +kernel

end N2.Catalogue.Search
