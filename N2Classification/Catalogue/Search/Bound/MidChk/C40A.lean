import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `40`, root kind `A 39`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_40A : bnd_rootChkK 40 (.fac (.A 39)) = true := by decide +kernel

end N2.Catalogue.Search
