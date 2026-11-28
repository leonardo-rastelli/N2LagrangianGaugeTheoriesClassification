import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `40`, root kind `D 21`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_40D : bnd_rootChkK 40 (.fac (.D 21)) = true := by decide +kernel

end N2.Catalogue.Search
