import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `40`, root kind `C 20`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_40C : bnd_rootChkK 40 (.fac (.C 20)) = true := by decide +kernel

end N2.Catalogue.Search
