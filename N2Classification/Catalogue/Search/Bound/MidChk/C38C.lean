import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `38`, root kind `C 19`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_38C : bnd_rootChkK 38 (.fac (.C 19)) = true := by decide +kernel

end N2.Catalogue.Search
