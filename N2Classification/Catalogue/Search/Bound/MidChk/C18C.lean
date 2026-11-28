import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `18`, root kind `C 9`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_18C : bnd_rootChkK 18 (.fac (.C 9)) = true := by decide +kernel

end N2.Catalogue.Search
