import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `16`, root kind `D 9`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_16D : bnd_rootChkK 16 (.fac (.D 9)) = true := by decide +kernel

end N2.Catalogue.Search
