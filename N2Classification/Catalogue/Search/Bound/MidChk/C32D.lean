import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `32`, root kind `D 17`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_32D : bnd_rootChkK 32 (.fac (.D 17)) = true := by decide +kernel

end N2.Catalogue.Search
