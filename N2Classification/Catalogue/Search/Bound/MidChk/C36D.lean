import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `36`, root kind `D 19`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_36D : bnd_rootChkK 36 (.fac (.D 19)) = true := by decide +kernel

end N2.Catalogue.Search
