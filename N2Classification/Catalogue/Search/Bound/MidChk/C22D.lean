import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `22`, root kind `D 12`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_22D : bnd_rootChkK 22 (.fac (.D 12)) = true := by decide +kernel

end N2.Catalogue.Search
