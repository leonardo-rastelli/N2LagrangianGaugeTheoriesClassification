import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `15`, root kind `A 14`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_15A : bnd_rootChkK 15 (.fac (.A 14)) = true := by decide +kernel

end N2.Catalogue.Search
