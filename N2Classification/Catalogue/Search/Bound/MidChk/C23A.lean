import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `23`, root kind `A 22`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_23A : bnd_rootChkK 23 (.fac (.A 22)) = true := by decide +kernel

end N2.Catalogue.Search
