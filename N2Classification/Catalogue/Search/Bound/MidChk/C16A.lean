import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `16`, root kind `A 15`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_16A : bnd_rootChkK 16 (.fac (.A 15)) = true := by decide +kernel

end N2.Catalogue.Search
