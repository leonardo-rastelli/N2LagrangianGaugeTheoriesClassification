import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `21`, root kind `A 20`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_21A : bnd_rootChkK 21 (.fac (.A 20)) = true := by decide +kernel

end N2.Catalogue.Search
