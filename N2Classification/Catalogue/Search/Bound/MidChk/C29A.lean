import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `29`, root kind `A 28`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_29A : bnd_rootChkK 29 (.fac (.A 28)) = true := by decide +kernel

end N2.Catalogue.Search
