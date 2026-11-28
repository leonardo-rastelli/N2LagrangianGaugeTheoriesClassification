import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `20`, root kind `A 19`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_20A : bnd_rootChkK 20 (.fac (.A 19)) = true := by decide +kernel

end N2.Catalogue.Search
