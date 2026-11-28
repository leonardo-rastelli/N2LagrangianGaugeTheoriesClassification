import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `42`, root kind `A 41`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_42A : bnd_rootChkK 42 (.fac (.A 41)) = true := by decide +kernel

end N2.Catalogue.Search
