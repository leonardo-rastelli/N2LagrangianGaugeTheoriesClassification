import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `32`, root kind `A 31`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_32A : bnd_rootChkK 32 (.fac (.A 31)) = true := by decide +kernel

end N2.Catalogue.Search
