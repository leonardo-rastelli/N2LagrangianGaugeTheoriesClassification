import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `34`, root kind `A 33`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_34A : bnd_rootChkK 34 (.fac (.A 33)) = true := by decide +kernel

end N2.Catalogue.Search
