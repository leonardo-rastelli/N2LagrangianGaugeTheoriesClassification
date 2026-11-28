import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `31`, root kind `B 16`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_31B : bnd_rootChkK 31 (.fac (.B 16)) = true := by decide +kernel

end N2.Catalogue.Search
