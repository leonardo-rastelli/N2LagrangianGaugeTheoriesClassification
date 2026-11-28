import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `21`, root kind `B 11`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_21B : bnd_rootChkK 21 (.fac (.B 11)) = true := by decide +kernel

end N2.Catalogue.Search
