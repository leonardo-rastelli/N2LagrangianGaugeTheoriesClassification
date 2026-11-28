import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `35`, root kind `B 18`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_35B : bnd_rootChkK 35 (.fac (.B 18)) = true := by decide +kernel

end N2.Catalogue.Search
