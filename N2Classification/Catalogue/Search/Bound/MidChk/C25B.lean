import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `25`, root kind `B 13`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_25B : bnd_rootChkK 25 (.fac (.B 13)) = true := by decide +kernel

end N2.Catalogue.Search
