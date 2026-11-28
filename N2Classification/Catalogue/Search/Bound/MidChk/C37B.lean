import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `37`, root kind `B 19`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_37B : bnd_rootChkK 37 (.fac (.B 19)) = true := by decide +kernel

end N2.Catalogue.Search
