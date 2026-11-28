import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `20`, root kind `D 11`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_20D : bnd_rootChkK 20 (.fac (.D 11)) = true := by decide +kernel

end N2.Catalogue.Search
