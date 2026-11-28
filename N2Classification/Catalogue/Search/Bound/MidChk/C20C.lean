import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `20`, root kind `C 10`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_20C : bnd_rootChkK 20 (.fac (.C 10)) = true := by decide +kernel

end N2.Catalogue.Search
