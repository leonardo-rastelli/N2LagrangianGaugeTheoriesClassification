import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `36`, root kind `C 18`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_36C : bnd_rootChkK 36 (.fac (.C 18)) = true := by decide +kernel

end N2.Catalogue.Search
