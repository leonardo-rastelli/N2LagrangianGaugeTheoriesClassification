import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `19`, root kind `B 10`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_19B : bnd_rootChkK 19 (.fac (.B 10)) = true := by decide +kernel

end N2.Catalogue.Search
