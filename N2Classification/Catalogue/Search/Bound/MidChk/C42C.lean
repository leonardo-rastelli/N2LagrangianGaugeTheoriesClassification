import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `42`, root kind `C 21`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_42C : bnd_rootChkK 42 (.fac (.C 21)) = true := by decide +kernel

end N2.Catalogue.Search
