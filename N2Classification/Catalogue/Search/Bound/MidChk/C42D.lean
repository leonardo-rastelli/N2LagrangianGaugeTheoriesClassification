import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `42`, root kind `D 22`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_42D : bnd_rootChkK 42 (.fac (.D 22)) = true := by decide +kernel

end N2.Catalogue.Search
