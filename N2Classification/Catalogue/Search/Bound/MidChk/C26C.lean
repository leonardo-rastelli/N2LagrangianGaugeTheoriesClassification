import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `26`, root kind `C 13`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_26C : bnd_rootChkK 26 (.fac (.C 13)) = true := by decide +kernel

end N2.Catalogue.Search
