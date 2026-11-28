import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `24`, root kind `C 12`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_24C : bnd_rootChkK 24 (.fac (.C 12)) = true := by decide +kernel

end N2.Catalogue.Search
