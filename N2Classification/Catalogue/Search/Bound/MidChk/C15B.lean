import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `15`, root kind `B 8`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_15B : bnd_rootChkK 15 (.fac (.B 8)) = true := by decide +kernel

end N2.Catalogue.Search
