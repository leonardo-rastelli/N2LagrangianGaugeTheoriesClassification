import N2Classification.Catalogue.Search.Bound.MidMat

/-! Kernel root check at root label `19`, root kind `A 18`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_rck_19A : bnd_rootChkK 19 (.fac (.A 18)) = true := by decide +kernel

end N2.Catalogue.Search
