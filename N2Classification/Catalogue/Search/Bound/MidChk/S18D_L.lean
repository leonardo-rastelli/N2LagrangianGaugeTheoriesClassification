import N2Classification.Catalogue.Search.Bound.MidSplit

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_s18D_L : (bnd_mat 18 (.fac (.D 10))).length = 21 := by decide +kernel

end N2.Catalogue.Search
