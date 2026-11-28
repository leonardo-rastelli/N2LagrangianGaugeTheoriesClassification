import N2Classification.Catalogue.Search.Bound.MidSplit

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_s30D_L : (bnd_mat 30 (.fac (.D 16))).length = 5 := by decide +kernel

end N2.Catalogue.Search
