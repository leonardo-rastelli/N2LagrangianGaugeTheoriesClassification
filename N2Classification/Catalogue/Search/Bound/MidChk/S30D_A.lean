import N2Classification.Catalogue.Search.Bound.MidSplit

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_s30D_A : bnd_chkA 30 (.fac (.D 16)) = true := by decide +kernel

end N2.Catalogue.Search
