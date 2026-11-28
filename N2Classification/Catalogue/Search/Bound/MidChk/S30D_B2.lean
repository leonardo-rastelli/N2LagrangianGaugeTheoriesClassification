import N2Classification.Catalogue.Search.Bound.MidSplit

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_s30D_B2 : goodB ((bnd_mat 30 (.fac (.D 16))).getD 2 default) = true := by
  decide +kernel

end N2.Catalogue.Search
