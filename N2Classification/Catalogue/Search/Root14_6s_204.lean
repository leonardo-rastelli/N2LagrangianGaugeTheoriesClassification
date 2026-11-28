import N2Classification.Catalogue.Search.Chk14

/-! The non-ADE tree number `204` at root label `6` (from `tab14`) is `goodB` (kernel). -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bad14_6s_204 : (((badAt tab14 6).drop (0 + 40 * 5 + 4)).take 1).all goodB = true := by
  decide +kernel

end N2.Catalogue.Search
