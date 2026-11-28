import N2Classification.Catalogue.Search.Chk14

/-! Non-ADE trees at root label `10`, materialised from `tab14`, entries `[30, 40)`: all `goodB` (kernel). -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bad14_10_3 : (((badAt tab14 10).drop (0 + 3 * 10)).take 10).all goodB = true := by
  decide +kernel

end N2.Catalogue.Search
