import N2Classification.Catalogue.Search.Chk14

/-! Non-ADE trees at root label `14`, materialised from `tab14`, entries `[21, 28)`: all `goodB` (kernel). -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bad14_14_3 : (((badAt tab14 14).drop (0 + 3 * 7)).take 7).all goodB = true := by
  decide +kernel

end N2.Catalogue.Search
