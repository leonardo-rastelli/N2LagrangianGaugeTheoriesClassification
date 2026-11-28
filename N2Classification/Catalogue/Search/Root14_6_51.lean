import N2Classification.Catalogue.Search.Chk14

/-! Non-ADE trees at root label `6`, materialised from `tab14`, entries `[255, 260)`: all `goodB` (kernel). -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bad14_6_51 : (((badAt tab14 6).drop (0 + 51 * 5)).take 5).all goodB = true := by
  decide +kernel

end N2.Catalogue.Search
