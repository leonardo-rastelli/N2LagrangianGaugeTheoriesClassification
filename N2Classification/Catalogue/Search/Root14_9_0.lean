import N2Classification.Catalogue.Search.Chk14

/-! Non-ADE trees at root label `9`, materialised from `tab14`, entries `[0, 20)`: all `goodB` (kernel). -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bad14_9_0 : (((badAt tab14 9).drop (0 + 0 * 20)).take 20).all goodB = true := by
  decide +kernel

end N2.Catalogue.Search
