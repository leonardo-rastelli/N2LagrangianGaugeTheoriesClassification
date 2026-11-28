import N2Classification.Catalogue.Search.Chk14

/-! Non-ADE trees at root label `5`, materialised from `tab14`, entries `[20, 40)`: all `goodB` (kernel). -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bad14_5_1 : (((badAt tab14 5).drop (0 + 1 * 20)).take 20).all goodB = true := by
  decide +kernel

end N2.Catalogue.Search
