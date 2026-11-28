import N2Classification.Catalogue.Search.Mat
import N2Classification.Catalogue.Search.Tab14

/-! Kernel check of the memo table `tab14`, entries `[50, 100)`. -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem tab14_chk_1 : ((tab14.nodes.drop (0 + 1 * 50)).take 50).all (chkE tab14) = true := by
  decide +kernel

end N2.Catalogue.Search
