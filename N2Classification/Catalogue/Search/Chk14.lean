import N2Classification.Catalogue.Search.Chk14_0
import N2Classification.Catalogue.Search.Chk14_1
import N2Classification.Catalogue.Search.Chk14_2
import N2Classification.Catalogue.Search.Chk14_3
import N2Classification.Catalogue.Search.Chk14_4
import N2Classification.Catalogue.Search.Chk14_5
import N2Classification.Catalogue.Search.Chk14_6
import N2Classification.Catalogue.Search.Chk14_7
import N2Classification.Catalogue.Search.Chk14_8
import N2Classification.Catalogue.Search.Chk14_9
import N2Classification.Catalogue.Search.Chk14_10
import N2Classification.Catalogue.Search.Chk14_11
import N2Classification.Catalogue.Search.Chk14_12

/-! The memo table `tab14` (root labels `≤ 14`, 647 states) satisfies `MemoOK` (kernel, 13 ranges of 50). -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem tab14_memo : MemoOK tab14.T tab14.dom := by
  apply memoOK_of_check
  have := all_of_ranges (chkE tab14) tab14.nodes 50 13 0 (fun j hj => by
    match j, hj with
    | 0, _ => exact tab14_chk_0
    | 1, _ => exact tab14_chk_1
    | 2, _ => exact tab14_chk_2
    | 3, _ => exact tab14_chk_3
    | 4, _ => exact tab14_chk_4
    | 5, _ => exact tab14_chk_5
    | 6, _ => exact tab14_chk_6
    | 7, _ => exact tab14_chk_7
    | 8, _ => exact tab14_chk_8
    | 9, _ => exact tab14_chk_9
    | 10, _ => exact tab14_chk_10
    | 11, _ => exact tab14_chk_11
    | 12, _ => exact tab14_chk_12) (by decide +kernel)
  simpa using this

end N2.Catalogue.Search
