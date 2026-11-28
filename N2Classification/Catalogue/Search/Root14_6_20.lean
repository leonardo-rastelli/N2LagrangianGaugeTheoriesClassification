import N2Classification.Catalogue.Search.Chunk
import N2Classification.Catalogue.Search.Root14_6s_100
import N2Classification.Catalogue.Search.Root14_6s_101
import N2Classification.Catalogue.Search.Root14_6s_102
import N2Classification.Catalogue.Search.Root14_6s_103
import N2Classification.Catalogue.Search.Root14_6s_104

/-! Non-ADE trees at root label `6` from `tab14`, entries `[100, 105)`, one tree per file. -/

namespace N2.Catalogue.Search

theorem bad14_6_20 : (((badAt tab14 6).drop (0 + 20 * 5)).take 5).all goodB = true := by
  apply take_all_of_ones
  intro i hi
  match i, hi with
    | 0, _ => exact bad14_6s_100
    | 1, _ => exact bad14_6s_101
    | 2, _ => exact bad14_6s_102
    | 3, _ => exact bad14_6s_103
    | 4, _ => exact bad14_6s_104

end N2.Catalogue.Search
