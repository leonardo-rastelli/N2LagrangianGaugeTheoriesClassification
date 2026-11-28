import N2Classification.Catalogue.Search.Chunk
import N2Classification.Catalogue.Search.Root14_6s_95
import N2Classification.Catalogue.Search.Root14_6s_96
import N2Classification.Catalogue.Search.Root14_6s_97
import N2Classification.Catalogue.Search.Root14_6s_98
import N2Classification.Catalogue.Search.Root14_6s_99

/-! Non-ADE trees at root label `6` from `tab14`, entries `[95, 100)`, one tree per file. -/

namespace N2.Catalogue.Search

theorem bad14_6_19 : (((badAt tab14 6).drop (0 + 19 * 5)).take 5).all goodB = true := by
  apply take_all_of_ones
  intro i hi
  match i, hi with
    | 0, _ => exact bad14_6s_95
    | 1, _ => exact bad14_6s_96
    | 2, _ => exact bad14_6s_97
    | 3, _ => exact bad14_6s_98
    | 4, _ => exact bad14_6s_99

end N2.Catalogue.Search
