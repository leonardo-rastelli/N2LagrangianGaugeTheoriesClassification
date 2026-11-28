import N2Classification.Catalogue.Search.Chunk
import N2Classification.Catalogue.Search.Root14_6s_50
import N2Classification.Catalogue.Search.Root14_6s_51
import N2Classification.Catalogue.Search.Root14_6s_52
import N2Classification.Catalogue.Search.Root14_6s_53
import N2Classification.Catalogue.Search.Root14_6s_54

/-! Non-ADE trees at root label `6` from `tab14`, entries `[50, 55)`, one tree per file. -/

namespace N2.Catalogue.Search

theorem bad14_6_10 : (((badAt tab14 6).drop (0 + 10 * 5)).take 5).all goodB = true := by
  apply take_all_of_ones
  intro i hi
  match i, hi with
    | 0, _ => exact bad14_6s_50
    | 1, _ => exact bad14_6s_51
    | 2, _ => exact bad14_6s_52
    | 3, _ => exact bad14_6s_53
    | 4, _ => exact bad14_6s_54

end N2.Catalogue.Search
