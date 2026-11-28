import N2Classification.Catalogue.Search.Chunk
import N2Classification.Catalogue.Search.Root14_6s_200
import N2Classification.Catalogue.Search.Root14_6s_201
import N2Classification.Catalogue.Search.Root14_6s_202
import N2Classification.Catalogue.Search.Root14_6s_203
import N2Classification.Catalogue.Search.Root14_6s_204

/-! Non-ADE trees at root label `6` from `tab14`, entries `[200, 205)`, one tree per file. -/

namespace N2.Catalogue.Search

theorem bad14_6_40 : (((badAt tab14 6).drop (0 + 40 * 5)).take 5).all goodB = true := by
  apply take_all_of_ones
  intro i hi
  match i, hi with
    | 0, _ => exact bad14_6s_200
    | 1, _ => exact bad14_6s_201
    | 2, _ => exact bad14_6s_202
    | 3, _ => exact bad14_6s_203
    | 4, _ => exact bad14_6s_204

end N2.Catalogue.Search
