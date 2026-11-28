import N2Classification.Catalogue.Search.Chunk
import N2Classification.Catalogue.Search.Root14_6s_235
import N2Classification.Catalogue.Search.Root14_6s_236
import N2Classification.Catalogue.Search.Root14_6s_237
import N2Classification.Catalogue.Search.Root14_6s_238
import N2Classification.Catalogue.Search.Root14_6s_239

/-! Non-ADE trees at root label `6` from `tab14`, entries `[235, 240)`, one tree per file. -/

namespace N2.Catalogue.Search

theorem bad14_6_47 : (((badAt tab14 6).drop (0 + 47 * 5)).take 5).all goodB = true := by
  apply take_all_of_ones
  intro i hi
  match i, hi with
    | 0, _ => exact bad14_6s_235
    | 1, _ => exact bad14_6s_236
    | 2, _ => exact bad14_6s_237
    | 3, _ => exact bad14_6s_238
    | 4, _ => exact bad14_6s_239

end N2.Catalogue.Search
