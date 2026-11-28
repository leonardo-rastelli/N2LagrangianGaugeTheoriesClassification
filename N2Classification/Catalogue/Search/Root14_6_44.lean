import N2Classification.Catalogue.Search.Chunk
import N2Classification.Catalogue.Search.Root14_6s_220
import N2Classification.Catalogue.Search.Root14_6s_221
import N2Classification.Catalogue.Search.Root14_6s_222
import N2Classification.Catalogue.Search.Root14_6s_223
import N2Classification.Catalogue.Search.Root14_6s_224

/-! Non-ADE trees at root label `6` from `tab14`, entries `[220, 225)`, one tree per file. -/

namespace N2.Catalogue.Search

theorem bad14_6_44 : (((badAt tab14 6).drop (0 + 44 * 5)).take 5).all goodB = true := by
  apply take_all_of_ones
  intro i hi
  match i, hi with
    | 0, _ => exact bad14_6s_220
    | 1, _ => exact bad14_6s_221
    | 2, _ => exact bad14_6s_222
    | 3, _ => exact bad14_6s_223
    | 4, _ => exact bad14_6s_224

end N2.Catalogue.Search
