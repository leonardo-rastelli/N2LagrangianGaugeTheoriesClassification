import N2Classification.Catalogue.Search.Chunk
import N2Classification.Catalogue.Search.Root14_6s_210
import N2Classification.Catalogue.Search.Root14_6s_211
import N2Classification.Catalogue.Search.Root14_6s_212
import N2Classification.Catalogue.Search.Root14_6s_213
import N2Classification.Catalogue.Search.Root14_6s_214

/-! Non-ADE trees at root label `6` from `tab14`, entries `[210, 215)`, one tree per file. -/

namespace N2.Catalogue.Search

theorem bad14_6_42 : (((badAt tab14 6).drop (0 + 42 * 5)).take 5).all goodB = true := by
  apply take_all_of_ones
  intro i hi
  match i, hi with
    | 0, _ => exact bad14_6s_210
    | 1, _ => exact bad14_6s_211
    | 2, _ => exact bad14_6s_212
    | 3, _ => exact bad14_6s_213
    | 4, _ => exact bad14_6s_214

end N2.Catalogue.Search
