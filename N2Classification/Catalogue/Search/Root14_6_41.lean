import N2Classification.Catalogue.Search.Chunk
import N2Classification.Catalogue.Search.Root14_6s_205
import N2Classification.Catalogue.Search.Root14_6s_206
import N2Classification.Catalogue.Search.Root14_6s_207
import N2Classification.Catalogue.Search.Root14_6s_208
import N2Classification.Catalogue.Search.Root14_6s_209

/-! Non-ADE trees at root label `6` from `tab14`, entries `[205, 210)`, one tree per file. -/

namespace N2.Catalogue.Search

theorem bad14_6_41 : (((badAt tab14 6).drop (0 + 41 * 5)).take 5).all goodB = true := by
  apply take_all_of_ones
  intro i hi
  match i, hi with
    | 0, _ => exact bad14_6s_205
    | 1, _ => exact bad14_6s_206
    | 2, _ => exact bad14_6s_207
    | 3, _ => exact bad14_6s_208
    | 4, _ => exact bad14_6s_209

end N2.Catalogue.Search
