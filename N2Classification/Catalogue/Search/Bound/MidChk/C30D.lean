import N2Classification.Catalogue.Search.Bound.MidChk.S30D_A
import N2Classification.Catalogue.Search.Bound.MidChk.S30D_L
import N2Classification.Catalogue.Search.Bound.MidChk.S30D_B0
import N2Classification.Catalogue.Search.Bound.MidChk.S30D_B1
import N2Classification.Catalogue.Search.Bound.MidChk.S30D_B2
import N2Classification.Catalogue.Search.Bound.MidChk.S30D_B3
import N2Classification.Catalogue.Search.Bound.MidChk.S30D_B4

/-! Kernel root check at root label `30`, root kind `D 16` (split: summaries, 5 trees). -/

namespace N2.Catalogue.Search

theorem bnd_rck_30D : bnd_rootChkK 30 (.fac (.D 16)) = true := by
  refine bnd_split bnd_s30D_A (fun i hi => ?_)
  rw [bnd_s30D_L] at hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact bnd_s30D_B0
  · exact bnd_s30D_B1
  · exact bnd_s30D_B2
  · exact bnd_s30D_B3
  · exact bnd_s30D_B4

end N2.Catalogue.Search
