import N2Classification.Catalogue.Search.Bound.MidChk.S18D_A
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_L
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_B0
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_B1
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_B2
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_B3
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_B4
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_B5
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_B6
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_B7
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_B8
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_B9
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_B10
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_B11
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_B12
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_B13
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_B14
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_B15
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_B16
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_B17
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_B18
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_B19
import N2Classification.Catalogue.Search.Bound.MidChk.S18D_B20

/-! Kernel root check at root label `18`, root kind `D 10` (split: summaries, 21 trees). -/

namespace N2.Catalogue.Search

theorem bnd_rck_18D : bnd_rootChkK 18 (.fac (.D 10)) = true := by
  refine bnd_split bnd_s18D_A (fun i hi => ?_)
  rw [bnd_s18D_L] at hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bnd_s18D_B0
  · exact bnd_s18D_B1
  · exact bnd_s18D_B2
  · exact bnd_s18D_B3
  · exact bnd_s18D_B4
  · exact bnd_s18D_B5
  · exact bnd_s18D_B6
  · exact bnd_s18D_B7
  · exact bnd_s18D_B8
  · exact bnd_s18D_B9
  · exact bnd_s18D_B10
  · exact bnd_s18D_B11
  · exact bnd_s18D_B12
  · exact bnd_s18D_B13
  · exact bnd_s18D_B14
  · exact bnd_s18D_B15
  · exact bnd_s18D_B16
  · exact bnd_s18D_B17
  · exact bnd_s18D_B18
  · exact bnd_s18D_B19
  · exact bnd_s18D_B20

end N2.Catalogue.Search
