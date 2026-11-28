import N2Classification.Higgsless.Affine.Chk_e8t_8_5_0
import N2Classification.Higgsless.Affine.Chk_e8t_8_5_1
import N2Classification.Higgsless.Affine.Chk_e8t_8_5_2
import N2Classification.Higgsless.Affine.Chk_e8t_8_5_3
import N2Classification.Higgsless.Affine.Chk_e8t_8_5_4
import N2Classification.Higgsless.Affine.Chk_e8t_8_5_5
import N2Classification.Higgsless.Affine.Chk_e8t_8_5_6
import N2Classification.Higgsless.Affine.Chk_e8t_8_5_7
import N2Classification.Higgsless.Affine.Chk_e8t_8_5_8
import N2Classification.Higgsless.Affine.Chk_e8t_8_5_9
import N2Classification.Higgsless.Affine.Chk_e8t_8_5_10
import N2Classification.Higgsless.Affine.Chk_e8t_8_5_11
import N2Classification.Higgsless.Affine.Chk_e8t_8_5_12
import N2Classification.Higgsless.Affine.Chk_e8t_8_5_13
import N2Classification.Higgsless.Affine.Chk_e8t_8_5_14

/-! Kernel check of the `e8t` search from vertex 8, first kind `C₂` (`aff_all_split2`). -/

namespace N2.HU
open Catalogue

theorem affChk_e8t_8_5 : (affRunFrom affSp_e8t_8 1 8 (AffSt.empty.setK 8 (.fac (.C 2)))).all
    (aff_fin affSp_e8t_8 affDl_e8t affCt_e8t_8) = true := by
  refine aff_all_split2 _ _ 1 7 _ 15 (by decide) fun j hj => ?_
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact affChk_e8t_8_5_0
  · exact affChk_e8t_8_5_1
  · exact affChk_e8t_8_5_2
  · exact affChk_e8t_8_5_3
  · exact affChk_e8t_8_5_4
  · exact affChk_e8t_8_5_5
  · exact affChk_e8t_8_5_6
  · exact affChk_e8t_8_5_7
  · exact affChk_e8t_8_5_8
  · exact affChk_e8t_8_5_9
  · exact affChk_e8t_8_5_10
  · exact affChk_e8t_8_5_11
  · exact affChk_e8t_8_5_12
  · exact affChk_e8t_8_5_13
  · exact affChk_e8t_8_5_14

end N2.HU
