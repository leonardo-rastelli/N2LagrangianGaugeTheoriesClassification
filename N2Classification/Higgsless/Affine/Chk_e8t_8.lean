import N2Classification.Higgsless.Affine.Chk_e8t_8_0
import N2Classification.Higgsless.Affine.Chk_e8t_8_1
import N2Classification.Higgsless.Affine.Chk_e8t_8_2
import N2Classification.Higgsless.Affine.Chk_e8t_8_3
import N2Classification.Higgsless.Affine.Chk_e8t_8_4
import N2Classification.Higgsless.Affine.Chk_e8t_8_5
import N2Classification.Higgsless.Affine.Chk_e8t_8_6

/-! Kernel check of the `e8t` search from vertex 8, split by the first kind (`aff_all_split`). -/

namespace N2.HU
open Catalogue

theorem affChk_e8t_8 : (affRun affSp_e8t_8).all (aff_fin affSp_e8t_8 affDl_e8t affCt_e8t_8) = true := by
  refine aff_all_split _ _ (n := 8) rfl fun K hK => ?_
  have hk : aff_kinds (affSp_e8t_8.bnd.getD (affSp_e8t_8.ord.getD 0 0) 0) =
      [.fac (.A 1), .fac (.A 3), .fac .G2, .so4, .fac (.B 2), .fac (.C 2), .fac (.B 3)] := by decide
  rw [hk] at hK
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact affChk_e8t_8_0
  · exact affChk_e8t_8_1
  · exact affChk_e8t_8_2
  · exact affChk_e8t_8_3
  · exact affChk_e8t_8_4
  · exact affChk_e8t_8_5
  · exact affChk_e8t_8_6

end N2.HU
