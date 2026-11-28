import N2Classification.Higgsless.Affine.Split

/-! Kernel check of the `e8t` search from vertex 8, first kind `.fac (.A 1)` (generated). -/

namespace N2.HU
open Catalogue

set_option maxRecDepth 100000 in
theorem affChk_e8t_8_0 : (affRunFrom affSp_e8t_8 1 8 (AffSt.empty.setK 8 (.fac (.A 1)))).all
    (aff_fin affSp_e8t_8 affDl_e8t affCt_e8t_8) = true := by
  decide +kernel

end N2.HU
