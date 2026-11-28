import Targets.HiggslessDpath

/-! The D̃-shaped part of `HL_ADE_cover`, now unconditional (uniform SO(8) nodes):
`adeH_dtB3` from `dpa_adeH_dtB3` (path-type mixed SO(7), ub-dpath) and
`dlf_adeH_dtLeafMix` (leaf-type mixed SO(7), ub-dleaf); then `ade_dtilde_cover` (hl-ade2). -/

namespace N2
namespace Higgsless

theorem ub_adeH_dtB3 : adeH_dtB3 := dpa_adeH_dtB3 dlf_adeH_dtLeafMix

theorem ub_adeH_dtilde : adeH_dtilde := ade_dtilde_cover ub_adeH_dtB3

end Higgsless
end N2
