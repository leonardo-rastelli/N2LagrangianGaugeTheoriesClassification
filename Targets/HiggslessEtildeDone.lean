import Targets.HiggslessEtOpen
import Targets.HiggslessAffine

/-! The Ẽ-shaped part of `HL_ADE_cover`, now unconditional (uniform SO(8) nodes):
`aff_adeH_etilde` (label bound + complete kernel search, ub-affine) applied to
`so4_etOpenLE` (member 12, ub-so4) and `eo_etOpenRest_proved` (members 3, 9, 15, 18, 21, ub-etopen). -/

namespace N2
namespace Higgsless

theorem ub_adeH_etilde : adeH_etilde :=
  aff_adeH_etilde (so4_etOpenLE eo_etOpenRest_proved)

end Higgsless
end N2
