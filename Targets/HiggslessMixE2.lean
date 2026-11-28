import Targets.HiggslessMixEtReg
import N2Classification.Higgsless.MixE2.Et
import N2Classification.Higgsless.MixE2.M12
import N2Classification.Higgsless.MixE2.EoM15
import N2Classification.Higgsless.MixE2.EoM18
import N2Classification.Higgsless.MixE2.M21X

/-!
# Branch `ub-mixe2` (`mx2_`): the eight `n_h ≤ n_v` mixed `Ẽ` members

`adeH_mixEtIrrLE` is reduced to member 21 alone (`adeH_mixEoM21`):
* members 14, 16, 17, 19: at most one real edge at each `SO(8)` pattern node (`MixE2/Et.lean`);
* member 12: frame-converted moment invariant (`MixE2/M12.lean`, as S098 in `Spo3/Star.lean`);
* members 15, 18: exact triality transports of the `SO(8)` edges, single-edge invariants
  (`MixE2/EoM15.lean`, `MixE2/EoM18.lean`).
Member 21 (`SO(11)[…, USp(8)+½F[SO(8)[USp(4)[SU(2)[SU(2)]]]]]`) is open: in its uniform witness
the `SO(8)` moment is nilpotent of type `[3,1⁵]`, which triality sends to `[2⁴]`, so no
transport exists.
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue HU

/-- **Remaining hypothesis**: mixed realisations of member 21. -/
def adeH_mixEoM21 : Prop :=
  HLCover (fun fs c => ¬ D4Uniform fs c ∧ Realizes eoM21Sk fs c)

/-- **`adeH_mixEtIrrLE` from member 21 alone.** -/
theorem mx2_adeH_mixEtIrrLE (h21 : adeH_mixEoM21) : adeH_mixEtIrrLE := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨hU, t, ht, hR⟩
  rw [mxe_irrLE_eq] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (mx2_m14_wit hfs hff hR)
  · exact Or.inr (mx2_m16_wit hfs hff hR)
  · exact Or.inr (mx2_m17_wit hfs hff hR)
  · exact Or.inr (mx2_m19_wit hfs hff hR)
  · exact Or.inr (mx2_m12_wit hfs hff hR)
  · exact Or.inr (mx2_m15_wit hfs hff hR)
  · exact Or.inr (mx2_m18_wit hfs hff hR)
  · exact h21 fs c hfs hconn hpos hv hc hff hn ⟨hU, hR⟩

/-- **`adeH_mixEtilde` from member 21 alone.** -/
theorem mx2_adeH_mixEtilde (h21 : adeH_mixEoM21) : adeH_mixEtilde :=
  mxe_adeH_mixEtilde' (mx2_adeH_mixEtIrrLE h21)

/-- **`adeH_mixEoM21` holds**: member 21 has a Higgs witness in every realisation
(`mx2M21X_wit`, `MixE2/M21X.lean`: an `so(3)` witness in which the `SO(8)` node carries one
pattern edge). -/
theorem mx2_adeH_mixEoM21 : adeH_mixEoM21 := by
  intro fs c hfs _ _ _ _ hff _ ⟨_, hR⟩
  exact Or.inr (mx2M21X_wit hfs hff hR)

/-- **`adeH_mixEtilde` holds.** -/
theorem mx2_adeH_mixEtilde_ok : adeH_mixEtilde := mx2_adeH_mixEtilde mx2_adeH_mixEoM21

end Higgsless
end N2
