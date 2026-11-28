import Targets.HiggslessSo4
import N2Classification.Higgsless.Cover.EoM3
import N2Classification.Higgsless.Cover.EoM9
import N2Classification.Higgsless.Cover.EoM15
import N2Classification.Higgsless.Cover.EoM18
import N2Classification.Higgsless.Cover.EoM21

/-!
# Branch `ub-etopen` (`eo_`): the remaining open `Ẽ` members

Kernel witnesses for `Ẽ` members 3, 9, 15, 18, 21 (`Cover/EoM*.lean`, constructions in
`scripts/etopen/`).  `eo_etOpenRest_proved : adeH_etOpenRest`, hence `eo_etOpen_proved : adeH_etOpen`.
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue HU

theorem eo_rest_eq : so4EtRest = [eoM3Sk, eoM9Sk, eoM15Sk, eoM18Sk, eoM21Sk] := by
  decide +kernel

/-- **Hypothesis: `Ẽ` member 21** (`SO(11)[USp(4)+½𝟒, USp(6)[USp(4){F/L2}], USp(8)+½𝟖[SO(8)[…]]]`). -/
def eo_m21 : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ Realizes eoM21Sk fs c)

/-- **`adeH_etOpenRest` from member 21.** -/
theorem eo_etOpenRest (h : eo_m21) : adeH_etOpenRest := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨hU, t, ht, hR⟩
  rw [eo_rest_eq] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (eoM3_wit hfs hff hU hR)
  · exact Or.inr (eoM9_wit hfs hff hU hR)
  · exact Or.inr (eoM15_wit hfs hff hU hR)
  · exact Or.inr (eoM18_wit hfs hff hU hR)
  · exact h fs c hfs hconn hpos hv hc hff hn ⟨hU, hR⟩

/-- **`adeH_etOpen` from member 21.** -/
theorem eo_etOpen (h : eo_m21) : adeH_etOpen := so4_etOpen (eo_etOpenRest h)

/-- **Member 21 has a witness.** -/
theorem eo_m21_proved : eo_m21 := fun _ _ hfs _ _ _ _ hff _ ⟨hU, hR⟩ => Or.inr (eoM21_wit hfs hff hU hR)

/-- **`adeH_etOpenRest` holds** (no hypotheses). -/
theorem eo_etOpenRest_proved : adeH_etOpenRest := eo_etOpenRest eo_m21_proved

/-- **`adeH_etOpen` holds** (no hypotheses). -/
theorem eo_etOpen_proved : adeH_etOpen := eo_etOpen eo_m21_proved

end Higgsless
end N2
