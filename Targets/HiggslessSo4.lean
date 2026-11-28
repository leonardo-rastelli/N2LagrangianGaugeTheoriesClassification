import Targets.HiggslessMech
import N2Classification.Higgsless.Cover.So4Members

/-!
# Branch `ub-so4` (`so4_`)

`SO(4) = SU(2) × SU(2)` nodes in the Higgs-witness bridge (`Upper/So4/`, `Cover/So4Pat.lean`) and
the `Ẽ` members that need them (`Cover/So4Members.lean`).

* `so4_etOpenLE`: `adeH_etOpenLE` reduces to its members other than member 12
  (`SO(8)[USp(4)[SO(4)]³]`, `so4M12_wit`).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue HU

/-- The `n_h ≤ n_v` open `Ẽ` members still without a kernel witness. -/
def so4EtRest : List Skeleton := (mecLE etOpenSk).filter (fun t => t != so4M12Sk)

theorem so4_etRest_len : so4EtRest.length = 5 := by decide +kernel

theorem so4M12_mem : so4M12Sk ∈ mecLE etOpenSk := by decide +kernel

/-- **Hypothesis: the remaining open `Ẽ` members** (members 3, 9, 15, 18, 21). -/
def adeH_etOpenRest : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ ∃ t ∈ so4EtRest, Realizes t fs c)

/-- **`adeH_etOpenLE` from the five remaining members** (member 12 by `so4M12_wit`). -/
theorem so4_etOpenLE (h : adeH_etOpenRest) : adeH_etOpenLE := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨hU, t, ht, hR⟩
  by_cases h12 : t = so4M12Sk
  · subst h12; exact Or.inr (so4M12_wit hfs hff hU hR)
  · exact h fs c hfs hconn hpos hv hc hff hn
      ⟨hU, t, List.mem_filter.mpr ⟨ht, by simpa using h12⟩, hR⟩

/-- **`adeH_etOpen` from the five remaining members.** -/
theorem so4_etOpen (h : adeH_etOpenRest) : adeH_etOpen := adeH_etOpen_of_LE (so4_etOpenLE h)

end Higgsless
end N2
