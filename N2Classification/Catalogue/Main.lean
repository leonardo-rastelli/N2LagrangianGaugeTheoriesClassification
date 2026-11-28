import N2Classification.Catalogue.Cycles
import N2Classification.Catalogue.Complete

/-!
# The catalogue: soundness and completeness

* **`catalogue_sound`** (no `sorry`): every member of every family of the catalogue
  (`InCatalogue`: `InSingle`, `Rare`, `InSU2World`, `InCycle`, `InADE`, `InTrunk`,
  `InSporadic`) with admissible factors is a valid conformal content.
* **`catalogue_complete_of`** (`Catalogue/Complete.lean`, no `sorry`): completeness, given the
  statements `C7Stmt` and `P6Stmt`, both proved in `Targets/Catalog.lean` (`c7_plateau`, `p6_sporadic`).
-/

namespace N2
namespace Catalogue

open Semisimple

/-- **Soundness of the catalogue.** -/
theorem catalogue_sound {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
    (h : InCatalogue fs c) : Sound fs c := by
  rcases h with h | h | h | h | h | h | h
  · exact single_sound h
  · exact (rare_sound h).2
  · exact su2_sound h
  · exact cycle_sound hfs h
  · exact ade_sound hfs h
  · exact trunk_sound hfs h
  · exact sporadic_sound hfs h

end Catalogue
end N2
