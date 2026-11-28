import N2Classification.Catalogue.Main
import N2Classification.Catalogue.C7ADE
import N2Classification.Catalogue.CycBridge
import N2Classification.Catalogue.TrunkBridge
import N2Classification.Catalogue.Search.Br2Cyc2
import N2Classification.Catalogue.Search.Bound.Main
import N2Classification.Catalogue.Search.Bound.Mid
import N2Classification.Catalogue.Search.Fin14

/-!
# The explicit catalogue of connected conformal semisimple contents (`docs/CENSUS.md`)

Definitions: `N2Classification/Catalogue/Defs.lean` (`Realizes`, `InSingle`, `Rare`,
`InSU2World`, `InCycle`, `InADE`, `InTrunk`, `InSporadic`, `InCatalogue`) on the data of
`Catalogue/Data.lean` (265 sporadic skeleta, 68 trunk ends).

**Proved** (main library, no `sorry`):
* `catalogue_sound`: every member of every family is a valid conformal content (sporadic list
  and rare theories by kernel checks, trunks for every length `L`, the three cycle families and
  the `SU(2)` world parametrically, `InADE` by its node equations);
* `catalogue_complete_of`: completeness given `C7Stmt` and `P6Stmt` (one factor, exceptional
  factors, rare theories, trifundamentals via census C3 + the `SU(2)` local rule, and the split
  `InADE` / not `InADE` are proved).

**Proved here**: `c7_plateau` (census C7, plateau ⇒ trunk or cycle) from `cycle_bridge`
(`Catalogue/CycBridge.lean`), `trunk_bridge` (`Catalogue/TrunkBridge.lean`) and the
finite/affine tree case `c7b_ade_tree` (`Catalogue/C7ADE.lean`).

**Proved here**: `p6_sporadic` (census P6, non-Dynkin contents without plateau) from
`p6_of_cycle2` (`Catalogue/Search/Br2Bridge.lean`), `br2_cycle2` (`Search/Br2Cyc2.lean`) and the
finite statement `p6_fin`.

**No `sorry` remains here.** `p6_fin` splits as `M ≤ 14` (`Search.finAt_le14`,
`Search/Fin14.lean`), `15 ≤ M ≤ 42` (`p6_fin_mid := Search.bnd_mid`, `Search/Bound/Mid.lean`)
and `M ≥ 43` (`Search.p6_large`, `Search/Bound/Main.lean`: every such tree passes the ADE test).
-/

namespace N2
namespace Catalogue

open Semisimple

/-- Cycle bridge (proved: `Catalogue/CycBridge.lean`). -/
theorem cycle_bridge : CycleBridge := cycle_bridge_proof

/-- Trunk bridge (proved: `Catalogue/TrunkBridge.lean`). -/
theorem trunk_bridge : TrunkBridge := trk_trunk_bridge

/-- **Census C7**, from the two bridges. -/
theorem c7_plateau : C7Stmt := c7_of (ade_bridge_of cycle_bridge) trunk_bridge

/-- **Census P6**, root labels `15 ≤ M ≤ 42` (`Search/Bound/Mid.lean`). -/
theorem p6_fin_mid : ∀ M, 15 ≤ M → M ≤ 42 → Search.P6FinAt M := Search.bnd_mid

theorem p6_fin_small : ∀ M, M ≤ 42 → Search.P6FinAt M := fun M h =>
  if h14 : M ≤ 14 then Search.finAt_le14 M h14 else p6_fin_mid M (by omega) h

/-- **Census P6**, the finite statement: `M ≤ 14` (`finAt_le14`), `15 ≤ M ≤ 42` (`bnd_mid`), `M ≥ 43` (`Search.p6_large`). -/
theorem p6_fin : ∀ M, M ≤ 100 → Search.P6FinAt M := fun M _ =>
  if h : M ≤ 42 then p6_fin_small M h else Search.p6_large M (by omega)

theorem p6_sporadic : P6Stmt := Search.p6_of_cycle2 Search.br2_cycle2 p6_fin

/-- **Completeness of the catalogue**: every charge-connected conformal content of admissible
factors (at least one) is in the catalogue. Depends on `c7_plateau`, `p6_sporadic`. -/
theorem catalogue_complete {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
    (hconn : ChargeConnected fs c) (hpos : 0 < fs.length) : InCatalogue fs c :=
  catalogue_complete_of c7_plateau p6_sporadic ⟨hfs, hv, hc, hconn⟩ hpos

/-- **Soundness of the catalogue** (proved). -/
theorem catalogue_sound' {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
    (h : InCatalogue fs c) : (∀ h ∈ c, Valid (gaugeOf fs) h) ∧ Conformal (gaugeOf fs) c :=
  catalogue_sound hfs h

/-- **The catalogue is exactly the connected conformal contents.** -/
theorem catalogue_iff {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hconn : ChargeConnected fs c) (hpos : 0 < fs.length) :
    InCatalogue fs c ↔ (∀ h ∈ c, Valid (gaugeOf fs) h) ∧ Conformal (gaugeOf fs) c :=
  ⟨catalogue_sound hfs, fun ⟨hv, hc⟩ => catalogue_complete hfs hv hc hconn hpos⟩

end Catalogue
end N2
