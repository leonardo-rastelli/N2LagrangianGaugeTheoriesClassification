import Targets.Catalog
import N2Classification.Higgsless.Catalogue

/-!
# Flavor-free conformal Lagrangian theories (Higgsless paper, §2.5 and §3)

**Definitions** (`N2Classification/Higgsless/`):
* `FlavorFree fs c`: every hyper is a half-hyper and no irrep occurs twice (no continuous flavor
  symmetry);
* `nH2 fs c = 2 n_h`, `nV fs = n_v = dim G`, `NoMoreHypers fs c : nH2 ≤ 2 nV` (`n_h ≤ n_v`);
* `InFFCatalogue`, `InHLCandidates` (`Higgsless/Catalogue.lean`).

**Theorems** (no `sorry`): for admissible factors, a charge-connected content and at least one
factor,
* `flavorFree_iff`: valid + conformal + flavor-free ⇔ `InFFCatalogue`;
* `hl_candidates_iff`: valid + conformal + flavor-free + `n_h ≤ n_v` ⇔ `InHLCandidates`.

Both follow from `catalogue_iff` (`Targets/Catalog.lean`) and the family-by-family analysis
`ff_families` (`Higgsless/Catalogue.lean`): `ff_single` (only `USp(4)` with `½ 16`), `ff_rare`
(only R1), `ff_cycle`, `ff_ade`, `ff_trunk`, `ff_sporadic` (128 skeleta, kernel-checked).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue

/-- **The flavor-free conformal contents are exactly the flavor-free catalogue.** -/
theorem flavorFree_iff {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hconn : ChargeConnected fs c) (hpos : 0 < fs.length) :
    ((∀ h ∈ c, Valid (gaugeOf fs) h) ∧ Conformal (gaugeOf fs) c ∧ FlavorFree fs c) ↔
      InFFCatalogue fs c := by
  rw [← catalogue_ff_iff hfs, catalogue_iff hfs hconn hpos]
  exact ⟨fun ⟨a, b, d⟩ => ⟨⟨a, b⟩, d⟩, fun ⟨⟨a, b⟩, d⟩ => ⟨a, b, d⟩⟩

/-- **The counting-level Higgsless candidates** (flavor-free and `n_h ≤ n_v`). -/
theorem hl_candidates_iff {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hconn : ChargeConnected fs c) (hpos : 0 < fs.length) :
    ((∀ h ∈ c, Valid (gaugeOf fs) h) ∧ Conformal (gaugeOf fs) c ∧ FlavorFree fs c ∧
      NoMoreHypers fs c) ↔ InHLCandidates fs c := by
  constructor
  · rintro ⟨a, b, d, e⟩; exact ⟨(flavorFree_iff hfs hconn hpos).mp ⟨a, b, d⟩, e⟩
  · rintro ⟨h, e⟩
    obtain ⟨a, b, d⟩ := (flavorFree_iff hfs hconn hpos).mpr h
    exact ⟨a, b, d, e⟩

end Higgsless
end N2
