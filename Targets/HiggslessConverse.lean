import Targets.HiggslessMixFin
import N2Classification.Higgsless.Converse.E78C
import N2Classification.Higgsless.Converse.DnC
import N2Classification.Higgsless.Converse.RareC
import N2Classification.Higgsless.Upper.Checks.ExHs

/-!
# The converse: the theories of the paper's list have no Higgs witness (`hl_lower`)

`hl_lower`: `InPaperList fs c → ¬ HasHiggsWitness fs c`, from the hypotheses below, and
`hl_classification`: with `hl_upper` (`Targets/HiggslessMixFin.lean`), for an admissible,
charge-connected, valid, conformal, flavor-free content with `n_h ≤ n_v`,
`InPaperList fs c ↔ ¬ HasHiggsWitness fs c`.

| hypothesis | content | status |
|---|---|---|
| `CvClassical` | first fundamental theorem for `∏ O × ∏ Sp` on bifundamentals, with the passage to `SO` (`Converse/Content.lean`) | **assumed** (classical) |
| (iii), (iv) | `E₇`, `E₈` quivers, every triality frame (they have no `SO(8)` node) | **proved** from `CvClassical`: `cv_E7_noWitness`, `cv_E8_noWitness` |
| `CvClassical4` | the same classical theorem for quivers with `SO(4) = SU(2) × SU(2)` nodes (`Converse/Content4.lean`) | **assumed** (classical) |
| (v) | `D_n` quivers in a uniform frame, every `n` | **proved** from `CvClassical4`: `cv_DnAll_noWitness` (`Converse/DnC.lean`) |
| `cvH_DnTw` | (v) in a triality-twisted frame | **assumed** (duality) |
| `cvH_Dual` | the `SO(5) ≅ USp(4)` dual frames of (v) | **assumed** (duality) |
| `CvPair` | an `SL(3) × SL(2)`-invariant of positive degree vanishes at a commuting pair of traceless `3 × 3` matrices with `tr A² = tr AB = tr B² = 0` (`Converse/RareC.lean`: Procesi's theorem and the null cone of the binary cubics) | **assumed** (classical) |
| (ii) | `SU(3) × SU(2) + ½(8, 2)`, both orders of the factors | **proved** from `CvPair`: `cv_rare_noWitness` (the F-terms are these matrix relations, `cvr_flat`) |
| `cvH_I`, `cvH_VI` | (i) `USp(4) + ½16`, (vi) `USp(8)[SO(6)] + ½48` | **assumed** (not classical; see below) |

**Faithfulness.**  Every hyper of the theories (i)–(vi) is modelled (`Upper/Irrep.lean`; the `16`
of `USp(4)` and the `48` of `USp(8)` by `vs16M`, `lam48M`, checked in `Upper/Checks/ExHs.lean`),
so `¬ HasHiggsWitness` is the absence of a Higgs branch for each of them.

**(i) and (vi)** are not reduced to a classical theorem: (i) is established in the companion
paper by a computer-algebra Hilbert series, and the argument there for (vi) is incomplete.
-/

namespace N2
namespace Higgsless
open Semisimple Catalogue Quiver HU HW

/-- (v) in a triality-twisted frame (duality). -/
def cvH_DnTw : Prop :=
  ∀ (fs : List Factor) (c : List SHyper), (∀ f ∈ fs, f.Adm) → (∀ h ∈ c, Valid (gaugeOf fs) h) →
    Conformal (gaugeOf fs) c → FlavorFree fs c → ¬ D4Uniform fs c →
    (∃ k, 1 ≤ k ∧ Realizes (skDn k) fs c) → ¬ HasHiggsWitness fs c

/-- The `SO(5) ≅ USp(4)` dual frames of (v) (duality). -/
def cvH_Dual : Prop :=
  ∀ (fs : List Factor) (c : List SHyper), (∀ f ∈ fs, f.Adm) → (∀ h ∈ c, Valid (gaugeOf fs) h) →
    Conformal (gaugeOf fs) c → FlavorFree fs c → InPaperListDual fs c → ¬ HasHiggsWitness fs c

/-- (i) `USp(4) + ½16`. -/
def cvH_I : Prop := ∀ (fs : List Factor) (c : List SHyper), FFSingle fs c → ¬ HasHiggsWitness fs c
/-- (vi) `USp(8)[SO(6)] + ½48`. -/
def cvH_VI : Prop :=
  ∀ (fs : List Factor) (c : List SHyper), (∀ f ∈ fs, f.Adm) → (∀ h ∈ c, Valid (gaugeOf fs) h) →
    Conformal (gaugeOf fs) c → FlavorFree fs c → Realizes skVI fs c → ¬ HasHiggsWitness fs c

/-- **The converse**: a content on the paper's list has no Higgs witness, from the classical
input and the hypotheses of the header. -/
theorem hl_lower (hF : CvClassical) (hF4 : CvClassical4) (hTw : cvH_DnTw) (hDual : cvH_Dual)
    (hP : CvPair) (hI : cvH_I) (hVI : cvH_VI)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c) (hff : FlavorFree fs c)
    (h : InPaperList fs c) : ¬ HasHiggsWitness fs c := by
  have hD : (∃ k, 1 ≤ k ∧ Realizes (skDn k) fs c) → ¬ HasHiggsWitness fs c := fun hk => by
    by_cases hU : D4Uniform fs c
    · obtain ⟨k, hk1, hR⟩ := hk
      exact cv_DnAll_noWitness hk1 hfs hv hc hff hU hR hF4
    · exact hTw fs c hfs hv hc hff hU hk
  rcases h with h | h | ⟨-, h | h | h⟩ | ⟨h, -⟩ | (h | h | h) | h
  · exact hI fs c h
  · exact cv_rare_noWitness hP h
  · exact cv_E7_noWitness hfs hv hc hff h hF
  · exact cv_E8_noWitness hfs hv hc hff h hF
  · exact hD h
  · exact hVI fs c hfs hv hc hff h
  · exact cv_E7_noWitness hfs hv hc hff h hF
  · exact cv_E8_noWitness hfs hv hc hff h hF
  · exact hD h
  · exact hDual fs c hfs hv hc hff h

/-- **The classification**, from the same hypotheses: an admissible, charge-connected, valid,
conformal, flavor-free content with `n_h ≤ n_v` is on the paper's list iff it has no Higgs
witness. -/
theorem hl_classification (hF : CvClassical) (hF4 : CvClassical4) (hTw : cvH_DnTw) (hDual : cvH_Dual)
    (hP : CvPair) (hI : cvH_I) (hVI : cvH_VI)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hconn : ChargeConnected fs c) (hpos : 0 < fs.length)
    (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c) (hff : FlavorFree fs c)
    (hn : NoMoreHypers fs c) : InPaperList fs c ↔ ¬ HasHiggsWitness fs c :=
  ⟨hl_lower hF hF4 hTw hDual hP hI hVI hfs hv hc hff, fun hno =>
    (hl_upper hfs hconn hpos ⟨hv, hc, hff, hn⟩).resolve_right hno⟩

end Higgsless
end N2
