import Targets.Higgsless
import N2Classification.Higgsless.Upper.Paper
import N2Classification.Higgsless.Upper.Defs
import N2Classification.Higgsless.Upper.RealizeSk
import N2Classification.Higgsless.Upper.Adapters

/-!
# The upper bound of the Higgsless classification (`new_ver2.tex` §3.1, result (i)–(vi))

**Statement.** For admissible factors, a charge-connected content and at least one factor, every
valid conformal flavor-free content with `n_h ≤ n_v` is on the paper's list (i)–(vi)
(`InPaperList`, `Higgsless/Upper/Paper.lean`) or has a certified non-trivial Higgs branch
(`HasHiggsWitness`, `Higgsless/Upper/Defs.lean`: an F-flat point over `ℤ[i]` of the actual
moment maps of all hypers, and a natural, local, gauge-invariant homogeneous polynomial of
positive degree that is non-zero there).

The proof splits the flavor-free catalogue (`hl_candidates_iff`) family by family:
* one factor (`FFSingle`) and rare (`FFRare`): items (i), (ii) of the list;
* `SU(2)` world, cycles, Dynkin/affine trees, trunks, sporadic: the cover statements
  `HL_SU2_cover`, `HL_cycle_cover`, `HL_ADE_cover`, `HL_trunk_cover`, `HL_sporadic_cover`
  (`HLCover F`: every member of `F` satisfying the hypotheses of the theorem is on the list or
  has a witness).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue HU

/-- **Cover statement for a family `F`**: every admissible, valid, conformal, charge-connected,
flavor-free content with `n_h ≤ n_v` in `F` is on the paper's list or has a Higgs witness. -/
def HLCover (F : List Factor → List SHyper → Prop) : Prop :=
  ∀ (fs : List Factor) (c : List SHyper), (∀ f ∈ fs, f.Adm) → ChargeConnected fs c →
    0 < fs.length → (∀ h ∈ c, Valid (gaugeOf fs) h) → Conformal (gaugeOf fs) c →
    FlavorFree fs c → NoMoreHypers fs c → F fs c → InPaperList fs c ∨ HasHiggsWitness fs c

/-- `A₁` class S (genus `≥ 3`) in every frame. -/
def HL_SU2_cover : Prop := HLCover InSU2World
/-- `SO(2n+2)–USp(2n)` loops, the `SO(8) × USp(6)` double edge, alternating `SO(6)–USp(4)` loops. -/
def HL_cycle_cover : Prop := HLCover FFCycle
/-- Flavor-free Dynkin/affine trees (contains (iii), (iv), (v)). -/
def HL_ADE_cover : Prop := HLCover FFADE
/-- Flavor-free `SO(8)–USp(6)` trunks. -/
def HL_trunk_cover : Prop := HLCover FFTrunk
/-- The 128 flavor-free sporadic skeleta (contains (vi)). -/
def HL_sporadic_cover : Prop := HLCover FFSporadic

/-- **The upper bound**, from the five cover statements. -/
theorem higgsless_upper_of (hS : HL_SU2_cover) (hC : HL_cycle_cover) (hA : HL_ADE_cover)
    (hT : HL_trunk_cover) (hP : HL_sporadic_cover)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hconn : ChargeConnected fs c) (hpos : 0 < fs.length)
    (h : (∀ h ∈ c, Valid (gaugeOf fs) h) ∧ Conformal (gaugeOf fs) c ∧ FlavorFree fs c ∧
      NoMoreHypers fs c) :
    InPaperList fs c ∨ HasHiggsWitness fs c := by
  obtain ⟨hv, hc, hff, hn⟩ := h
  obtain ⟨⟨_, hfam⟩, _⟩ := (hl_candidates_iff hfs hconn hpos).mp ⟨hv, hc, hff, hn⟩
  rcases hfam with h | h | h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact hS fs c hfs hconn hpos hv hc hff hn h
  · exact hC fs c hfs hconn hpos hv hc hff hn h
  · exact hA fs c hfs hconn hpos hv hc hff hn h
  · exact hT fs c hfs hconn hpos hv hc hff hn h
  · exact hP fs c hfs hconn hpos hv hc hff hn h

end Higgsless
end N2
