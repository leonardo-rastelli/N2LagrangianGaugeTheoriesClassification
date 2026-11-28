import Targets.HiggslessADE
import N2Classification.Higgsless.Cover.FinIrrPl

/-!
# Irregular finite shapes: the extended-graph `D̃` placements (branch `ub-finirr`, `fir_`)

`adeH_finIrr` (finite `A, D, E` effective shape, flavor-free, not regular, not a dual frame) is
reduced to the members **without** a placed `D̃` pattern of the extended graph:

* `fir_DtPlaced fs c`: some realisation `s` of `(fs, c)` carries a placement `FirPl` of
  `patQ (D̃_M) (dtT b0 M) (dtD b0 M)` (any `M`, both end types; `M = 0` is the `D̃₄` star), whose
  virtual `SO(1)` leaves are residual `½□` (the paper's `1`-gon leaves), with local `SO(8)`
  uniformity on the real pattern edges (`FirPl.Uni`, automatic under `D4Uniform`).
* `fir_DtPlaced_wit` (**proved**, all `M`, all ranks): such members have a Higgs witness
  (`ade_dtW`, `pm_Dtuu`, `pm_Dtuo`, `pm_Dtoo`, `wD4u`, `wD4o`, padded by `Witness.ofEmb`).
* `adeH_finIrrOpen`: the remaining hypothesis.  `adeH_finIrr_of_open`: it implies `adeH_finIrr`.
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue Quiver HU

/-- **A placed `D̃` (or `D̃₄` star) pattern of the extended graph.** -/
def fir_DtPlaced (fs : List Factor) (c : List SHyper) : Prop :=
  ∃ (s : Skeleton) (b0 : Bool) (M : Nat) (F : FirPl s (dtilde M) (dtT b0 M) (dtD b0 M))
    (D : RealData s fs c), D.ResEq ∧ F.Uni D

theorem fir_DtPlaced_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (h : fir_DtPlaced fs c) : HasHiggsWitness fs c := by
  obtain ⟨_, _, _, F, D, hD, hu⟩ := h
  exact fir_dt_witness' F hfs hff D hD hu

/-- `fir_DtPlaced` from a realisation and a placement, under `D4Uniform`. -/
theorem fir_DtPlaced_of {fs : List Factor} {c : List SHyper} {s : Skeleton} (hR : Realizes s fs c)
    (hU : D4Uniform fs c) {b0 : Bool} {M : Nat} (F : FirPl s (dtilde M) (dtT b0 M) (dtD b0 M)) :
    fir_DtPlaced fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  exact ⟨s, b0, M, F, D, hD, F.uni_of D hU⟩

/-- **Hypothesis: irregular finite members with no placed `D̃` of the extended graph.** -/
def adeH_finIrrOpen : Prop :=
  HLCover (fun fs c => ¬ IsDualFrameV fs c ∧ (∃ s P, budgetOK s = true ∧ ffB s = true ∧
    IsFiniteADE P ∧ EffShape s P ∧ Realizes s fs c ∧ ¬ fin_Reg s) ∧ ¬ fir_DtPlaced fs c)

/-- **`adeH_finIrr` from the open members.** -/
theorem adeH_finIrr_of_open (h : adeH_finIrrOpen) : adeH_finIrr := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨hd, hA⟩
  by_cases hp : fir_DtPlaced fs c
  · exact Or.inr (fir_DtPlaced_wit hfs hff hp)
  · exact h fs c hfs hconn hpos hv hc hff hn ⟨hd, hA, hp⟩

/-- **`HL_ADE_cover`** with the finite shapes reduced to `adeH_finIrrOpen`. -/
theorem cov_ade_cover_finOpen (hM : MixedSO8ADE) (hB3 : adeH_dtB3) (hE : adeH_etIrr)
    (hF : adeH_finIrrOpen) : HL_ADE_cover :=
  cov_ade_cover_fin hM hB3 hE (adeH_finIrr_of_open hF)

end Higgsless
end N2
