import Targets.HiggslessArms
import Targets.HiggslessDk
import Targets.HiggslessChains
import Targets.HiggslessChSp
import Targets.HiggslessExotic
import Targets.HiggslessMixE2
import Targets.HiggslessMixDtilde
import Targets.HiggslessDtildeDone
import Targets.HiggslessEtildeDone
import Targets.HiggslessSporadic
import Targets.HiggslessTrkHard
import Targets.HiggslessSU2
import N2Classification.Higgsless.Cover.SpJ
import N2Classification.Higgsless.Cover.SpJ2
import N2Classification.Higgsless.Cover.SpJ3
import N2Classification.Higgsless.Cover.SpJ4
import N2Classification.Higgsless.Cover.SpJ5
import N2Classification.Higgsless.Cover.SpJ6
import N2Classification.Higgsless.Cover.SpJ7
import N2Classification.Higgsless.Cover.SpJ8

/-!
# The upper bound from its remaining hypotheses (`hl_upper_open`)

One statement assembling every proved cover.  **`hl_upper_open`**: every admissible,
charge-connected, valid, conformal, flavor-free content with `n_h ≤ n_v` is on the paper's list
(`InPaperList`) or has a Higgs witness, *provided* the six hypotheses below hold.

| hypothesis | content |
|---|---|
| `SpoHOpen5` | sporadics S166, S185 in triality-mixed realisations; **proved**: `spo_hOpen5` (`hl_upper_open4`) |
| `adeH_mixEoM21` | irregular `Ẽ` member 21 with mixed `SO(8)`; **proved**: `mx2_adeH_mixEoM21` (`hl_upper_open3`) |
| `adeH_mixFinite` | finite Dynkin shapes with a non-uniform `SO(8)` triality frame; **proved**: `hl_mixFinite_ok` (`Targets/HiggslessMixFin.lean`), so **`hl_upper` has no hypothesis** |
| `hl_hDk` | classification of the `D_k` shapes (`cl_classifyShape`); **proved**: `hl_hDk_ok`, so `hl_upper_open5` takes the other five only |
| `ch_hCrest` | 22 `c = 6` chain families (ends #34, #37 against #11, #14, #20, #43); **proved**: `ch_hCrest_ok` (`hl_upper_open2`) |
| `hl_hSpOpen` | the literals of `fbSpRest` covered neither in `ChSp` nor in `Exotic` (`hlSpOpen`, 41); **proved**: `hl_hSpOpen_ok` (`Cover/SpJ.lean`, …, `SpJ8.lean`), so `hl_upper_open1` takes `adeH_mixFinite` only |

All six are proved; the final statement, with no hypothesis, is `hl_upper`
(`Targets/HiggslessMixFin.lean`).  The classification by shape needs no uniformity hypothesis
(`Classify/DtOK.lean`), and every family and literal has a witness in every triality frame.
-/

namespace N2
namespace Higgsless
open Semisimple Catalogue Quiver HU

/-- The `D_k` shapes. -/
def hl_hDk : Prop := cl_classifyShape (fun P => ∃ k, 4 ≤ k ∧ P = tri 1 1 (k - 3))

/-- The literals open on both routes (`ch_hSpRest_of`, `ex_hSpRest_of`). -/
def hlSpOpen : List Skeleton :=
  fbSpRest.filter fun s => !(chSpCov.contains s) && s != exF034 &&
    !(exLitCov.any fun i => s == fbSp i)

theorem hlSpOpen_length : hlSpOpen.length = 41 := by decide +kernel

def hl_hSpOpen : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ ∃ s ∈ hlSpOpen, Realizes s fs c)

/-- **`fb_hSpRest` from the literals open on both routes.** -/
theorem hl_hSpRest_of (h : hl_hSpOpen) : fb_hSpRest := by
  intro fs c hfs hconn hpos hv hcf hff hn ⟨hU, s, hs, hR⟩
  by_cases hc : chSpCov.contains s = true
  · exact Or.inr (ch_sp_wit (by simpa using hc) hfs hff hU hR)
  by_cases h34 : s = exF034
  · subst h34; exact Or.inl (ex_F034_paper hfs hff hR)
  by_cases hl : ∃ i ∈ exLitCov, s = fbSp i
  · obtain ⟨i, hi, rfl⟩ := hl
    exact Or.inr (ex_lit_wit hi hfs hff hR)
  · refine h fs c hfs hconn hpos hv hcf hff hn ⟨hU, s, List.mem_filter.mpr ⟨hs, ?_⟩, hR⟩
    have hl' : ∀ i ∈ exLitCov, ¬ s = fbSp i := fun i hi he => hl ⟨i, hi, he⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq]
    exact ⟨⟨by simpa using hc, h34⟩, fun i hi => hl' i hi⟩

/-- **`HL_ADE_cover` from its remaining hypotheses.** -/
theorem hl_ade_cover (h21 : adeH_mixEoM21) (hMF : adeH_mixFinite) (hD : hl_hDk)
    (hCr : ch_hCrest) (hSp : hl_hSpOpen) : HL_ADE_cover :=
  cl_ade_cover (mxu_mixedSO8ADE (mx2_adeH_mixEtilde h21) hMF) ub_adeH_dtB3
    (aff_adeH_etIrr_LE (so4_etOpenLE eo_etOpenRest_proved)) arm_classifyA' hD
    ex_hV1 ex_hV2 fb_hV3 fb_hV4 ex_hW (ch_hC hCr) (fb_hSp_of (hl_hSpRest_of hSp))

/-- **The upper bound from its six remaining hypotheses.** -/
theorem hl_upper_open (hSpo : SpoHOpen5) (h21 : adeH_mixEoM21) (hMF : adeH_mixFinite)
    (hD : hl_hDk) (hCr : ch_hCrest) (hSp : hl_hSpOpen)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hconn : ChargeConnected fs c) (hpos : 0 < fs.length)
    (h : (∀ h ∈ c, Valid (gaugeOf fs) h) ∧ Conformal (gaugeOf fs) c ∧ FlavorFree fs c ∧
      NoMoreHypers fs c) :
    InPaperList fs c ∨ HasHiggsWitness fs c :=
  higgsless_upper_of su2_cover mec_HL_cycle_cover (hl_ade_cover h21 hMF hD hCr hSp)
    r6_trunk_cover (spo_cover7 hSpo) hfs hconn hpos h

/-- **The `D_k` shapes from the plateau hypothesis** (`armD_classify'`,
`Targets/HiggslessDk.lean`).  A `D`-shaped member with a label `≥ 22` has a Higgs witness or
starts with the regular cap of (v) and is in `fa_skV1`, `fa_skV2`, `fa_skV4`, `fa_skW`, `skDn` or a
dual frame; one with all labels `≤ 21` has a Higgs witness, has `n_h > n_v`, realises a target
(`armD_tgt`), or its run from the centre enters the `USp(6) – SO(8)` plateau (`armD_hPlat`). -/
theorem hl_hDk_of (h : armD_hPlat) : hl_hDk := armD_classify' h

/-- **The upper bound**, with the `D_k` hypothesis reduced to the plateau hypothesis
`armD_hPlat`. -/
theorem hl_upper_open' (hSpo : SpoHOpen5) (h21 : adeH_mixEoM21) (hMF : adeH_mixFinite)
    (hDp : armD_hPlat) (hCr : ch_hCrest) (hSp : hl_hSpOpen)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hconn : ChargeConnected fs c) (hpos : 0 < fs.length)
    (h : (∀ h ∈ c, Valid (gaugeOf fs) h) ∧ Conformal (gaugeOf fs) c ∧ FlavorFree fs c ∧
      NoMoreHypers fs c) :
    InPaperList fs c ∨ HasHiggsWitness fs c :=
  hl_upper_open hSpo h21 hMF (hl_hDk_of hDp) hCr hSp hfs hconn hpos h

/-- **The `D_k` shapes are classified** (`armD_classify_ok`, `Targets/HiggslessDk.lean`): the
plateau hypothesis holds (`armD_hPlat_ok`, from `armD_plat`). -/
theorem hl_hDk_ok : hl_hDk := armD_classify_ok

/-- **The upper bound from its five remaining hypotheses.** -/
theorem hl_upper_open5 (hSpo : SpoHOpen5) (h21 : adeH_mixEoM21) (hMF : adeH_mixFinite)
    (hCr : ch_hCrest) (hSp : hl_hSpOpen)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hconn : ChargeConnected fs c) (hpos : 0 < fs.length)
    (h : (∀ h ∈ c, Valid (gaugeOf fs) h) ∧ Conformal (gaugeOf fs) c ∧ FlavorFree fs c ∧
      NoMoreHypers fs c) :
    InPaperList fs c ∨ HasHiggsWitness fs c :=
  hl_upper_open hSpo h21 hMF hl_hDk_ok hCr hSp hfs hconn hpos h

/-- **The upper bound from its four remaining hypotheses** (`SpoHOpen5` holds: `spo_hOpen5`,
`Targets/HiggslessSporadic.lean`). -/
theorem hl_upper_open4 (h21 : adeH_mixEoM21) (hMF : adeH_mixFinite)
    (hCr : ch_hCrest) (hSp : hl_hSpOpen)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hconn : ChargeConnected fs c) (hpos : 0 < fs.length)
    (h : (∀ h ∈ c, Valid (gaugeOf fs) h) ∧ Conformal (gaugeOf fs) c ∧ FlavorFree fs c ∧
      NoMoreHypers fs c) :
    InPaperList fs c ∨ HasHiggsWitness fs c :=
  hl_upper_open5 spo_hOpen5 h21 hMF hCr hSp hfs hconn hpos h

/-- **The upper bound from its three remaining hypotheses** (`adeH_mixEoM21` holds:
`mx2_adeH_mixEoM21`, `Targets/HiggslessMixE2.lean`). -/
theorem hl_upper_open3 (hMF : adeH_mixFinite) (hCr : ch_hCrest) (hSp : hl_hSpOpen)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hconn : ChargeConnected fs c) (hpos : 0 < fs.length)
    (h : (∀ h ∈ c, Valid (gaugeOf fs) h) ∧ Conformal (gaugeOf fs) c ∧ FlavorFree fs c ∧
      NoMoreHypers fs c) :
    InPaperList fs c ∨ HasHiggsWitness fs c :=
  hl_upper_open4 mx2_adeH_mixEoM21 hMF hCr hSp hfs hconn hpos h

/-- **The upper bound from its two remaining hypotheses** (`ch_hCrest` holds: `ch_hCrest_ok`,
`Targets/HiggslessChains.lean`, the `J₂` flow of `Cover/ChJ2.lean`). -/
theorem hl_upper_open2 (hMF : adeH_mixFinite) (hSp : hl_hSpOpen)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hconn : ChargeConnected fs c) (hpos : 0 < fs.length)
    (h : (∀ h ∈ c, Valid (gaugeOf fs) h) ∧ Conformal (gaugeOf fs) c ∧ FlavorFree fs c ∧
      NoMoreHypers fs c) :
    InPaperList fs c ∨ HasHiggsWitness fs c :=
  hl_upper_open3 hMF ch_hCrest_ok hSp hfs hconn hpos h

/-! ## The literals -/

/-- Literals with a small witness (`Cover/SpJ.lean`, `SpJ2.lean`, …, `SpJ8.lean`): an `so(3)` of
an `SO` centre (14, 16, 17, 22, 25, 26, 59), a triple of nilpotent elements with sum zero in an
`sp(4)`, `sp(6)` or `sp(10)` of a `USp` centre (40, 41, 42, 80, 83, 84, 85), or the `sl₂` of
`12 = 2 ⊗ 6` at an `SO(12)` with a local half-spinor (60–67, 70, 71) and its compression to
`SO(11)` (44–47, 49, 50), or the `sl₂` of `6 = 2 ⊗ 3` at a `USp(6)` with a local `½14′` (29, 58), or the same with two local
half-hypers (43, 48, 51–57; `ex_place_loc2`). -/
def hlSpJ : List Nat := [14, 25, 59, 16, 22, 17, 26, 40, 41, 42, 80, 85, 83, 84,
  60, 61, 62, 63, 64, 65, 66, 67, 70, 71, 44, 45, 46, 47, 49, 50, 29, 58,
  43, 48, 55, 51, 52, 53, 54, 56, 57]

theorem hl_spJ_wit {i : Nat} (hi : i ∈ hlSpJ) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hU : D4Uniform fs c)
    (hR : Realizes (fbSp i) fs c) : HasHiggsWitness fs c := by
  simp only [hlSpJ, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact spJ14_wit hfs hff hU hR
  · exact spJ25_wit hfs hff hU hR
  · exact spJ59_wit hfs hff hR
  · exact spJ16_wit hfs hff hU hR
  · exact spJ22_wit hfs hff hU hR
  · exact spJ17_wit hfs hff hU hR
  · exact spJ26_wit hfs hff hU hR
  · exact spJ40_wit hfs hff hU hR
  · exact spJ41_wit hfs hff hU hR
  · exact spJ42_wit hfs hff hU hR
  · exact spJ80_wit hfs hff hU hR
  · exact spJ85_wit hfs hff hU hR
  · exact spJ83_wit hfs hff hU hR
  · exact spJ84_wit hfs hff hU hR
  · exact spJ60_wit hfs hff hR
  · exact spJ61_wit hfs hff hR
  · exact spJ62_wit hfs hff hR
  · exact spJ63_wit hfs hff hR
  · exact spJ64_wit hfs hff hR
  · exact spJ65_wit hfs hff hR
  · exact spJ66_wit hfs hff hR
  · exact spJ67_wit hfs hff hR
  · exact spJ70_wit hfs hff hR
  · exact spJ71_wit hfs hff hR
  · exact spJ44_wit hfs hff hR
  · exact spJ45_wit hfs hff hR
  · exact spJ46_wit hfs hff hR
  · exact spJ47_wit hfs hff hR
  · exact spJ49_wit hfs hff hR
  · exact spJ50_wit hfs hff hR
  · exact spJ29_wit hfs hff hR
  · exact spJ58_wit hfs hff hR
  · exact spJ43_wit hfs hff hR
  · exact spJ48_wit hfs hff hR
  · exact spJ55_wit hfs hff hR
  · exact spJ51_wit hfs hff hR
  · exact spJ52_wit hfs hff hR
  · exact spJ53_wit hfs hff hR
  · exact spJ54_wit hfs hff hR
  · exact spJ56_wit hfs hff hR
  · exact spJ57_wit hfs hff hR

/-- The literals of `hlSpOpen` without those of `hlSpJ`. -/
def hlSpOpen2 : List Skeleton := hlSpOpen.filter fun s => !(hlSpJ.any fun i => s == fbSp i)

theorem hlSpOpen2_nil : hlSpOpen2 = [] := by decide +kernel

/-- **Remaining literals.** -/
def hl_hSpOpen2 : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ ∃ s ∈ hlSpOpen2, Realizes s fs c)

theorem hl_hSpOpen_of (h : hl_hSpOpen2) : hl_hSpOpen := by
  intro fs c hfs hconn hpos hv hcf hff hn ⟨hU, s, hs, hR⟩
  by_cases hl : ∃ i ∈ hlSpJ, s = fbSp i
  · obtain ⟨i, hi, rfl⟩ := hl
    exact Or.inr (hl_spJ_wit hi hfs hff hU hR)
  · refine h fs c hfs hconn hpos hv hcf hff hn ⟨hU, s, List.mem_filter.mpr ⟨hs, ?_⟩, hR⟩
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
    exact fun i hi he => hl ⟨i, hi, he⟩

/-- The upper bound from `adeH_mixFinite` and `hl_hSpOpen2` (which holds: `hl_hSpOpen2_ok`). -/
theorem hl_upper_open2' (hMF : adeH_mixFinite) (hSp : hl_hSpOpen2)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hconn : ChargeConnected fs c) (hpos : 0 < fs.length)
    (h : (∀ h ∈ c, Valid (gaugeOf fs) h) ∧ Conformal (gaugeOf fs) c ∧ FlavorFree fs c ∧
      NoMoreHypers fs c) :
    InPaperList fs c ∨ HasHiggsWitness fs c :=
  hl_upper_open2 hMF (hl_hSpOpen_of hSp) hfs hconn hpos h

/-- No literal is left. -/
theorem hl_hSpOpen2_ok : hl_hSpOpen2 := by
  intro fs c _ _ _ _ _ _ _ ⟨_, s, hs, _⟩
  rw [hlSpOpen2_nil] at hs
  exact absurd hs (by simp)

/-- **All the literals open on both routes have a Higgs witness.** -/
theorem hl_hSpOpen_ok : hl_hSpOpen := hl_hSpOpen_of hl_hSpOpen2_ok

/-- **The upper bound from its single remaining hypothesis `adeH_mixFinite`** (finite Dynkin
shapes with a non-uniform `SO(8)` triality frame). -/
theorem hl_upper_open1 (hMF : adeH_mixFinite)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hconn : ChargeConnected fs c) (hpos : 0 < fs.length)
    (h : (∀ h ∈ c, Valid (gaugeOf fs) h) ∧ Conformal (gaugeOf fs) c ∧ FlavorFree fs c ∧
      NoMoreHypers fs c) :
    InPaperList fs c ∨ HasHiggsWitness fs c :=
  hl_upper_open2 hMF hl_hSpOpen_ok hfs hconn hpos h

end Higgsless
end N2
