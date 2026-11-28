import Targets.HiggslessUpper
import N2Classification.Higgsless.Cover.Cycle
import N2Classification.Higgsless.Cover.TrunkLocal
import N2Classification.Higgsless.Cover.TrunkEnds

/-!
# Cover statements of the Higgsless upper bound (branch `hl-cover`)

**Triality-mixed `SO(8)` nodes.** A realisation may let an `SO(8)` factor act through two
different `8`s on different hypers (`¬ D4Uniform`). Those cases are split off as
`MixedSO8Cyc`, `MixedSO8Trunk`, `MixedSO8ADE` (witnesses through mixed nodes: branch
`hl-exact`); every cover theorem here proves the `D4Uniform` cases.

* `cov_cycle_cover : MixedSO8Cyc → HL_cycle_cover`.
* `trk_uniform_cover : TrkHU6 → HLCover (FFTrunk ∧ D4Uniform)`,
  `trk_mixed_cover : TrkHMix → TrkHU6 → MixedSO8Trunk`,
  `cov_trunk_cover : TrkHMix → TrkHU6 → HL_trunk_cover` (branch `hl-trunk`).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue HU

/-- Mixed-`SO(8)` cycles (includes the double edge `soUspLoop 3 1`, which is never uniform). -/
def MixedSO8Cyc : Prop := HLCover (fun fs c => FFCycle fs c ∧ ¬ D4Uniform fs c)
/-- Mixed-`SO(8)` trunks. -/
def MixedSO8Trunk : Prop := HLCover (fun fs c => FFTrunk fs c ∧ ¬ D4Uniform fs c)
/-- Mixed-`SO(8)` Dynkin/affine trees. -/
def MixedSO8ADE : Prop := HLCover (fun fs c => FFADE fs c ∧ ¬ D4Uniform fs c)
/-- All mixed-`SO(8)` cases. -/
def MixedSO8Hyp : Prop := MixedSO8Cyc ∧ MixedSO8Trunk ∧ MixedSO8ADE

/-- **`HL_cycle_cover`**, the uniform cases proved: `SO(2n+2) – USp(2n)` loops of length
`2k ≥ 4` and alternating `SO(6) – USp(4)` loops carry `loop_witness`; the double edge
`SO(8) × USp(6)` is never uniform. -/
theorem cov_cycle_cover (hM : MixedSO8Cyc) : HL_cycle_cover := by
  intro fs c hfs hconn hpos hv hc hff hn hF
  by_cases hU : D4Uniform fs c
  · right
    obtain ⟨s, hs, hR⟩ := hF
    rcases hs with ⟨n, k, hn2, hk, rfl⟩ | rfl | ⟨w, hw, hm, ht, rfl⟩
    · exact cov_soUsp_witness hn2 hk hfs hff hU hR
    · exact (cov_loop31_not_uniform hfs hR hff hU).elim
    · obtain ⟨sh, hsh⟩ := cov_mix_sh hm ht hw
      exact (cov_mixLoopL w sh hw (cov_mix_even hm ht (by omega)) hsh).witness hfs hff hU hR
  · exact hM fs c hfs hconn hpos hv hc hff hn ⟨hF, hU⟩

/-! ## Trunks (branch `hl-trunk`, `Cover/Trunk.lean`) -/

/-- **Hypothesis: mixed `SO(8)` nodes of the trunk patterns** (mixed-triality witnesses):
1. the `SO(8)` of `SO(8)[SU(2)³]` (left end), acting through two different `8`s on its four
   edges, any partner end, any `L`;
2. the same `SO(8)` as the right end of an `SO(8) – SO(8)` trunk;
3. any mixed `SO(8)` of an `SO(8) – SO(8)` trunk with ends `SO(8)[SU(2), USp(4)…]`. -/
def TrkHMix : Prop :=
  HLCover (fun fs c => ∃ eb L, ((eb ∈ ffSO8 ∧ L % 2 = 1) ∨ (eb ∈ ffUSp6 ∧ L % 2 = 0)) ∧
    ∃ D : RealData (trunk trkX0 eb L) fs c, TrkPat.MixedAt _ D 0) ∧
  HLCover (fun fs c => ∃ ea ∈ [trkE1, trkE4], ∃ L, L % 2 = 1 ∧
    ∃ D : RealData (trunk ea trkX0 L) fs c, TrkPat.MixedAt _ D (ea.nodes.length + L)) ∧
  HLCover (fun fs c => ∃ ea ∈ [trkE1, trkE4], ∃ eb ∈ [trkE1, trkE4], ∃ k,
    ∃ D : RealData (trunk ea eb (2 * k + 1)) fs c, ∃ i, TrkPat.MixedAt _ D i)

/-- **Hypothesis: the `USp(6)`-end families with an end `SO(8)[SU(2), USp(4)…]`** (`trkU6Open`: the
16 flavor-free `USp(6)` ends without a local witness here). -/
def TrkHU6 : Prop :=
  HLCover (fun fs c => ∃ ea ∈ [trkE1, trkE4], ∃ eb ∈ trkU6Open, ∃ L, L % 2 = 0 ∧
    Realizes (trunk ea eb L) fs c)

theorem trk_U6 (hU6 : TrkHU6) {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hconn : ChargeConnected fs c) (hpos : 0 < fs.length) (hv : ∀ h ∈ c, Valid (gaugeOf fs) h)
    (hc : Conformal (gaugeOf fs) c) (hff : FlavorFree fs c) (hn : NoMoreHypers fs c)
    (h : ∃ ea ∈ [trkE1, trkE4], ∃ eb ∈ ffUSp6, ∃ L, L % 2 = 0 ∧ Realizes (trunk ea eb L) fs c) :
    InPaperList fs c ∨ HasHiggsWitness fs c := by
  obtain ⟨ea, hea, eb, heb, L, hL, hR⟩ := h
  rcases trk_U6_split heb with h | h
  · exact hU6 fs c hfs hconn hpos hv hc hff hn ⟨ea, hea, eb, h, L, hL, hR⟩
  · exact Or.inr (trk_U6_local h hfs hff hR)

/-- **Uniform trunks**: every `D4Uniform` member is covered, given `TrkHU6`. -/
theorem trk_uniform_cover (hU6 : TrkHU6) : HLCover (fun fs c => FFTrunk fs c ∧ D4Uniform fs c) := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨hT, hU⟩
  rcases trk_cases hfs hff hT with h | ⟨_, _, _, _, hm⟩ | ⟨_, _, _, _, _, hm⟩ |
      ⟨_, _, _, _, _, _, _, hm⟩ | h
  · exact Or.inr h
  · exact (trk_not_mixed hU hm).elim
  · exact (trk_not_mixed hU hm).elim
  · exact (trk_not_mixed hU hm).elim
  · exact trk_U6 hU6 hfs hconn hpos hv hc hff hn h

/-- **`MixedSO8Trunk`** from the two hypotheses. -/
theorem trk_mixed_cover (hM : TrkHMix) (hU6 : TrkHU6) : MixedSO8Trunk := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨hT, _⟩
  rcases trk_cases hfs hff hT with h | h | h | h | h
  · exact Or.inr h
  · exact hM.1 fs c hfs hconn hpos hv hc hff hn h
  · exact hM.2.1 fs c hfs hconn hpos hv hc hff hn h
  · exact hM.2.2 fs c hfs hconn hpos hv hc hff hn h
  · exact trk_U6 hU6 hfs hconn hpos hv hc hff hn h

/-- **`HL_trunk_cover`** from the two hypotheses. -/
theorem cov_trunk_cover (hM : TrkHMix) (hU6 : TrkHU6) : HL_trunk_cover := by
  intro fs c hfs hconn hpos hv hc hff hn hT
  by_cases hU : D4Uniform fs c
  · exact trk_uniform_cover hU6 fs c hfs hconn hpos hv hc hff hn ⟨hT, hU⟩
  · exact trk_mixed_cover hM hU6 fs c hfs hconn hpos hv hc hff hn ⟨hT, hU⟩

/-! ## `TrkHU6` reduced (branch `hl-trunk2`, `Cover/TrunkLeaf.lean`, `Cover/TrunkEnds.lean`)

Ten of the sixteen ends of `trkU6Open` carry an end-local witness on the end with the adjacent
trunk `SO(8)` (`TkEnd`, with residual `½□` leaves: `tk_leaf`), valid for both partners, every even
`L`, uniform or mixed triality: `#6, #7` (`s6_wE6/7`), `#17` (`s6_wE17`, `𝟓` in the content
basis), `#26` (`ex_wG2E26`), `#30` (`P2`), `#28, #29, #31, #39, #40` (new, `ends_half.py`).  What
remains are the ends `#11, #14, #20, #34, #37, #43`. -/

/-- **Hypothesis: the six remaining `USp(6)` ends** (`tkU6Hard` = ends `#11, #14, #20, #34, #37,
#43`, i.e. `usp6Ends` indices `10, 13, 19, 33, 36, 42`) with partner `SO(8)[SU(2), USp(4)…]`. -/
def TrkHU6Hard : Prop :=
  HLCover (fun fs c => ∃ ea ∈ [trkE1, trkE4], ∃ eb ∈ tkU6Hard, ∃ L, L % 2 = 0 ∧
    Realizes (trunk ea eb L) fs c)

/-- **`TrkHU6` from the six remaining ends.** -/
theorem tk_trkHU6 (hH : TrkHU6Hard) : TrkHU6 := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨ea, hea, eb, heb, L, hL, hR⟩
  rcases tk_open_mem heb with h | h
  · exact Or.inr (tk_done_witness hea h hL hfs hff hR)
  · exact hH fs c hfs hconn hpos hv hc hff hn ⟨ea, hea, eb, h, L, hL, hR⟩

/-- **`HL_trunk_cover`** from `TrkHMix` and the six remaining ends. -/
theorem cov_trunk_cover_hard (hM : TrkHMix) (hH : TrkHU6Hard) : HL_trunk_cover :=
  cov_trunk_cover hM (tk_trkHU6 hH)

end Higgsless
end N2
