import Targets.HiggslessADE
import N2Classification.Higgsless.Mixed.Trunk
import N2Classification.Higgsless.Mixed.ADE
import N2Classification.Higgsless.Mixed.Insert
import N2Classification.Higgsless.Mixed.Cycle

/-!
# Triality-mixed `SO(8)` nodes: the trunk and `D̃₄` hypotheses discharged (branch `hl-mixed`)

* `mx_TrkHMix : TrkHMix` (**proved**): the three mixed-trunk patterns of `hl-trunk`
  (`Targets/HiggslessCover.lean`): the 4-valent `SO(8)` of `trkX0` on either side
  (`mx_trk_X0L`, `mx_trk_X0R`, via the split star `mx_star_witness`), and the `D̃` chains with
  two `SO(8)` ends for every `k` (`mx_trk_Doo`).  In fact every realisation of these trunk
  shapes is covered, uniform or not.
* `cov_trunk_cover' : TrkHU6 → HL_trunk_cover`.
* `mx_so8MixStar : adeH_so8MixStar` (**proved**, every rank).
* `mx_mixDt0 : adeH_mixDt0` (**proved**), via `ade_dt0_of` and `mx_ade_star_witness`.

The remaining hypotheses of `HL_trunk_cover` and of `MixedSO8ADE` are listed in
`docs/HIGGSLESS_MIXED.md`.
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue HU

theorem mx_mem2 {x : Skeleton} (h : x ∈ [trkE1, trkE4]) : x = trkE1 ∨ x = trkE4 := by
  simpa using h

theorem mx_DEnd {x : Skeleton} (h : x ∈ [trkE1, trkE4]) : TrkDEnd x := by
  rcases mx_mem2 h with rfl | rfl
  · exact trk_E1_DEnd
  · exact trk_E4_DEnd

/-- **`TrkHMix` holds.** -/
theorem mx_TrkHMix : TrkHMix := by
  refine ⟨?_, ?_, ?_⟩
  · intro fs c hfs _ _ _ _ hff _ ⟨eb, L, hcase, D, _⟩
    right
    rcases hcase with ⟨heb, hL⟩ | ⟨heb, hL⟩
    · have heb' := heb
      rw [trk_ffSO8] at heb'
      have hB0 : kindAt eb 0 = kc (L + 1) := by
        unfold kc; rw [if_pos (by omega)]
        rcases trk_mem3 heb' with rfl | rfl | rfl <;> rfl
      have hb : 0 < eb.nodes.length := by rcases trk_mem3 heb' with rfl | rfl | rfl <;> decide
      exact mx_trk_X0L hB0 hb hfs hff D
    · obtain ⟨hk0, hb⟩ := trk_ffUSp6_kind eb heb
      have hB0 : kindAt eb 0 = kc (L + 1) := by
        rw [hk0]; unfold kc; rw [if_neg (by omega)]
      exact mx_trk_X0L hB0 hb hfs hff D
  · intro fs c hfs _ _ _ _ hff _ ⟨ea, hea, L, hL, D, _⟩
    right
    rcases mx_mem2 hea with rfl | rfl
    · exact mx_trk_X0R rfl (by decide) hL hfs hff D
    · exact mx_trk_X0R rfl (by decide) hL hfs hff D
  · intro fs c hfs _ _ _ _ hff _ ⟨ea, hea, eb, heb, k, D, _⟩
    exact Or.inr (mx_trk_Doo (mx_DEnd hea) (mx_DEnd heb) k hfs hff D)

/-- **`HL_trunk_cover` from `TrkHU6` alone.** -/
theorem cov_trunk_cover' (hU6 : TrkHU6) : HL_trunk_cover := cov_trunk_cover mx_TrkHMix hU6

/-- **`MixedSO8Trunk` from `TrkHU6` alone.** -/
theorem mx_mixedSO8Trunk (hU6 : TrkHU6) : MixedSO8Trunk := trk_mixed_cover mx_TrkHMix hU6

/-- **`adeH_so8MixStar` holds** (every rank, any `8`s). -/
theorem mx_so8MixStar : adeH_so8MixStar := by
  intro s fs c hfs hff hR i ks js H _
  obtain ⟨D⟩ := realData_of hR
  exact mx_star_witness D hfs hff H

/-- **`adeH_mixDt0` holds.** -/
theorem mx_mixDt0 : adeH_mixDt0 := by
  intro fs c hfs _ _ _ _ hff _ ⟨⟨s, hb, hf, ⟨P, hP, hS⟩, hR⟩, _⟩
  subst hP
  exact Or.inr (mx_dt0 hfs hff hb hf hS hR)

/-- `MixedSO8ADE` from the three remaining mixed shapes. -/
theorem mx_mixedSO8ADE (h1 : adeH_mixDtilde) (h2 : adeH_mixEtilde) (h3 : adeH_mixFinite) :
    MixedSO8ADE := ade_mixed_of mx_mixDt0 h1 h2 h3

/-- The trunk cover, conditional only on the six hard `USp(6)` ends (`TrkHU6Hard`):
mixed-triality members via `mx_TrkHMix`, the other ten ends via `tk_trkHU6`. -/
theorem cov_trunk_cover'' (hH : TrkHU6Hard) : HL_trunk_cover :=
  cov_trunk_cover' (tk_trkHU6 hH)

/-- **`MixedSO8Cyc` holds** (branch `ub-mech`, `Mixed/Cycle.lean`): loops of length `2k ≥ 4` via
`TrkPat.mx_split` on the `CovLoop` placement with the reference configuration `mlC`; the double
edge `soUspLoop 3 1` by a direct `CPat` of `mlQ 1` and `mx_witness`. -/
theorem mec_MixedSO8Cyc : MixedSO8Cyc := by
  intro fs c hfs _ _ _ _ hff _ ⟨hF, _⟩
  exact Or.inr (mec_cycle_witness hfs hff hF)

/-- **`HL_cycle_cover` holds unconditionally.** -/
theorem mec_HL_cycle_cover : HL_cycle_cover := cov_cycle_cover mec_MixedSO8Cyc

end Higgsless
end N2
