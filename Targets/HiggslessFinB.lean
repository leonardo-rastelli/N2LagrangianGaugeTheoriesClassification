import Targets.HiggslessFinIrrFam
import N2Classification.Higgsless.Cover.FbFam
import N2Classification.Higgsless.Cover.FbChain
import N2Classification.Higgsless.Cover.FbSp

/-!
# Branch `ub-finB` (`fb_`): the witness half of `adeH_finIrrOpen`

Discharges `ub-finA`'s family hypotheses (`Targets/HiggslessFinIrrFam.lean`):

* `fb_hV3 : fa_hV3` — `fa_skV3 k` (`USp(8)+½□[G₂]` tail, `m = 4k`, `k ≥ 3`): the extended graph
  with the `G₂` drawn as an `SO(7)` leaf is `D̃_{2k−4}`; `FirPl` with role `g2F` (`Cover/FbG2.lean`).
* `fb_hV4 : fa_hV4` — `fa_skV4 k b` (family (c)): `pm_spinC (k − 2)` placed by a relabelling
  (`Cover/FbSpinC.lean`, `Cover/FbFam.lean`).
* `fb_hC_of : fb_hCrest → fa_hC` — the `c = 6` chains with an end gadget in `fbEasy` (13 of the 19)
  and `L ≥ 1`, or a spinor end `0–4, 6` and any `L`, through the catalogue end witnesses
  (`Cover/FbChain.lean`, `Cover/FbEmb.lean`).
* `fb_hSp_of : fb_hSpRest → fa_hSp` — seven literals placed with existing witnesses
  (`Cover/FbSp.lean`).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue HU

/-- **`fa_hV3` holds.** -/
theorem fb_hV3 : fa_hV3 := by
  intro fs c hfs _ _ _ _ hff _ ⟨hU, k, hk, hR⟩
  exact Or.inr (fb_V3_wit hk hfs hff hU hR)

/-- **`fa_hV4` holds.** -/
theorem fb_hV4 : fa_hV4 := by
  intro fs c hfs _ _ _ _ hff _ ⟨_, k, b, hk, hR⟩
  exact Or.inr (fb_V4_wit hk b hfs hff hR)

/-- **Remaining `c = 6` chains**: no end in `fbEasy0` (spinor gadgets `0–4, 6`, witnesses avoiding
the trunk `SO(8)`), and `L = 0` or no end in `fbEasy` (the gadgets `5, 7, 8, 14, 16, 17`: `T1`, `T2`,
`T2'` through the spinor or the vector, are left). -/
def fb_hCrest : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ ∃ L a b, fa_cOK L a b ∧ a ∉ fbEasy0 ∧ b ∉ fbEasy0 ∧
    (L = 0 ∨ (a ∉ fbEasy ∧ b ∉ fbEasy)) ∧ Realizes (fa_skC L a b) fs c)

/-- **`fa_hC` from the remaining chains** (`fb_C_wit`, `fb_C_endA0`, `fb_C_endB0`). -/
theorem fb_hC_of (h : fb_hCrest) : fa_hC := by
  intro fs c hfs hconn hpos hv hcf hff hn ⟨hU, L, a, b, hok, hR⟩
  by_cases ha0 : a ∈ fbEasy0
  · exact Or.inr (fb_C_endA0 ha0 hfs hff hR)
  by_cases hb0 : b ∈ fbEasy0
  · exact Or.inr (fb_C_endB0 hb0 hfs hff hR)
  by_cases hL : L = 0
  · exact h fs c hfs hconn hpos hv hcf hff hn ⟨hU, L, a, b, hok, ha0, hb0, Or.inl hL, hR⟩
  · by_cases he : a ∈ fbEasy ∨ b ∈ fbEasy
    · exact Or.inr (fb_C_wit (by omega) he hfs hff hR)
    · exact h fs c hfs hconn hpos hv hcf hff hn
        ⟨hU, L, a, b, hok, ha0, hb0, Or.inr ⟨fun h' => he (Or.inl h'), fun h' => he (Or.inr h')⟩, hR⟩

/-- The literals of `fa_spSk` not placed here (79 of 86). -/
def fbSpRest : List Skeleton := fa_spSk.filter fun s => !(fbSpCov.contains s)

theorem fb_spRest_length : fbSpRest.length = 79 := by decide +kernel

/-- **Remaining literals.** -/
def fb_hSpRest : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ ∃ s ∈ fbSpRest, Realizes s fs c)

/-- **`fa_hSp` from the remaining literals** (`fb_sp_wit`: `F033, F035, F038, F039, F068, F069,
F072`). -/
theorem fb_hSp_of (h : fb_hSpRest) : fa_hSp := by
  intro fs c hfs hconn hpos hv hcf hff hn ⟨hU, s, hs, hR⟩
  by_cases hc : fbSpCov.contains s = true
  · exact Or.inr (fb_sp_wit (by simpa using hc) hfs hff hU hR)
  · exact h fs c hfs hconn hpos hv hcf hff hn
      ⟨hU, s, List.mem_filter.mpr ⟨hs, by simpa using hc⟩, hR⟩

end Higgsless
end N2
