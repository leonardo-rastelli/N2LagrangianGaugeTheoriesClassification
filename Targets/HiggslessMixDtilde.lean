import Targets.HiggslessADE
import Targets.HiggslessMixed
import N2Classification.Higgsless.Mixed.DtAllMain

/-!
# `adeH_mixDtilde`: `D̃_{L+5}` with triality-mixed `SO(8)` nodes (branch `ub-mixd`, `mxd_`)

`mxd_dtilde_witness` (`Mixed/DtMix.lean`): every flavor-free `D̃_{M+4}` realisation (`M ≥ 1`,
every rank, every length) **without a mixed `SO(7)`** has a Higgs witness, whatever `8`s its
`SO(8)` nodes use.  So `adeH_mixDtilde` reduces to the members that also have a mixed `SO(7)`
(`mxdH_dtB3`, the mixed-`SO(8)` analogue of `adeH_dtB3`).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue Quiver HU

/-- **Hypothesis: `D̃_{L+5}` with a mixed `SO(8)` and a mixed `SO(7)`** (an `SO(7)` acting through
`7` on some edges and `8_s` on others), not `D4Uniform`. -/
def mxdH_dtB3 : Prop :=
  HLCover (fun fs c => ¬ D4Uniform fs c ∧ ∃ s L, budgetOK s = true ∧ ffB s = true ∧
    EffShape s (dtilde (L + 1)) ∧ Realizes s fs c ∧ ¬ ade_NoMixB3 s)

/-- **`adeH_mixDtilde` from the mixed-`SO(7)` members.** -/
theorem mxd_adeH_mixDtilde (h : mxdH_dtB3) : adeH_mixDtilde := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨⟨s, hb, hf, ⟨P, ⟨L, hP⟩, hS⟩, hR⟩, hU⟩
  subst hP
  by_cases hB : ade_NoMixB3 s
  · exact Or.inr (mxd_dtilde_witness hfs hff hb hf hS (by omega) hR hB)
  · exact h fs c hfs hconn hpos hv hc hff hn ⟨hU, s, L, hb, hf, hS, hR, hB⟩

/-- The uniform `D̃_{L+5}` members without a mixed `SO(7)` again, now without `ade_DtW`'s `δ`
ranks: `mxd_dtilde_witness` does not use `D4Uniform`. -/
theorem mxd_dtilde_noMixB3 : HLCover (fun fs c => ∃ s L, budgetOK s = true ∧ ffB s = true ∧
    EffShape s (dtilde (L + 1)) ∧ Realizes s fs c ∧ ade_NoMixB3 s) := by
  intro fs c hfs _ _ _ _ hff _ ⟨s, L, hb, hf, hS, hR, hB⟩
  exact Or.inr (mxd_dtilde_witness hfs hff hb hf hS (by omega) hR hB)

/-! ## Every `D̃_{L+5}` member (`Mixed/DtAllMain.lean`, `mxu_dtilde_witness`)

The `SO(8)` and `SO(7)` vertices are split edge by edge; the `2δ` path block `Y` and the four
`USp(2)` leaf blocks have isometric Gaussian-integer transports that serve both for triality
(`8_v → 8_±`) and for `Spin(7)` (`7 → 8_s`), so no uniformity of any kind is needed. -/

/-- **`adeH_mixDtilde` holds.** -/
theorem mxu_adeH_mixDtilde : adeH_mixDtilde := by
  intro fs c hfs _ _ _ _ hff _ ⟨⟨s, hb, hf, ⟨P, ⟨L, hP⟩, hS⟩, hR⟩, _⟩
  subst hP
  exact Or.inr (mxu_dtilde_witness hfs hff hb hf hS (by omega) hR)

/-- **`mxdH_dtB3` holds** (so the reduction above is unconditional too). -/
theorem mxu_mxdH_dtB3 : mxdH_dtB3 := by
  intro fs c hfs _ _ _ _ hff _ ⟨_, s, L, hb, hf, hS, hR, _⟩
  exact Or.inr (mxu_dtilde_witness hfs hff hb hf hS (by omega) hR)

/-- **`adeH_dtB3` holds** (uniform `D̃` members with a mixed `SO(7)`, leaf or path type). -/
theorem mxu_adeH_dtB3 : adeH_dtB3 := by
  intro fs c hfs _ _ _ _ hff _ ⟨_, s, L, hb, hf, hS, hR, _⟩
  exact Or.inr (mxu_dtilde_witness hfs hff hb hf hS (by omega) hR)

/-- **`adeH_dtilde` holds.** -/
theorem mxu_adeH_dtilde : adeH_dtilde := ade_dtilde_cover mxu_adeH_dtB3

/-- `MixedSO8ADE` from the two remaining mixed shapes. -/
theorem mxu_mixedSO8ADE (h2 : adeH_mixEtilde) (h3 : adeH_mixFinite) : MixedSO8ADE :=
  mx_mixedSO8ADE mxu_adeH_mixDtilde h2 h3

end Higgsless
end N2
