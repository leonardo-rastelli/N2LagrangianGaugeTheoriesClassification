import Targets.HiggslessMixed
import N2Classification.Higgsless.Cover.NhCount

/-!
# Branch `ub-mech` (`mec_`)

* `mec_MixedSO8Cyc`, `mec_HL_cycle_cover` (`Targets/HiggslessMixed.lean`): **`HL_cycle_cover`
  holds unconditionally.**
* `n_h > n_v` members (`Cover/NhCount.lean`): `mecNV s = n_v` and `mecNH2 s ≤ 2 n_h` for every
  flavor-free realisation of a half-edge skeleton; a member with `2 · mecNV < mecNH2` (`mecGT`)
  never satisfies `NoMoreHypers`.  `mecLE L` keeps the other members.
  - `adeH_etOpen_of_LE`: `adeH_etOpen` reduces to the 6 members of `mecLE etOpenSk` (indices
    3, 9, 12, 15, 18, 21 of `members.json`); the 16 others have `n_h > n_v`.
  - `mec_adeH_dtOpen`: **`adeH_dtOpen` holds** (both `D̃₈` members have `n_h > n_v`; the
    `USp(6)` fill `½ 14'` is bounded below by the table ratio bound `mecFillF`).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue HU

/-- **Reduction of a member hypothesis to its members that can satisfy `n_h ≤ n_v`.** -/
theorem mec_cover_LE {L : List Skeleton} {Q : List Factor → List SHyper → Prop}
    (h : HLCover (fun fs c => Q fs c ∧ ∃ t ∈ mecLE L, Realizes t fs c)) :
    HLCover (fun fs c => Q fs c ∧ ∃ t ∈ L, Realizes t fs c) := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨hQ, t, ht, hR⟩
  rcases mec_mem_LE ht with hg | hl
  · exact absurd hn (mec_not_nmh_of hg hfs hff hR)
  · exact h fs c hfs hconn hpos hv hc hff hn ⟨hQ, t, hl, hR⟩

/-- The irregular `Ẽ` members without a witness that can have `n_h ≤ n_v` (6 of 22). -/
def adeH_etOpenLE : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ ∃ t ∈ mecLE etOpenSk, Realizes t fs c)

theorem mec_etOpenLE_len : (mecLE etOpenSk).length = 6 := by decide +kernel

/-- **`adeH_etOpen` from its 6 `n_h ≤ n_v` members.** -/
theorem adeH_etOpen_of_LE (h : adeH_etOpenLE) : adeH_etOpen := mec_cover_LE h

theorem mec_dtOpenLE_nil : mecLE dtOpenSk = [] := by decide +kernel

/-- **`adeH_dtOpen` holds**: both members (`D̃₈`, a `USp(6)` with `½ 14'`) have `n_h > n_v`. -/
theorem mec_adeH_dtOpen : adeH_dtOpen := by
  refine mec_cover_LE ?_
  intro _ _ _ _ _ _ _ _ _ ⟨_, t, ht, _⟩
  rw [mec_dtOpenLE_nil] at ht; exact absurd ht (by simp)

end Higgsless
end N2
