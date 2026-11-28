import Targets.HiggslessMixed
import N2Classification.Higgsless.Mixed.HardData43
import N2Classification.Higgsless.Mixed.HardData6X

/-!
# The hard `USp(6)` trunk ends (branch `ub-trkhard3`)

`TrkHU6Hard` (`Targets/HiggslessCover.lean`) covers the trunks
`SO(8)[SU(2), USp(4)…] – USp(6) – (SO(8) – USp(6))^k – eb`, `eb ∈ tkU6Hard` (ends
`#11, #14, #20, #34, #37, #43`), partner `trkE1` or `trkE4`, every even `L`.

* **Proved** (`th3_hard3`, `Mixed/HardData.lean`): the six families `#11, #14, #20` × partners,
  every `L`, every realisation (any `8`s at every `SO(8)` factor): the absorber of
  `scripts/trkhard2/b11hand.py` against the trunk block `mxY` (`YJYᵀ = 8P`), split `SO(8)` copies
  (`LPat.mx_selSplit`, `Mixed/SplitEx.lean`), trunk insertion (`th3_trunk_witness`,
  `Mixed/TrunkIns.lean`).
* **Proved** (`th3_hard43`, `Mixed/HardData43.lean`): end `#43` × partners, with its `SO(4)` node
  (`B43_1.pkl`): the `LPat4` versions `LPat4.mx_split4` (`Mixed/Split4.lean`) and
  `th3_trunk_witness4` (`Mixed/TrunkIns4.lean`).
* **Proved** (`r6_TrkHU6Rank6`, branch `ub-rank6`): `TrkHU6Rank6` (ends `#34, #37` × partners)
  with the rank-6 trunk block `r6_Y` (`Y J Yᵀ = s²(P + R)`), `Mixed/HardData6*.lean`,
  `Mixed/Split4X.lean`, data `scripts/rank6/`.  Hence `r6_TrkHU6Hard` and `r6_trunk_cover`
  (`HL_trunk_cover`) unconditionally.
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue HU

/-- End `#34`. -/
def th3_U34 : Skeleton := usp6Ends.getD 33 ⟨[], []⟩
/-- End `#37`. -/
def th3_U37 : Skeleton := usp6Ends.getD 36 ⟨[], []⟩

/-- **Hypothesis: the rank-6 families** `#34, #37` × `trkE1, trkE4`. -/
def TrkHU6Rank6 : Prop :=
  HLCover (fun fs c => ∃ ea ∈ [trkE1, trkE4], ∃ eb ∈ [th3_U34, th3_U37], ∃ L, L % 2 = 0 ∧
    Realizes (trunk ea eb L) fs c)

theorem th3_hard_mem {eb : Skeleton} (h : eb ∈ tkU6Hard) :
    eb ∈ [th3_U11, th3_U14, th3_U20] ∨ eb ∈ [th3_U34, th3_U37] ∨ eb = th3_U43' := by
  simp only [tkU6Hard, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by simp [th3_U11])
  · exact Or.inl (by simp [th3_U14])
  · exact Or.inl (by simp [th3_U20])
  · exact Or.inr (Or.inl (by simp [th3_U34]))
  · exact Or.inr (Or.inl (by simp [th3_U37]))
  · exact Or.inr (Or.inr rfl)

/-- **`TrkHU6Hard` from the rank-6 families `#34, #37`.** -/
theorem th3_TrkHU6Hard (h6 : TrkHU6Rank6) : TrkHU6Hard := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨ea, hea, eb, heb, L, hL, hR⟩
  rcases th3_hard_mem heb with h | h | rfl
  · exact Or.inr (th3_hard3 hea h hL hfs hff hR)
  · exact h6 fs c hfs hconn hpos hv hc hff hn ⟨ea, hea, eb, h, L, hL, hR⟩
  · exact Or.inr (th3_hard43 hea hL hfs hff hR)

/-- **The trunk cover from `TrkHU6Rank6` alone.** -/
theorem th3_trunk_cover (h6 : TrkHU6Rank6) : HL_trunk_cover :=
  cov_trunk_cover'' (th3_TrkHU6Hard h6)

/-- **`TrkHU6Rank6`** (branch `ub-rank6`): ends `#34` (`r6_hard34`) and `#37` (`r6_hard37`,
`Mixed/HardData6X.lean`), the rank-6 trunk block `r6_Y` and the partner sources of
`scripts/rank6/`. -/
theorem r6_TrkHU6Rank6 : TrkHU6Rank6 := by
  intro fs c hfs _ _ _ _ hff _ ⟨ea, hea, eb, heb, L, hL, hR⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at heb
  rcases heb with rfl | rfl
  · exact Or.inr (r6_hard34 hea hL hfs hff hR)
  · exact Or.inr (r6_hard37 hea hL hfs hff hR)

/-- **`TrkHU6Hard`**, unconditionally. -/
theorem r6_TrkHU6Hard : TrkHU6Hard := th3_TrkHU6Hard r6_TrkHU6Rank6

/-- **The trunk cover**, unconditionally. -/
theorem r6_trunk_cover : HL_trunk_cover := th3_trunk_cover r6_TrkHU6Rank6

end Higgsless
end N2
