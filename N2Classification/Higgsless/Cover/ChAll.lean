import N2Classification.Higgsless.Cover.ChTrunk6
import N2Classification.Higgsless.Cover.ChL0F

/-!
# The `c = 6` chains proved here (`ch_`): dispatch

* `ch0List` (`L = 0`, 57 ordered pairs): two spinor ends `5, 7, 8` (`Cover/ChL0Abs.lean`), a spinor
  end against `9–13, 15, 18` (`Cover/ChL0.lean`) or `14` (`Cover/ChL0F.lean`);
* `chTList` (`L ≥ 1`, 16 ordered pairs): both ends in `5, 7, 8, 14` or both in `16, 17` (`Cover/ChTrunk.lean`,
  `Cover/ChTrunk43.lean`, `Cover/ChTrunk6.lean`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

def ch0List : List (Nat × Nat) := [(5, 5), (5, 7), (5, 8), (7, 5), (7, 7), (7, 8), (8, 5), (8, 7), (8, 8), (5, 9), (9, 5), (5, 10), (10, 5), (5, 11), (11, 5), (5, 12), (12, 5), (5, 13), (13, 5), (5, 15), (15, 5), (5, 18), (18, 5), (5, 14), (14, 5), (7, 9), (9, 7), (7, 10), (10, 7), (7, 11), (11, 7), (7, 12), (12, 7), (7, 13), (13, 7), (7, 15), (15, 7), (7, 18), (18, 7), (7, 14), (14, 7), (8, 9), (9, 8), (8, 10), (10, 8), (8, 11), (11, 8), (8, 12), (12, 8), (8, 13), (13, 8), (8, 15), (15, 8), (8, 18), (18, 8), (8, 14), (14, 8)]
def chTList : List (Nat × Nat) := [(5, 5), (5, 7), (5, 8), (7, 5), (7, 7), (7, 8), (8, 5), (8, 7), (8, 8), (5, 14), (7, 14), (8, 14), (14, 5), (14, 7), (14, 8), (14, 14), (16, 16), (16, 17), (17, 16), (17, 17)]

theorem ch0_all {a b : Nat} (h : (a, b) ∈ ch0List) : ChWit 0 a b := by
  simp only [ch0List, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ch0A_5_5_wit
  · exact ch0A_5_7_wit
  · exact ch0A_5_8_wit
  · exact ch0A_7_5_wit
  · exact ch0A_7_7_wit
  · exact ch0A_7_8_wit
  · exact ch0A_8_5_wit
  · exact ch0A_8_7_wit
  · exact ch0A_8_8_wit
  · exact ch0P_5_9_wit
  · exact ch0P_9_5_wit
  · exact ch0P_5_10_wit
  · exact ch0P_10_5_wit
  · exact ch0P_5_11_wit
  · exact ch0P_11_5_wit
  · exact ch0P_5_12_wit
  · exact ch0P_12_5_wit
  · exact ch0P_5_13_wit
  · exact ch0P_13_5_wit
  · exact ch0P_5_15_wit
  · exact ch0P_15_5_wit
  · exact ch0P_5_18_wit
  · exact ch0P_18_5_wit
  · exact ch0F_5_14_wit
  · exact ch0F_14_5_wit
  · exact ch0P_7_9_wit
  · exact ch0P_9_7_wit
  · exact ch0P_7_10_wit
  · exact ch0P_10_7_wit
  · exact ch0P_7_11_wit
  · exact ch0P_11_7_wit
  · exact ch0P_7_12_wit
  · exact ch0P_12_7_wit
  · exact ch0P_7_13_wit
  · exact ch0P_13_7_wit
  · exact ch0P_7_15_wit
  · exact ch0P_15_7_wit
  · exact ch0P_7_18_wit
  · exact ch0P_18_7_wit
  · exact ch0F_7_14_wit
  · exact ch0F_14_7_wit
  · exact ch0P_8_9_wit
  · exact ch0P_9_8_wit
  · exact ch0P_8_10_wit
  · exact ch0P_10_8_wit
  · exact ch0P_8_11_wit
  · exact ch0P_11_8_wit
  · exact ch0P_8_12_wit
  · exact ch0P_12_8_wit
  · exact ch0P_8_13_wit
  · exact ch0P_13_8_wit
  · exact ch0P_8_15_wit
  · exact ch0P_15_8_wit
  · exact ch0P_8_18_wit
  · exact ch0P_18_8_wit
  · exact ch0F_8_14_wit
  · exact ch0F_14_8_wit

theorem chT_all {L a b : Nat} (hL : 1 ≤ L) (h : (a, b) ∈ chTList) : ChWit L a b := by
  simp only [chTList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact chT_5_5_wit hL
  · exact chT_5_7_wit hL
  · exact chT_5_8_wit hL
  · exact chT_7_5_wit hL
  · exact chT_7_7_wit hL
  · exact chT_7_8_wit hL
  · exact chT_8_5_wit hL
  · exact chT_8_7_wit hL
  · exact chT_8_8_wit hL
  · exact chU_5_14_wit hL
  · exact chU_7_14_wit hL
  · exact chU_8_14_wit hL
  · exact chU_14_5_wit hL
  · exact chU_14_7_wit hL
  · exact chU_14_8_wit hL
  · exact chU_14_14_wit hL
  · exact chR_16_16_wit hL
  · exact chR_16_17_wit hL
  · exact chR_17_16_wit hL
  · exact chR_17_17_wit hL

end N2.HU
