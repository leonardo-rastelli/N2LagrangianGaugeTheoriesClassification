import N2Classification.Higgsless.Arms.Data

/-! Kernel checks: closure of the reachable states of the path automaton, good/non-good split. -/

namespace N2.HU

set_option maxRecDepth 100000 in
theorem armClosed_ok : armClosed armReach armGood = true := by
  unfold armClosed
  refine armClosedOn_split _ _ _ 112 ?_ ?_
  · refine armClosedOn_split _ _ _ 56 ?_ ?_ <;> decide +kernel
  · refine armClosedOn_split _ _ _ 56 ?_ ?_ <;> decide +kernel

theorem armStart_reach (st : ArmSt) (hst : st ∈ arm_start 21) : st ∈ armReach := by
  have h : (arm_start 21).all (armReach.contains ·) = true := by decide +kernel
  simpa using List.all_eq_true.mp h st hst

end N2.HU
