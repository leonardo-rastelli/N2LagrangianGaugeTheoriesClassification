import N2Classification.Higgsless.Arms.DSmallData
import N2Classification.Higgsless.Arms.Data

/-! Kernel checks for the `D` shapes with labels `≤ 21`: closure of the states reachable from the
forks, good / non-good split, and the walk check (every walk from a fork is covered or enters a
listed plateau prefix). -/

namespace N2.HU

set_option maxRecDepth 100000 in
theorem armD_closed_ok : armClosed armD_reach armD_good = true := by
  unfold armClosed
  refine armClosedOn_split _ _ _ 72 ?_ ?_
  · refine armClosedOn_split _ _ _ 36 ?_ ?_ <;> decide +kernel
  · refine armClosedOn_split _ _ _ 36 ?_ ?_ <;> decide +kernel

set_option maxRecDepth 100000 in
theorem armD_start_ok : armD_forks.all (fun f => armD_reach.contains (forkSt f)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem armD_dfs_ok : armD_forks.all (fun f => !armD_good.contains (forkSt f) ||
    armDfs (armD_good.contains ·) armIsPlat armD_pref (armD_cov armD_ct f) armD_fuel []
      (forkSt f)) = true := by
  decide +kernel

end N2.HU
