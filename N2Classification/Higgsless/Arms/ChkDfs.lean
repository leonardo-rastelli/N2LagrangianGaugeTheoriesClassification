import N2Classification.Higgsless.Arms.Data

/-! Kernel check: every walk of the path automaton is covered or enters a listed plateau prefix. -/

namespace N2.HU

set_option maxRecDepth 100000 in
theorem armDfs_all : (arm_start 21).all (fun st => !armGood.contains st ||
    armDfs (armGood.contains ·) armIsPlat armPref (arm_cov armCt) armFuel [] st) = true := by
  decide +kernel

theorem armDfs_start (st : ArmSt) (hst : st ∈ arm_start 21) (hg : armGood.contains st = true) :
    armDfs (armGood.contains ·) armIsPlat armPref (arm_cov armCt) armFuel [] st = true := by
  have := List.all_eq_true.mp armDfs_all st hst
  rw [hg] at this
  simpa using this

end N2.HU
