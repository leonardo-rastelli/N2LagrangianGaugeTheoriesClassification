import N2Classification.Higgsless.Spo3.MixMom
import N2Classification.Higgsless.MixE2.Adapt
import N2Classification.Higgsless.Cover.EoM15

/-!
# `Ẽ` member 15 (`eoM15Sk`) in **every** realisation (`mx2_`)

`SO(8)[SU(2), USp(4)[SO(4)], USp(6)[SO(7){F/S}[…]]]`: the three `SO(8)` edges may use any `8`s.
Reference: `10 ×` the uniform witness `eoM15WC`.  The `SU(2)`, `USp(4)` edge moments are minimal
nilpotent and the `USp(6)` edge moment is semisimple with spectrum `(±320², 0⁴)`, all triality
invariant; exact transports keep the `USp` moments (`scripts/higgsless_mixe2/trans.py`).  The
invariant is the single-edge walk along the `SO(7)–USp(6)` edge `3`, not at the `SO(8)` node
(`LPat.mx_selSplit`).  Data from `scripts/higgsless_mixe2/gen1518.py`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxRecDepth 100000

def mx2oM15C : Config GI := mkC
  [[[⟨0, -20⟩, ⟨0, 40⟩], [⟨0, 40⟩, ⟨0, 20⟩], [40, (-20)], [20, 40], [0, 0], [0, 0], [0, 0], [0, 0]],
   [[(-20), (-40), 0, 0], [(-40), 20, 0, 0], [⟨0, 40⟩, ⟨0, 20⟩, 0, 0], [⟨0, -20⟩, ⟨0, 40⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[⟨-40, -40⟩, 80, ⟨-80, 80⟩, ⟨40, -40⟩, ⟨0, -80⟩, ⟨-120, -40⟩], [⟨40, -40⟩, ⟨-40, 40⟩, 0, 0, ⟨40, 40⟩, ⟨120, -40⟩], [⟨0, 40⟩, ⟨0, -40⟩, ⟨0, 40⟩, 40, (-80), ⟨-40, 200⟩], [⟨0, -40⟩, ⟨0, 40⟩, ⟨0, -40⟩, 40, ⟨40, 40⟩, ⟨120, -40⟩], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
   [[0, ⟨0, -40⟩, 0, 0, 0, 0], [(-40), 0, 0, 0, 0, 0], [⟨0, 40⟩, ⟨0, -40⟩, 0, ⟨0, -40⟩, 0, 0], [40, (-40), (-40), 0, 0, 0], [⟨-40, 20⟩, ⟨0, 40⟩, ⟨40, -60⟩, ⟨0, 80⟩, 0, (-80)], [(-40), ⟨-20, -40⟩, ⟨80, 80⟩, ⟨-60, -40⟩, (-40), 0], [0, ⟨-40, -20⟩, ⟨80, 40⟩, ⟨-40, 20⟩, ⟨-80, 40⟩, ⟨0, 160⟩], [⟨20, 40⟩, 0, ⟨20, -40⟩, 40, ⟨0, 80⟩, ⟨160, 80⟩]],
   [[0, 40, 0, 0], [0, ⟨0, 40⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [40, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[⟨0, 40⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
def mx2oM15Tt : Config GI := mkC
  [[[(-8), 16], [⟨0, 40⟩, ⟨0, 20⟩], [⟨0, -20⟩, ⟨0, -35⟩], [(-44), (-37)], [8, (-16)], [⟨0, 40⟩, ⟨0, 20⟩], [⟨0, -20⟩, ⟨0, -35⟩], [(-44), (-37)]],
   [[(-8), 16], [⟨0, 40⟩, ⟨0, 20⟩], [⟨0, -20⟩, ⟨0, -35⟩], [(-44), (-37)], [8, (-16)], [⟨0, 40⟩, ⟨0, 20⟩], [⟨0, -20⟩, ⟨0, -35⟩], [(-44), (-37)]],
   [[⟨0, -8⟩, ⟨0, -16⟩, 0, 0], [(-40), 20, 0, 0], [(-20), 35, 0, 0], [⟨0, 44⟩, ⟨0, -37⟩, 0, 0], [⟨0, 8⟩, ⟨0, 16⟩, 0, 0], [(-40), 20, 0, 0], [(-20), 35, 0, 0], [⟨0, 44⟩, ⟨0, -37⟩, 0, 0]],
   [[⟨0, -8⟩, ⟨0, -16⟩, 0, 0], [(-40), 20, 0, 0], [(-20), 35, 0, 0], [⟨0, 44⟩, ⟨0, -37⟩, 0, 0], [⟨0, 8⟩, ⟨0, 16⟩, 0, 0], [(-40), 20, 0, 0], [(-20), 35, 0, 0], [⟨0, 44⟩, ⟨0, -37⟩, 0, 0]],
   [[⟨40, -30⟩, ⟨-40, 30⟩, 10, ⟨0, -10⟩, ⟨30, 50⟩, ⟨140, -20⟩], [⟨10, 40⟩, ⟨-10, -40⟩, ⟨0, 30⟩, 30, ⟨-70, 10⟩, ⟨-20, 180⟩], [⟨-40, -30⟩, 70, ⟨-70, 60⟩, ⟨30, -40⟩, ⟨10, -70⟩, ⟨-100, -60⟩], [⟨10, -40⟩, ⟨0, 50⟩, ⟨-20, -50⟩, ⟨40, 10⟩, ⟨50, 30⟩, ⟨100, -60⟩], [⟨-40, 30⟩, ⟨40, -30⟩, (-10), ⟨0, 10⟩, ⟨-30, -50⟩, ⟨-140, 20⟩], [⟨10, 40⟩, ⟨-10, -40⟩, ⟨0, 30⟩, 30, ⟨-70, 10⟩, ⟨-20, 180⟩], [⟨-40, -30⟩, 70, ⟨-70, 60⟩, ⟨30, -40⟩, ⟨10, -70⟩, ⟨-100, -60⟩], [⟨10, -40⟩, ⟨0, 50⟩, ⟨-20, -50⟩, ⟨40, 10⟩, ⟨50, 30⟩, ⟨100, -60⟩]],
   [[⟨40, -30⟩, ⟨-40, 30⟩, 10, ⟨0, -10⟩, ⟨30, 50⟩, ⟨140, -20⟩], [⟨10, 40⟩, ⟨-10, -40⟩, ⟨0, 30⟩, 30, ⟨-70, 10⟩, ⟨-20, 180⟩], [⟨-40, -30⟩, 70, ⟨-70, 60⟩, ⟨30, -40⟩, ⟨10, -70⟩, ⟨-100, -60⟩], [⟨10, -40⟩, ⟨0, 50⟩, ⟨-20, -50⟩, ⟨40, 10⟩, ⟨50, 30⟩, ⟨100, -60⟩], [⟨-40, 30⟩, ⟨40, -30⟩, (-10), ⟨0, 10⟩, ⟨-30, -50⟩, ⟨-140, 20⟩], [⟨10, 40⟩, ⟨-10, -40⟩, ⟨0, 30⟩, 30, ⟨-70, 10⟩, ⟨-20, 180⟩], [⟨-40, -30⟩, 70, ⟨-70, 60⟩, ⟨30, -40⟩, ⟨10, -70⟩, ⟨-100, -60⟩], [⟨10, -40⟩, ⟨0, 50⟩, ⟨-20, -50⟩, ⟨40, 10⟩, ⟨50, 30⟩, ⟨100, -60⟩]]]
def mx2oM15Mt : Config GI := mkC
  [[[0, 2000, ⟨0, -1200⟩, ⟨0, -1600⟩, 0, 0, 0, 0], [(-2000), 0, ⟨0, -1600⟩, ⟨0, 1200⟩, 0, 0, 0, 0], [⟨0, 1200⟩, ⟨0, 1600⟩, 0, 2000, 0, 0, 0, 0], [⟨0, 1600⟩, ⟨0, -1200⟩, (-2000), 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[0, ⟨0, -800⟩, ⟨0, 600⟩, 1000, 0, ⟨0, -800⟩, ⟨0, 600⟩, 1000], [⟨0, 800⟩, 0, 1000, ⟨0, -600⟩, ⟨0, -800⟩, 0, 1000, ⟨0, -600⟩], [⟨0, -600⟩, (-1000), 0, ⟨0, -800⟩, ⟨0, 600⟩, (-1000), 0, ⟨0, -800⟩], [(-1000), ⟨0, 600⟩, ⟨0, 800⟩, 0, 1000, ⟨0, 600⟩, ⟨0, 800⟩, 0], [0, ⟨0, 800⟩, ⟨0, -600⟩, (-1000), 0, ⟨0, 800⟩, ⟨0, -600⟩, (-1000)], [⟨0, 800⟩, 0, 1000, ⟨0, -600⟩, ⟨0, -800⟩, 0, 1000, ⟨0, -600⟩], [⟨0, -600⟩, (-1000), 0, ⟨0, -800⟩, ⟨0, 600⟩, (-1000), 0, ⟨0, -800⟩], [(-1000), ⟨0, 600⟩, ⟨0, 800⟩, 0, 1000, ⟨0, 600⟩, ⟨0, 800⟩, 0]],
   [[0, ⟨0, -800⟩, ⟨0, 600⟩, 1000, 0, ⟨0, -800⟩, ⟨0, 600⟩, 1000], [⟨0, 800⟩, 0, 1000, ⟨0, -600⟩, ⟨0, -800⟩, 0, 1000, ⟨0, -600⟩], [⟨0, -600⟩, (-1000), 0, ⟨0, -800⟩, ⟨0, 600⟩, (-1000), 0, ⟨0, -800⟩], [(-1000), ⟨0, 600⟩, ⟨0, 800⟩, 0, 1000, ⟨0, 600⟩, ⟨0, 800⟩, 0], [0, ⟨0, 800⟩, ⟨0, -600⟩, (-1000), 0, ⟨0, 800⟩, ⟨0, -600⟩, (-1000)], [⟨0, 800⟩, 0, 1000, ⟨0, -600⟩, ⟨0, -800⟩, 0, 1000, ⟨0, -600⟩], [⟨0, -600⟩, (-1000), 0, ⟨0, -800⟩, ⟨0, 600⟩, (-1000), 0, ⟨0, -800⟩], [(-1000), ⟨0, 600⟩, ⟨0, 800⟩, 0, 1000, ⟨0, 600⟩, ⟨0, 800⟩, 0]],
   [[0, (-2000), ⟨0, 1200⟩, ⟨0, -1600⟩, 0, 0, 0, 0], [2000, 0, ⟨0, -1600⟩, ⟨0, -1200⟩, 0, 0, 0, 0], [⟨0, -1200⟩, ⟨0, 1600⟩, 0, (-2000), 0, 0, 0, 0], [⟨0, 1600⟩, ⟨0, 1200⟩, 2000, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[0, ⟨0, -800⟩, ⟨0, -600⟩, (-1000), 0, ⟨0, -800⟩, ⟨0, -600⟩, (-1000)], [⟨0, 800⟩, 0, (-1000), ⟨0, 600⟩, ⟨0, -800⟩, 0, (-1000), ⟨0, 600⟩], [⟨0, 600⟩, 1000, 0, ⟨0, -800⟩, ⟨0, -600⟩, 1000, 0, ⟨0, -800⟩], [1000, ⟨0, -600⟩, ⟨0, 800⟩, 0, (-1000), ⟨0, -600⟩, ⟨0, 800⟩, 0], [0, ⟨0, 800⟩, ⟨0, 600⟩, 1000, 0, ⟨0, 800⟩, ⟨0, 600⟩, 1000], [⟨0, 800⟩, 0, (-1000), ⟨0, 600⟩, ⟨0, -800⟩, 0, (-1000), ⟨0, 600⟩], [⟨0, 600⟩, 1000, 0, ⟨0, -800⟩, ⟨0, -600⟩, 1000, 0, ⟨0, -800⟩], [1000, ⟨0, -600⟩, ⟨0, 800⟩, 0, (-1000), ⟨0, -600⟩, ⟨0, 800⟩, 0]],
   [[0, ⟨0, -800⟩, ⟨0, -600⟩, (-1000), 0, ⟨0, -800⟩, ⟨0, -600⟩, (-1000)], [⟨0, 800⟩, 0, (-1000), ⟨0, 600⟩, ⟨0, -800⟩, 0, (-1000), ⟨0, 600⟩], [⟨0, 600⟩, 1000, 0, ⟨0, -800⟩, ⟨0, -600⟩, 1000, 0, ⟨0, -800⟩], [1000, ⟨0, -600⟩, ⟨0, 800⟩, 0, (-1000), ⟨0, -600⟩, ⟨0, 800⟩, 0], [0, ⟨0, 800⟩, ⟨0, 600⟩, 1000, 0, ⟨0, 800⟩, ⟨0, 600⟩, 1000], [⟨0, 800⟩, 0, (-1000), ⟨0, 600⟩, ⟨0, -800⟩, 0, (-1000), ⟨0, 600⟩], [⟨0, 600⟩, 1000, 0, ⟨0, -800⟩, ⟨0, -600⟩, 1000, 0, ⟨0, -800⟩], [1000, ⟨0, -600⟩, ⟨0, 800⟩, 0, (-1000), ⟨0, -600⟩, ⟨0, 800⟩, 0]],
   [[0, 0, 0, ⟨0, 3200⟩, 0, 0, 0, 0], [0, 0, ⟨0, 3200⟩, 0, 0, 0, 0, 0], [0, ⟨0, -3200⟩, 0, 0, 0, 0, 0, 0], [⟨0, -3200⟩, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[0, ⟨0, 1600⟩, 0, 0, 0, ⟨0, 1600⟩, 0, 0], [⟨0, -1600⟩, 0, 0, 0, ⟨0, 1600⟩, 0, 0, 0], [0, 0, 0, ⟨0, 1600⟩, 0, 0, 0, ⟨0, 1600⟩], [0, 0, ⟨0, -1600⟩, 0, 0, 0, ⟨0, -1600⟩, 0], [0, ⟨0, -1600⟩, 0, 0, 0, ⟨0, -1600⟩, 0, 0], [⟨0, -1600⟩, 0, 0, 0, ⟨0, 1600⟩, 0, 0, 0], [0, 0, 0, ⟨0, 1600⟩, 0, 0, 0, ⟨0, 1600⟩], [0, 0, ⟨0, -1600⟩, 0, 0, 0, ⟨0, -1600⟩, 0]],
   [[0, ⟨0, 1600⟩, 0, 0, 0, ⟨0, 1600⟩, 0, 0], [⟨0, -1600⟩, 0, 0, 0, ⟨0, 1600⟩, 0, 0, 0], [0, 0, 0, ⟨0, 1600⟩, 0, 0, 0, ⟨0, 1600⟩], [0, 0, ⟨0, -1600⟩, 0, 0, 0, ⟨0, -1600⟩, 0], [0, ⟨0, -1600⟩, 0, 0, 0, ⟨0, -1600⟩, 0, 0], [⟨0, -1600⟩, 0, 0, 0, ⟨0, 1600⟩, 0, 0, 0], [0, 0, 0, ⟨0, 1600⟩, 0, 0, 0, ⟨0, 1600⟩], [0, 0, ⟨0, -1600⟩, 0, 0, 0, ⟨0, -1600⟩, 0]]]

/-- Reference witness (scaled uniform witness). -/
def mx2oM15W : ExWitness eoM15WQ eoM15WStd eoM15WSN where
  Q := mx2oM15C
  s := ⟨2, false⟩
  ss := [⟨2, true⟩, ⟨2, false⟩, ⟨2, true⟩]
  flat := exflat_of_B (nV := 8) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

/-- Transports: `T e l` with `φ_l(soC(T e l)) = φ_v(soC(C e))`, `spC(T e l) = spC(C e)`. -/
def mx2oM15T (e l : Nat) : Mat GI :=
  if l = 0 ∨ ¬ (e = 0 ∨ e = 1 ∨ e = 2) then mx2oM15C e else mx2oM15Tt ((if e = 0 then 0 else if e = 1 then 2 else if e = 2 then 4 else 0) + (if l = 1 then 0 else 1))

theorem mx2oM15T_ge2 (e l : Nat) (hl : 2 ≤ l) : mx2oM15T e l = mx2oM15T e 2 := by
  unfold mx2oM15T; simp [show l ≠ 0 by omega, show l ≠ 1 by omega]

theorem mx2oM15_m_0_1 : MEq 8 8 (soC (eoM15WQ.dim (eoM15WQ.esp 0)) (mx2oM15T 0 1)) (mx2oM15Mt 1) := by unfold MEq; decide +kernel
theorem mx2oM15_p_0_1 : ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen 1 A) (mx2oM15Mt 1)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (mx2oM15Mt 0)) := by decide +kernel
theorem mx2oM15_m_0_2 : MEq 8 8 (soC (eoM15WQ.dim (eoM15WQ.esp 0)) (mx2oM15T 0 2)) (mx2oM15Mt 2) := by unfold MEq; decide +kernel
theorem mx2oM15_p_0_2 : ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen 2 A) (mx2oM15Mt 2)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (mx2oM15Mt 0)) := by decide +kernel
theorem mx2oM15_m_0_0 : MEq 8 8 (soC (eoM15WQ.dim (eoM15WQ.esp 0)) (mx2oM15C 0)) (mx2oM15Mt 0) := by unfold MEq; decide +kernel
theorem mx2oM15_m_1_1 : MEq 8 8 (soC (eoM15WQ.dim (eoM15WQ.esp 1)) (mx2oM15T 1 1)) (mx2oM15Mt 4) := by unfold MEq; decide +kernel
theorem mx2oM15_p_1_1 : ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen 1 A) (mx2oM15Mt 4)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (mx2oM15Mt 3)) := by decide +kernel
theorem mx2oM15_m_1_2 : MEq 8 8 (soC (eoM15WQ.dim (eoM15WQ.esp 1)) (mx2oM15T 1 2)) (mx2oM15Mt 5) := by unfold MEq; decide +kernel
theorem mx2oM15_p_1_2 : ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen 2 A) (mx2oM15Mt 5)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (mx2oM15Mt 3)) := by decide +kernel
theorem mx2oM15_m_1_0 : MEq 8 8 (soC (eoM15WQ.dim (eoM15WQ.esp 1)) (mx2oM15C 1)) (mx2oM15Mt 3) := by unfold MEq; decide +kernel
theorem mx2oM15_m_2_1 : MEq 8 8 (soC (eoM15WQ.dim (eoM15WQ.esp 2)) (mx2oM15T 2 1)) (mx2oM15Mt 7) := by unfold MEq; decide +kernel
theorem mx2oM15_p_2_1 : ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen 1 A) (mx2oM15Mt 7)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (mx2oM15Mt 6)) := by decide +kernel
theorem mx2oM15_m_2_2 : MEq 8 8 (soC (eoM15WQ.dim (eoM15WQ.esp 2)) (mx2oM15T 2 2)) (mx2oM15Mt 8) := by unfold MEq; decide +kernel
theorem mx2oM15_p_2_2 : ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen 2 A) (mx2oM15Mt 8)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (mx2oM15Mt 6)) := by decide +kernel
theorem mx2oM15_m_2_0 : MEq 8 8 (soC (eoM15WQ.dim (eoM15WQ.esp 2)) (mx2oM15C 2)) (mx2oM15Mt 6) := by unfold MEq; decide +kernel

theorem mx2oM15_htr : ∀ e < eoM15WQ.ne, eoM15P.mxSel e = true → ∀ l A, A < 64 →
    tr 8 (mmul 8 (ml_so8Gen l A) (soC (eoM15WQ.dim (eoM15WQ.esp e)) (mx2oM15T e l))) =
      tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (eoM15WQ.dim (eoM15WQ.esp e)) (mx2oM15W.Q e))) := by
  intro e he hs l A hA
  have h8 : e = 0 ∨ e = 1 ∨ e = 2 := by revert e he hs; decide
  rcases Nat.lt_or_ge l 1 with h0 | h1
  · obtain rfl : l = 0 := by omega
    unfold mx2oM15T; simp only [true_or, if_true]; rfl
  have key : ∀ l', (l' = 1 ∨ l' = 2) → ∀ A < 64,
      tr 8 (mmul 8 (ml_so8Gen l' A) (soC (eoM15WQ.dim (eoM15WQ.esp e)) (mx2oM15T e l'))) =
        tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (eoM15WQ.dim (eoM15WQ.esp e)) (mx2oM15W.Q e))) := by
    intro l' hl A hA
    rcases h8 with rfl | rfl | rfl
    · rcases hl with rfl | rfl
      · exact sp3_htr_of mx2oM15_m_0_1 mx2oM15_m_0_0 mx2oM15_p_0_1 A hA
      · exact sp3_htr_of mx2oM15_m_0_2 mx2oM15_m_0_0 mx2oM15_p_0_2 A hA
    · rcases hl with rfl | rfl
      · exact sp3_htr_of mx2oM15_m_1_1 mx2oM15_m_1_0 mx2oM15_p_1_1 A hA
      · exact sp3_htr_of mx2oM15_m_1_2 mx2oM15_m_1_0 mx2oM15_p_1_2 A hA
    · rcases hl with rfl | rfl
      · exact sp3_htr_of mx2oM15_m_2_1 mx2oM15_m_2_0 mx2oM15_p_2_1 A hA
      · exact sp3_htr_of mx2oM15_m_2_2 mx2oM15_m_2_0 mx2oM15_p_2_2 A hA
  rcases (show l = 1 ∨ 2 ≤ l by omega) with rfl | hl
  · exact key 1 (Or.inl rfl) A hA
  · rw [mx2oM15T_ge2 e l hl, ml_so8Gen_ge2 (by omega) (by omega)]
    exact key 2 (Or.inr rfl) A hA

theorem mx2oM15_hsp3 : ∀ e < eoM15WQ.ne, eoM15P.mxSel e = true → ∀ l < 3, ∀ a < eoM15WQ.dim (eoM15WQ.esp e),
    ∀ b < eoM15WQ.dim (eoM15WQ.esp e), spC 8 (mx2oM15T e l) a b = spC 8 (mx2oM15W.Q e) a b := by
  decide +kernel

theorem mx2oM15_hsp : ∀ e < eoM15WQ.ne, eoM15P.mxSel e = true → ∀ l, ∀ a < eoM15WQ.dim (eoM15WQ.esp e),
    ∀ b < eoM15WQ.dim (eoM15WQ.esp e), spC 8 (mx2oM15T e l) a b = spC 8 (mx2oM15W.Q e) a b := by
  intro e he hs l a ha b hb
  rcases Nat.lt_or_ge l 3 with h3 | h3
  · exact mx2oM15_hsp3 e he hs l h3 a ha b hb
  · rw [mx2oM15T_ge2 e l (by omega)]; exact mx2oM15_hsp3 e he hs 2 (by omega) a ha b hb

theorem mx2oM15_hT : ∀ e < eoM15WQ.ne, eoM15P.mxSel e = false → ∀ l, mx2oM15T e l = mx2oM15W.Q e := by
  intro e he hs l
  have : ¬ (e = 0 ∨ e = 1 ∨ e = 2) := by
    rintro (rfl | rfl | rfl) <;> exact absurd hs (by decide)
  unfold mx2oM15T; rw [if_pos (Or.inr this)]; rfl

/-- **Member 15: a Higgs witness for every realisation.** -/
theorem mx2_m15_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes eoM15Sk fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  refine eoM15P.mx_selSplit D hfs hff hD mx2oM15W ?_ (by decide) (by decide) mx2oM15T mx2oM15_htr
    mx2oM15_hsp mx2oM15_hT (e₀ := 3) (by decide) (fun l => mx2oM15_hT 3 (by decide) (by decide) l)
    (by decide +kernel)
  intro sn hsn
  simp only [eoM15WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

end N2.HU
