import N2Classification.Higgsless.Cover.EtMixW

/-!
# Mixed data for the regular `Ẽ` witnesses (`mxe_`)

Exact triality transports (`4 ×`) of the blocks of `wE6u`, `wE7o`, `wE8o` at the vertices allowed
for an `SO(8)` (`scripts/higgsless_mixe/witt.py`, `genT.py`: isometric extension of
`Im Q → ℂ⁸` intertwining `soC Q` with its transport, Witt's theorem), and the instances
`MxeEt` for both centre types of `Ẽ₆, Ẽ₇, Ẽ₈`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

set_option maxRecDepth 100000

/-- Edges of `e6t` (pattern numbering) whose `SO` end may be an `SO(8)` and whose block needs a transport. -/
def mxeNeed_e6 : List Nat := [0, 1, 2, 3, 4, 5]
/-- `4 ×` the transport of label `1` (`wE6u`). -/
def mxeT_e6_1 : Config GI := mkC
  [[[⟨0, -3⟩, ⟨0, -40⟩, ⟨0, -3⟩, ⟨0, 40⟩, ⟨0, 2⟩, ⟨0, -10⟩], [⟨5, 0⟩, ⟨40, 0⟩, ⟨5, 0⟩, ⟨-40, 0⟩, ⟨2, 0⟩, ⟨-10, 0⟩], [⟨0, 4⟩, ⟨0, -20⟩, ⟨0, 4⟩, ⟨0, 20⟩, ⟨0, 4⟩, ⟨0, 20⟩], [0, ⟨20, 0⟩, 0, ⟨-20, 0⟩, ⟨4, 0⟩, ⟨20, 0⟩], [⟨0, 5⟩, ⟨0, 40⟩, ⟨0, 5⟩, ⟨0, -40⟩, ⟨0, 2⟩, ⟨0, -10⟩], [⟨-5, 0⟩, ⟨-40, 0⟩, ⟨-5, 0⟩, ⟨40, 0⟩, ⟨-2, 0⟩, ⟨10, 0⟩], [0, ⟨0, -20⟩, 0, ⟨0, 20⟩, ⟨0, -4⟩, ⟨0, -20⟩], [0, ⟨-20, 0⟩, 0, ⟨20, 0⟩, ⟨-4, 0⟩, ⟨-20, 0⟩]],
   [[⟨0, 2⟩, ⟨0, 10⟩], [⟨2, 0⟩, ⟨10, 0⟩], [⟨0, 4⟩, ⟨0, -20⟩], [⟨4, 0⟩, ⟨-20, 0⟩], [⟨0, 2⟩, ⟨0, 10⟩], [⟨-2, 0⟩, ⟨-10, 0⟩], [⟨0, -4⟩, ⟨0, 20⟩], [⟨-4, 0⟩, ⟨20, 0⟩]],
   [[⟨0, -2⟩, ⟨0, -64⟩, ⟨0, -2⟩, ⟨0, 32⟩, ⟨0, -2⟩, ⟨0, 32⟩], [0, ⟨24, 0⟩, ⟨4, 0⟩, ⟨8, 0⟩, ⟨-4, 0⟩, ⟨8, 0⟩], [0, ⟨0, 24⟩, ⟨0, -4⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 8⟩], [⟨2, 0⟩, ⟨-64, 0⟩, ⟨2, 0⟩, ⟨32, 0⟩, ⟨2, 0⟩, ⟨32, 0⟩], [⟨0, -2⟩, ⟨0, 64⟩, ⟨0, -2⟩, ⟨0, -32⟩, ⟨0, -2⟩, ⟨0, -32⟩], [0, ⟨-24, 0⟩, ⟨4, 0⟩, ⟨-8, 0⟩, ⟨-4, 0⟩, ⟨-8, 0⟩], [0, ⟨0, -24⟩, ⟨0, 4⟩, ⟨0, -8⟩, ⟨0, -4⟩, ⟨0, -8⟩], [⟨-2, 0⟩, ⟨64, 0⟩, ⟨-2, 0⟩, ⟨-32, 0⟩, ⟨-2, 0⟩, ⟨-32, 0⟩]],
   [[⟨0, -2⟩, 0], [0, ⟨-40, 0⟩], [0, ⟨0, -40⟩], [⟨2, 0⟩, 0], [⟨0, -2⟩, 0], [0, ⟨40, 0⟩], [0, ⟨0, 40⟩], [⟨-2, 0⟩, 0]],
   [[⟨0, -5⟩, ⟨0, 36⟩, ⟨0, 5⟩, ⟨0, 32⟩, ⟨0, 8⟩, ⟨0, 2⟩], [⟨3, 0⟩, ⟨-44, 0⟩, ⟨-3, 0⟩, ⟨-48, 0⟩, ⟨-8, 0⟩, ⟨2, 0⟩], [0, ⟨0, 28⟩, 0, ⟨0, 36⟩, ⟨0, -4⟩, ⟨0, -4⟩], [⟨-4, 0⟩, ⟨-12, 0⟩, ⟨4, 0⟩, ⟨-4, 0⟩, ⟨4, 0⟩, ⟨-4, 0⟩], [⟨0, 3⟩, ⟨0, -44⟩, ⟨0, -3⟩, ⟨0, -48⟩, ⟨0, -8⟩, ⟨0, 2⟩], [⟨-3, 0⟩, ⟨44, 0⟩, ⟨3, 0⟩, ⟨48, 0⟩, ⟨8, 0⟩, ⟨-2, 0⟩], [⟨0, 4⟩, ⟨0, 12⟩, ⟨0, -4⟩, ⟨0, 4⟩, ⟨0, -4⟩, ⟨0, 4⟩], [⟨4, 0⟩, ⟨12, 0⟩, ⟨-4, 0⟩, ⟨4, 0⟩, ⟨-4, 0⟩, ⟨4, 0⟩]],
   [[⟨0, -2⟩, ⟨0, -2⟩], [⟨-2, 0⟩, ⟨-2, 0⟩], [⟨0, -4⟩, ⟨0, 4⟩], [⟨-4, 0⟩, ⟨4, 0⟩], [⟨0, -2⟩, ⟨0, -2⟩], [⟨2, 0⟩, ⟨2, 0⟩], [⟨0, 4⟩, ⟨0, -4⟩], [⟨4, 0⟩, ⟨-4, 0⟩]]]
/-- `4 ×` the transport of label `2` (`wE6u`). -/
def mxeT_e6_2 : Config GI := mkC
  [[[⟨0, -3⟩, ⟨0, -40⟩, ⟨0, -3⟩, ⟨0, 40⟩, ⟨0, 2⟩, ⟨0, -10⟩], [⟨5, 0⟩, ⟨40, 0⟩, ⟨5, 0⟩, ⟨-40, 0⟩, ⟨2, 0⟩, ⟨-10, 0⟩], [⟨0, 4⟩, ⟨0, -20⟩, ⟨0, 4⟩, ⟨0, 20⟩, ⟨0, 4⟩, ⟨0, 20⟩], [0, ⟨20, 0⟩, 0, ⟨-20, 0⟩, ⟨4, 0⟩, ⟨20, 0⟩], [⟨0, 5⟩, ⟨0, 40⟩, ⟨0, 5⟩, ⟨0, -40⟩, ⟨0, 2⟩, ⟨0, -10⟩], [⟨-5, 0⟩, ⟨-40, 0⟩, ⟨-5, 0⟩, ⟨40, 0⟩, ⟨-2, 0⟩, ⟨10, 0⟩], [0, ⟨0, -20⟩, 0, ⟨0, 20⟩, ⟨0, -4⟩, ⟨0, -20⟩], [0, ⟨-20, 0⟩, 0, ⟨20, 0⟩, ⟨-4, 0⟩, ⟨-20, 0⟩]],
   [[⟨0, 2⟩, ⟨0, 10⟩], [⟨2, 0⟩, ⟨10, 0⟩], [⟨0, 4⟩, ⟨0, -20⟩], [⟨4, 0⟩, ⟨-20, 0⟩], [⟨0, 2⟩, ⟨0, 10⟩], [⟨-2, 0⟩, ⟨-10, 0⟩], [⟨0, -4⟩, ⟨0, 20⟩], [⟨-4, 0⟩, ⟨20, 0⟩]],
   [[⟨0, -2⟩, ⟨0, -64⟩, ⟨0, -2⟩, ⟨0, 32⟩, ⟨0, -2⟩, ⟨0, 32⟩], [0, ⟨24, 0⟩, ⟨4, 0⟩, ⟨8, 0⟩, ⟨-4, 0⟩, ⟨8, 0⟩], [0, ⟨0, 24⟩, ⟨0, -4⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 8⟩], [⟨2, 0⟩, ⟨-64, 0⟩, ⟨2, 0⟩, ⟨32, 0⟩, ⟨2, 0⟩, ⟨32, 0⟩], [⟨0, -2⟩, ⟨0, 64⟩, ⟨0, -2⟩, ⟨0, -32⟩, ⟨0, -2⟩, ⟨0, -32⟩], [0, ⟨-24, 0⟩, ⟨4, 0⟩, ⟨-8, 0⟩, ⟨-4, 0⟩, ⟨-8, 0⟩], [0, ⟨0, -24⟩, ⟨0, 4⟩, ⟨0, -8⟩, ⟨0, -4⟩, ⟨0, -8⟩], [⟨-2, 0⟩, ⟨64, 0⟩, ⟨-2, 0⟩, ⟨-32, 0⟩, ⟨-2, 0⟩, ⟨-32, 0⟩]],
   [[⟨0, -2⟩, 0], [0, ⟨-40, 0⟩], [0, ⟨0, -40⟩], [⟨2, 0⟩, 0], [⟨0, -2⟩, 0], [0, ⟨40, 0⟩], [0, ⟨0, 40⟩], [⟨-2, 0⟩, 0]],
   [[⟨0, -5⟩, ⟨0, 36⟩, ⟨0, 5⟩, ⟨0, 32⟩, ⟨0, 8⟩, ⟨0, 2⟩], [⟨3, 0⟩, ⟨-44, 0⟩, ⟨-3, 0⟩, ⟨-48, 0⟩, ⟨-8, 0⟩, ⟨2, 0⟩], [0, ⟨0, 28⟩, 0, ⟨0, 36⟩, ⟨0, -4⟩, ⟨0, -4⟩], [⟨-4, 0⟩, ⟨-12, 0⟩, ⟨4, 0⟩, ⟨-4, 0⟩, ⟨4, 0⟩, ⟨-4, 0⟩], [⟨0, 3⟩, ⟨0, -44⟩, ⟨0, -3⟩, ⟨0, -48⟩, ⟨0, -8⟩, ⟨0, 2⟩], [⟨-3, 0⟩, ⟨44, 0⟩, ⟨3, 0⟩, ⟨48, 0⟩, ⟨8, 0⟩, ⟨-2, 0⟩], [⟨0, 4⟩, ⟨0, 12⟩, ⟨0, -4⟩, ⟨0, 4⟩, ⟨0, -4⟩, ⟨0, 4⟩], [⟨4, 0⟩, ⟨12, 0⟩, ⟨-4, 0⟩, ⟨4, 0⟩, ⟨-4, 0⟩, ⟨4, 0⟩]],
   [[⟨0, -2⟩, ⟨0, -2⟩], [⟨-2, 0⟩, ⟨-2, 0⟩], [⟨0, -4⟩, ⟨0, 4⟩], [⟨-4, 0⟩, ⟨4, 0⟩], [⟨0, -2⟩, ⟨0, -2⟩], [⟨2, 0⟩, ⟨2, 0⟩], [⟨0, 4⟩, ⟨0, -4⟩], [⟨4, 0⟩, ⟨-4, 0⟩]]]
/-- Edges of `e7t` (pattern numbering) whose `SO` end may be an `SO(8)` and whose block needs a transport. -/
def mxeNeed_e7 : List Nat := [2, 3, 5, 6]
/-- `4 ×` the transport of label `1` (`wE7o`). -/
def mxeT_e7_1 : Config GI := mkC
  [[],
   [],
   [[0, 0, 0, ⟨0, -216⟩, ⟨0, 2⟩, 0], [⟨-4, 0⟩, ⟨-48, 0⟩, 0, ⟨108, 0⟩, ⟨-4, 0⟩, ⟨48, 0⟩], [⟨0, 4⟩, ⟨0, -48⟩, 0, ⟨0, 108⟩, ⟨0, 4⟩, ⟨0, 48⟩], [0, 0, 0, ⟨-216, 0⟩, ⟨-2, 0⟩, 0], [0, 0, 0, ⟨0, 216⟩, ⟨0, 2⟩, 0], [⟨-4, 0⟩, ⟨48, 0⟩, 0, ⟨-108, 0⟩, ⟨-4, 0⟩, ⟨-48, 0⟩], [⟨0, -4⟩, ⟨0, 48⟩, 0, ⟨0, -108⟩, ⟨0, -4⟩, ⟨0, -48⟩], [0, 0, 0, ⟨216, 0⟩, ⟨2, 0⟩, 0]],
   [[⟨0, 2⟩, 0], [0, ⟨-48, 0⟩], [0, ⟨0, -48⟩], [⟨-2, 0⟩, 0], [⟨0, 2⟩, 0], [0, ⟨48, 0⟩], [0, ⟨0, 48⟩], [⟨2, 0⟩, 0]],
   [],
   [[0, ⟨0, -17⟩, ⟨0, -2⟩, ⟨0, 48⟩, ⟨0, -5⟩, 0], [0, ⟨-7, 0⟩, ⟨2, 0⟩, ⟨-48, 0⟩, ⟨-3, 0⟩, 0], [0, ⟨0, -4⟩, ⟨0, 4⟩, ⟨0, 96⟩, 0, 0], [0, ⟨16, 0⟩, ⟨-4, 0⟩, ⟨-96, 0⟩, ⟨-4, 0⟩, 0], [0, ⟨0, 7⟩, ⟨0, -2⟩, ⟨0, 48⟩, ⟨0, 3⟩, 0], [0, ⟨7, 0⟩, ⟨-2, 0⟩, ⟨48, 0⟩, ⟨3, 0⟩, 0], [0, ⟨0, 16⟩, ⟨0, -4⟩, ⟨0, -96⟩, ⟨0, -4⟩, 0], [0, ⟨-16, 0⟩, ⟨4, 0⟩, ⟨96, 0⟩, ⟨4, 0⟩, 0]],
   [[⟨0, -2⟩, ⟨0, -48⟩], [⟨2, 0⟩, ⟨48, 0⟩], [⟨0, 4⟩, ⟨0, -96⟩], [⟨-4, 0⟩, ⟨96, 0⟩], [⟨0, -2⟩, ⟨0, -48⟩], [⟨-2, 0⟩, ⟨-48, 0⟩], [⟨0, -4⟩, ⟨0, 96⟩], [⟨4, 0⟩, ⟨-96, 0⟩]]]
/-- `4 ×` the transport of label `2` (`wE7o`). -/
def mxeT_e7_2 : Config GI := mkC
  [[],
   [],
   [[0, 0, 0, ⟨0, -216⟩, ⟨0, 2⟩, 0], [⟨-4, 0⟩, ⟨-48, 0⟩, 0, ⟨108, 0⟩, ⟨-4, 0⟩, ⟨48, 0⟩], [⟨0, 4⟩, ⟨0, -48⟩, 0, ⟨0, 108⟩, ⟨0, 4⟩, ⟨0, 48⟩], [0, 0, 0, ⟨-216, 0⟩, ⟨-2, 0⟩, 0], [0, 0, 0, ⟨0, 216⟩, ⟨0, 2⟩, 0], [⟨-4, 0⟩, ⟨48, 0⟩, 0, ⟨-108, 0⟩, ⟨-4, 0⟩, ⟨-48, 0⟩], [⟨0, -4⟩, ⟨0, 48⟩, 0, ⟨0, -108⟩, ⟨0, -4⟩, ⟨0, -48⟩], [0, 0, 0, ⟨216, 0⟩, ⟨2, 0⟩, 0]],
   [[⟨0, 2⟩, 0], [0, ⟨-48, 0⟩], [0, ⟨0, -48⟩], [⟨-2, 0⟩, 0], [⟨0, 2⟩, 0], [0, ⟨48, 0⟩], [0, ⟨0, 48⟩], [⟨2, 0⟩, 0]],
   [],
   [[0, ⟨0, -17⟩, ⟨0, -2⟩, ⟨0, 48⟩, ⟨0, -5⟩, 0], [0, ⟨-7, 0⟩, ⟨2, 0⟩, ⟨-48, 0⟩, ⟨-3, 0⟩, 0], [0, ⟨0, -4⟩, ⟨0, 4⟩, ⟨0, 96⟩, 0, 0], [0, ⟨16, 0⟩, ⟨-4, 0⟩, ⟨-96, 0⟩, ⟨-4, 0⟩, 0], [0, ⟨0, 7⟩, ⟨0, -2⟩, ⟨0, 48⟩, ⟨0, 3⟩, 0], [0, ⟨7, 0⟩, ⟨-2, 0⟩, ⟨48, 0⟩, ⟨3, 0⟩, 0], [0, ⟨0, 16⟩, ⟨0, -4⟩, ⟨0, -96⟩, ⟨0, -4⟩, 0], [0, ⟨-16, 0⟩, ⟨4, 0⟩, ⟨96, 0⟩, ⟨4, 0⟩, 0]],
   [[⟨0, -2⟩, ⟨0, -48⟩], [⟨2, 0⟩, ⟨48, 0⟩], [⟨0, 4⟩, ⟨0, -96⟩], [⟨-4, 0⟩, ⟨96, 0⟩], [⟨0, -2⟩, ⟨0, -48⟩], [⟨-2, 0⟩, ⟨-48, 0⟩], [⟨0, -4⟩, ⟨0, 96⟩], [⟨4, 0⟩, ⟨-96, 0⟩]]]
/-- Edges of `e8t` (pattern numbering) whose `SO` end may be an `SO(8)` and whose block needs a transport. -/
def mxeNeed_e8 : List Nat := [6, 7]
/-- `4 ×` the transport of label `1` (`wE8o`). -/
def mxeT_e8_1 : Config GI := mkC
  [[],
   [],
   [],
   [],
   [],
   [],
   [[⟨0, 5⟩, ⟨0, -5616⟩, ⟨0, -8⟩, ⟨0, -2808⟩, ⟨0, -2⟩, ⟨0, -30528⟩], [⟨3, 0⟩, ⟨-206352, 0⟩, ⟨-8, 0⟩, ⟨-103176, 0⟩, ⟨2, 0⟩, ⟨-75456, 0⟩], [0, ⟨0, 253728⟩, ⟨0, -4⟩, ⟨0, 126864⟩, ⟨0, 4⟩, ⟨0, 71424⟩], [⟨4, 0⟩, ⟨-147744, 0⟩, ⟨-4, 0⟩, ⟨-73872, 0⟩, ⟨-4, 0⟩, ⟨-18432, 0⟩], [⟨0, -3⟩, ⟨0, 206352⟩, ⟨0, 8⟩, ⟨0, 103176⟩, ⟨0, -2⟩, ⟨0, 75456⟩], [⟨-3, 0⟩, ⟨206352, 0⟩, ⟨8, 0⟩, ⟨103176, 0⟩, ⟨-2, 0⟩, ⟨75456, 0⟩], [⟨0, 4⟩, ⟨0, -147744⟩, ⟨0, -4⟩, ⟨0, -73872⟩, ⟨0, -4⟩, ⟨0, -18432⟩], [⟨-4, 0⟩, ⟨147744, 0⟩, ⟨4, 0⟩, ⟨73872, 0⟩, ⟨4, 0⟩, ⟨18432, 0⟩]],
   [[⟨0, 2⟩, ⟨0, -27720⟩], [⟨-2, 0⟩, ⟨27720, 0⟩], [⟨0, -4⟩, ⟨0, -55440⟩], [⟨4, 0⟩, ⟨55440, 0⟩], [⟨0, 2⟩, ⟨0, -27720⟩], [⟨2, 0⟩, ⟨-27720, 0⟩], [⟨0, 4⟩, ⟨0, 55440⟩], [⟨-4, 0⟩, ⟨-55440, 0⟩]]]
/-- `4 ×` the transport of label `2` (`wE8o`). -/
def mxeT_e8_2 : Config GI := mkC
  [[],
   [],
   [],
   [],
   [],
   [],
   [[⟨0, 5⟩, ⟨0, -5616⟩, ⟨0, -8⟩, ⟨0, -2808⟩, ⟨0, -2⟩, ⟨0, -30528⟩], [⟨3, 0⟩, ⟨-206352, 0⟩, ⟨-8, 0⟩, ⟨-103176, 0⟩, ⟨2, 0⟩, ⟨-75456, 0⟩], [0, ⟨0, 253728⟩, ⟨0, -4⟩, ⟨0, 126864⟩, ⟨0, 4⟩, ⟨0, 71424⟩], [⟨4, 0⟩, ⟨-147744, 0⟩, ⟨-4, 0⟩, ⟨-73872, 0⟩, ⟨-4, 0⟩, ⟨-18432, 0⟩], [⟨0, -3⟩, ⟨0, 206352⟩, ⟨0, 8⟩, ⟨0, 103176⟩, ⟨0, -2⟩, ⟨0, 75456⟩], [⟨-3, 0⟩, ⟨206352, 0⟩, ⟨8, 0⟩, ⟨103176, 0⟩, ⟨-2, 0⟩, ⟨75456, 0⟩], [⟨0, 4⟩, ⟨0, -147744⟩, ⟨0, -4⟩, ⟨0, -73872⟩, ⟨0, -4⟩, ⟨0, -18432⟩], [⟨-4, 0⟩, ⟨147744, 0⟩, ⟨4, 0⟩, ⟨73872, 0⟩, ⟨4, 0⟩, ⟨18432, 0⟩]],
   [[⟨0, 2⟩, ⟨0, -27720⟩], [⟨-2, 0⟩, ⟨27720, 0⟩], [⟨0, -4⟩, ⟨0, -55440⟩], [⟨4, 0⟩, ⟨55440, 0⟩], [⟨0, 2⟩, ⟨0, -27720⟩], [⟨2, 0⟩, ⟨-27720, 0⟩], [⟨0, 4⟩, ⟨0, 55440⟩], [⟨-4, 0⟩, ⟨-55440, 0⟩]]]


/-! ### `e6t`, centre type `true` -/

theorem mxeD6o_zero : ∀ e < e6t.edges.length, (etQ e6t e6Par true).eso e ∈ mxeAl6 → e ∉ ([] : List Nat) →
    ∀ i < 8, ∀ j < 8, pad (etD e6t ((etQ e6t e6Par true).eso e)) (etD e6t ((etQ e6t e6Par true).eso e))
      (soC (etD e6t ((etQ e6t e6Par true).esp e)) ((e6W true).Q e)) i j = 0 := by
  decide +kernel

/-- Mixed data for `e6t`, centre type `true`. -/
def mxeD6o : MxeEt e6t e6Par mxeAl6 true where
  W := e6W true
  T := fun _ => mkC []
  need := []
  hlt := by decide +kernel
  hzero := mxeD6o_zero
  htr e he := absurd he (by simp)
  hsp e he := absurd he (by simp)
  hchain := chain_of_B _ _ _ (by decide +kernel)
  hmeet := mxeMeet_of_B _ _ _ _ (by decide +kernel)
  hwalk := Or.inl (by decide +kernel)


/-! ### `e6t`, centre type `false` -/

theorem mxeD6u_tr1 : ∀ e ∈ mxeNeed_e6, ∀ A < 64,
    tr 8 (mmul 8 (ml_so8Gen 1 A) (soC (etD e6t ((etQ e6t e6Par false).esp e)) (mxeT_e6_1 e))) =
      tr 8 (mmul 8 (ml_so8Gen 0 A) (msmul 16 (pad (etD e6t ((etQ e6t e6Par false).eso e)) (etD e6t ((etQ e6t e6Par false).eso e))
        (soC (etD e6t ((etQ e6t e6Par false).esp e)) ((e6W false).Q e))))) := by
  decide +kernel

theorem mxeD6u_sp1 : ∀ e ∈ mxeNeed_e6, ∀ a < etD e6t ((etQ e6t e6Par false).esp e), ∀ a' < etD e6t ((etQ e6t e6Par false).esp e),
    spC 8 (mxeT_e6_1 e) a a' = msmul 16 (spC (etD e6t ((etQ e6t e6Par false).eso e)) ((e6W false).Q e)) a a' := by
  decide +kernel

theorem mxeD6u_tr2 : ∀ e ∈ mxeNeed_e6, ∀ A < 64,
    tr 8 (mmul 8 (ml_so8Gen 2 A) (soC (etD e6t ((etQ e6t e6Par false).esp e)) (mxeT_e6_2 e))) =
      tr 8 (mmul 8 (ml_so8Gen 0 A) (msmul 16 (pad (etD e6t ((etQ e6t e6Par false).eso e)) (etD e6t ((etQ e6t e6Par false).eso e))
        (soC (etD e6t ((etQ e6t e6Par false).esp e)) ((e6W false).Q e))))) := by
  decide +kernel

theorem mxeD6u_sp2 : ∀ e ∈ mxeNeed_e6, ∀ a < etD e6t ((etQ e6t e6Par false).esp e), ∀ a' < etD e6t ((etQ e6t e6Par false).esp e),
    spC 8 (mxeT_e6_2 e) a a' = msmul 16 (spC (etD e6t ((etQ e6t e6Par false).eso e)) ((e6W false).Q e)) a a' := by
  decide +kernel

theorem mxeD6u_zero : ∀ e < e6t.edges.length, (etQ e6t e6Par false).eso e ∈ mxeAl6 → e ∉ (mxeNeed_e6 : List Nat) →
    ∀ i < 8, ∀ j < 8, pad (etD e6t ((etQ e6t e6Par false).eso e)) (etD e6t ((etQ e6t e6Par false).eso e))
      (soC (etD e6t ((etQ e6t e6Par false).esp e)) ((e6W false).Q e)) i j = 0 := by
  decide +kernel

/-- Mixed data for `e6t`, centre type `false`. -/
def mxeD6u : MxeEt e6t e6Par mxeAl6 false where
  W := e6W false
  T := fun l => if l = 1 then mxeT_e6_1 else mxeT_e6_2
  need := mxeNeed_e6
  hlt := by decide +kernel
  hzero := mxeD6u_zero
  htr e he l hl A hA := by
    rcases hl with rfl | rfl
    · exact mxeD6u_tr1 e he A hA
    · exact mxeD6u_tr2 e he A hA
  hsp e he l hl a ha a' ha' := by
    rcases hl with rfl | rfl
    · exact mxeD6u_sp1 e he a ha a' ha'
    · exact mxeD6u_sp2 e he a ha a' ha'
  hchain := chain_of_B _ _ _ (by decide +kernel)
  hmeet := mxeMeet_of_B _ _ _ _ (by decide +kernel)
  hwalk := Or.inr ⟨0, [2, 0, 2], by decide +kernel, by decide +kernel, by decide +kernel⟩


/-! ### `e7t`, centre type `true` -/

theorem mxeD7o_tr1 : ∀ e ∈ mxeNeed_e7, ∀ A < 64,
    tr 8 (mmul 8 (ml_so8Gen 1 A) (soC (etD e7t ((etQ e7t e7Par true).esp e)) (mxeT_e7_1 e))) =
      tr 8 (mmul 8 (ml_so8Gen 0 A) (msmul 16 (pad (etD e7t ((etQ e7t e7Par true).eso e)) (etD e7t ((etQ e7t e7Par true).eso e))
        (soC (etD e7t ((etQ e7t e7Par true).esp e)) ((e7W true).Q e))))) := by
  decide +kernel

theorem mxeD7o_sp1 : ∀ e ∈ mxeNeed_e7, ∀ a < etD e7t ((etQ e7t e7Par true).esp e), ∀ a' < etD e7t ((etQ e7t e7Par true).esp e),
    spC 8 (mxeT_e7_1 e) a a' = msmul 16 (spC (etD e7t ((etQ e7t e7Par true).eso e)) ((e7W true).Q e)) a a' := by
  decide +kernel

theorem mxeD7o_tr2 : ∀ e ∈ mxeNeed_e7, ∀ A < 64,
    tr 8 (mmul 8 (ml_so8Gen 2 A) (soC (etD e7t ((etQ e7t e7Par true).esp e)) (mxeT_e7_2 e))) =
      tr 8 (mmul 8 (ml_so8Gen 0 A) (msmul 16 (pad (etD e7t ((etQ e7t e7Par true).eso e)) (etD e7t ((etQ e7t e7Par true).eso e))
        (soC (etD e7t ((etQ e7t e7Par true).esp e)) ((e7W true).Q e))))) := by
  decide +kernel

theorem mxeD7o_sp2 : ∀ e ∈ mxeNeed_e7, ∀ a < etD e7t ((etQ e7t e7Par true).esp e), ∀ a' < etD e7t ((etQ e7t e7Par true).esp e),
    spC 8 (mxeT_e7_2 e) a a' = msmul 16 (spC (etD e7t ((etQ e7t e7Par true).eso e)) ((e7W true).Q e)) a a' := by
  decide +kernel

theorem mxeD7o_zero : ∀ e < e7t.edges.length, (etQ e7t e7Par true).eso e ∈ mxeAl7 → e ∉ (mxeNeed_e7 : List Nat) →
    ∀ i < 8, ∀ j < 8, pad (etD e7t ((etQ e7t e7Par true).eso e)) (etD e7t ((etQ e7t e7Par true).eso e))
      (soC (etD e7t ((etQ e7t e7Par true).esp e)) ((e7W true).Q e)) i j = 0 := by
  decide +kernel

/-- Mixed data for `e7t`, centre type `true`. -/
def mxeD7o : MxeEt e7t e7Par mxeAl7 true where
  W := e7W true
  T := fun l => if l = 1 then mxeT_e7_1 else mxeT_e7_2
  need := mxeNeed_e7
  hlt := by decide +kernel
  hzero := mxeD7o_zero
  htr e he l hl A hA := by
    rcases hl with rfl | rfl
    · exact mxeD7o_tr1 e he A hA
    · exact mxeD7o_tr2 e he A hA
  hsp e he l hl a ha a' ha' := by
    rcases hl with rfl | rfl
    · exact mxeD7o_sp1 e he a ha a' ha'
    · exact mxeD7o_sp2 e he a ha a' ha'
  hchain := chain_of_B _ _ _ (by decide +kernel)
  hmeet := mxeMeet_of_B _ _ _ _ (by decide +kernel)
  hwalk := Or.inl (by decide +kernel)


/-! ### `e7t`, centre type `false` -/

theorem mxeD7u_zero : ∀ e < e7t.edges.length, (etQ e7t e7Par false).eso e ∈ mxeAl7 → e ∉ ([] : List Nat) →
    ∀ i < 8, ∀ j < 8, pad (etD e7t ((etQ e7t e7Par false).eso e)) (etD e7t ((etQ e7t e7Par false).eso e))
      (soC (etD e7t ((etQ e7t e7Par false).esp e)) ((e7W false).Q e)) i j = 0 := by
  decide +kernel

/-- Mixed data for `e7t`, centre type `false`. -/
def mxeD7u : MxeEt e7t e7Par mxeAl7 false where
  W := e7W false
  T := fun _ => mkC []
  need := []
  hlt := by decide +kernel
  hzero := mxeD7u_zero
  htr e he := absurd he (by simp)
  hsp e he := absurd he (by simp)
  hchain := chain_of_B _ _ _ (by decide +kernel)
  hmeet := mxeMeet_of_B _ _ _ _ (by decide +kernel)
  hwalk := Or.inl (by decide +kernel)


/-! ### `e8t`, centre type `true` -/

theorem mxeD8o_tr1 : ∀ e ∈ mxeNeed_e8, ∀ A < 64,
    tr 8 (mmul 8 (ml_so8Gen 1 A) (soC (etD e8t ((etQ e8t e8Par true).esp e)) (mxeT_e8_1 e))) =
      tr 8 (mmul 8 (ml_so8Gen 0 A) (msmul 16 (pad (etD e8t ((etQ e8t e8Par true).eso e)) (etD e8t ((etQ e8t e8Par true).eso e))
        (soC (etD e8t ((etQ e8t e8Par true).esp e)) ((e8W true).Q e))))) := by
  decide +kernel

theorem mxeD8o_sp1 : ∀ e ∈ mxeNeed_e8, ∀ a < etD e8t ((etQ e8t e8Par true).esp e), ∀ a' < etD e8t ((etQ e8t e8Par true).esp e),
    spC 8 (mxeT_e8_1 e) a a' = msmul 16 (spC (etD e8t ((etQ e8t e8Par true).eso e)) ((e8W true).Q e)) a a' := by
  decide +kernel

theorem mxeD8o_tr2 : ∀ e ∈ mxeNeed_e8, ∀ A < 64,
    tr 8 (mmul 8 (ml_so8Gen 2 A) (soC (etD e8t ((etQ e8t e8Par true).esp e)) (mxeT_e8_2 e))) =
      tr 8 (mmul 8 (ml_so8Gen 0 A) (msmul 16 (pad (etD e8t ((etQ e8t e8Par true).eso e)) (etD e8t ((etQ e8t e8Par true).eso e))
        (soC (etD e8t ((etQ e8t e8Par true).esp e)) ((e8W true).Q e))))) := by
  decide +kernel

theorem mxeD8o_sp2 : ∀ e ∈ mxeNeed_e8, ∀ a < etD e8t ((etQ e8t e8Par true).esp e), ∀ a' < etD e8t ((etQ e8t e8Par true).esp e),
    spC 8 (mxeT_e8_2 e) a a' = msmul 16 (spC (etD e8t ((etQ e8t e8Par true).eso e)) ((e8W true).Q e)) a a' := by
  decide +kernel

theorem mxeD8o_zero : ∀ e < e8t.edges.length, (etQ e8t e8Par true).eso e ∈ mxeAl8 → e ∉ (mxeNeed_e8 : List Nat) →
    ∀ i < 8, ∀ j < 8, pad (etD e8t ((etQ e8t e8Par true).eso e)) (etD e8t ((etQ e8t e8Par true).eso e))
      (soC (etD e8t ((etQ e8t e8Par true).esp e)) ((e8W true).Q e)) i j = 0 := by
  decide +kernel

/-- Mixed data for `e8t`, centre type `true`. -/
def mxeD8o : MxeEt e8t e8Par mxeAl8 true where
  W := e8W true
  T := fun l => if l = 1 then mxeT_e8_1 else mxeT_e8_2
  need := mxeNeed_e8
  hlt := by decide +kernel
  hzero := mxeD8o_zero
  htr e he l hl A hA := by
    rcases hl with rfl | rfl
    · exact mxeD8o_tr1 e he A hA
    · exact mxeD8o_tr2 e he A hA
  hsp e he l hl a ha a' ha' := by
    rcases hl with rfl | rfl
    · exact mxeD8o_sp1 e he a ha a' ha'
    · exact mxeD8o_sp2 e he a ha a' ha'
  hchain := chain_of_B _ _ _ (by decide +kernel)
  hmeet := mxeMeet_of_B _ _ _ _ (by decide +kernel)
  hwalk := Or.inl (by decide +kernel)


/-! ### `e8t`, centre type `false` -/

theorem mxeD8u_zero : ∀ e < e8t.edges.length, (etQ e8t e8Par false).eso e ∈ mxeAl8 → e ∉ ([] : List Nat) →
    ∀ i < 8, ∀ j < 8, pad (etD e8t ((etQ e8t e8Par false).eso e)) (etD e8t ((etQ e8t e8Par false).eso e))
      (soC (etD e8t ((etQ e8t e8Par false).esp e)) ((e8W false).Q e)) i j = 0 := by
  decide +kernel

/-- Mixed data for `e8t`, centre type `false`. -/
def mxeD8u : MxeEt e8t e8Par mxeAl8 false where
  W := e8W false
  T := fun _ => mkC []
  need := []
  hlt := by decide +kernel
  hzero := mxeD8u_zero
  htr e he := absurd he (by simp)
  hsp e he := absurd he (by simp)
  hchain := chain_of_B _ _ _ (by decide +kernel)
  hmeet := mxeMeet_of_B _ _ _ _ (by decide +kernel)
  hwalk := Or.inl (by decide +kernel)

end N2.HU
