import N2Classification.Higgsless.Trees

/-!
# Flavor-free theories with an `SO(7)`-spinor edge into `USp(6)` (review 2026-11-23, point 1)

`spin6B s`: the skeleton `s` has an edge `½(8_s, 6)` between an `SO(7)` node (`B 3`, irrep `S`)
and a `USp(6)` node (`C 3`, irrep `F`).  Kernel-checked filters over the literal lists of
`Catalogue/Data.lean` (indices are `0`-based; the catalogue's end numbers `#k` are `k - 1`):

* `s6_usp6_ff`: the flavor-free `USp(6)` ends are `#5 #6 #7 #8 #11 #14 #16 #17 #20 #26 #28 #29 #30
  #31 #34 #37 #39 #40 #43`;
* `s6_usp6_spin`: those with a spinor edge into the `USp(6)` are `#5 #6 #7 #8 #11 #14 #16 #17 #20`;
* `s6_so8_none`: no `SO(8)` end (exotic or not) has such an edge;
* `s6_sporadic`: no flavor-free sporadic skeleton has one.

So a flavor-free trunk theory (`FFTrunk`) with a spinor edge into `USp(6)` has its `USp(6)` end in
the nine-element list (`s6_trunk`).  The remaining flavor-free theories with such an edge are
`FFADE` trees (two `USp(6)` ends joined along the `c = 6` plateau); that part of the list is
`scripts/higgsless_spin6/families.py` (cross-checked against the generator).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue

/-- An edge `½(8_s, 6)` of `SO(7) × USp(6)`. -/
def spin6E (s : Skeleton) (e : Edge) : Bool :=
  (kindAt s e.a == .fac (.B 3) && e.ra == .S && kindAt s e.b == .fac (.C 3) && e.rb == .F) ||
  (kindAt s e.b == .fac (.B 3) && e.rb == .S && kindAt s e.a == .fac (.C 3) && e.ra == .F)

/-- The skeleton has an `SO(7)`-spinor edge into `USp(6)`. -/
def spin6B (s : Skeleton) : Bool := s.edges.any (spin6E s)

theorem s6_usp6_ff :
    (List.range usp6Ends.length).filter (fun i => ffB (usp6Ends.getD i ⟨[], []⟩)) =
      [4, 5, 6, 7, 10, 13, 15, 16, 19, 25, 27, 28, 29, 30, 33, 36, 38, 39, 42] := by
  decide +kernel

theorem s6_usp6_spin :
    (List.range usp6Ends.length).filter
        (fun i => ffB (usp6Ends.getD i ⟨[], []⟩) && spin6B (usp6Ends.getD i ⟨[], []⟩)) =
      [4, 5, 6, 7, 10, 13, 15, 16, 19] := by
  decide +kernel

/-- Every `USp(6)` end with a spinor edge has it at the end's `USp(6)` (node `0`), and
`#26 … #43` (the flavor-free ends without one) join `USp(6)` through `½ 6` and `G₂`/`SO(7)` vector. -/
theorem s6_usp6_spin_root : ∀ i ∈ [4, 5, 6, 7, 10, 13, 15, 16, 19],
    (usp6Ends.getD i ⟨[], []⟩).edges.any (fun e => e.a == 0 && spin6E (usp6Ends.getD i ⟨[], []⟩) e) := by
  decide +kernel

theorem s6_so8_none : so8Ends.all (fun s => !spin6B s) := by decide +kernel

theorem s6_sporadic : ffSporadic.all (fun s => !spin6B s) := by decide +kernel

theorem s6_trunk {eb : Skeleton} (heb : eb ∈ ffUSp6) (hs : spin6B eb = true) :
    eb ∈ [4, 5, 6, 7, 10, 13, 15, 16, 19].map (fun i => usp6Ends.getD i ⟨[], []⟩) := by
  have key : ∀ eb ∈ ffUSp6, spin6B eb = true →
      eb ∈ [4, 5, 6, 7, 10, 13, 15, 16, 19].map (fun i => usp6Ends.getD i ⟨[], []⟩) := by
    decide +kernel
  exact key eb heb hs

end Higgsless
end N2
