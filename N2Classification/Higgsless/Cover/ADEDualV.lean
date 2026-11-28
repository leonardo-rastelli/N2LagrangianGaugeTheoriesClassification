import N2Classification.Higgsless.Cover.ADEDual

/-!
# The `SO(5) ≅ USp(4)` dual frames of (v) (`IsDualFrameV`)

The paper (App. "Dualities among branches") identifies `– SO(5) – USp(2) – SO(3)`
(`– USp(4)_{Λ²} – SU(2) – SU(2)_{adj}`) with `– USp(4) – SO(4)` by class S duality.  In the `D_n`
family (v) the `USp(4) – SO(4)` tails are:
* `m = 4` (`skDn 1 = USp(4)[SO(4)³]`): each of the three `SO(4)` leaves with the centre;
* `m = 4k ≥ 8`: the last `USp(4) – SO(4)` of the long arm.
Replacing tails gives:
* `skDual1 j`, `j = 1, 2, 3`: `USp(4)[SO(4)^{3−j}, (SO(5)–USp(2)–SO(3))^j]`, effective shapes
  `D₅`, `E₆`, `Ẽ₆` (`j = 3` is `SO(5) – (USp(2) – SO(3))³`);
* `skDnDual k`, `k ≥ 2`: (v) at `m = 4k` with the tail `USp(4) – SO(4)` replaced
  (`USp(4)` acting through `𝟒` on the `SO(8)` and through `𝟓` on the new `SU(2)`), shape
  `D_{2k+3}`.
The same contents are expected Higgsless (same `n_h`, `n_v` as (v)); `IsDualFrameV` is meant to be
`⊆ InPaperListDual` (hl-target).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue

/-- An `SU(2)` node. -/
def su2N : Node := ⟨.fac (.A 1), 2, 0⟩

/-- `USp(4)[SO(4)^{3−j}, (SO(5)–USp(2)–SO(3))^j]`: node `0` the `USp(4)`, then the `3 − j` `SO(4)`
leaves, then the `j` pairs `SU(2)_{Λ²}`, `SU(2)_{adj}`. -/
def skDual1 (j : Nat) : Skeleton :=
  ⟨[spN 4] ++ List.replicate (3 - j) (soN 4) ++ (List.replicate j [su2N, su2N]).flatten,
   (List.range (3 - j)).map (fun i => bfe 4 (1 + i) 0) ++
   ((List.range j).map fun i =>
      [⟨0, 4 - j + 2 * i, .L2, .F, true⟩, ⟨4 - j + 2 * i, 5 - j + 2 * i, .F, .adj, true⟩]).flatten⟩

/-- (v) at `m = 4k`, `k ≥ 2`, with the tail `USp(4) – SO(4)` replaced by
`USp(4)_{Λ²} – SU(2) – SU(2)_{adj}`: the `SO(4)` (node `2k + 1`) becomes an `SU(2)`, joined to the
`USp(4)` (node `2k`) through `Λ²`, and a new `SU(2)` (node `2k + 2`) through its adjoint. -/
def skDnDual (k : Nat) : Skeleton :=
  ⟨([spN (4 * k), soN (2 * k + 2), soN (2 * k + 2)] ++ (dnChainNodes k).dropLast) ++
      [su2N, su2N],
   ([bfe (2 * k + 2) 1 0, bfe (2 * k + 2) 2 0] ++ (dnChainEdges k).dropLast) ++
      [⟨2 * k, 2 * k + 1, .L2, .F, true⟩, ⟨2 * k + 1, 2 * k + 2, .F, .adj, true⟩]⟩

theorem skDual_budgets : budgetOK (skDual1 1) = true ∧ budgetOK (skDual1 2) = true ∧
    budgetOK (skDual1 3) = true ∧ budgetOK (skDnDual 2) = true ∧ budgetOK (skDnDual 3) = true ∧
    budgetOK (skDnDual 4) = true := by decide +kernel

/-- **The `SO(5) ≅ USp(4)` dual frames of (v)** (expected Higgsless; to be `InPaperListDual`). -/
def IsDualFrameV (fs : List Factor) (c : List SHyper) : Prop :=
  (∃ j, 1 ≤ j ∧ j ≤ 3 ∧ Realizes (skDual1 j) fs c) ∨ (∃ k, 2 ≤ k ∧ Realizes (skDnDual k) fs c)

end Higgsless
end N2
