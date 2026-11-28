import N2Classification.Higgsless.Catalogue

/-!
# The paper's list (i)–(vi) of candidate Higgsless Lagrangian SCFTs (`new_ver2.tex` §3.1)

* (i)   `USp(4)` (or `SO(5)`) with `½ 16`: `FFSingle`;
* (ii)  `SU(3) × SU(2)` with `½ (8, 2)`: `FFRare` (both factor orders);
* (iii) the `E₇` bifundamental quiver `USp(16)[SO(14)–USp(8)–SO(6), SO(12)–USp(4), SO(10)]`;
* (iv)  the `E₈` bifundamental quiver
        `USp(28)[SO(24)–USp(16)–SO(12)–USp(4), SO(20)–USp(8), SO(16)]`;
* (v)   for `m = 4k`, `k ≥ 1`: `USp(m)[SO((m+4)/2), SO((m+4)/2), SO(m)–USp(m-4)–SO(m-4)–⋯–USp(4)–SO(4)]`;
* (vi)  `½ asym3 – USp(8) – SO(6)` (`USp(8)` with `½ 48 ⊕ ½ (8, 6)`, `SO(6) = SU(4)` acting
        through `Λ²`).

(iii)–(vi) are realisations (`Realizes`, `Catalogue/Defs.lean`) of explicit skeleta, so the
order of the factors and of the hypers is free, `SO(6)` is `SU(4)` through `Λ² = 6`, `SO(4)` is
`SU(2) × SU(2)` (the `so4` node: the 3-gon `½(4, 2, 2)`), and `USp(4)` may be `SO(5)` through its
spinor.  `SO(8)` nodes realise their edges through `8_v`, `8_s` or `8_c` (`roles`); the paper's
theories use **one** `8` per `SO(8)` factor (up to triality), which is `D4Uniform`; the mixed
choices are the separate disjunct `InPaperListTwisted` (duality frames of (v)).  For (vi) the
`USp(8)` residual is filled by the half-hyper in `asym3 = [0, 0, 1, 0]`.
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue

/-- Kind and irrep of an `SO(N)` node, `N` even `≥ 4`: `so4`, `SU(4)` through `Λ²`, `D (N/2)`. -/
def soK (N : Nat) : Kind := if N = 4 then .so4 else if N = 6 then .fac (.A 3) else .fac (.D (N / 2))
def soR (N : Nat) : Rep := if N = 6 then .L2 else .V

/-- `SO(N)` node, `USp(N)` node. -/
def soN (N : Nat) : Node := ⟨soK N, N - 2, 0⟩
def spN (N : Nat) : Node := ⟨.fac (.C (N / 2)), N, 0⟩

/-- Half-bifundamental between the `SO(N)` node `i` and the `USp` node `j` (oriented `USp → so4`
for `N = 4`, as `EdgeHyp` requires). -/
def bfe (N i j : Nat) : Edge := if N = 4 then ⟨j, i, .F, .V, true⟩ else ⟨i, j, soR N, .F, true⟩

/-- (iii) The `E₇` quiver. Nodes: `0 USp(16), 1 SO(14), 2 USp(8), 3 SO(6), 4 SO(12), 5 USp(4),
6 SO(10)`. -/
def skE7 : Skeleton :=
  ⟨[spN 16, soN 14, spN 8, soN 6, soN 12, spN 4, soN 10],
   [bfe 14 1 0, bfe 14 1 2, bfe 6 3 2, bfe 12 4 0, bfe 12 4 5, bfe 10 6 0]⟩

/-- (iv) The `E₈` quiver. Nodes: `0 USp(28), 1 SO(24), 2 USp(16), 3 SO(12), 4 USp(4), 5 SO(20),
6 USp(8), 7 SO(16)`. -/
def skE8 : Skeleton :=
  ⟨[spN 28, soN 24, spN 16, soN 12, spN 4, soN 20, spN 8, soN 16],
   [bfe 24 1 0, bfe 24 1 2, bfe 12 3 2, bfe 12 3 4, bfe 20 5 0, bfe 20 5 6, bfe 16 7 0]⟩

/-- The chain `SO(4k) – USp(4k-4) – SO(4k-4) – ⋯ – USp(4) – SO(4)` hanging from node `0`;
nodes `3 + 2t` (`SO(4k - 4t)`, `t < k`) and `4 + 2t` (`USp(4k - 4t - 4)`, `t < k - 1`). -/
def dnChainNodes (k : Nat) : List Node :=
  (List.range (2 * k - 1)).map fun u =>
    if u % 2 = 0 then soN (4 * k - 2 * u) else spN (4 * k - 2 * u - 2)

def dnChainEdges (k : Nat) : List Edge :=
  (List.range (2 * k - 1)).map fun u =>
    if u % 2 = 0 then bfe (4 * k - 2 * u) (3 + u) (if u = 0 then 0 else 2 + u)
    else bfe (4 * k - 2 * u + 2) (2 + u) (3 + u)

/-- (v) The `D_n` family, `m = 4k`: `0 USp(m)`, `1, 2 SO((m+4)/2) = SO(2k+2)`, then the chain. -/
def skDn (k : Nat) : Skeleton :=
  ⟨[spN (4 * k), soN (2 * k + 2), soN (2 * k + 2)] ++ dnChainNodes k,
   [bfe (2 * k + 2) 1 0, bfe (2 * k + 2) 2 0] ++ dnChainEdges k⟩

/-- (vi) `½ asym3 – USp(8) – SO(6)`: `0 USp(8)` (residual `14`, the `½ 48`), `1 SO(6)`. -/
def skVI : Skeleton := ⟨[⟨.fac (.C 4), 8, 14⟩, soN 6], [bfe 6 1 0]⟩

theorem paper_budgets : budgetOK skE7 = true ∧ budgetOK skE8 = true ∧ budgetOK skVI = true ∧
    budgetOK (skDn 1) = true ∧ budgetOK (skDn 2) = true ∧ budgetOK (skDn 3) = true ∧
    budgetOK (skDn 4) = true ∧ budgetOK (skDn 5) = true := by decide +kernel

/-- Every `SO(8)` factor acts through a single `8` on all hypers charged under it. -/
def D4Uniform (fs : List Factor) (c : List SHyper) : Prop :=
  ∀ a < fs.length, fs.getD a .G2 = .D 4 → ∀ h ∈ c, ∀ h' ∈ c,
    ¬ TrivAt (gaugeOf fs) h a → ¬ TrivAt (gaugeOf fs) h' a → wAt h a = wAt h' a

/-- **Triality-twisted frames** of (iii)–(v): any `8_v/8_s/8_c` choice per edge at the `SO(8)`
nodes that `Realizes` allows. The paper (v2, §3.5 "Triality frames", and App. B) identifies the
mixed `USp(4) – SO(8) – USp(8)` node of the `D_n` quivers (`n ≥ 6`) as another weakly coupled
frame of (v) (Argyres–Seiberg on the tail `[SO(8)] – USp(4) – SO(4)`); (iii), (iv) have no
`SO(8)` node. These are expected Higgsless and are covered on the converse side. -/
def InPaperListTwisted (fs : List Factor) (c : List SHyper) : Prop :=
  Realizes skE7 fs c ∨ Realizes skE8 fs c ∨ ∃ k, 1 ≤ k ∧ Realizes (skDn k) fs c

/-! ### `SO(5) ≅ USp(4)` dual frames of (v)

The paper (App. "Dualities among branches") identifies the tail `– SO(5) – USp(2) – SO(3)`
(`USp(4)` through `𝟓 = Λ²`, an `SU(2)`, and an `SU(2)` through its adjoint) with `– USp(4) – SO(4)`
by class S duality. Among (i)–(vi) only the `D_n` family (v) has `USp(4) – SO(4)` tails ((iii),
(iv) end in `USp(4)` nodes attached to `SO(12)`, which is not this tail; (vi) has none):
* `m = 4` (`skDn 1 = USp(4)[SO(4)³]`): any `j = 1, 2, 3` of the three leaves (`pdDual1 j`, effective
  shapes `D₅`, `E₆`, `Ẽ₆`; `j = 3` is `SO(5) – (USp(2) – SO(3))³`);
* `m = 4k ≥ 8`: the last `USp(4) – SO(4)` of the long arm (`pdDnDual k`, shape `D_{2k+3}`).
These frames have the same `n_h`, `n_v` as (v); their Higgslessness is **conditional on the class S
duality** (as for the triality frames), not proved by the paper's preprojective argument, which
applies to the bifundamental frame. The skeleta are those of `IsDualFrameV` (branch `hl-ade2`,
`Cover/ADEDualV.lean`); `Upper/DualFrames.lean` proves `IsDualFrameV ⊆ InPaperListDual`. -/

/-- An `SU(2)` node. -/
def pdSU2 : Node := ⟨.fac (.A 1), 2, 0⟩

/-- `USp(4)[SO(4)^{3−j}, (SO(5)–USp(2)–SO(3))^j]`. -/
def pdDual1 (j : Nat) : Skeleton :=
  ⟨[spN 4] ++ List.replicate (3 - j) (soN 4) ++ (List.replicate j [pdSU2, pdSU2]).flatten,
   (List.range (3 - j)).map (fun i => bfe 4 (1 + i) 0) ++
   ((List.range j).map fun i =>
      [⟨0, 4 - j + 2 * i, .L2, .F, true⟩, ⟨4 - j + 2 * i, 5 - j + 2 * i, .F, .adj, true⟩]).flatten⟩

/-- (v) at `m = 4k`, `k ≥ 2`, with the tail `USp(4) – SO(4)` replaced by
`USp(4)_{Λ²} – SU(2) – SU(2)_{adj}`. -/
def pdDnDual (k : Nat) : Skeleton :=
  ⟨([spN (4 * k), soN (2 * k + 2), soN (2 * k + 2)] ++ (dnChainNodes k).dropLast) ++
      [pdSU2, pdSU2],
   ([bfe (2 * k + 2) 1 0, bfe (2 * k + 2) 2 0] ++ (dnChainEdges k).dropLast) ++
      [⟨2 * k, 2 * k + 1, .L2, .F, true⟩, ⟨2 * k + 1, 2 * k + 2, .F, .adj, true⟩]⟩

theorem pdDual_budgets : budgetOK (pdDual1 1) = true ∧ budgetOK (pdDual1 2) = true ∧
    budgetOK (pdDual1 3) = true ∧ budgetOK (pdDnDual 2) = true ∧ budgetOK (pdDnDual 3) = true := by
  decide +kernel

/-- **`SO(5) ≅ USp(4)` dual frames of (v)** (any triality choice that `Realizes` allows). -/
def InPaperListDual (fs : List Factor) (c : List SHyper) : Prop :=
  (∃ j, 1 ≤ j ∧ j ≤ 3 ∧ Realizes (pdDual1 j) fs c) ∨ (∃ k, 2 ≤ k ∧ Realizes (pdDnDual k) fs c)

/-- **The paper's list (i)–(vi)**, with the triality-twisted frames of (iii)–(v) and the
`SO(5) ≅ USp(4)` dual frames of (v) as separate disjuncts (both conditional on dualities). -/
def InPaperList (fs : List Factor) (c : List SHyper) : Prop :=
  FFSingle fs c ∨ FFRare fs c ∨
  (D4Uniform fs c ∧ (Realizes skE7 fs c ∨ Realizes skE8 fs c ∨
    (∃ k, 1 ≤ k ∧ Realizes (skDn k) fs c))) ∨
  (Realizes skVI fs c ∧ ∃ h ∈ c, ∃ a < fs.length, fs.getD a .G2 = .C 4 ∧ wAt h a = [0, 0, 1, 0]) ∨
  InPaperListTwisted fs c ∨ InPaperListDual fs c

end Higgsless
end N2
