import N2Classification.Higgsless.Cover.FinIrrPl
import N2Classification.Higgsless.Cover.ADEEtW

/-!
# Irregular finite shapes: the families of the open members (branch `ub-finA`, `fa_`)

The members of `adeH_finIrrOpen` (finite `A, D, E` effective shape, flavor-free, irregular, not a
dual frame of (v), no placed `D̃` of the extended graph) found by the census
(`scripts/higgsless_finirr/results/finirr_open_irregular_M44.txt`, root label `M ≤ 44`, no
plateau) and by the plateau search (`scripts/higgsless_finA/plat.py`, `c = 6` plateau up to `4`
steps, `M ≤ 12` with `2`) fall into the following skeleton families
(`scripts/higgsless_finA/fam.py`; `docs/HIGGSLESS_FINIRR.md`):

* `fa_skV1 k … fa_skV4 k b` (`k ≥ 3`): the `D_n` family (v) at `m = 4k` with its tail replaced by
  `SO(12)+½S+½C`; `SO(12)+½S[USp(4)]` (also `½C`: same skeleton); `USp(8)+½□[G₂]`;
  `USp(8)[SO(7)_S[SU(2)_S]]` (`b = true`) or `USp(8)[SO(7)_S[SU(2)_V+½□]]` (`b = false`);
* `fa_skW k` (`k ≥ 2`): `m = 4k + 2`, `USp(m)[SO(2k+3)², SO(m)[USp(m−4)[⋯ SO(10)[USp(6)+½□+½Λ³]]]]`;
* `fa_skC L a b` (`fa_cOK L a b`): the `c = 6` chains `E_a – USp(6) – (SO(8) – USp(6))^L – E_b`
  with end gadgets `fa_cEnd` (an `SO(7)` through `8_s`, or through `7` with a `½□` on the
  attaching `USp(6)`, carrying one of nine subtrees; or `G₂[SU(2)+½□]` with a `½□`);
* `fa_spSk`: the 86 remaining skeleta (all with root label `≤ 44`; the `E`-type ones and the
  small ones, `M ≤ 12`, including the `k = 2` members of the `V3`, `V4` and the `k = 1` member of
  the `W` family).

`fa_EtPlaced` is the `Ẽ` analogue of `fir_DtPlaced` (an `Ẽ₆, Ẽ₇, Ẽ₈` placed with residual
leaves); `fa_EtPlaced_wit` (**proved**) gives its Higgs witness.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-! ## Building blocks -/

/-- `SO(N)` as a skeleton kind: `SO(3) = SU(2)` (adjoint), `SO(4)` the `so4` node,
`SO(5) = USp(4)` (`Λ²`), `SO(6) = SU(4)` (`Λ²`). -/
def faSoK (N : Nat) : Kind :=
  if N = 3 then .fac (.A 1) else if N = 4 then .so4 else if N = 5 then .fac (.C 2) else
  if N = 6 then .fac (.A 3) else if N % 2 = 1 then .fac (.B (N / 2)) else .fac (.D (N / 2))
/-- The vector of `SO(N)` in `faSoK N`. -/
def faSoR (N : Nat) : Rep := if N = 3 then .adj else if N = 5 ∨ N = 6 then .L2 else .V
/-- `SO(N)` node with residual `r`. -/
def faSo (N r : Nat) : Node := ⟨faSoK N, N, r⟩
/-- `USp(N)` node with residual `r`. -/
def faSp (N r : Nat) : Node := ⟨.fac (.C (N / 2)), N, r⟩
/-- `SU(2)` node with residual `r`. -/
def faSu2 (r : Nat) : Node := ⟨.fac (.A 1), 2, r⟩
/-- `SO(7)`, `G₂`, `SO(4)` nodes. -/
def faSo7 : Node := ⟨.fac (.B 3), 7, 0⟩
def faG2 : Node := ⟨.fac .G2, 7, 0⟩
def faSo4 : Node := ⟨.so4, 4, 0⟩

/-- Half-bifundamental between the `SO(N)` node `i` and the `USp` node `j`. -/
def faBf (N i j : Nat) : Edge := if N = 4 then ⟨j, i, .F, .V, true⟩ else ⟨i, j, faSoR N, .F, true⟩

/-- The chain `SO(top) – USp(top−4) – SO(top−4) – ⋯` of length `len`, nodes `st + u`, hanging from
the `USp(top)` node `root`. -/
def faChN (top len : Nat) : List Node :=
  (List.range len).map fun u => if u % 2 = 0 then faSo (top - 2 * u) 0 else faSp (top - 2 * u - 2) 0
def faChE (top len st root : Nat) : List Edge :=
  (List.range len).map fun u =>
    let prev := if u = 0 then root else st + u - 1
    if u % 2 = 0 then faBf (top - 2 * u) (st + u) prev else faBf (top - 2 * u + 2) prev (st + u)

/-- Shift an edge. -/
def faShE (o : Nat) (E : Edge) : Edge := { E with a := E.a + o, b := E.b + o }

/-- Attach the gadget `g` (root = its node `0`) to `s` by the edge `E` (global indices; the root
of `g` is the node `s.nodes.length`). -/
def faAtt (s g : Skeleton) (E : Edge) : Skeleton :=
  ⟨s.nodes ++ g.nodes, s.edges ++ E :: g.edges.map (faShE s.nodes.length)⟩

/-- `USp(m)[SO(N), SO(N), chain]`: centre `0`, leaves `1, 2`, the chain from `SO(m)` of length
`len` at nodes `3, …`. -/
def faDBase (m N len : Nat) : Skeleton :=
  ⟨[faSp m 0, faSo N 0, faSo N 0] ++ faChN m len, [faBf N 1 0, faBf N 2 0] ++ faChE m len 3 0⟩

/-- The last node of the chain (the centre if the chain is empty). -/
def faTip (len : Nat) : Nat := if len = 0 then 0 else 2 + len

/-! ## The (v)-type families, `m = 4k`, `k ≥ 3` -/

/-- `… SO(12)+½S+½C` (tip `USp(12)`). -/
def fa_skV1 (k : Nat) : Skeleton :=
  faAtt (faDBase (4 * k) (2 * k + 2) (2 * k - 6)) ⟨[faSo 12 16], []⟩
    (faBf 12 (2 * k - 3) (faTip (2 * k - 6)))
/-- `… SO(12)+½S[USp(4)]` (or `½C`). -/
def fa_skV2 (k : Nat) : Skeleton :=
  faAtt (faDBase (4 * k) (2 * k + 2) (2 * k - 6)) ⟨[faSo 12 8, faSp 4 0], [faBf 12 0 1]⟩
    (faBf 12 (2 * k - 3) (faTip (2 * k - 6)))
/-- `… SO(12)[USp(8)+½□[G₂]]` (tip `SO(12)`). -/
def fa_skV3 (k : Nat) : Skeleton :=
  faAtt (faDBase (4 * k) (2 * k + 2) (2 * k - 5)) ⟨[faSp 8 1, faG2], [⟨0, 1, .F, .seven, true⟩]⟩
    (faBf 12 (faTip (2 * k - 5)) (2 * k - 2))
/-- `… SO(12)[USp(8)[SO(7)_S[SU(2)]]]`: the `SO(7)–SU(2)` edge is the spinor (`b`) or the vector
with a `½□` at the `SU(2)` (`!b`). -/
def fa_skV4 (k : Nat) (b : Bool) : Skeleton :=
  faAtt (faDBase (4 * k) (2 * k + 2) (2 * k - 5))
    ⟨[faSp 8 0, faSo7, faSu2 (if b then 0 else 1)],
     [⟨1, 0, .S, .F, true⟩, ⟨1, 2, if b then .S else .V, .F, true⟩]⟩
    (faBf 12 (faTip (2 * k - 5)) (2 * k - 2))

/-! ## `m = 4k + 2`, `k ≥ 2` -/

/-- `USp(4k+2)[SO(2k+3)², SO(4k+2)[⋯ SO(10)[USp(6)+½□+½Λ³]]]` (tip `SO(10)`). -/
def fa_skW (k : Nat) : Skeleton :=
  faAtt (faDBase (4 * k + 2) (2 * k + 3) (2 * k - 3)) ⟨[faSp 6 6], []⟩
    (faBf 10 (faTip (2 * k - 3)) (2 * k))

/-! ## The `c = 6` chains -/

/-- The nine subtrees of an `SO(7)` end (root `0` is the `SO(7)`): the edges into them use the
spinor or the vector of `SO(7)`. -/
def faSo7Sub : List Skeleton :=
  [⟨[faSo7, faSu2 0, faSu2 0], [⟨0, 1, .S, .F, true⟩, ⟨0, 2, .S, .F, true⟩]⟩,
   ⟨[faSo7, faSu2 0, faSu2 1], [⟨0, 1, .S, .F, true⟩, ⟨0, 2, .V, .F, true⟩]⟩,
   ⟨[faSo7, faSu2 1, faSu2 1], [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩]⟩,
   ⟨[faSo7, faSp 4 0, faSo4], [⟨0, 1, .S, .F, true⟩, ⟨1, 2, .F, .V, true⟩]⟩,
   ⟨[faSo7, faSp 4 0, faSu2 0, faSu2 0],
     [⟨0, 1, .S, .F, true⟩, ⟨1, 2, .L2, .F, true⟩, ⟨2, 3, .F, .adj, true⟩]⟩,
   ⟨[faSo7, faSp 4 1, faSo4], [⟨0, 1, .V, .F, true⟩, ⟨1, 2, .F, .V, true⟩]⟩,
   ⟨[faSo7, faSp 4 1, faSu2 0, faSu2 0],
     [⟨0, 1, .V, .F, true⟩, ⟨1, 2, .L2, .F, true⟩, ⟨2, 3, .F, .adj, true⟩]⟩,
   ⟨[faSo7, faSp 4 0, faSp 4 0, faSo4],
     [⟨0, 1, .V, .F, true⟩, ⟨1, 2, .F, .L2, true⟩, ⟨2, 3, .F, .V, true⟩]⟩,
   ⟨[faSo7, faSp 4 0, faSp 4 0, faSu2 0, faSu2 0],
     [⟨0, 1, .V, .F, true⟩, ⟨1, 2, .F, .L2, true⟩, ⟨2, 3, .L2, .F, true⟩, ⟨3, 4, .F, .adj, true⟩]⟩]

/-- **End gadgets of the `c = 6` chains** `(g, r, fl)`: the root `0` of `g` joins a `USp(6)` of
the chain through `(r, □)`; `fl`: that `USp(6)` carries a `½□`.  Indices `0–8`: `SO(7)` through
`8_s`; `9–17`: `SO(7)` through `7` (`fl`); `18`: `G₂[SU(2)+½□]` through `7` (`fl`). -/
def fa_cEnd : List (Skeleton × Rep × Bool) :=
  faSo7Sub.map (fun g => (g, .S, false)) ++ faSo7Sub.map (fun g => (g, .V, true)) ++
    [(⟨[faG2, faSu2 1], [⟨0, 1, .seven, .F, true⟩]⟩, .seven, true)]

def faCE (a : Nat) : Skeleton × Rep × Bool := fa_cEnd.getD a (⟨[], []⟩, .V, false)

/-- The chain `USp(6) – (SO(8) – USp(6))^L` (nodes `0 … 2L`), with `½□` residuals `r0`, `r1` at the
two end `USp(6)`s (`L = 0`: `r0 + r1` at the single one). -/
def faTrunk6 (L r0 r1 : Nat) : Skeleton :=
  ⟨(List.range (2 * L + 1)).map (fun i =>
      if i % 2 = 1 then faSo 8 0 else
      faSp 6 ((if i = 0 then r0 else 0) + (if i = 2 * L then r1 else 0))),
   (List.range (2 * L)).map fun i =>
      if i % 2 = 0 then ⟨i + 1, i, .V, .F, true⟩ else ⟨i, i + 1, .V, .F, true⟩⟩

/-- **The `c = 6` chain** `E_a – USp(6) – (SO(8) – USp(6))^L – E_b`. -/
def fa_skC (L a b : Nat) : Skeleton :=
  let T := faTrunk6 L (if (faCE a).2.2 then 1 else 0) (if (faCE b).2.2 then 1 else 0)
  let A := faAtt T (faCE a).1 ⟨T.nodes.length, 0, (faCE a).2.1, .F, true⟩
  faAtt A (faCE b).1 ⟨A.nodes.length, 2 * L, (faCE b).2.1, .F, true⟩

/-- Admissible parameters: valid gadgets, and not both `½□` on the single `USp(6)` of `L = 0`. -/
def fa_cOK (L a b : Nat) : Prop :=
  a < fa_cEnd.length ∧ b < fa_cEnd.length ∧ (L = 0 → ¬ ((faCE a).2.2 = true ∧ (faCE b).2.2 = true))

/-! ## The finite part (`scripts/higgsless_finA/gen_lean.py`, from `finite.txt`) -/

/-- The 86 open skeleta outside the parametric families (comments: root label `M`, effective
shape, `n_h/n_v` of the census row). -/
def fa_spSk : List Skeleton := [
  -- F000  M=4 A6 n_h/n_v=56/56  USp(4)[G2{F/7}[USp(4){7/F}+(1/2 F)[SO(4)]], USp(4){F/L2}[SO(4)]]
  ⟨[⟨.fac (.C 2), 4, 0⟩, ⟨.fac .G2, 7, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .F, .seven, true⟩, ⟨1, 2, .seven, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .F, .L2, true⟩, ⟨4, 5, .F, .V, true⟩]⟩,
  -- F001  M=4 A7 n_h/n_v=56/56  USp(4)[G2{F/7}[USp(4){7/F}+(1/2 F)[SO(4)]], USp(4){F/L2}[SU(2){L2/F}[SU(2){F/adj}]]]
  ⟨[⟨.fac (.C 2), 4, 0⟩, ⟨.fac .G2, 7, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .F, .seven, true⟩, ⟨1, 2, .seven, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .F, .L2, true⟩, ⟨4, 5, .L2, .F, true⟩, ⟨5, 6, .F, .adj, true⟩]⟩,
  -- F002  M=4 A7 n_h/n_v=56/56  USp(4)[G2{F/7}[USp(4){7/F}+(1/2 F)[SU(2){L2/F}[SU(2){F/adj}]]], USp(4){F/L2}[SO(4)]]
  ⟨[⟨.fac (.C 2), 4, 0⟩, ⟨.fac .G2, 7, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .F, .seven, true⟩, ⟨1, 2, .seven, .F, true⟩, ⟨2, 3, .L2, .F, true⟩, ⟨3, 4, .F, .adj, true⟩, ⟨0, 5, .F, .L2, true⟩, ⟨5, 6, .F, .V, true⟩]⟩,
  -- F003  M=4 A7 n_h/n_v=64/66  USp(4)[G2{F/7}[USp(4){7/F}[USp(4){F/L2}[SO(4)]]], USp(4){F/L2}[SO(4)]]
  ⟨[⟨.fac (.C 2), 4, 0⟩, ⟨.fac .G2, 7, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .F, .seven, true⟩, ⟨1, 2, .seven, .F, true⟩, ⟨2, 3, .F, .L2, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨0, 5, .F, .L2, true⟩, ⟨5, 6, .F, .V, true⟩]⟩,
  -- F004  M=4 A8 n_h/n_v=56/56  USp(4)[G2{F/7}[USp(4){7/F}+(1/2 F)[SU(2){L2/F}[SU(2){F/adj}]]], USp(4){F/L2}[SU(2){L2/F}[SU(2){F/adj}]]]
  ⟨[⟨.fac (.C 2), 4, 0⟩, ⟨.fac .G2, 7, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .F, .seven, true⟩, ⟨1, 2, .seven, .F, true⟩, ⟨2, 3, .L2, .F, true⟩, ⟨3, 4, .F, .adj, true⟩, ⟨0, 5, .F, .L2, true⟩, ⟨5, 6, .L2, .F, true⟩, ⟨6, 7, .F, .adj, true⟩]⟩,
  -- F005  M=4 A8 n_h/n_v=64/66  USp(4)[G2{F/7}[USp(4){7/F}[USp(4){F/L2}[SO(4)]]], USp(4){F/L2}[SU(2){L2/F}[SU(2){F/adj}]]]
  ⟨[⟨.fac (.C 2), 4, 0⟩, ⟨.fac .G2, 7, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .F, .seven, true⟩, ⟨1, 2, .seven, .F, true⟩, ⟨2, 3, .F, .L2, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨0, 5, .F, .L2, true⟩, ⟨5, 6, .L2, .F, true⟩, ⟨6, 7, .F, .adj, true⟩]⟩,
  -- F006  M=4 A9 n_h/n_v=64/66  USp(4)[G2{F/7}[USp(4){7/F}[USp(4){F/L2}[SU(2){L2/F}[SU(2){F/adj}]]]], USp(4){F/L2}[SU(2){L2/F}[SU(2){F/adj}]]]
  ⟨[⟨.fac (.C 2), 4, 0⟩, ⟨.fac .G2, 7, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .F, .seven, true⟩, ⟨1, 2, .seven, .F, true⟩, ⟨2, 3, .F, .L2, true⟩, ⟨3, 4, .L2, .F, true⟩, ⟨4, 5, .F, .adj, true⟩, ⟨0, 6, .F, .L2, true⟩, ⟨6, 7, .L2, .F, true⟩, ⟨7, 8, .F, .adj, true⟩]⟩,
  -- F007  M=5 E6 n_h/n_v=56/56  SO(7)[SU(2)+(1/2 F), USp(4)+(1/2 F)[SO(4)], USp(4)+(1/2 F)[SO(4)]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 1⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .V, .F, true⟩, ⟨4, 5, .F, .V, true⟩]⟩,
  -- F008  M=5 E6 n_h/n_v=56/56  SO(7)[SU(2)+(1/2 F), USp(4)+(1/2 F)[SO(4)], USp(4){S/F}[SO(4)]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 1⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .S, .F, true⟩, ⟨4, 5, .F, .V, true⟩]⟩,
  -- F009  M=5 E6 n_h/n_v=56/56  SO(7)[SU(2)+(1/2 F), USp(4){S/F}[SO(4)], USp(4){S/F}[SO(4)]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 1⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .S, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .S, .F, true⟩, ⟨4, 5, .F, .V, true⟩]⟩,
  -- F010  M=5 E6 n_h/n_v=56/56  SO(7)[SU(2){S/F}, USp(4)+(1/2 F)[SO(4)], USp(4)+(1/2 F)[SO(4)]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .S, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .V, .F, true⟩, ⟨4, 5, .F, .V, true⟩]⟩,
  -- F011  M=5 E6 n_h/n_v=56/56  SO(7)[SU(2){S/F}, USp(4)+(1/2 F)[SO(4)], USp(4){S/F}[SO(4)]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .S, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .S, .F, true⟩, ⟨4, 5, .F, .V, true⟩]⟩,
  -- F012  M=5 E6 n_h/n_v=56/56  SO(7)[SU(2){S/F}, USp(4){S/F}[SO(4)], USp(4){S/F}[SO(4)]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .S, .F, true⟩, ⟨0, 2, .S, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .S, .F, true⟩, ⟨4, 5, .F, .V, true⟩]⟩,
  -- F013  M=5 E7 n_h/n_v=56/56  SO(7)[SU(2)+(1/2 F), USp(4)+(1/2 F)[SO(4)], USp(4)+(1/2 F)[SU(2){L2/F}[SU(2){F/adj}]]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 1⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .V, .F, true⟩, ⟨4, 5, .L2, .F, true⟩, ⟨5, 6, .F, .adj, true⟩]⟩,
  -- F014  M=5 E7 n_h/n_v=64/66  SO(7)[SU(2)+(1/2 F), USp(4)+(1/2 F)[SO(4)], USp(4)[USp(4){F/L2}[SO(4)]]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 1⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .V, .F, true⟩, ⟨4, 5, .F, .L2, true⟩, ⟨5, 6, .F, .V, true⟩]⟩,
  -- F015  M=5 E7 n_h/n_v=56/56  SO(7)[SU(2)+(1/2 F), USp(4)+(1/2 F)[SO(4)], USp(4){S/F}[SU(2){L2/F}[SU(2){F/adj}]]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 1⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .S, .F, true⟩, ⟨4, 5, .L2, .F, true⟩, ⟨5, 6, .F, .adj, true⟩]⟩,
  -- F016  M=5 E7 n_h/n_v=56/56  SO(7)[SU(2)+(1/2 F), USp(4)+(1/2 F)[SU(2){L2/F}[SU(2){F/adj}]], USp(4){S/F}[SO(4)]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 1⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .L2, .F, true⟩, ⟨3, 4, .F, .adj, true⟩, ⟨0, 5, .S, .F, true⟩, ⟨5, 6, .F, .V, true⟩]⟩,
  -- F017  M=5 E7 n_h/n_v=64/66  SO(7)[SU(2)+(1/2 F), USp(4)[USp(4){F/L2}[SO(4)]], USp(4){S/F}[SO(4)]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 1⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .L2, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨0, 5, .S, .F, true⟩, ⟨5, 6, .F, .V, true⟩]⟩,
  -- F018  M=5 E7 n_h/n_v=56/56  SO(7)[SU(2)+(1/2 F), USp(4){S/F}[SO(4)], USp(4){S/F}[SU(2){L2/F}[SU(2){F/adj}]]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 1⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .S, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .S, .F, true⟩, ⟨4, 5, .L2, .F, true⟩, ⟨5, 6, .F, .adj, true⟩]⟩,
  -- F019  M=5 E7 n_h/n_v=56/56  SO(7)[SU(2){S/F}, USp(4)+(1/2 F)[SO(4)], USp(4)+(1/2 F)[SU(2){L2/F}[SU(2){F/adj}]]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .S, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .V, .F, true⟩, ⟨4, 5, .L2, .F, true⟩, ⟨5, 6, .F, .adj, true⟩]⟩,
  -- F020  M=5 E7 n_h/n_v=64/66  SO(7)[SU(2){S/F}, USp(4)+(1/2 F)[SO(4)], USp(4)[USp(4){F/L2}[SO(4)]]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .S, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .V, .F, true⟩, ⟨4, 5, .F, .L2, true⟩, ⟨5, 6, .F, .V, true⟩]⟩,
  -- F021  M=5 E7 n_h/n_v=56/56  SO(7)[SU(2){S/F}, USp(4)+(1/2 F)[SO(4)], USp(4){S/F}[SU(2){L2/F}[SU(2){F/adj}]]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .S, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .S, .F, true⟩, ⟨4, 5, .L2, .F, true⟩, ⟨5, 6, .F, .adj, true⟩]⟩,
  -- F022  M=5 E7 n_h/n_v=56/56  SO(7)[SU(2){S/F}, USp(4)+(1/2 F)[SU(2){L2/F}[SU(2){F/adj}]], USp(4){S/F}[SO(4)]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .S, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .L2, .F, true⟩, ⟨3, 4, .F, .adj, true⟩, ⟨0, 5, .S, .F, true⟩, ⟨5, 6, .F, .V, true⟩]⟩,
  -- F023  M=5 E7 n_h/n_v=64/66  SO(7)[SU(2){S/F}, USp(4)[USp(4){F/L2}[SO(4)]], USp(4){S/F}[SO(4)]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .S, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .L2, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨0, 5, .S, .F, true⟩, ⟨5, 6, .F, .V, true⟩]⟩,
  -- F024  M=5 E7 n_h/n_v=56/56  SO(7)[SU(2){S/F}, USp(4){S/F}[SO(4)], USp(4){S/F}[SU(2){L2/F}[SU(2){F/adj}]]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .S, .F, true⟩, ⟨0, 2, .S, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .S, .F, true⟩, ⟨4, 5, .L2, .F, true⟩, ⟨5, 6, .F, .adj, true⟩]⟩,
  -- F025  M=5 E8 n_h/n_v=64/66  SO(7)[SU(2)+(1/2 F), USp(4)+(1/2 F)[SO(4)], USp(4)[USp(4){F/L2}[SU(2){L2/F}[SU(2){F/adj}]]]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 1⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .V, .F, true⟩, ⟨4, 5, .F, .L2, true⟩, ⟨5, 6, .L2, .F, true⟩, ⟨6, 7, .F, .adj, true⟩]⟩,
  -- F026  M=5 E8 n_h/n_v=64/66  SO(7)[SU(2)+(1/2 F), USp(4)[USp(4){F/L2}[SU(2){L2/F}[SU(2){F/adj}]]], USp(4){S/F}[SO(4)]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 1⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .L2, true⟩, ⟨3, 4, .L2, .F, true⟩, ⟨4, 5, .F, .adj, true⟩, ⟨0, 6, .S, .F, true⟩, ⟨6, 7, .F, .V, true⟩]⟩,
  -- F027  M=5 E8 n_h/n_v=64/66  SO(7)[SU(2){S/F}, USp(4)+(1/2 F)[SO(4)], USp(4)[USp(4){F/L2}[SU(2){L2/F}[SU(2){F/adj}]]]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .S, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .V, .F, true⟩, ⟨4, 5, .F, .L2, true⟩, ⟨5, 6, .L2, .F, true⟩, ⟨6, 7, .F, .adj, true⟩]⟩,
  -- F028  M=5 E8 n_h/n_v=64/66  SO(7)[SU(2){S/F}, USp(4)[USp(4){F/L2}[SU(2){L2/F}[SU(2){F/adj}]]], USp(4){S/F}[SO(4)]]
  ⟨[⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .S, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .L2, true⟩, ⟨3, 4, .L2, .F, true⟩, ⟨4, 5, .F, .adj, true⟩, ⟨0, 6, .S, .F, true⟩, ⟨6, 7, .F, .V, true⟩]⟩,
  -- F029  M=6 A3 n_h/n_v=40/41  USp(6)+(1/2 F,1/2 L3)[USp(4){F/L2}, USp(4){F/L2}]
  ⟨[⟨.fac (.C 3), 6, 6⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩],
   [⟨0, 1, .F, .L2, true⟩, ⟨0, 2, .F, .L2, true⟩]⟩,
  -- F030  M=6 E8 n_h/n_v=104/105  SO(8)[SU(2), USp(4)[SO(4)], USp(6)+(1/2 F)[SO(7)[USp(4)+(1/2 F)[SO(4)]]]]
  ⟨[⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 3), 6, 1⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .V, .F, true⟩, ⟨4, 5, .F, .V, true⟩, ⟨5, 6, .V, .F, true⟩, ⟨6, 7, .F, .V, true⟩]⟩,
  -- F031  M=6 E8 n_h/n_v=104/105  SO(8)[SU(2), USp(4)[SO(4)], USp(6)+(1/2 F)[SO(7)[USp(4){S/F}[SO(4)]]]]
  ⟨[⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 3), 6, 1⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .V, .F, true⟩, ⟨4, 5, .F, .V, true⟩, ⟨5, 6, .S, .F, true⟩, ⟨6, 7, .F, .V, true⟩]⟩,
  -- F032  M=6 E8 n_h/n_v=104/105  SO(8)[SU(2), USp(4)[SO(4)], USp(6)[SO(7){F/S}[USp(4)+(1/2 F)[SO(4)]]]]
  ⟨[⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .V, .F, true⟩, ⟨4, 5, .F, .S, true⟩, ⟨5, 6, .V, .F, true⟩, ⟨6, 7, .F, .V, true⟩]⟩,
  -- F033  M=6 E8 n_h/n_v=104/105  SO(8)[SU(2), USp(4)[SO(4)], USp(6)[SO(7){F/S}[USp(4){S/F}[SO(4)]]]]
  ⟨[⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .V, .F, true⟩, ⟨4, 5, .F, .S, true⟩, ⟨5, 6, .S, .F, true⟩, ⟨6, 7, .F, .V, true⟩]⟩,
  -- F034  M=8 A2 n_h/n_v=48/51  USp(8)+(1/2 L3)[SU(4){F/L2}]
  ⟨[⟨.fac (.C 4), 8, 14⟩, ⟨.fac (.A 3), 4, 0⟩],
   [⟨0, 1, .F, .L2, true⟩]⟩,
  -- F035  M=8 D4 n_h/n_v=80/80  USp(8)+(1/2 F)[G2{F/7}, SU(4){F/L2}, SU(4){F/L2}]
  ⟨[⟨.fac (.C 4), 8, 1⟩, ⟨.fac .G2, 7, 0⟩, ⟨.fac (.A 3), 4, 0⟩, ⟨.fac (.A 3), 4, 0⟩],
   [⟨0, 1, .F, .seven, true⟩, ⟨0, 2, .F, .L2, true⟩, ⟨0, 3, .F, .L2, true⟩]⟩,
  -- F036  M=8 D5 n_h/n_v=88/89  USp(8)[G2{F/7}, SO(7)[SU(2)+(1/2 F)], SU(4){F/L2}]
  ⟨[⟨.fac (.C 4), 8, 0⟩, ⟨.fac .G2, 7, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 1⟩, ⟨.fac (.A 3), 4, 0⟩],
   [⟨0, 1, .F, .seven, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨0, 4, .F, .L2, true⟩]⟩,
  -- F037  M=8 D5 n_h/n_v=88/89  USp(8)[G2{F/7}, SO(7)[SU(2){S/F}], SU(4){F/L2}]
  ⟨[⟨.fac (.C 4), 8, 0⟩, ⟨.fac .G2, 7, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 3), 4, 0⟩],
   [⟨0, 1, .F, .seven, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨2, 3, .S, .F, true⟩, ⟨0, 4, .F, .L2, true⟩]⟩,
  -- F038  M=8 D5 n_h/n_v=88/90  USp(8)[SO(7){F/S}[SU(2)+(1/2 F)], SU(4){F/L2}, SU(4){F/L2}]
  ⟨[⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 1⟩, ⟨.fac (.A 3), 4, 0⟩, ⟨.fac (.A 3), 4, 0⟩],
   [⟨0, 1, .F, .S, true⟩, ⟨1, 2, .V, .F, true⟩, ⟨0, 3, .F, .L2, true⟩, ⟨0, 4, .F, .L2, true⟩]⟩,
  -- F039  M=8 D5 n_h/n_v=88/90  USp(8)[SO(7){F/S}[SU(2){S/F}], SU(4){F/L2}, SU(4){F/L2}]
  ⟨[⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 3), 4, 0⟩, ⟨.fac (.A 3), 4, 0⟩],
   [⟨0, 1, .F, .S, true⟩, ⟨1, 2, .S, .F, true⟩, ⟨0, 3, .F, .L2, true⟩, ⟨0, 4, .F, .L2, true⟩]⟩,
  -- F040  M=8 E6 n_h/n_v=96/99  USp(8)[SO(7)[SU(2)+(1/2 F)], SO(7)[SU(2)+(1/2 F)], SU(4){F/L2}]
  ⟨[⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 1⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 1⟩, ⟨.fac (.A 3), 4, 0⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨1, 2, .V, .F, true⟩, ⟨0, 3, .F, .V, true⟩, ⟨3, 4, .V, .F, true⟩, ⟨0, 5, .F, .L2, true⟩]⟩,
  -- F041  M=8 E6 n_h/n_v=96/99  USp(8)[SO(7)[SU(2)+(1/2 F)], SO(7)[SU(2){S/F}], SU(4){F/L2}]
  ⟨[⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 1⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 3), 4, 0⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨1, 2, .V, .F, true⟩, ⟨0, 3, .F, .V, true⟩, ⟨3, 4, .S, .F, true⟩, ⟨0, 5, .F, .L2, true⟩]⟩,
  -- F042  M=8 E6 n_h/n_v=96/99  USp(8)[SO(7)[SU(2){S/F}], SO(7)[SU(2){S/F}], SU(4){F/L2}]
  ⟨[⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 3), 4, 0⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨1, 2, .S, .F, true⟩, ⟨0, 3, .F, .V, true⟩, ⟨3, 4, .S, .F, true⟩, ⟨0, 5, .F, .L2, true⟩]⟩,
  -- F043  M=9 A10 n_h/n_v=216/216  SO(11)+(1/2 S)[USp(6)+(1/2 L3), USp(8)[SO(9)[USp(6)[SO(7)[USp(4)[USp(4){F/L2}[SU(2){L2/F}[SU(2){F/adj}]]]]]]]]
  ⟨[⟨.fac (.B 5), 11, 8⟩, ⟨.fac (.C 3), 6, 5⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.B 4), 9, 0⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨3, 4, .V, .F, true⟩, ⟨4, 5, .F, .V, true⟩, ⟨5, 6, .V, .F, true⟩, ⟨6, 7, .F, .L2, true⟩, ⟨7, 8, .L2, .F, true⟩, ⟨8, 9, .F, .adj, true⟩]⟩,
  -- F044  M=9 A10 n_h/n_v=216/216  SO(11)+(1/2 S)[USp(6)[USp(4){F/L2}], USp(8)[SO(9)[USp(6)[SO(7)[USp(4)+(1/2 F)[SU(2){L2/F}[SU(2){F/adj}]]]]]]]
  ⟨[⟨.fac (.B 5), 11, 8⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.B 4), 9, 0⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨1, 2, .F, .L2, true⟩, ⟨0, 3, .V, .F, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .V, .F, true⟩, ⟨7, 8, .L2, .F, true⟩, ⟨8, 9, .F, .adj, true⟩]⟩,
  -- F045  M=9 A10 n_h/n_v=224/226  SO(11)+(1/2 S)[USp(6)[USp(4){F/L2}], USp(8)[SO(9)[USp(6)[SO(7)[USp(4)[USp(4){F/L2}[SO(4)]]]]]]]
  ⟨[⟨.fac (.B 5), 11, 8⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.B 4), 9, 0⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨1, 2, .F, .L2, true⟩, ⟨0, 3, .V, .F, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .V, .F, true⟩, ⟨7, 8, .F, .L2, true⟩, ⟨8, 9, .F, .V, true⟩]⟩,
  -- F046  M=9 A10 n_h/n_v=216/216  SO(11)+(1/2 S)[USp(6)[USp(4){F/L2}], USp(8)[SO(9)[USp(6)[SO(7)[USp(4){S/F}[SU(2){L2/F}[SU(2){F/adj}]]]]]]]
  ⟨[⟨.fac (.B 5), 11, 8⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.B 4), 9, 0⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨1, 2, .F, .L2, true⟩, ⟨0, 3, .V, .F, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .S, .F, true⟩, ⟨7, 8, .L2, .F, true⟩, ⟨8, 9, .F, .adj, true⟩]⟩,
  -- F047  M=9 A11 n_h/n_v=224/226  SO(11)+(1/2 S)[USp(6)[USp(4){F/L2}], USp(8)[SO(9)[USp(6)[SO(7)[USp(4)[USp(4){F/L2}[SU(2){L2/F}[SU(2){F/adj}]]]]]]]]
  ⟨[⟨.fac (.B 5), 11, 8⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.B 4), 9, 0⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨1, 2, .F, .L2, true⟩, ⟨0, 3, .V, .F, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .V, .F, true⟩, ⟨7, 8, .F, .L2, true⟩, ⟨8, 9, .L2, .F, true⟩, ⟨9, 10, .F, .adj, true⟩]⟩,
  -- F048  M=9 A9 n_h/n_v=216/216  SO(11)+(1/2 S)[USp(6)+(1/2 L3), USp(8)[SO(9)[USp(6)[SO(7)[USp(4)[USp(4){F/L2}[SO(4)]]]]]]]
  ⟨[⟨.fac (.B 5), 11, 8⟩, ⟨.fac (.C 3), 6, 5⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.B 4), 9, 0⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨3, 4, .V, .F, true⟩, ⟨4, 5, .F, .V, true⟩, ⟨5, 6, .V, .F, true⟩, ⟨6, 7, .F, .L2, true⟩, ⟨7, 8, .F, .V, true⟩]⟩,
  -- F049  M=9 A9 n_h/n_v=216/216  SO(11)+(1/2 S)[USp(6)[USp(4){F/L2}], USp(8)[SO(9)[USp(6)[SO(7)[USp(4)+(1/2 F)[SO(4)]]]]]]
  ⟨[⟨.fac (.B 5), 11, 8⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.B 4), 9, 0⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨1, 2, .F, .L2, true⟩, ⟨0, 3, .V, .F, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .V, .F, true⟩, ⟨7, 8, .F, .V, true⟩]⟩,
  -- F050  M=9 A9 n_h/n_v=216/216  SO(11)+(1/2 S)[USp(6)[USp(4){F/L2}], USp(8)[SO(9)[USp(6)[SO(7)[USp(4){S/F}[SO(4)]]]]]]
  ⟨[⟨.fac (.B 5), 11, 8⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.B 4), 9, 0⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨1, 2, .F, .L2, true⟩, ⟨0, 3, .V, .F, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .S, .F, true⟩, ⟨7, 8, .F, .V, true⟩]⟩,
  -- F051  M=9 D10 n_h/n_v=216/216  SO(11)[USp(4)+(1/2 F), USp(6)+(1/2 L3), USp(8)[SO(9)[USp(6)[SO(7)[USp(4)+(1/2 F)[SU(2){L2/F}[SU(2){F/adj}]]]]]]]
  ⟨[⟨.fac (.B 5), 11, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.fac (.C 3), 6, 5⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.B 4), 9, 0⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨0, 3, .V, .F, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .V, .F, true⟩, ⟨7, 8, .L2, .F, true⟩, ⟨8, 9, .F, .adj, true⟩]⟩,
  -- F052  M=9 D10 n_h/n_v=224/226  SO(11)[USp(4)+(1/2 F), USp(6)+(1/2 L3), USp(8)[SO(9)[USp(6)[SO(7)[USp(4)[USp(4){F/L2}[SO(4)]]]]]]]
  ⟨[⟨.fac (.B 5), 11, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.fac (.C 3), 6, 5⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.B 4), 9, 0⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨0, 3, .V, .F, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .V, .F, true⟩, ⟨7, 8, .F, .L2, true⟩, ⟨8, 9, .F, .V, true⟩]⟩,
  -- F053  M=9 D10 n_h/n_v=216/216  SO(11)[USp(4)+(1/2 F), USp(6)+(1/2 L3), USp(8)[SO(9)[USp(6)[SO(7)[USp(4){S/F}[SU(2){L2/F}[SU(2){F/adj}]]]]]]]
  ⟨[⟨.fac (.B 5), 11, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.fac (.C 3), 6, 5⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.B 4), 9, 0⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨0, 3, .V, .F, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .S, .F, true⟩, ⟨7, 8, .L2, .F, true⟩, ⟨8, 9, .F, .adj, true⟩]⟩,
  -- F054  M=9 D11 n_h/n_v=224/226  SO(11)[USp(4)+(1/2 F), USp(6)+(1/2 L3), USp(8)[SO(9)[USp(6)[SO(7)[USp(4)[USp(4){F/L2}[SU(2){L2/F}[SU(2){F/adj}]]]]]]]]
  ⟨[⟨.fac (.B 5), 11, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.fac (.C 3), 6, 5⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.B 4), 9, 0⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨0, 3, .V, .F, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .V, .F, true⟩, ⟨7, 8, .F, .L2, true⟩, ⟨8, 9, .L2, .F, true⟩, ⟨9, 10, .F, .adj, true⟩]⟩,
  -- F055  M=9 D5 n_h/n_v=128/128  SO(11)[USp(6)+(1/2 L3), USp(6)+(1/2 L3), USp(6)[USp(4){F/L2}]]
  ⟨[⟨.fac (.B 5), 11, 0⟩, ⟨.fac (.C 3), 6, 5⟩, ⟨.fac (.C 3), 6, 5⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.C 2), 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨0, 3, .V, .F, true⟩, ⟨3, 4, .F, .L2, true⟩]⟩,
  -- F056  M=9 D9 n_h/n_v=216/216  SO(11)[USp(4)+(1/2 F), USp(6)+(1/2 L3), USp(8)[SO(9)[USp(6)[SO(7)[USp(4)+(1/2 F)[SO(4)]]]]]]
  ⟨[⟨.fac (.B 5), 11, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.fac (.C 3), 6, 5⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.B 4), 9, 0⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨0, 3, .V, .F, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .V, .F, true⟩, ⟨7, 8, .F, .V, true⟩]⟩,
  -- F057  M=9 D9 n_h/n_v=216/216  SO(11)[USp(4)+(1/2 F), USp(6)+(1/2 L3), USp(8)[SO(9)[USp(6)[SO(7)[USp(4){S/F}[SO(4)]]]]]]
  ⟨[⟨.fac (.B 5), 11, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.fac (.C 3), 6, 5⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.B 4), 9, 0⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨0, 3, .V, .F, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .S, .F, true⟩, ⟨7, 8, .F, .V, true⟩]⟩,
  -- F058  M=9 E6 n_h/n_v=136/138  SO(11)[USp(6)+(1/2 L3), USp(6)[USp(4){F/L2}], USp(6)[USp(4){F/L2}]]
  ⟨[⟨.fac (.B 5), 11, 0⟩, ⟨.fac (.C 3), 6, 5⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.C 2), 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .L2, true⟩, ⟨0, 4, .V, .F, true⟩, ⟨4, 5, .F, .L2, true⟩]⟩,
  -- F059  M=9 E8 n_h/n_v=176/176  SO(11)[USp(4)+(1/2 F), USp(6)[USp(4){F/L2}], USp(8)+(1/2 F)[SO(8)[USp(4)[SO(4)]]]]
  ⟨[⟨.fac (.B 5), 11, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 4), 8, 1⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .L2, true⟩, ⟨0, 4, .V, .F, true⟩, ⟨4, 5, .F, .V, true⟩, ⟨5, 6, .V, .F, true⟩, ⟨6, 7, .F, .V, true⟩]⟩,
  -- F060  M=10 A10 n_h/n_v=224/226  SO(12)+(1/2 C)[USp(8)[SO(8)[USp(4)[SO(4)]]], USp(8)[SO(8)[USp(4)[SU(2){L2/F}[SU(2){F/adj}]]]]]
  ⟨[⟨.fac (.D 6), 12, 8⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨1, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨0, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .V, .F, true⟩, ⟨7, 8, .L2, .F, true⟩, ⟨8, 9, .F, .adj, true⟩]⟩,
  -- F061  M=10 A10 n_h/n_v=224/226  SO(12)+(1/2 S)[USp(8)[SO(8)[USp(4)[SO(4)]]], USp(8)[SO(8)[USp(4)[SU(2){L2/F}[SU(2){F/adj}]]]]]
  ⟨[⟨.fac (.D 6), 12, 8⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨1, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨0, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .V, .F, true⟩, ⟨7, 8, .L2, .F, true⟩, ⟨8, 9, .F, .adj, true⟩]⟩,
  -- F062  M=10 A11 n_h/n_v=224/226  SO(12)+(1/2 C)[USp(8)[SO(8)[USp(4)[SU(2){L2/F}[SU(2){F/adj}]]]], USp(8)[SO(8)[USp(4)[SU(2){L2/F}[SU(2){F/adj}]]]]]
  ⟨[⟨.fac (.D 6), 12, 8⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨1, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨3, 4, .L2, .F, true⟩, ⟨4, 5, .F, .adj, true⟩, ⟨0, 6, .V, .F, true⟩, ⟨6, 7, .F, .V, true⟩, ⟨7, 8, .V, .F, true⟩, ⟨8, 9, .L2, .F, true⟩, ⟨9, 10, .F, .adj, true⟩]⟩,
  -- F063  M=10 A11 n_h/n_v=224/226  SO(12)+(1/2 S)[USp(8)[SO(8)[USp(4)[SU(2){L2/F}[SU(2){F/adj}]]]], USp(8)[SO(8)[USp(4)[SU(2){L2/F}[SU(2){F/adj}]]]]]
  ⟨[⟨.fac (.D 6), 12, 8⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨1, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨3, 4, .L2, .F, true⟩, ⟨4, 5, .F, .adj, true⟩, ⟨0, 6, .V, .F, true⟩, ⟨6, 7, .F, .V, true⟩, ⟨7, 8, .V, .F, true⟩, ⟨8, 9, .L2, .F, true⟩, ⟨9, 10, .F, .adj, true⟩]⟩,
  -- F064  M=10 A9 n_h/n_v=224/226  SO(12)+(1/2 C)[USp(8)[SO(8)[USp(4)[SO(4)]]], USp(8)[SO(8)[USp(4)[SO(4)]]]]
  ⟨[⟨.fac (.D 6), 12, 8⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨1, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨0, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .V, .F, true⟩, ⟨7, 8, .F, .V, true⟩]⟩,
  -- F065  M=10 A9 n_h/n_v=224/226  SO(12)+(1/2 S)[USp(8)[SO(8)[USp(4)[SO(4)]]], USp(8)[SO(8)[USp(4)[SO(4)]]]]
  ⟨[⟨.fac (.D 6), 12, 8⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨1, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨0, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .V, .F, true⟩, ⟨7, 8, .F, .V, true⟩]⟩,
  -- F066  M=10 D10 n_h/n_v=216/216  SO(12)+(1/2 C)[USp(8)[SO(8)[SU(2), SU(2)]], USp(8)[SO(8)[USp(4)[SU(2){L2/F}[SU(2){F/adj}]]]]]
  ⟨[⟨.fac (.D 6), 12, 8⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨1, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨2, 4, .V, .F, true⟩, ⟨0, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .V, .F, true⟩, ⟨7, 8, .L2, .F, true⟩, ⟨8, 9, .F, .adj, true⟩]⟩,
  -- F067  M=10 D10 n_h/n_v=216/216  SO(12)+(1/2 S)[USp(8)[SO(8)[SU(2), SU(2)]], USp(8)[SO(8)[USp(4)[SU(2){L2/F}[SU(2){F/adj}]]]]]
  ⟨[⟨.fac (.D 6), 12, 8⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨1, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨2, 4, .V, .F, true⟩, ⟨0, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .V, .F, true⟩, ⟨7, 8, .L2, .F, true⟩, ⟨8, 9, .F, .adj, true⟩]⟩,
  -- F068  M=10 D5 n_h/n_v=128/128  USp(10)+(1/2 F)[SO(7), SO(7){F/S}, SO(8)[SU(2)]]
  ⟨[⟨.fac (.C 5), 10, 1⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨0, 2, .F, .S, true⟩, ⟨0, 3, .F, .V, true⟩, ⟨3, 4, .V, .F, true⟩]⟩,
  -- F069  M=10 D5 n_h/n_v=128/128  USp(10)[SO(7){F/S}, SO(7){F/S}, SO(8)[SU(2)]]
  ⟨[⟨.fac (.C 5), 10, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .F, .S, true⟩, ⟨0, 2, .F, .S, true⟩, ⟨0, 3, .F, .V, true⟩, ⟨3, 4, .V, .F, true⟩]⟩,
  -- F070  M=10 D9 n_h/n_v=216/216  SO(12)+(1/2 C)[USp(8)[SO(8)[SU(2), SU(2)]], USp(8)[SO(8)[USp(4)[SO(4)]]]]
  ⟨[⟨.fac (.D 6), 12, 8⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨1, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨2, 4, .V, .F, true⟩, ⟨0, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .V, .F, true⟩, ⟨7, 8, .F, .V, true⟩]⟩,
  -- F071  M=10 D9 n_h/n_v=216/216  SO(12)+(1/2 S)[USp(8)[SO(8)[SU(2), SU(2)]], USp(8)[SO(8)[USp(4)[SO(4)]]]]
  ⟨[⟨.fac (.D 6), 12, 8⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 4, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨1, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨2, 4, .V, .F, true⟩, ⟨0, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .V, .F, true⟩, ⟨7, 8, .F, .V, true⟩]⟩,
  -- F072  M=10 E6 n_h/n_v=136/138  USp(10)[SO(7){F/S}, SO(8)[SU(2)], SO(8)[SU(2)]]
  ⟨[⟨.fac (.C 5), 10, 0⟩, ⟨.fac (.B 3), 7, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.D 4), 8, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .F, .S, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨0, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩]⟩,
  -- F073  M=16 D5 n_h/n_v=344/344  USp(16)[SO(12)+(1/2 C), SO(12)+(1/2 C), SO(12)[USp(4)]]
  ⟨[⟨.fac (.C 8), 16, 0⟩, ⟨.fac (.D 6), 12, 8⟩, ⟨.fac (.D 6), 12, 8⟩, ⟨.fac (.D 6), 12, 0⟩, ⟨.fac (.C 2), 4, 0⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨0, 3, .F, .V, true⟩, ⟨3, 4, .V, .F, true⟩]⟩,
  -- F074  M=16 D5 n_h/n_v=344/344  USp(16)[SO(12)+(1/2 C), SO(12)+(1/2 S), SO(12)[USp(4)]]
  ⟨[⟨.fac (.C 8), 16, 0⟩, ⟨.fac (.D 6), 12, 8⟩, ⟨.fac (.D 6), 12, 8⟩, ⟨.fac (.D 6), 12, 0⟩, ⟨.fac (.C 2), 4, 0⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨0, 3, .F, .V, true⟩, ⟨3, 4, .V, .F, true⟩]⟩,
  -- F075  M=16 D5 n_h/n_v=344/344  USp(16)[SO(12)+(1/2 S), SO(12)+(1/2 S), SO(12)[USp(4)]]
  ⟨[⟨.fac (.C 8), 16, 0⟩, ⟨.fac (.D 6), 12, 8⟩, ⟨.fac (.D 6), 12, 8⟩, ⟨.fac (.D 6), 12, 0⟩, ⟨.fac (.C 2), 4, 0⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨0, 3, .F, .V, true⟩, ⟨3, 4, .V, .F, true⟩]⟩,
  -- F076  M=16 D6 n_h/n_v=384/389  USp(16)[SO(10), SO(12)+(1/2 C), SO(14)[USp(8)[SU(4){F/L2}]]]
  ⟨[⟨.fac (.C 8), 16, 0⟩, ⟨.fac (.D 5), 10, 0⟩, ⟨.fac (.D 6), 12, 8⟩, ⟨.fac (.D 7), 14, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.A 3), 4, 0⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨0, 3, .F, .V, true⟩, ⟨3, 4, .V, .F, true⟩, ⟨4, 5, .F, .L2, true⟩]⟩,
  -- F077  M=16 D6 n_h/n_v=384/389  USp(16)[SO(10), SO(12)+(1/2 S), SO(14)[USp(8)[SU(4){F/L2}]]]
  ⟨[⟨.fac (.C 8), 16, 0⟩, ⟨.fac (.D 5), 10, 0⟩, ⟨.fac (.D 6), 12, 8⟩, ⟨.fac (.D 7), 14, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.A 3), 4, 0⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨0, 3, .F, .V, true⟩, ⟨3, 4, .V, .F, true⟩, ⟨4, 5, .F, .L2, true⟩]⟩,
  -- F078  M=16 E6 n_h/n_v=352/354  USp(16)[SO(12)+(1/2 C), SO(12)[USp(4)], SO(12)[USp(4)]]
  ⟨[⟨.fac (.C 8), 16, 0⟩, ⟨.fac (.D 6), 12, 8⟩, ⟨.fac (.D 6), 12, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.D 6), 12, 0⟩, ⟨.fac (.C 2), 4, 0⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨0, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩]⟩,
  -- F079  M=16 E6 n_h/n_v=352/354  USp(16)[SO(12)+(1/2 S), SO(12)[USp(4)], SO(12)[USp(4)]]
  ⟨[⟨.fac (.C 8), 16, 0⟩, ⟨.fac (.D 6), 12, 8⟩, ⟨.fac (.D 6), 12, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.D 6), 12, 0⟩, ⟨.fac (.C 2), 4, 0⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨0, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩]⟩,
  -- F080  M=20 E7 n_h/n_v=608/614  USp(20)[SO(12), SO(15)[USp(6)+(1/2 F)], SO(17)[USp(10)[SO(7)]]]
  ⟨[⟨.fac (.C 10), 20, 0⟩, ⟨.fac (.D 6), 12, 0⟩, ⟨.fac (.B 7), 15, 0⟩, ⟨.fac (.C 3), 6, 1⟩, ⟨.fac (.B 8), 17, 0⟩, ⟨.fac (.C 5), 10, 0⟩, ⟨.fac (.B 3), 7, 0⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨0, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩]⟩,
  -- F081  M=28 E7 n_h/n_v=1224/1230  USp(28)[SO(16), SO(20)[USp(8)], SO(24)[USp(16)[SO(12)+(1/2 C)]]]
  ⟨[⟨.fac (.C 14), 28, 0⟩, ⟨.fac (.D 8), 16, 0⟩, ⟨.fac (.D 10), 20, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 12), 24, 0⟩, ⟨.fac (.C 8), 16, 0⟩, ⟨.fac (.D 6), 12, 8⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨0, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩]⟩,
  -- F082  M=28 E7 n_h/n_v=1224/1230  USp(28)[SO(16), SO(20)[USp(8)], SO(24)[USp(16)[SO(12)+(1/2 S)]]]
  ⟨[⟨.fac (.C 14), 28, 0⟩, ⟨.fac (.D 8), 16, 0⟩, ⟨.fac (.D 10), 20, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 12), 24, 0⟩, ⟨.fac (.C 8), 16, 0⟩, ⟨.fac (.D 6), 12, 8⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨0, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩]⟩,
  -- F083  M=34 E8 n_h/n_v=1832/1839  USp(34)[SO(19), SO(24)[USp(10)], SO(29)[USp(20)[SO(15)[USp(6)+(1/2 F)]]]]
  ⟨[⟨.fac (.C 17), 34, 0⟩, ⟨.fac (.B 9), 19, 0⟩, ⟨.fac (.D 12), 24, 0⟩, ⟨.fac (.C 5), 10, 0⟩, ⟨.fac (.B 14), 29, 0⟩, ⟨.fac (.C 10), 20, 0⟩, ⟨.fac (.B 7), 15, 0⟩, ⟨.fac (.C 3), 6, 1⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨0, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .V, .F, true⟩]⟩,
  -- F084  M=38 E8 n_h/n_v=2264/2270  USp(38)[SO(21), SO(27)[USp(12)+(1/2 F)], SO(32)[USp(22)[SO(16)[USp(6)]]]]
  ⟨[⟨.fac (.C 19), 38, 0⟩, ⟨.fac (.B 10), 21, 0⟩, ⟨.fac (.B 13), 27, 0⟩, ⟨.fac (.C 6), 12, 1⟩, ⟨.fac (.D 16), 32, 0⟩, ⟨.fac (.C 11), 22, 0⟩, ⟨.fac (.D 8), 16, 0⟩, ⟨.fac (.C 3), 6, 0⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨0, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .V, .F, true⟩]⟩,
  -- F085  M=44 E8 n_h/n_v=3056/3060  USp(44)[SO(24), SO(31)[USp(14)+(1/2 F)], SO(37)[USp(26)[SO(19)[USp(8)+(1/2 F)]]]]
  ⟨[⟨.fac (.C 22), 44, 0⟩, ⟨.fac (.D 12), 24, 0⟩, ⟨.fac (.B 15), 31, 0⟩, ⟨.fac (.C 7), 14, 1⟩, ⟨.fac (.B 18), 37, 0⟩, ⟨.fac (.C 13), 26, 0⟩, ⟨.fac (.B 9), 19, 0⟩, ⟨.fac (.C 4), 8, 1⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨0, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .V, .F, true⟩]⟩]


/-! ## Family membership -/

/-- **The families of the open irregular finite-shape members.** -/
def fa_InFam (fs : List Factor) (c : List SHyper) : Prop :=
  (∃ k, 3 ≤ k ∧ Realizes (fa_skV1 k) fs c) ∨
  (∃ k, 3 ≤ k ∧ Realizes (fa_skV2 k) fs c) ∨
  (∃ k, 3 ≤ k ∧ Realizes (fa_skV3 k) fs c) ∨
  (∃ k b, 3 ≤ k ∧ Realizes (fa_skV4 k b) fs c) ∨
  (∃ k, 2 ≤ k ∧ Realizes (fa_skW k) fs c) ∨
  (∃ L a b, fa_cOK L a b ∧ Realizes (fa_skC L a b) fs c) ∨
  (∃ s ∈ fa_spSk, Realizes s fs c)

/-! ## `Ẽ` placements -/

/-- The three `Ẽ` patterns with their parities. -/
def faEt : Nat → Pattern × List Nat
  | 0 => (e6t, e6Par)
  | 1 => (e7t, e7Par)
  | _ => (e8t, e8Par)

/-- **A placed `Ẽ₆, Ẽ₇, Ẽ₈`** (ranks `2δ`, types alternating from the centre, residual `½□`
leaves allowed), with local `SO(8)` uniformity. -/
def fa_EtPlaced (fs : List Factor) (c : List SHyper) : Prop :=
  ∃ (s : Skeleton) (i : Nat) (b : Bool) (F : FirPl s (faEt i).1 (etT (faEt i).2 b) (etD (faEt i).1))
    (D : RealData s fs c), i < 3 ∧ D.ResEq ∧ F.Uni D

theorem faEt_W (i : Nat) (b : Bool) :
    Nonempty (Witness GI (patQ (faEt i).1 (etT (faEt i).2 b) (etD (faEt i).1))) := by
  match i with
  | 0 => exact ⟨e6W b⟩
  | 1 => exact ⟨e7W b⟩
  | _ + 2 => exact ⟨e8W b⟩

/-- **`Ẽ` placements have a Higgs witness.** -/
theorem fa_EtPlaced_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (h : fa_EtPlaced fs c) : HasHiggsWitness fs c := by
  obtain ⟨_, i, b, F, D, _, hD, hu⟩ := h
  exact F.witness D hfs hff hD hu (Classical.choice (faEt_W i b))

end N2.HU
