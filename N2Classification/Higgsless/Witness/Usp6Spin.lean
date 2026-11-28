import N2Classification.Higgsless.Witness.Spin

/-!
# Witnesses for the `USp(6)` spinor chains (`m = 3`)

`docs/HIGGSLESS.md` §4 item 3 lists flavor-free conformal quivers with two `SO(7)`-spinor edges
`½(8_s, 6)` to `USp(6)` nodes, which the paper's `m ≤ 2` trades do not cover.  Each end of such a
chain is one of
* `T1`: `SO(7)_S – USp(4)[½𝟒] – SO(4)`,
* `T2`: `SO(7)_S – USp(4) – USp(4)_𝟓 – SO(4)` (the second `USp(4)` acts through its `𝟓` on the first),
* `T2'`: `SO(7)_S – USp(4) – SO(5) – SU(2) – SO(3)` (the `USp(4)` acting through its `𝟓` on both sides),
* `T3`: `SO(7)_S –½(8_s,4)– USp(4) – SO(4)` (a second, `m = 2`, spinor edge),

joined through `USp(6) – (SO(8) – USp(6))^L`, `L ≥ 0`.  All of them have a Higgs branch:

* `wU6P1` certifies every chain with a `T1` end (the pattern lives in one end);
* `wU6P3` certifies every chain with a `T3` end (one end; an ordinary `SpinWitness`);
* `wU6P2L0` … certify the chains with two `T2`/`T2'` ends for `L` up to the bound generated
  (the configuration is uniform in `L`, see `scripts/higgsless_usp6/usp6exact.py`).

In each case the other fields of the theory are set to zero: every F-term is a sum over the
half-hypers at a node, so a configuration that is F-flat for a set of half-hypers stays F-flat when
the others are added at zero (`Witness.theory_fflat`).  A `USp(4)` acting through `𝟓` on an edge is
an `SO(5)` node for that edge (`sp(4) ≅ so(5)`, so the F-term is the full `so(5)` moment map).

## Mixed `SO(7)` nodes

An `SO(7)` node with a spinor edge and a vector edge is split into a spinor copy `s` (dimension `8`,
rows in the octonion basis of `Spin.lean`) and a vector copy `v` (dimension `7`).  `Spin(7)` acts on
the `8` through `ρ(Tᵢⱼ) = -½ LᵢLⱼ` and on the `7` through `Tᵢⱼ = eᵢeⱼᵀ - eⱼeᵢᵀ`; the F-term is
`tr(ρ(Tᵢⱼ) M₈) + tr(Tᵢⱼ M₇) = 0` with `M₈ = mom s`, `M₇ = mom v`, i.e.
`tr(LᵢLⱼ M₈) + 4 (M₇)ᵢⱼ = 0` (`MixF`).  `spin_vec_hom` checks that `Tᵢⱼ ↦ -½ LᵢLⱼ` is a Lie algebra
map compatible with the vector representation, which fixes both the sign and the factor `4`.
Closed-walk invariants contracting the copies with `δ₈`, `δ₇` are invariant, since `Spin(7)` acts by
orthogonal matrices on both (`wtrace_gauge`).

Scripts: `scripts/higgsless_usp6/` (`model.py` numerical hyperkähler search, `usp6exact.py` exact
configurations, `gen_lean.py` this file).
-/

namespace N2.HW

set_option synthInstance.maxSize 4096
set_option Elab.async false

/-- `LᵢLⱼ` for `i ≠ j` and `0` for `i = j`, as a table (`= -2 ρ(Tᵢⱼ)`). -/
def RtabRaw : List (List (List (List Int))) :=
  [[[[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
    [[0, 0, 0, -1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0]],
    [[0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0]],
    [[0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [-1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0]]],
   [[[0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0]],
    [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
    [[0, -1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 1, 0]],
    [[0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [-1, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, -1, 0], [0, 1, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]]],
   [[[0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0]],
    [[0, 1, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, -1, 0]],
    [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, -1, 0], [0, -1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, -1], [-1, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0]]],
   [[[0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, -1, 0], [0, -1, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
    [[0, -1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 1, 0]],
    [[0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0]],
    [[0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0]]],
   [[[0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, -1], [1, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0]],
    [[0, 1, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, -1, 0]],
    [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0]],
    [[0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0]]],
   [[[0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, -1], [1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0]],
    [[0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0]],
    [[0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0]],
    [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
    [[0, 1, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 1, 0]]],
   [[[0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0], [0, -1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0]],
    [[0, 0, 0, 1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0]],
    [[0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0]],
    [[0, -1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, -1, 0]],
    [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]]]]

/-- `Rt i j = LᵢLⱼ` (`i ≠ j`), `0` (`i = j`). -/
def Rt (i j : Nat) : Mat GI := fun a b => ⟨(((RtabRaw.getD i []).getD j []).getD a []).getD b 0, 0⟩

theorem Rt_eq : ∀ i < 7, ∀ j < 7, ∀ a < 8, ∀ b < 8,
    Rt i j a b = if i = j then 0 else mmul 8 (Lmat i) (Lmat j) a b := by decide +kernel

/-- The bracket relations of `so(7)` for `Rᵢⱼ = -2ρ(Tᵢⱼ)` at a fixed `(i, j)`, with
`[Tᵢⱼ, Tₖₗ] = δⱼₖ Tᵢₗ - δᵢₖ Tⱼₗ - δⱼₗ Tᵢₖ + δᵢₗ Tⱼₖ`. -/
def SpinHomPair (i j : Nat) : Prop := ∀ k < 7, ∀ l < 7, k < l → ∀ a < 8, ∀ b < 8,
    mmul 8 (Rt i j) (Rt k l) a b - mmul 8 (Rt k l) (Rt i j) a b =
      -2 * ((if j = k then Rt i l a b else 0) - (if i = k then Rt j l a b else 0)
        - (if j = l then Rt i k a b else 0) + (if i = l then Rt j k a b else 0))

theorem spin_hom_0_1 : SpinHomPair 0 1 := by unfold SpinHomPair; decide +kernel
theorem spin_hom_0_2 : SpinHomPair 0 2 := by unfold SpinHomPair; decide +kernel
theorem spin_hom_0_3 : SpinHomPair 0 3 := by unfold SpinHomPair; decide +kernel
theorem spin_hom_0_4 : SpinHomPair 0 4 := by unfold SpinHomPair; decide +kernel
theorem spin_hom_0_5 : SpinHomPair 0 5 := by unfold SpinHomPair; decide +kernel
theorem spin_hom_0_6 : SpinHomPair 0 6 := by unfold SpinHomPair; decide +kernel
theorem spin_hom_1_2 : SpinHomPair 1 2 := by unfold SpinHomPair; decide +kernel
theorem spin_hom_1_3 : SpinHomPair 1 3 := by unfold SpinHomPair; decide +kernel
theorem spin_hom_1_4 : SpinHomPair 1 4 := by unfold SpinHomPair; decide +kernel
theorem spin_hom_1_5 : SpinHomPair 1 5 := by unfold SpinHomPair; decide +kernel
theorem spin_hom_1_6 : SpinHomPair 1 6 := by unfold SpinHomPair; decide +kernel
theorem spin_hom_2_3 : SpinHomPair 2 3 := by unfold SpinHomPair; decide +kernel
theorem spin_hom_2_4 : SpinHomPair 2 4 := by unfold SpinHomPair; decide +kernel
theorem spin_hom_2_5 : SpinHomPair 2 5 := by unfold SpinHomPair; decide +kernel
theorem spin_hom_2_6 : SpinHomPair 2 6 := by unfold SpinHomPair; decide +kernel
theorem spin_hom_3_4 : SpinHomPair 3 4 := by unfold SpinHomPair; decide +kernel
theorem spin_hom_3_5 : SpinHomPair 3 5 := by unfold SpinHomPair; decide +kernel
theorem spin_hom_3_6 : SpinHomPair 3 6 := by unfold SpinHomPair; decide +kernel
theorem spin_hom_4_5 : SpinHomPair 4 5 := by unfold SpinHomPair; decide +kernel
theorem spin_hom_4_6 : SpinHomPair 4 6 := by unfold SpinHomPair; decide +kernel
theorem spin_hom_5_6 : SpinHomPair 5 6 := by unfold SpinHomPair; decide +kernel

/-- `Tᵢⱼ ↦ -½ LᵢLⱼ` is a Lie algebra map `so(7) → so(8)`: the bracket relations hold for all `i < j`, `k < l` (both sides are antisymmetric in `(i, j)` and in `(k, l)`). -/
theorem spin_vec_hom : ∀ i < 7, ∀ j < 7, i < j → SpinHomPair i j := by
  intro i hi j hj hij
  match i, j with
  | 0, 0 => omega
  | 0, 1 => exact spin_hom_0_1
  | 0, 2 => exact spin_hom_0_2
  | 0, 3 => exact spin_hom_0_3
  | 0, 4 => exact spin_hom_0_4
  | 0, 5 => exact spin_hom_0_5
  | 0, 6 => exact spin_hom_0_6
  | 1, 0 => omega
  | 1, 1 => omega
  | 1, 2 => exact spin_hom_1_2
  | 1, 3 => exact spin_hom_1_3
  | 1, 4 => exact spin_hom_1_4
  | 1, 5 => exact spin_hom_1_5
  | 1, 6 => exact spin_hom_1_6
  | 2, 0 => omega
  | 2, 1 => omega
  | 2, 2 => omega
  | 2, 3 => exact spin_hom_2_3
  | 2, 4 => exact spin_hom_2_4
  | 2, 5 => exact spin_hom_2_5
  | 2, 6 => exact spin_hom_2_6
  | 3, 0 => omega
  | 3, 1 => omega
  | 3, 2 => omega
  | 3, 3 => omega
  | 3, 4 => exact spin_hom_3_4
  | 3, 5 => exact spin_hom_3_5
  | 3, 6 => exact spin_hom_3_6
  | 4, 0 => omega
  | 4, 1 => omega
  | 4, 2 => omega
  | 4, 3 => omega
  | 4, 4 => omega
  | 4, 5 => exact spin_hom_4_5
  | 4, 6 => exact spin_hom_4_6
  | 5, 0 => omega
  | 5, 1 => omega
  | 5, 2 => omega
  | 5, 3 => omega
  | 5, 4 => omega
  | 5, 5 => omega
  | 5, 6 => exact spin_hom_5_6
  | 6, 0 => omega
  | 6, 1 => omega
  | 6, 2 => omega
  | 6, 3 => omega
  | 6, 4 => omega
  | 6, 5 => omega
  | 6, 6 => omega
  | _+7, _ => omega
  | _, _+7 => omega

/-- F-term of a mixed `SO(7)` node with spinor copy `s` and vector copy `v`. -/
abbrev MixF (q : OSQ) (Q : Config GI) (s v : Nat) : Prop :=
  ∀ i < 7, ∀ j < 7, tr 8 (mmul 8 (Rt i j) (mom q Q s)) + 4 * mom q Q v i j = 0

/-- A Higgs-branch certificate for a quiver with mixed `SO(7)` nodes `sv` (pairs (spinor copy,
vector copy)); the nodes with `std v = true` have the ordinary F-term, and every other node is a
copy (`cover`). -/
structure MixWitness (Γ : OSQ) (std : Nat → Bool) (sv : List (Nat × Nat)) where
  Q : Config GI
  s : Step
  ss : List Step
  dims : ∀ p ∈ sv, Γ.dim p.1 = 8 ∧ Γ.dim p.2 = 7 ∧ Γ.so p.1 = true ∧ Γ.so p.2 = true
  cover : ∀ v, std v = false → ∃ p ∈ sv, v = p.1 ∨ v = p.2
  flat : ∀ v, std v = true → ∀ a < Γ.dim v, ∀ b < Γ.dim v, mom Γ Q v a b = 0
  mix : ∀ p ∈ sv, MixF Γ Q p.1 p.2
  closed : Closed Γ s ss
  ne : wtrace Γ Q s ss ≠ 0

theorem cover_of_B (l : List Bool) (sv : List (Nat × Nat))
    (h : ∀ v < l.length, l.getD v true = false → ∃ p ∈ sv, v = p.1 ∨ v = p.2) :
    ∀ v, l.getD v true = false → ∃ p ∈ sv, v = p.1 ∨ v = p.2 := by
  intro v hv
  by_cases hlt : v < l.length
  · exact h v hlt hv
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hv
    exact absurd hv (by decide)

theorem mom_out {q : OSQ} {nV : Nat} (hb : ∀ e < q.ne, q.eso e < nV ∧ q.esp e < nV)
    (Q : Config GI) (v : Nat) (hv : nV ≤ v) (a b : Nat) : mom q Q v a b = 0 := by
  unfold mom
  exact fsum_eq_zero _ (fun e he => by
    have h1 : q.eso e ≠ v := by have := (hb e he).1; omega
    have h2 : q.esp e ≠ v := by have := (hb e he).2; omega
    simp [emom, h1, h2]; grind)

theorem mixflat_of_B {q : OSQ} {std : Nat → Bool} {nV : Nat} {Q : Config GI}
    (hb : ∀ e < q.ne, q.eso e < nV ∧ q.esp e < nV)
    (h : ∀ v < nV, std v = true → ∀ a < q.dim v, ∀ b < q.dim v, mom q Q v a b = 0) :
    ∀ v, std v = true → ∀ a < q.dim v, ∀ b < q.dim v, mom q Q v a b = 0 := by
  intro v hs a ha b hb'
  by_cases hv : v < nV
  · exact h v hv hs a ha b hb'
  · exact mom_out hb Q v (by omega) a b

/-- Pattern `P1` (end of type `T1`): `USp(6) –S– SO(7) –V– USp(4)[½𝟒] – SO(4)`. Spinor edge: the columns of `q` span a maximal isotropic subspace, `qJqᵀ = w₀∧w₁ + w₂∧w₃` with `w = e₀+ie₁, e₂+ie₃, e₄+ie₅, e₆−ie₇`, so `qᵀq = 0` (the `USp(6)` F-term) and the `spin(7)` part of `qJqᵀ` is cancelled by `a J aᵀ = -2i E₀₁` on the vector edge; `aᵀa = diag(1,-4,0,0)` is cancelled at `USp(4)` by the `SO(4)` edge (`b₀₀ = i`) and the half-hyper (`c₁ = 2`). Invariant `tr((aJaᵀ)²) = 8`. -/
def wU6P1Q : OSQ := mkQ [false, true, true, false, true, true] [6, 8, 7, 4, 4, 1] [(1, 0), (2, 3), (4, 3), (5, 3)]
/-- Nodes with the ordinary F-term (`false` at the two copies of each mixed `SO(7)`). -/
def wU6P1Std (v : Nat) : Bool := ([true, false, false, true, true, true] : List Bool).getD v true
/-- Configuration. -/
def wU6P1C : Config GI := mkC
  [[[1, 0, 0, 0, 0, 0], [⟨0, 1⟩, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, ⟨0, 1⟩, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, ⟨0, 1⟩, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, ⟨0, -1⟩, 0, 0]],
    [[1, 0, 0, 0], [0, ⟨0, -2⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[⟨0, 1⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[0, 2, 0, 0]]]
/-- Higgs-branch witness. -/
def wU6P1 : MixWitness wU6P1Q wU6P1Std [(1, 2)] where
  Q := wU6P1C
  s := ⟨1, true⟩
  ss := [⟨1, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  dims := by decide
  cover := cover_of_B _ _ (by decide)
  flat := mixflat_of_B (nV := 6) (by decide) (by decide +kernel)
  mix := by decide +kernel
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

/-- Pattern `P3` (end of type `T3`): `USp(6) –S– SO(7) –S– USp(4)`. `q₁` (to `USp(6)`) and `q₂` (to `USp(4)`) span complementary maximal isotropic subspaces `W, W̄`; `q₁ᵀq₁ = q₂ᵀq₂ = 0` and `q₁Jq₁ᵀ + q₂Jq₂ᵀ` lies in the complement of `spin(7)`. Invariant `tr(q₁Jq₁ᵀ q₂Jq₂ᵀ) = -16`. -/
def wU6P3Q : OSQ := mkQ [false, true, false] [6, 8, 4] [(1, 0), (1, 2)]
/-- `Spin(7)` nodes of `wU6P3Q`. -/
def wU6P3S (v : Nat) : Bool := ([false, true, false] : List Bool).getD v false
/-- Configuration. -/
def wU6P3C : Config GI := mkC
  [[[1, 0, 0, 0, 0, 0], [⟨0, 1⟩, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, ⟨0, 1⟩, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, ⟨0, 1⟩, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, ⟨0, -1⟩, 0, 0]],
    [[1, 0, 0, 0], [⟨0, -1⟩, 0, 0, 0], [0, 1, 0, 0], [0, ⟨0, -1⟩, 0, 0], [0, 0, 1, 0], [0, 0, ⟨0, -1⟩, 0], [0, 0, 0, 1], [0, 0, 0, ⟨0, 1⟩]]]
/-- Higgs-branch witness. -/
def wU6P3 : SpinWitness wU6P3Q wU6P3S where
  Q := wU6P3C
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := fflatSpin_of_B (nV := 3) (by decide)
    (fun v hv => by simp only [wU6P3S]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl)
    (by decide +kernel)
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

/-- Pattern `P2` with `L = 0` (two ends of type `T2`/`T2'`): `SO(5) – USp(4) – SO(7)_S – USp(6) – SO(7)_S – USp(4) – SO(5)`. End configuration `qJqᵀ = L₀(L₁ + iL₂) + 2iL₁` (rank 6), `aJaᵀ = 2 e₀∧(e₁+ie₂)`, `aᵀa = diag(1,0,0,0)` cancelled by the `SO(5)` edge `d₀₀ = i`; the `USp(6)` block `qᵀq` is transmitted along the plateau by `iq, q, iq, …` and cancelled by the second end (all its fields times `i`). Everything is scaled by `3`. Invariant `tr((qJqᵀ)²)` on the first spinor edge. -/
def wU6P2L0Q : OSQ := mkQ [true, false, true, true, false, true, true, false, true] [5, 4, 8, 7, 6, 8, 7, 4, 5] [(0, 1), (3, 1), (2, 4), (5, 4), (6, 7), (8, 7)]
/-- Nodes with the ordinary F-term (`false` at the two copies of each mixed `SO(7)`). -/
def wU6P2L0Std (v : Nat) : Bool := ([true, true, false, false, true, false, false, true, true] : List Bool).getD v true
/-- Configuration. -/
def wU6P2L0C : Config GI := mkC
  [[[⟨0, 3⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[3, 0, 0, 0], [0, 6, 0, 0], [0, ⟨0, 6⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[0, ⟨0, -3⟩, 0, 0, 0, 0], [0, ⟨-3, 0⟩, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [⟨0, 3⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -9⟩, 0, 0], [0, 0, 0, ⟨-3, 0⟩, 0, ⟨0, -8⟩], [0, 0, ⟨-3, 0⟩, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, ⟨-3, 0⟩, 0]],
    [[0, 3, 0, 0, 0, 0], [0, ⟨0, -3⟩, 0, 0, 0, 0], [⟨0, -3⟩, 0, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [0, 0, 0, 9, 0, 0], [0, 0, 0, ⟨0, -3⟩, 0, 8], [0, 0, ⟨0, -3⟩, 0, 0, 0], [0, 0, 1, 0, ⟨0, -3⟩, 0]],
    [[⟨0, 3⟩, 0, 0, 0], [0, ⟨0, 6⟩, 0, 0], [0, ⟨-6, 0⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[⟨-3, 0⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness. -/
def wU6P2L0 : MixWitness wU6P2L0Q wU6P2L0Std [(2, 3), (5, 6)] where
  Q := wU6P2L0C
  s := ⟨2, true⟩
  ss := [⟨2, false⟩, ⟨2, true⟩, ⟨2, false⟩]
  dims := by decide
  cover := cover_of_B _ _ (by decide)
  flat := mixflat_of_B (nV := 9) (by decide) (by decide +kernel)
  mix := by decide +kernel
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

/-- Pattern `P2` with `L = 1` (two ends of type `T2`/`T2'`): `SO(5) – USp(4) – SO(7)_S – USp(6) – (SO(8) – USp(6))^1 – SO(7)_S – USp(4) – SO(5)`. End configuration `qJqᵀ = L₀(L₁ + iL₂) + 2iL₁` (rank 6), `aJaᵀ = 2 e₀∧(e₁+ie₂)`, `aᵀa = diag(1,0,0,0)` cancelled by the `SO(5)` edge `d₀₀ = i`; the `USp(6)` block `qᵀq` is transmitted along the plateau by `iq, q, iq, …` and cancelled by the second end (all its fields times `i`). Everything is scaled by `3`. Invariant `tr((qJqᵀ)²)` on the first spinor edge. -/
def wU6P2L1Q : OSQ := mkQ [true, false, true, true, false, true, false, true, true, false, true] [5, 4, 8, 7, 6, 8, 6, 8, 7, 4, 5] [(0, 1), (3, 1), (2, 4), (5, 4), (5, 6), (7, 6), (8, 9), (10, 9)]
/-- Nodes with the ordinary F-term (`false` at the two copies of each mixed `SO(7)`). -/
def wU6P2L1Std (v : Nat) : Bool := ([true, true, false, false, true, true, true, false, false, true, true] : List Bool).getD v true
/-- Configuration. -/
def wU6P2L1C : Config GI := mkC
  [[[⟨0, 3⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[3, 0, 0, 0], [0, 6, 0, 0], [0, ⟨0, 6⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[0, ⟨0, -3⟩, 0, 0, 0, 0], [0, ⟨-3, 0⟩, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [⟨0, 3⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -9⟩, 0, 0], [0, 0, 0, ⟨-3, 0⟩, 0, ⟨0, -8⟩], [0, 0, ⟨-3, 0⟩, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, ⟨-3, 0⟩, 0]],
    [[0, 3, 0, 0, 0, 0], [0, ⟨0, -3⟩, 0, 0, 0, 0], [⟨0, -3⟩, 0, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [0, 0, 0, 9, 0, 0], [0, 0, 0, ⟨0, -3⟩, 0, 8], [0, 0, ⟨0, -3⟩, 0, 0, 0], [0, 0, 1, 0, ⟨0, -3⟩, 0]],
    [[0, ⟨0, -3⟩, 0, 0, 0, 0], [0, ⟨-3, 0⟩, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [⟨0, 3⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -9⟩, 0, 0], [0, 0, 0, ⟨-3, 0⟩, 0, ⟨0, -8⟩], [0, 0, ⟨-3, 0⟩, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, ⟨-3, 0⟩, 0]],
    [[0, 3, 0, 0, 0, 0], [0, ⟨0, -3⟩, 0, 0, 0, 0], [⟨0, -3⟩, 0, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [0, 0, 0, 9, 0, 0], [0, 0, 0, ⟨0, -3⟩, 0, 8], [0, 0, ⟨0, -3⟩, 0, 0, 0], [0, 0, 1, 0, ⟨0, -3⟩, 0]],
    [[⟨0, 3⟩, 0, 0, 0], [0, ⟨0, 6⟩, 0, 0], [0, ⟨-6, 0⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[⟨-3, 0⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness. -/
def wU6P2L1 : MixWitness wU6P2L1Q wU6P2L1Std [(2, 3), (7, 8)] where
  Q := wU6P2L1C
  s := ⟨2, true⟩
  ss := [⟨2, false⟩, ⟨2, true⟩, ⟨2, false⟩]
  dims := by decide
  cover := cover_of_B _ _ (by decide)
  flat := mixflat_of_B (nV := 11) (by decide) (by decide +kernel)
  mix := by decide +kernel
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

/-- Pattern `P2` with `L = 2` (two ends of type `T2`/`T2'`): `SO(5) – USp(4) – SO(7)_S – USp(6) – (SO(8) – USp(6))^2 – SO(7)_S – USp(4) – SO(5)`. End configuration `qJqᵀ = L₀(L₁ + iL₂) + 2iL₁` (rank 6), `aJaᵀ = 2 e₀∧(e₁+ie₂)`, `aᵀa = diag(1,0,0,0)` cancelled by the `SO(5)` edge `d₀₀ = i`; the `USp(6)` block `qᵀq` is transmitted along the plateau by `iq, q, iq, …` and cancelled by the second end (all its fields times `i`). Everything is scaled by `3`. Invariant `tr((qJqᵀ)²)` on the first spinor edge. -/
def wU6P2L2Q : OSQ := mkQ [true, false, true, true, false, true, false, true, false, true, true, false, true] [5, 4, 8, 7, 6, 8, 6, 8, 6, 8, 7, 4, 5] [(0, 1), (3, 1), (2, 4), (5, 4), (5, 6), (7, 6), (7, 8), (9, 8), (10, 11), (12, 11)]
/-- Nodes with the ordinary F-term (`false` at the two copies of each mixed `SO(7)`). -/
def wU6P2L2Std (v : Nat) : Bool := ([true, true, false, false, true, true, true, true, true, false, false, true, true] : List Bool).getD v true
/-- Configuration. -/
def wU6P2L2C : Config GI := mkC
  [[[⟨0, 3⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[3, 0, 0, 0], [0, 6, 0, 0], [0, ⟨0, 6⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[0, ⟨0, -3⟩, 0, 0, 0, 0], [0, ⟨-3, 0⟩, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [⟨0, 3⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -9⟩, 0, 0], [0, 0, 0, ⟨-3, 0⟩, 0, ⟨0, -8⟩], [0, 0, ⟨-3, 0⟩, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, ⟨-3, 0⟩, 0]],
    [[0, 3, 0, 0, 0, 0], [0, ⟨0, -3⟩, 0, 0, 0, 0], [⟨0, -3⟩, 0, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [0, 0, 0, 9, 0, 0], [0, 0, 0, ⟨0, -3⟩, 0, 8], [0, 0, ⟨0, -3⟩, 0, 0, 0], [0, 0, 1, 0, ⟨0, -3⟩, 0]],
    [[0, ⟨0, -3⟩, 0, 0, 0, 0], [0, ⟨-3, 0⟩, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [⟨0, 3⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -9⟩, 0, 0], [0, 0, 0, ⟨-3, 0⟩, 0, ⟨0, -8⟩], [0, 0, ⟨-3, 0⟩, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, ⟨-3, 0⟩, 0]],
    [[0, 3, 0, 0, 0, 0], [0, ⟨0, -3⟩, 0, 0, 0, 0], [⟨0, -3⟩, 0, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [0, 0, 0, 9, 0, 0], [0, 0, 0, ⟨0, -3⟩, 0, 8], [0, 0, ⟨0, -3⟩, 0, 0, 0], [0, 0, 1, 0, ⟨0, -3⟩, 0]],
    [[0, ⟨0, -3⟩, 0, 0, 0, 0], [0, ⟨-3, 0⟩, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [⟨0, 3⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -9⟩, 0, 0], [0, 0, 0, ⟨-3, 0⟩, 0, ⟨0, -8⟩], [0, 0, ⟨-3, 0⟩, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, ⟨-3, 0⟩, 0]],
    [[0, 3, 0, 0, 0, 0], [0, ⟨0, -3⟩, 0, 0, 0, 0], [⟨0, -3⟩, 0, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [0, 0, 0, 9, 0, 0], [0, 0, 0, ⟨0, -3⟩, 0, 8], [0, 0, ⟨0, -3⟩, 0, 0, 0], [0, 0, 1, 0, ⟨0, -3⟩, 0]],
    [[⟨0, 3⟩, 0, 0, 0], [0, ⟨0, 6⟩, 0, 0], [0, ⟨-6, 0⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[⟨-3, 0⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness. -/
def wU6P2L2 : MixWitness wU6P2L2Q wU6P2L2Std [(2, 3), (9, 10)] where
  Q := wU6P2L2C
  s := ⟨2, true⟩
  ss := [⟨2, false⟩, ⟨2, true⟩, ⟨2, false⟩]
  dims := by decide
  cover := cover_of_B _ _ (by decide)
  flat := mixflat_of_B (nV := 13) (by decide) (by decide +kernel)
  mix := by decide +kernel
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

/-- Pattern `P2` with `L = 3` (two ends of type `T2`/`T2'`): `SO(5) – USp(4) – SO(7)_S – USp(6) – (SO(8) – USp(6))^3 – SO(7)_S – USp(4) – SO(5)`. End configuration `qJqᵀ = L₀(L₁ + iL₂) + 2iL₁` (rank 6), `aJaᵀ = 2 e₀∧(e₁+ie₂)`, `aᵀa = diag(1,0,0,0)` cancelled by the `SO(5)` edge `d₀₀ = i`; the `USp(6)` block `qᵀq` is transmitted along the plateau by `iq, q, iq, …` and cancelled by the second end (all its fields times `i`). Everything is scaled by `3`. Invariant `tr((qJqᵀ)²)` on the first spinor edge. -/
def wU6P2L3Q : OSQ := mkQ [true, false, true, true, false, true, false, true, false, true, false, true, true, false, true] [5, 4, 8, 7, 6, 8, 6, 8, 6, 8, 6, 8, 7, 4, 5] [(0, 1), (3, 1), (2, 4), (5, 4), (5, 6), (7, 6), (7, 8), (9, 8), (9, 10), (11, 10), (12, 13), (14, 13)]
/-- Nodes with the ordinary F-term (`false` at the two copies of each mixed `SO(7)`). -/
def wU6P2L3Std (v : Nat) : Bool := ([true, true, false, false, true, true, true, true, true, true, true, false, false, true, true] : List Bool).getD v true
/-- Configuration. -/
def wU6P2L3C : Config GI := mkC
  [[[⟨0, 3⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[3, 0, 0, 0], [0, 6, 0, 0], [0, ⟨0, 6⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[0, ⟨0, -3⟩, 0, 0, 0, 0], [0, ⟨-3, 0⟩, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [⟨0, 3⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -9⟩, 0, 0], [0, 0, 0, ⟨-3, 0⟩, 0, ⟨0, -8⟩], [0, 0, ⟨-3, 0⟩, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, ⟨-3, 0⟩, 0]],
    [[0, 3, 0, 0, 0, 0], [0, ⟨0, -3⟩, 0, 0, 0, 0], [⟨0, -3⟩, 0, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [0, 0, 0, 9, 0, 0], [0, 0, 0, ⟨0, -3⟩, 0, 8], [0, 0, ⟨0, -3⟩, 0, 0, 0], [0, 0, 1, 0, ⟨0, -3⟩, 0]],
    [[0, ⟨0, -3⟩, 0, 0, 0, 0], [0, ⟨-3, 0⟩, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [⟨0, 3⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -9⟩, 0, 0], [0, 0, 0, ⟨-3, 0⟩, 0, ⟨0, -8⟩], [0, 0, ⟨-3, 0⟩, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, ⟨-3, 0⟩, 0]],
    [[0, 3, 0, 0, 0, 0], [0, ⟨0, -3⟩, 0, 0, 0, 0], [⟨0, -3⟩, 0, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [0, 0, 0, 9, 0, 0], [0, 0, 0, ⟨0, -3⟩, 0, 8], [0, 0, ⟨0, -3⟩, 0, 0, 0], [0, 0, 1, 0, ⟨0, -3⟩, 0]],
    [[0, ⟨0, -3⟩, 0, 0, 0, 0], [0, ⟨-3, 0⟩, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [⟨0, 3⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -9⟩, 0, 0], [0, 0, 0, ⟨-3, 0⟩, 0, ⟨0, -8⟩], [0, 0, ⟨-3, 0⟩, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, ⟨-3, 0⟩, 0]],
    [[0, 3, 0, 0, 0, 0], [0, ⟨0, -3⟩, 0, 0, 0, 0], [⟨0, -3⟩, 0, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [0, 0, 0, 9, 0, 0], [0, 0, 0, ⟨0, -3⟩, 0, 8], [0, 0, ⟨0, -3⟩, 0, 0, 0], [0, 0, 1, 0, ⟨0, -3⟩, 0]],
    [[0, ⟨0, -3⟩, 0, 0, 0, 0], [0, ⟨-3, 0⟩, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [⟨0, 3⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -9⟩, 0, 0], [0, 0, 0, ⟨-3, 0⟩, 0, ⟨0, -8⟩], [0, 0, ⟨-3, 0⟩, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, ⟨-3, 0⟩, 0]],
    [[0, 3, 0, 0, 0, 0], [0, ⟨0, -3⟩, 0, 0, 0, 0], [⟨0, -3⟩, 0, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [0, 0, 0, 9, 0, 0], [0, 0, 0, ⟨0, -3⟩, 0, 8], [0, 0, ⟨0, -3⟩, 0, 0, 0], [0, 0, 1, 0, ⟨0, -3⟩, 0]],
    [[⟨0, 3⟩, 0, 0, 0], [0, ⟨0, 6⟩, 0, 0], [0, ⟨-6, 0⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[⟨-3, 0⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness. -/
def wU6P2L3 : MixWitness wU6P2L3Q wU6P2L3Std [(2, 3), (11, 12)] where
  Q := wU6P2L3C
  s := ⟨2, true⟩
  ss := [⟨2, false⟩, ⟨2, true⟩, ⟨2, false⟩]
  dims := by decide
  cover := cover_of_B _ _ (by decide)
  flat := mixflat_of_B (nV := 15) (by decide) (by decide +kernel)
  mix := by decide +kernel
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

/-- Pattern `P2` with `L = 4` (two ends of type `T2`/`T2'`): `SO(5) – USp(4) – SO(7)_S – USp(6) – (SO(8) – USp(6))^4 – SO(7)_S – USp(4) – SO(5)`. End configuration `qJqᵀ = L₀(L₁ + iL₂) + 2iL₁` (rank 6), `aJaᵀ = 2 e₀∧(e₁+ie₂)`, `aᵀa = diag(1,0,0,0)` cancelled by the `SO(5)` edge `d₀₀ = i`; the `USp(6)` block `qᵀq` is transmitted along the plateau by `iq, q, iq, …` and cancelled by the second end (all its fields times `i`). Everything is scaled by `3`. Invariant `tr((qJqᵀ)²)` on the first spinor edge. -/
def wU6P2L4Q : OSQ := mkQ [true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true] [5, 4, 8, 7, 6, 8, 6, 8, 6, 8, 6, 8, 6, 8, 7, 4, 5] [(0, 1), (3, 1), (2, 4), (5, 4), (5, 6), (7, 6), (7, 8), (9, 8), (9, 10), (11, 10), (11, 12), (13, 12), (14, 15), (16, 15)]
/-- Nodes with the ordinary F-term (`false` at the two copies of each mixed `SO(7)`). -/
def wU6P2L4Std (v : Nat) : Bool := ([true, true, false, false, true, true, true, true, true, true, true, true, true, false, false, true, true] : List Bool).getD v true
/-- Configuration. -/
def wU6P2L4C : Config GI := mkC
  [[[⟨0, 3⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[3, 0, 0, 0], [0, 6, 0, 0], [0, ⟨0, 6⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[0, ⟨0, -3⟩, 0, 0, 0, 0], [0, ⟨-3, 0⟩, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [⟨0, 3⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -9⟩, 0, 0], [0, 0, 0, ⟨-3, 0⟩, 0, ⟨0, -8⟩], [0, 0, ⟨-3, 0⟩, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, ⟨-3, 0⟩, 0]],
    [[0, 3, 0, 0, 0, 0], [0, ⟨0, -3⟩, 0, 0, 0, 0], [⟨0, -3⟩, 0, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [0, 0, 0, 9, 0, 0], [0, 0, 0, ⟨0, -3⟩, 0, 8], [0, 0, ⟨0, -3⟩, 0, 0, 0], [0, 0, 1, 0, ⟨0, -3⟩, 0]],
    [[0, ⟨0, -3⟩, 0, 0, 0, 0], [0, ⟨-3, 0⟩, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [⟨0, 3⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -9⟩, 0, 0], [0, 0, 0, ⟨-3, 0⟩, 0, ⟨0, -8⟩], [0, 0, ⟨-3, 0⟩, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, ⟨-3, 0⟩, 0]],
    [[0, 3, 0, 0, 0, 0], [0, ⟨0, -3⟩, 0, 0, 0, 0], [⟨0, -3⟩, 0, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [0, 0, 0, 9, 0, 0], [0, 0, 0, ⟨0, -3⟩, 0, 8], [0, 0, ⟨0, -3⟩, 0, 0, 0], [0, 0, 1, 0, ⟨0, -3⟩, 0]],
    [[0, ⟨0, -3⟩, 0, 0, 0, 0], [0, ⟨-3, 0⟩, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [⟨0, 3⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -9⟩, 0, 0], [0, 0, 0, ⟨-3, 0⟩, 0, ⟨0, -8⟩], [0, 0, ⟨-3, 0⟩, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, ⟨-3, 0⟩, 0]],
    [[0, 3, 0, 0, 0, 0], [0, ⟨0, -3⟩, 0, 0, 0, 0], [⟨0, -3⟩, 0, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [0, 0, 0, 9, 0, 0], [0, 0, 0, ⟨0, -3⟩, 0, 8], [0, 0, ⟨0, -3⟩, 0, 0, 0], [0, 0, 1, 0, ⟨0, -3⟩, 0]],
    [[0, ⟨0, -3⟩, 0, 0, 0, 0], [0, ⟨-3, 0⟩, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [⟨0, 3⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -9⟩, 0, 0], [0, 0, 0, ⟨-3, 0⟩, 0, ⟨0, -8⟩], [0, 0, ⟨-3, 0⟩, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, ⟨-3, 0⟩, 0]],
    [[0, 3, 0, 0, 0, 0], [0, ⟨0, -3⟩, 0, 0, 0, 0], [⟨0, -3⟩, 0, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [0, 0, 0, 9, 0, 0], [0, 0, 0, ⟨0, -3⟩, 0, 8], [0, 0, ⟨0, -3⟩, 0, 0, 0], [0, 0, 1, 0, ⟨0, -3⟩, 0]],
    [[0, ⟨0, -3⟩, 0, 0, 0, 0], [0, ⟨-3, 0⟩, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [⟨0, 3⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -9⟩, 0, 0], [0, 0, 0, ⟨-3, 0⟩, 0, ⟨0, -8⟩], [0, 0, ⟨-3, 0⟩, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, ⟨-3, 0⟩, 0]],
    [[0, 3, 0, 0, 0, 0], [0, ⟨0, -3⟩, 0, 0, 0, 0], [⟨0, -3⟩, 0, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [0, 0, 0, 9, 0, 0], [0, 0, 0, ⟨0, -3⟩, 0, 8], [0, 0, ⟨0, -3⟩, 0, 0, 0], [0, 0, 1, 0, ⟨0, -3⟩, 0]],
    [[⟨0, 3⟩, 0, 0, 0], [0, ⟨0, 6⟩, 0, 0], [0, ⟨-6, 0⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[⟨-3, 0⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness. -/
def wU6P2L4 : MixWitness wU6P2L4Q wU6P2L4Std [(2, 3), (13, 14)] where
  Q := wU6P2L4C
  s := ⟨2, true⟩
  ss := [⟨2, false⟩, ⟨2, true⟩, ⟨2, false⟩]
  dims := by decide
  cover := cover_of_B _ _ (by decide)
  flat := mixflat_of_B (nV := 17) (by decide) (by decide +kernel)
  mix := by decide +kernel
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

/-- Pattern `P2` with `L = 5` (two ends of type `T2`/`T2'`): `SO(5) – USp(4) – SO(7)_S – USp(6) – (SO(8) – USp(6))^5 – SO(7)_S – USp(4) – SO(5)`. End configuration `qJqᵀ = L₀(L₁ + iL₂) + 2iL₁` (rank 6), `aJaᵀ = 2 e₀∧(e₁+ie₂)`, `aᵀa = diag(1,0,0,0)` cancelled by the `SO(5)` edge `d₀₀ = i`; the `USp(6)` block `qᵀq` is transmitted along the plateau by `iq, q, iq, …` and cancelled by the second end (all its fields times `i`). Everything is scaled by `3`. Invariant `tr((qJqᵀ)²)` on the first spinor edge. -/
def wU6P2L5Q : OSQ := mkQ [true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true] [5, 4, 8, 7, 6, 8, 6, 8, 6, 8, 6, 8, 6, 8, 6, 8, 7, 4, 5] [(0, 1), (3, 1), (2, 4), (5, 4), (5, 6), (7, 6), (7, 8), (9, 8), (9, 10), (11, 10), (11, 12), (13, 12), (13, 14), (15, 14), (16, 17), (18, 17)]
/-- Nodes with the ordinary F-term (`false` at the two copies of each mixed `SO(7)`). -/
def wU6P2L5Std (v : Nat) : Bool := ([true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true] : List Bool).getD v true
/-- Configuration. -/
def wU6P2L5C : Config GI := mkC
  [[[⟨0, 3⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[3, 0, 0, 0], [0, 6, 0, 0], [0, ⟨0, 6⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[0, ⟨0, -3⟩, 0, 0, 0, 0], [0, ⟨-3, 0⟩, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [⟨0, 3⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -9⟩, 0, 0], [0, 0, 0, ⟨-3, 0⟩, 0, ⟨0, -8⟩], [0, 0, ⟨-3, 0⟩, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, ⟨-3, 0⟩, 0]],
    [[0, 3, 0, 0, 0, 0], [0, ⟨0, -3⟩, 0, 0, 0, 0], [⟨0, -3⟩, 0, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [0, 0, 0, 9, 0, 0], [0, 0, 0, ⟨0, -3⟩, 0, 8], [0, 0, ⟨0, -3⟩, 0, 0, 0], [0, 0, 1, 0, ⟨0, -3⟩, 0]],
    [[0, ⟨0, -3⟩, 0, 0, 0, 0], [0, ⟨-3, 0⟩, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [⟨0, 3⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -9⟩, 0, 0], [0, 0, 0, ⟨-3, 0⟩, 0, ⟨0, -8⟩], [0, 0, ⟨-3, 0⟩, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, ⟨-3, 0⟩, 0]],
    [[0, 3, 0, 0, 0, 0], [0, ⟨0, -3⟩, 0, 0, 0, 0], [⟨0, -3⟩, 0, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [0, 0, 0, 9, 0, 0], [0, 0, 0, ⟨0, -3⟩, 0, 8], [0, 0, ⟨0, -3⟩, 0, 0, 0], [0, 0, 1, 0, ⟨0, -3⟩, 0]],
    [[0, ⟨0, -3⟩, 0, 0, 0, 0], [0, ⟨-3, 0⟩, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [⟨0, 3⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -9⟩, 0, 0], [0, 0, 0, ⟨-3, 0⟩, 0, ⟨0, -8⟩], [0, 0, ⟨-3, 0⟩, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, ⟨-3, 0⟩, 0]],
    [[0, 3, 0, 0, 0, 0], [0, ⟨0, -3⟩, 0, 0, 0, 0], [⟨0, -3⟩, 0, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [0, 0, 0, 9, 0, 0], [0, 0, 0, ⟨0, -3⟩, 0, 8], [0, 0, ⟨0, -3⟩, 0, 0, 0], [0, 0, 1, 0, ⟨0, -3⟩, 0]],
    [[0, ⟨0, -3⟩, 0, 0, 0, 0], [0, ⟨-3, 0⟩, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [⟨0, 3⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -9⟩, 0, 0], [0, 0, 0, ⟨-3, 0⟩, 0, ⟨0, -8⟩], [0, 0, ⟨-3, 0⟩, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, ⟨-3, 0⟩, 0]],
    [[0, 3, 0, 0, 0, 0], [0, ⟨0, -3⟩, 0, 0, 0, 0], [⟨0, -3⟩, 0, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [0, 0, 0, 9, 0, 0], [0, 0, 0, ⟨0, -3⟩, 0, 8], [0, 0, ⟨0, -3⟩, 0, 0, 0], [0, 0, 1, 0, ⟨0, -3⟩, 0]],
    [[0, ⟨0, -3⟩, 0, 0, 0, 0], [0, ⟨-3, 0⟩, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [⟨0, 3⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -9⟩, 0, 0], [0, 0, 0, ⟨-3, 0⟩, 0, ⟨0, -8⟩], [0, 0, ⟨-3, 0⟩, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, ⟨-3, 0⟩, 0]],
    [[0, 3, 0, 0, 0, 0], [0, ⟨0, -3⟩, 0, 0, 0, 0], [⟨0, -3⟩, 0, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [0, 0, 0, 9, 0, 0], [0, 0, 0, ⟨0, -3⟩, 0, 8], [0, 0, ⟨0, -3⟩, 0, 0, 0], [0, 0, 1, 0, ⟨0, -3⟩, 0]],
    [[0, ⟨0, -3⟩, 0, 0, 0, 0], [0, ⟨-3, 0⟩, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [⟨0, 3⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -9⟩, 0, 0], [0, 0, 0, ⟨-3, 0⟩, 0, ⟨0, -8⟩], [0, 0, ⟨-3, 0⟩, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, ⟨-3, 0⟩, 0]],
    [[0, 3, 0, 0, 0, 0], [0, ⟨0, -3⟩, 0, 0, 0, 0], [⟨0, -3⟩, 0, 0, 0, 0, 0], [⟨-3, 0⟩, 0, 0, 0, 0, 0], [0, 0, 0, 9, 0, 0], [0, 0, 0, ⟨0, -3⟩, 0, 8], [0, 0, ⟨0, -3⟩, 0, 0, 0], [0, 0, 1, 0, ⟨0, -3⟩, 0]],
    [[⟨0, 3⟩, 0, 0, 0], [0, ⟨0, 6⟩, 0, 0], [0, ⟨-6, 0⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[⟨-3, 0⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness. -/
def wU6P2L5 : MixWitness wU6P2L5Q wU6P2L5Std [(2, 3), (15, 16)] where
  Q := wU6P2L5C
  s := ⟨2, true⟩
  ss := [⟨2, false⟩, ⟨2, true⟩, ⟨2, false⟩]
  dims := by decide
  cover := cover_of_B _ _ (by decide)
  flat := mixflat_of_B (nV := 19) (by decide) (by decide +kernel)
  mix := by decide +kernel
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

end N2.HW
