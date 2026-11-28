import N2Classification.Higgsless.Witness.Spin

/-!
# Witnesses for flavor-free candidates with `SO(7)`-spinor edges to `USp(2m)`, `m ≥ 3`

These theories (from the flavor-free census, `docs/HIGGSLESS.md` on branch `higgsless`) are not on
the paper's lists and are not excluded by its affine-subgraph arguments.  Each has a Higgs branch:

* `wSpinA`: `USp(10)[SO(7)_S, SO(7)_S, SO(8)[SU(2)]]` (`n_h = n_v = 128`);
* `wSpinB`: `USp(10)[SO(7)_S, SO(8)[SU(2)], SO(8)[SU(2)]]` (`136/138`);
* `wSpinC8`, `wSpinC12`, `wSpinC16`: the `D_n`-type family
  `USp(m)[SO((m+4)/2)², SO(m)[USp(m−4)[⋯USp(8)[SO(7)_S[SU(2)]]]]]` at `m = 8, 12, 16`.

Mechanism: on a spinor edge, `q = P` (a signed permutation, padded) has moment
`P J Pᵀ = L₁ ∈ so(8)`, which lies in the complement of `spin(7)`, so the `Spin(7)` F-term
vanishes while `tr((qJqᵀ)²) = tr(L₁²) = -8 ≠ 0`.  The `USp` contribution `PᵀP = 1₈` is cancelled
by a second spinor edge (`iP`, case (a)), by two isotropic legs (case (b)), or transmitted along
the chain with alternating factors `i` to the centre and cancelled by the two `SO((m+4)/2)` legs
(family (c); the same configuration works for every `m ∈ 4ℤ, m ≥ 8`).  The edges not shown
(set to zero) are extra matter in the sense of `Witness.theory_fflat`.  For `USp(2m)` with
`2m < 8` the mechanism fails (`L₁` has rank 8), consistent with the `m ≤ 2` trades.
-/

namespace N2.HW

/-- Candidate (a) `USp(10)[SO(7)_S, SO(7)_S, SO(8)[SU(2)]]`: the subquiver `SO(7)_S – USp(10) – SO(7)_S` (the `SO(8)` edges set to zero). Invariant `tr((q₁Jq₁ᵀ)²) = -8` on the first spinor edge. -/
def wSpinAQ : OSQ := mkQ [false, true, true] [10, 8, 8] [(1, 0), (2, 0)]
/-- `Spin(7)` nodes of `wSpinAQ`. -/
def wSpinAS (v : Nat) : Bool := ([false, true, true] : List Bool).getD v false
/-- Configuration. -/
def wSpinAC : Config GI := mkC
  [[[0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0]],
    [[0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0], [⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0], [0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0], [0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0]]]
/-- Higgs-branch witness. -/
def wSpinA : SpinWitness wSpinAQ wSpinAS where
  Q := wSpinAC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩]
  flat := fflatSpin_of_B (nV := 3) (by decide)
    (fun v hv => by simp only [wSpinAS]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl)
    (by decide +kernel)
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel


/-- Candidate (b) `USp(10)[SO(7)_S, SO(8)[SU(2)], SO(8)[SU(2)]]`: subquiver `USp(10)[SO(7)_S, SO(8), SO(8)]` (the `SU(2)` edges set to zero). Invariant `tr((q₁Jq₁ᵀ)²) = -8`. -/
def wSpinBQ : OSQ := mkQ [false, true, true, true] [10, 8, 8, 8] [(1, 0), (2, 0), (3, 0)]
/-- `Spin(7)` nodes of `wSpinBQ`. -/
def wSpinBS (v : Nat) : Bool := ([false, true, false, false] : List Bool).getD v false
/-- Configuration. -/
def wSpinBC : Config GI := mkC
  [[[0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0]],
    [[⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    [[0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]]
/-- Higgs-branch witness. -/
def wSpinB : SpinWitness wSpinBQ wSpinBS where
  Q := wSpinBC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩]
  flat := fflatSpin_of_B (nV := 4) (by decide)
    (fun v hv => by simp only [wSpinBS]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl)
    (by decide +kernel)
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel


/-- Family (c) at `m = 8`: `USp(8)[SO(6)², SO(8)[⋯USp(8)[SO(7)_S]]]` with the `SO(7)–SU(2)` edge (spinor, or vector with `½□` at `SU(2)`) set to zero. A block `P` with `PJPᵀ = L₁` on the spinor edge is transmitted to the centre with alternating factors `i`, and absorbed by two isotropic legs. Invariant `tr((qJqᵀ)²) = -8` on the spinor edge. -/
def wSpinC8Q : OSQ := mkQ [false, true, true, true] [8, 6, 6, 8] [(1, 0), (2, 0), (3, 0)]
/-- `Spin(7)` nodes of `wSpinC8Q`. -/
def wSpinC8S (v : Nat) : Bool := ([false, false, false, true] : List Bool).getD v false
/-- Configuration. -/
def wSpinC8C : Config GI := mkC
  [[[⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0], [0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0], [0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0], [0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
    [[0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0], [0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
    [[0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1]]]
/-- Higgs-branch witness. -/
def wSpinC8 : SpinWitness wSpinC8Q wSpinC8S where
  Q := wSpinC8C
  s := ⟨2, true⟩
  ss := [⟨2, false⟩, ⟨2, true⟩, ⟨2, false⟩]
  flat := fflatSpin_of_B (nV := 4) (by decide)
    (fun v hv => by simp only [wSpinC8S]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl)
    (by decide +kernel)
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel


/-- Family (c) at `m = 12`: `USp(12)[SO(8)², SO(12)[⋯USp(8)[SO(7)_S]]]` with the `SO(7)–SU(2)` edge (spinor, or vector with `½□` at `SU(2)`) set to zero. A block `P` with `PJPᵀ = L₁` on the spinor edge is transmitted to the centre with alternating factors `i`, and absorbed by two isotropic legs. Invariant `tr((qJqᵀ)²) = -8` on the spinor edge. -/
def wSpinC12Q : OSQ := mkQ [false, true, true, true, false, true] [12, 8, 8, 12, 8, 8] [(1, 0), (2, 0), (3, 0), (3, 4), (5, 4)]
/-- `Spin(7)` nodes of `wSpinC12Q`. -/
def wSpinC12S (v : Nat) : Bool := ([false, false, false, false, false, true] : List Bool).getD v false
/-- Configuration. -/
def wSpinC12C : Config GI := mkC
  [[[⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    [[0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    [[⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0], [0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0], [0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0], [0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0], [0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0], [0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0], [0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
    [[0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1]]]
/-- Higgs-branch witness. -/
def wSpinC12 : SpinWitness wSpinC12Q wSpinC12S where
  Q := wSpinC12C
  s := ⟨4, true⟩
  ss := [⟨4, false⟩, ⟨4, true⟩, ⟨4, false⟩]
  flat := fflatSpin_of_B (nV := 6) (by decide)
    (fun v hv => by simp only [wSpinC12S]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl)
    (by decide +kernel)
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel


/-- Family (c) at `m = 16`: `USp(16)[SO(10)², SO(16)[⋯USp(8)[SO(7)_S]]]` with the `SO(7)–SU(2)` edge (spinor, or vector with `½□` at `SU(2)`) set to zero. A block `P` with `PJPᵀ = L₁` on the spinor edge is transmitted to the centre with alternating factors `i`, and absorbed by two isotropic legs. Invariant `tr((qJqᵀ)²) = -8` on the spinor edge. -/
def wSpinC16Q : OSQ := mkQ [false, true, true, true, false, true, false, true] [16, 10, 10, 16, 12, 12, 8, 8] [(1, 0), (2, 0), (3, 0), (3, 4), (5, 4), (5, 6), (7, 6)]
/-- `Spin(7)` nodes of `wSpinC16Q`. -/
def wSpinC16S (v : Nat) : Bool := ([false, false, false, false, false, false, false, true] : List Bool).getD v false
/-- Configuration. -/
def wSpinC16C : Config GI := mkC
  [[[⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    [[0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    [[⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    [[⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0], [0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0], [0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0], [0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0], [0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0], [0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0], [0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
    [[0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1]]]
/-- Higgs-branch witness. -/
def wSpinC16 : SpinWitness wSpinC16Q wSpinC16S where
  Q := wSpinC16C
  s := ⟨6, true⟩
  ss := [⟨6, false⟩, ⟨6, true⟩, ⟨6, false⟩]
  flat := fflatSpin_of_B (nV := 8) (by decide)
    (fun v hv => by simp only [wSpinC16S]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl)
    (by decide +kernel)
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

end N2.HW
