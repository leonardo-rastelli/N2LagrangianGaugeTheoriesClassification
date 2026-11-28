import N2Classification.Higgsless.Witness.Usp6Spin

/-!
# Local witnesses for the `USp(6)` ends `#5`, `#6`, `#7` (`SO(7)_S` with two `SU(2)` leaves)

Ends `#5`–`#7` of Appendix B of the catalogue: `USp(6) –½(8_s,6)– SO(7)` with two `SU(2)` leaves,
each joined through the spinor `½(8,2)` or through the vector `½(7,2)` with a `½ 2` at the `SU(2)`.
The pattern (the end together with its `USp(6)`, `(n_h, n_v) = (40, 48)`) already has a Higgs branch,
so every theory containing one of these ends has one (other fields set to zero; every F-term is a
sum over the half-hypers at a node).

Common spinor field: the columns of `q` span the maximal isotropic `W = ⟨e₀+ie₁, e₂+ie₃, e₄+ie₅,
e₆−ie₇⟩`, so `qᵀq = 0` (the `USp(6)` F-term) and the `spin(7)` part of `qJqᵀ` is that of the vector
2-form `-2i e₀∧e₁` (pattern `P1` of `Usp6Spin.lean`).  Each leaf contributes a 2-form on a null or
degenerate plane, which the `SU(2)` F-term allows, and the two leaves together cancel `-2i e₀∧e₁`.
`SU(2)` is `USp(2)` (dimension `2`), a `½ 2` is an edge to an `SO(1)` node.

Scripts: `scripts/higgsless_spin6/ends567.py` (exact check), `gen_lean.py` (this file).
-/

namespace N2.HW

set_option synthInstance.maxSize 4096
set_option Elab.async false

/-- End `#5`: `USp(6) –S– SO(7) –S– SU(2)`, `–S– SU(2)`. Leaves `r₁ = i[e₀+ie₁, e₂+ie₃]`, `r₂ = -[e₀−ie₁, e₂−ie₃]` (null planes, `rᵀr = 0`). Invariant `tr(r₁Jr₁ᵀ r₂Jr₂ᵀ) = 8`. -/
def s6_wE5Q : OSQ := mkQ [false, true, false, false] [6, 8, 2, 2] [(1, 0), (1, 2), (1, 3)]
/-- `Spin(7)` nodes of `s6_wE5Q`. -/
def s6_wE5S (v : Nat) : Bool := ([false, true, false, false] : List Bool).getD v false
/-- Configuration. -/
def s6_wE5C : Config GI := mkC
  [[[1, 0, 0, 0, 0, 0], [⟨0, 1⟩, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, ⟨0, 1⟩, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, ⟨0, 1⟩, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, ⟨0, -1⟩, 0, 0]],
    [[⟨0, 1⟩, 0], [⟨-1, 0⟩, 0], [0, ⟨0, 1⟩], [0, ⟨-1, 0⟩], [0, 0], [0, 0], [0, 0], [0, 0]],
    [[⟨-1, 0⟩, 0], [⟨0, 1⟩, 0], [0, ⟨-1, 0⟩], [0, ⟨0, 1⟩], [0, 0], [0, 0], [0, 0], [0, 0]]]
/-- Higgs-branch witness. -/
def s6_wE5 : SpinWitness s6_wE5Q s6_wE5S where
  Q := s6_wE5C
  s := ⟨1, true⟩
  ss := [⟨1, false⟩, ⟨2, true⟩, ⟨2, false⟩]
  flat := fflatSpin_of_B (nV := 4) (by decide)
    (fun v hv => by simp only [s6_wE5S]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl)
    (by decide +kernel)
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

/-- End `#6`: `USp(6) –S– SO(7) –S– SU(2)`, `–V– SU(2)[½2]`. Spinor leaf `r = [e₀−ie₁, e₂−ie₃]` (in `W̄`), vector leaf `a = [e₀, e₂−ie₁]`, `aᵀa = diag(1,0)` cancelled by `c = (i, 0)`. Invariant `tr(qJqᵀ rJrᵀ) = -8`. -/
def s6_wE6Q : OSQ := mkQ [false, true, true, false, false, true] [6, 8, 7, 2, 2, 1] [(1, 0), (1, 3), (2, 4), (5, 4)]
/-- Nodes with the ordinary F-term (`false` at the two copies of each mixed `SO(7)`). -/
def s6_wE6Std (v : Nat) : Bool := ([true, false, false, true, true, true] : List Bool).getD v true
/-- Configuration. -/
def s6_wE6C : Config GI := mkC
  [[[1, 0, 0, 0, 0, 0], [⟨0, 1⟩, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, ⟨0, 1⟩, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, ⟨0, 1⟩, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, ⟨0, -1⟩, 0, 0]],
    [[1, 0], [⟨0, -1⟩, 0], [0, 1], [0, ⟨0, -1⟩], [0, 0], [0, 0], [0, 0], [0, 0]],
    [[1, 0], [0, ⟨0, -1⟩], [0, 1], [0, 0], [0, 0], [0, 0], [0, 0]],
    [[⟨0, 1⟩, 0]]]
/-- Higgs-branch witness. -/
def s6_wE6 : MixWitness s6_wE6Q s6_wE6Std [(1, 2)] where
  Q := s6_wE6C
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  dims := by decide
  cover := cover_of_B _ _ (by decide)
  flat := mixflat_of_B (nV := 6) (by decide) (by decide +kernel)
  mix := by decide +kernel
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

/-- End `#7`: `USp(6) –S– SO(7) –V– SU(2)[½2]`, `–V– SU(2)[½2]`. `a₁ = [e₀+ie₂, −ie₁]`, `a₂ = [e₀−ie₂, −ie₁]`, `aₖᵀaₖ = diag(0,−1)` cancelled by `cₖ = (0, 1)`. Invariant `tr(a₁Ja₁ᵀ a₂Ja₂ᵀ) = 4`. -/
def s6_wE7Q : OSQ := mkQ [false, true, true, false, false, true, true] [6, 8, 7, 2, 2, 1, 1] [(1, 0), (2, 3), (2, 4), (5, 3), (6, 4)]
/-- Nodes with the ordinary F-term (`false` at the two copies of each mixed `SO(7)`). -/
def s6_wE7Std (v : Nat) : Bool := ([true, false, false, true, true, true, true] : List Bool).getD v true
/-- Configuration. -/
def s6_wE7C : Config GI := mkC
  [[[1, 0, 0, 0, 0, 0], [⟨0, 1⟩, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, ⟨0, 1⟩, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, ⟨0, 1⟩, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, ⟨0, -1⟩, 0, 0]],
    [[1, 0], [0, ⟨0, -1⟩], [⟨0, 1⟩, 0], [0, 0], [0, 0], [0, 0], [0, 0]],
    [[1, 0], [0, ⟨0, -1⟩], [⟨0, -1⟩, 0], [0, 0], [0, 0], [0, 0], [0, 0]],
    [[0, 1]],
    [[0, 1]]]
/-- Higgs-branch witness. -/
def s6_wE7 : MixWitness s6_wE7Q s6_wE7Std [(1, 2)] where
  Q := s6_wE7C
  s := ⟨1, true⟩
  ss := [⟨1, false⟩, ⟨2, true⟩, ⟨2, false⟩]
  dims := by decide
  cover := cover_of_B _ _ (by decide)
  flat := mixflat_of_B (nV := 7) (by decide) (by decide +kernel)
  mix := by decide +kernel
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

end N2.HW
