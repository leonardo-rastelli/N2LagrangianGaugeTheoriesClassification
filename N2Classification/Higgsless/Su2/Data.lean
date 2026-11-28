import N2Classification.Higgsless.Upper.So4.Main
import N2Classification.Higgsless.Cover.Models

/-!
# The GHZ configuration of the `SU(2)` world: data and kernel checks (`su2_`)

A trifundamental `½(2,2,2)` at slots `p < q < r` is the `QModel4` edge `SO(4)_{q,r} – USp(2)_p`.
With signs `σ_p, σ_q, σ_r` (`true = +1`) its configuration is `su2Qt σ_p σ_q σ_r = C · x`, where
`x = λ (u_p ⊗ u_q ⊗ u_r + u'_p ⊗ u'_q ⊗ u'_r)` (the GHZ tensor, `(u, u') = (e₀, e₁)` for `σ = +1`,
`(e₁, e₀)` for `σ = −1`, `λ = 1` or `i` with `λ² = σ_pσ_qσ_r`) and `C = so4C`
(`scripts/higgsless_su2/emit_data.py`).  Every leg then contributes `σ · κ` to the node pairing
of its factor (`su2_legP`, `su2_legQ`, `su2_legR`).  A handle `½(2_b, 3_a) ⊕ ½(2_b)` carries
`su2Qm`, `su2Qd`: nothing at the triplet (`su2_legMt`), and `cm + cd = −κ` at the doublet.
The walk `tr((J QᵀQ)²)` on a trifundamental is non-zero (`su2_walk_ne`).
-/

namespace N2.HU
open N2.HW Semisimple

def su2QtT : List (List (List GI)) := [[[⟨-1, -1⟩, ⟨-1, -1⟩], [⟨0, 1⟩, (-1)], [⟨1, -1⟩, ⟨-1, 1⟩], [1, ⟨0, -1⟩]],
  [[(-1), ⟨0, 1⟩], [⟨1, 1⟩, ⟨1, 1⟩], [⟨0, -1⟩, 1], [⟨1, -1⟩, ⟨-1, 1⟩]],
  [[⟨0, 1⟩, (-1)], [⟨1, 1⟩, ⟨1, 1⟩], [1, ⟨0, -1⟩], [⟨-1, 1⟩, ⟨1, -1⟩]],
  [[⟨-1, -1⟩, ⟨-1, -1⟩], [(-1), ⟨0, 1⟩], [⟨-1, 1⟩, ⟨1, -1⟩], [⟨0, -1⟩, 1]],
  [[⟨1, -1⟩, ⟨1, -1⟩], [⟨0, -1⟩, (-1)], [⟨-1, -1⟩, ⟨1, 1⟩], [1, ⟨0, 1⟩]],
  [[1, ⟨0, 1⟩], [⟨1, -1⟩, ⟨1, -1⟩], [⟨0, -1⟩, (-1)], [⟨1, 1⟩, ⟨-1, -1⟩]],
  [[⟨0, 1⟩, 1], [⟨1, -1⟩, ⟨1, -1⟩], [(-1), ⟨0, -1⟩], [⟨-1, -1⟩, ⟨1, 1⟩]],
  [[⟨1, -1⟩, ⟨1, -1⟩], [(-1), ⟨0, -1⟩], [⟨1, 1⟩, ⟨-1, -1⟩], [⟨0, 1⟩, 1]]]

/-- Index of a sign triple. -/
def su2Ix (sp sq sr : Bool) : Nat := (if sp then 0 else 4) + (if sq then 0 else 2) + (if sr then 0 else 1)

/-- The trifundamental configuration (`4 × 2`). -/
def su2Qt (sp sq sr : Bool) : Mat GI := fun r t => tget su2QtT (su2Ix sp sq sr) r t
/-- The `½(2,3)` of a handle (`3 × 2`). -/
def su2Qm : Mat GI := fun r t => tget [[[1, ⟨0, -1⟩], [0, 0], [0, 0]]] 0 r t
/-- The `½(2)` of a handle (`1 × 2`). -/
def su2Qd : Mat GI := fun r t => tget [[[⟨0, 1⟩, (-1)]]] 0 r t

/-- The common leg value `κ`. -/
def su2κ (A : Nat) : GI := ([0, 4, 0, (-4), 0, 0, 0, 0, 0] : List GI).getD A 0
/-- `±1`. -/
def su2sg (b : Bool) : GI := if b then 1 else -1

/-- `SO` end moment of an edge. -/
def su2Mso (Q : Mat GI) : Mat GI := mmul 2 (mmul 2 Q Jm) (tp Q)
/-- `USp` end moment of an edge whose `SO` end has dimension `d`. -/
def su2Msp (d : Nat) (Q : Mat GI) : Mat GI := mmul d (tp Q) Q

/-- The pairing at a `USp(2)` node of the doublet model. -/
def su2Kp (A : Nat) : Mat GI := mmul 2 Jm (a1M.gen A)

set_option maxRecDepth 10000

theorem su2_legP : ∀ sp sq sr : Bool, ∀ A < 9,
    fro 2 (su2Kp A) (su2Msp 4 (su2Qt sp sq sr)) = su2sg sp * su2κ A := by decide +kernel

theorem su2_legQ : ∀ sp sq sr : Bool, ∀ A < 9,
    fro 4 (so4Xb A) (su2Mso (su2Qt sp sq sr)) = su2sg sq * su2κ A := by decide +kernel

theorem su2_legR : ∀ sp sq sr : Bool, ∀ A < 9,
    fro 4 (so4Xc A) (su2Mso (su2Qt sp sq sr)) = su2sg sr * su2κ A := by decide +kernel

theorem su2_legMt : ∀ A < 9, fro 3 (vecGen 3 A) (su2Mso su2Qm) = 0 := by decide +kernel

theorem su2_legH : ∀ A < 9,
    fro 2 (su2Kp A) (su2Msp 3 su2Qm) + fro 2 (su2Kp A) (su2Msp 1 su2Qd) = - su2κ A := by
  decide +kernel

/-- The walk value `tr(J QᵀQ J QᵀQ)`-type: `tr(Pf · X · P · X · P · X · P · X)` for the steps
`⟨k, false⟩, ⟨k, true⟩, ⟨k, false⟩, ⟨k, true⟩` with `USp(2)` start and an `SO(4)` end. -/
def su2W4 (Q : Mat GI) : GI :=
  tr 2 (mmul 2 Jm (mmul 4 (tp Q) (mmul 4 one (mmul 2 Q (mmul 2 Jm (mmul 4 (tp Q)
    (mmul 4 one Q)))))))

theorem su2_walk_ne : ∀ sp sq sr : Bool, su2W4 (su2Qt sp sq sr) ≠ 0 := by decide +kernel

end N2.HU
