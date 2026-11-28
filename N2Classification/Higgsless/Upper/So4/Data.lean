import N2Classification.Higgsless.Upper.BridgeCert

/-!
# `SO(4) = SU(2) × SU(2)`: the change of basis `(2,2) ↔ 4` over `ℤ[i]` (`so4_`)

The `so4` skeleton node is two `SU(2)` factors `b, b'`; an edge into it is the half-hyper
`½(4, 2, 2)` of `USp(4) × SU(2) × SU(2)`.  On the doublet pair `(α, β)` (flattened `p = 2α + β`)
the content form is `B = J ⊗ J` (`so4B`), the generators of the two factors are
`Gb(A) = ρ₂(T_A) ⊗ 1`, `Gc(A) = 1 ⊗ ρ₂(T_A)` (`so4Gb`, `so4Gc`, `ρ₂ = spinM 3 2 gam3`).

`V = so4V` (integral) satisfies `Vᵀ B V = 2i · 1`, so `V/(1+i)` is an isometry `(ℂ⁴, δ) → (ℂ⁴, B)`.
With `C = Vᵀ B` (`so4C`, integral): `C V = 2i · 1`, and the conjugated generators
`Xb(A) = V⁻¹ Gb(A) V`, `Xc(A) = V⁻¹ Gc(A) V` are **integral** and in `so(4, δ)`
(`so4Xb`, `so4Xc`), with `C · Gb(A) = Xb(A) · C` (`so4_CGb`, `so4_CGc`).  All facts are kernel
checks.  (`V` was found by a search over `((1+i)⁻¹ ℤ[i])⁴`, ``scripts/so4/so4_basis.py`.)
-/

namespace N2.HU
open N2.HW Semisimple

/-- Entry of a table of `4 × 4` matrices. -/
def so4V : Mat GI := fun r t => tget [[[⟨-1, -1⟩, (-1), ⟨-1, 1⟩, ⟨0, -1⟩], [(-1), ⟨-1, 1⟩, ⟨0, 1⟩, ⟨-1, -1⟩], [⟨0, -1⟩, ⟨-1, 1⟩, 1, ⟨1, 1⟩], [⟨-1, -1⟩, ⟨0, 1⟩, ⟨1, -1⟩, 1]]] 0 r t

def so4C : Mat GI := fun r t => tget [[[⟨-1, -1⟩, ⟨0, 1⟩, 1, ⟨-1, -1⟩], [⟨0, 1⟩, ⟨1, -1⟩, ⟨1, -1⟩, (-1)], [⟨1, -1⟩, (-1), ⟨0, -1⟩, ⟨-1, 1⟩], [1, ⟨-1, -1⟩, ⟨1, 1⟩, ⟨0, -1⟩]]] 0 r t

def so4XbT : List (List (List GI)) := [[[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
  [[0, 0, 1, 0], [0, 0, 0, (-1)], [(-1), 0, 0, 0], [0, 1, 0, 0]],
  [[0, 0, 0, 1], [0, 0, 1, 0], [0, (-1), 0, 0], [(-1), 0, 0, 0]],
  [[0, 0, (-1), 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, (-1), 0, 0]],
  [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
  [[0, 1, 0, 0], [(-1), 0, 0, 0], [0, 0, 0, 1], [0, 0, (-1), 0]],
  [[0, 0, 0, (-1)], [0, 0, (-1), 0], [0, 1, 0, 0], [1, 0, 0, 0]],
  [[0, (-1), 0, 0], [1, 0, 0, 0], [0, 0, 0, (-1)], [0, 0, 1, 0]],
  [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]

def so4XcT : List (List (List GI)) := [[[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
  [[0, ⟨0, 2⟩, 3, ⟨0, 2⟩], [⟨0, -2⟩, 0, ⟨0, -2⟩, 3], [(-3), ⟨0, 2⟩, 0, ⟨0, -2⟩], [⟨0, -2⟩, (-3), ⟨0, 2⟩, 0]],
  [[0, (-1), ⟨0, 2⟩, (-2)], [1, 0, 2, ⟨0, 2⟩], [⟨0, -2⟩, (-2), 0, 1], [2, ⟨0, -2⟩, (-1), 0]],
  [[0, ⟨0, -2⟩, (-3), ⟨0, -2⟩], [⟨0, 2⟩, 0, ⟨0, 2⟩, (-3)], [3, ⟨0, -2⟩, 0, ⟨0, 2⟩], [⟨0, 2⟩, 3, ⟨0, -2⟩, 0]],
  [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
  [[0, 2, ⟨0, -2⟩, 1], [(-2), 0, (-1), ⟨0, -2⟩], [⟨0, 2⟩, 1, 0, (-2)], [(-1), ⟨0, 2⟩, 2, 0]],
  [[0, 1, ⟨0, -2⟩, 2], [(-1), 0, (-2), ⟨0, -2⟩], [⟨0, 2⟩, 2, 0, (-1)], [(-2), ⟨0, 2⟩, 1, 0]],
  [[0, (-2), ⟨0, 2⟩, (-1)], [2, 0, 1, ⟨0, 2⟩], [⟨0, -2⟩, (-1), 0, 2], [1, ⟨0, -2⟩, (-2), 0]],
  [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]

/-- `Xb(A) = V⁻¹ (ρ₂(T_A) ⊗ 1) V`. -/
def so4Xb (A : Nat) : Mat GI := fun r t => tget so4XbT A r t
/-- `Xc(A) = V⁻¹ (1 ⊗ ρ₂(T_A)) V`. -/
def so4Xc (A : Nat) : Mat GI := fun r t => tget so4XcT A r t

/-- The `SU(2)` doublet model. -/
def a1M : IrrepModel := spinM 3 2 gam3 1 Jm true

theorem irrepOf_a1 : irrepOf (.A 1) [1] = some a1M := rfl

/-- `ρ₂(T_A) ⊗ 1` on `p = 2α + β`. -/
def so4Gb (A : Nat) : Mat GI := fun p q => if p % 2 = q % 2 then a1M.gen A (p / 2) (q / 2) else 0
/-- `1 ⊗ ρ₂(T_A)`. -/
def so4Gc (A : Nat) : Mat GI := fun p q => if p / 2 = q / 2 then a1M.gen A (p % 2) (q % 2) else 0
/-- `J ⊗ J`. -/
def so4B : Mat GI := fun p q => Jm (p / 2) (q / 2) * Jm (p % 2) (q % 2)

/-- `2i`. -/
def gi2 : GI := ⟨0, 2⟩
/-- `1 + i`. -/
def gi11 : GI := ⟨1, 1⟩

theorem gi11_sq : gi11 * gi11 = gi2 := by decide

theorem so4_CGb : ∀ A < 9, MEq 4 4 (mmul 4 so4C (so4Gb A)) (mmul 4 (so4Xb A) so4C) := by
  unfold MEq; decide +kernel
theorem so4_CGc : ∀ A < 9, MEq 4 4 (mmul 4 so4C (so4Gc A)) (mmul 4 (so4Xc A) so4C) := by
  unfold MEq; decide +kernel
theorem so4_CV : MEq 4 4 (mmul 4 so4C so4V) (msmul gi2 one) := by
  unfold MEq; decide +kernel
theorem so4_VB : MEq 4 4 (mmul 4 (tp so4V) so4B) so4C := by
  unfold MEq; decide +kernel
theorem so4_Xb_anti : ∀ A < 9, MEq 4 4 (madd (tp (so4Xb A)) (so4Xb A)) (fun _ _ => 0) := by
  unfold MEq; decide +kernel
theorem so4_Xc_anti : ∀ A < 9, MEq 4 4 (madd (tp (so4Xc A)) (so4Xc A)) (fun _ _ => 0) := by
  unfold MEq; decide +kernel

end N2.HU
