import N2Classification.Higgsless.Mixed.Split
import N2Classification.Higgsless.Cover.TrunkDoo

/-!
# Data for the mixed `D̃` chain (`mx_`, see `Mixed/Chain.lean`)

`SO(8)[SU(2), USp(4)…] – USp(6) – (SO(8) – USp(6))^k – SO(8)[SU(2), USp(4)…]` (the trunks
`trunk ea eb (2k+1)`, `ea, eb ∈ {trkE1, trkE4}`), every `k`, every realisation (`mx_trk_Doo`).

Reference configuration `Q₀` on `trkDooQ k` (TrunkDoo's pattern at actual ranks, `(8; 6, 2, 4)`):
* the trunk carries `Y, iY, −Y, iY, …` (trunk insertion of `iY`), where `Y` (`mxY`, `8 × 6` of
  rank `4`) has `YJYᵀ = 2(e₂∧e₄ − e₀∧e₆)`, which lies in the 2-dimensional common equaliser
  `E` of the three `8`s (`mxY_eq`): every inner `SO(8)` F-term is `−φ_a(M_Y) + φ_b(M_Y) = 0`
  for any labels `a, b`;
* each end `SO(8)` has the leaves `Q₁, Q₂` (`8 × 2`, isotropic, on `e₀, e₂, e₄, e₆`; `mxChT0`)
  with `Q₁JQ₁ᵀ + Q₂JQ₂ᵀ = −YJYᵀ` (right end: `iQ₁, iQ₂` against `iY`).
The leaves are transported to `8₊, 8₋` (`mxChT1`).  Invariant: `tr((YJYᵀ)²) = −256` on the
first trunk edge, which never moves.  `TrkPat.mx_split` then splits every `SO(8)` into private
copies.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- Chain end leaves, reference. -/
def mxChT0 : Config GI := mkC
  [[[2, 0], [0, 0], [⟨0, 2⟩, 0], [0, 0], [0, ⟨0, 2⟩], [0, 0], [0, 2], [0, 0]],
    [[2, 0], [0, 0], [⟨0, -2⟩, 0], [0, 0], [0, ⟨0, -2⟩], [0, 0], [0, 2], [0, 0]]]

/-- Chain end leaves, transported. -/
def mxChT1 : Config GI := mkC
  [[[⟨0, -2⟩, 0], [0, 0], [(-2), 0], [0, 0], [0, 2], [0, 0], [0, ⟨0, 2⟩], [0, 0]],
    [[⟨0, 2⟩, 0], [0, 0], [(-2), 0], [0, 0], [0, 2], [0, 0], [0, ⟨0, -2⟩], [0, 0]]]

/-- The trunk block `Y`. -/
def mxY : Mat GI := (mkC [[[0, 0, 0, 4, 0, 0], [0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 4, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0]]]) 0

/-- `wDtoo3Q` at the actual ranks (`= trkDooQ 0`). -/
def mxChBQ : OSQ := { wDtoo3Q with dim := trkDooDim }

/-- Reference configuration of the base chain: `Y, iY, Q₁, Q₂, iQ₁, iQ₂`. -/
def mxChC0 : Config GI := fun e =>
  if e = 0 then mxY else if e = 1 then msmul GI.I mxY else if e = 2 then mxChT0 0
  else if e = 3 then mxChT0 1 else if e = 4 then msmul GI.I (mxChT0 0) else msmul GI.I (mxChT0 1)

theorem mxCh_flat0 : FFlat mxChBQ mxChC0 := fflat_of_B (nV := 7) (by decide) (by decide +kernel)

theorem mxY_eq1 : ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen 1 A) (soC 6 mxY)) =
    tr 8 (mmul 8 (ml_so8Gen 0 A) (soC 6 mxY)) := by decide +kernel
theorem mxY_eq2 : ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen 2 A) (soC 6 mxY)) =
    tr 8 (mmul 8 (ml_so8Gen 0 A) (soC 6 mxY)) := by decide +kernel
theorem mxCh_tr1a : ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen 1 A) (soC 2 (mxChT1 0))) =
    tr 8 (mmul 8 (ml_so8Gen 0 A) (soC 2 (mxChT0 0))) := by decide +kernel
theorem mxCh_tr1b : ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen 1 A) (soC 4 (mxChT1 1))) =
    tr 8 (mmul 8 (ml_so8Gen 0 A) (soC 4 (mxChT0 1))) := by decide +kernel
theorem mxCh_tr2a : ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen 2 A) (soC 2 (mxChT1 0))) =
    tr 8 (mmul 8 (ml_so8Gen 0 A) (soC 2 (mxChT0 0))) := by decide +kernel
theorem mxCh_tr2b : ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen 2 A) (soC 4 (mxChT1 1))) =
    tr 8 (mmul 8 (ml_so8Gen 0 A) (soC 4 (mxChT0 1))) := by decide +kernel
theorem mxCh_iso : ∀ x < 2, ∀ a < 4, ∀ b < 4,
    spC 8 (mxChT0 x) a b = 0 ∧ spC 8 (mxChT1 x) a b = 0 := by decide +kernel

/-- The invariant `tr((YJYᵀ)²) = −256`. -/
theorem mxCh_inv0 : wtrace mxChBQ mxChC0 ⟨0, true⟩ [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩] ≠ 0 := by
  decide +kernel

/-- The base edges with the transported leaves (label `l`; `0` is the reference). -/
def mxChTb (e l : Nat) : Mat GI :=
  if l = 0 then mxChC0 e else if e = 2 then mxChT1 0 else if e = 3 then mxChT1 1
  else if e = 4 then msmul GI.I (mxChT1 0) else if e = 5 then msmul GI.I (mxChT1 1)
  else mxChC0 e

/-- `USp`-side dimensions of the base edges. -/
def mxChDs (e : Nat) : Nat := ([6, 6, 2, 4, 2, 4] : List Nat).getD e 0

theorem mxChTb_tr1 : ∀ e < 6, ∀ A < 64,
    tr 8 (mmul 8 (ml_so8Gen 1 A) (soC (mxChDs e) (mxChTb e 1))) =
      tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (mxChDs e) (mxChC0 e))) := by decide +kernel
theorem mxChTb_tr2 : ∀ e < 6, ∀ A < 64,
    tr 8 (mmul 8 (ml_so8Gen 2 A) (soC (mxChDs e) (mxChTb e 1))) =
      tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (mxChDs e) (mxChC0 e))) := by decide +kernel
theorem mxChTb_sp : ∀ e < 6, ∀ a < mxChDs e, ∀ b < mxChDs e,
    spC 8 (mxChTb e 1) a b = spC 8 (mxChC0 e) a b := by decide +kernel

end N2.HU
