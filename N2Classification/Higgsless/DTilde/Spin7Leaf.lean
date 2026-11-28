import N2Classification.Higgsless.Mixed.Insert
import N2Classification.Higgsless.Witness.ParamChains

/-!
# Leaf-type mixed `SO(7)` ends of the `D̃` chain: `7 → 8_s` transports (`dtl_`)

At an `SO`-type end of the `D̃` chain witnesses (`wDtoo3`, `wDtuo2`, hence `pm_Dtoo`, `pm_Dtuo`)
the two leaf blocks are isotropic `USp(2)` blocks (`QᵀQ = 0`, rank 2): their `so(4) ⊂ so(7)`
moments are minimal nilpotents.  `Spin(7) ⊂ SO(8)` through `8_s` is the triality image of the
standard `SO(7)` and the minimal orbit of `so(8)` is triality invariant, so each such block has a
**transport** `Q'` (`8 × 2`) with the same `spin(7)` pairing through the spinor as `Q` (padded into
the `7`) through the vector, and the same `USp(2)` moment:

  `tr(ρ_S(T_A) · Q'JQ'ᵀ) = tr(ρ_V(T_A) · QJQᵀ)` for all `A`, `Q'ᵀQ' = QᵀQ (= 0)`

(`dtl_tr_*`, after scaling by 2; `ρ_V = ex_vecGen 7`, `ρ_S = ex_spin7S`, the content's tables).
The four leaf blocks of `wDtoo3` are `dtl_lA … dtl_lD`.

`dtl_wDtoo3S`: `wDtoo3` with its `SO` end `0` a **mixed `SO(7)`** (the path edge through the `7`,
both leaves through the `8_s`): an `ExWitness` with the special node `⟨[0, 7], 49,
ex_spin7mGen⟩` (copy `0` = the `7`, copy `7` = the `8`).  `dtl_pmDtooS k`: the same for every
path length `3 + 2k` (`ExWitness.mx_insert`).  Scripts: `scripts/higgsless_dtilde/spin7tr.py`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-! ## The leaf blocks (×2) and their transports -/

/-- A `d × 2` block from a list of rows. -/
def dtl_blk (rows : List (List GI)) : Mat GI := fun r s => (rows.getD r []).getD s 0

def dtl_lA : Mat GI := dtl_blk [[⟨0, 2⟩, 0], [-2, 0], [0, ⟨0, 2⟩], [0, -2]]
def dtl_lB : Mat GI := dtl_blk [[⟨0, 2⟩, 0], [2, 0], [0, ⟨0, 2⟩], [0, 2]]
def dtl_lC : Mat GI := dtl_blk [[2, 0], [⟨0, 2⟩, 0], [0, 2], [0, ⟨0, 2⟩]]
def dtl_lD : Mat GI := dtl_blk [[2, 0], [⟨0, -2⟩, 0], [0, 2], [0, ⟨0, -2⟩]]

def dtl_sA : Mat GI := dtl_blk [[2, 0], [0, ⟨0, -1⟩], [0, 1], [⟨0, 2⟩, 0], [-2, 0], [0, ⟨0, -1⟩], [0, 1], [⟨0, 2⟩, 0]]
def dtl_sB : Mat GI := dtl_blk [[2, 0], [0, ⟨0, 1⟩], [0, 1], [⟨0, -2⟩, 0], [-2, 0], [0, ⟨0, 1⟩], [0, 1], [⟨0, -2⟩, 0]]
def dtl_sC : Mat GI := dtl_blk [[2, 0], [0, ⟨0, 1⟩], [0, -1], [⟨0, 2⟩, 0], [-2, 0], [0, ⟨0, 1⟩], [0, -1], [⟨0, 2⟩, 0]]
def dtl_sD : Mat GI := dtl_blk [[2, 0], [0, ⟨0, -1⟩], [0, -1], [⟨0, -2⟩, 0], [-2, 0], [0, ⟨0, -1⟩], [0, -1], [⟨0, -2⟩, 0]]

/-- The transport identities. -/
def dtl_Tr (Q Q' : Mat GI) : Prop :=
  (∀ A < 49, tr 8 (mmul 8 (ex_spin7S A) (soC 2 Q')) = tr 7 (mmul 7 (ex_vecGen 7 A) (soC 2 Q))) ∧
  ∀ a < 2, ∀ b < 2, spC 8 Q' a b = spC 7 Q a b

instance (Q Q' : Mat GI) : Decidable (dtl_Tr Q Q') := by unfold dtl_Tr; infer_instance

theorem dtl_tr_A : dtl_Tr dtl_lA dtl_sA := by decide +kernel
theorem dtl_tr_B : dtl_Tr dtl_lB dtl_sB := by decide +kernel
theorem dtl_tr_C : dtl_Tr dtl_lC dtl_sC := by decide +kernel
theorem dtl_tr_D : dtl_Tr dtl_lD dtl_sD := by decide +kernel

/-! ## `wDtoo3` with a mixed `SO(7)` end -/

/-- Nodes: `0` the `7`-copy (path edge), `1` `USp(4)`, `2` `SO(4)` (other end), `3, 4` the
`USp(2)` leaves of the mixed end, `5, 6` the leaves of node `2`, `7` the `8`-copy. -/
def dtl_DtooSQ : OSQ :=
  mkQ [true, false, true, false, false, false, false, true] [7, 4, 4, 2, 2, 2, 2, 8]
    [(0, 1), (2, 1), (7, 3), (7, 4), (2, 5), (2, 6)]

theorem dtl_DtooSQ_wf : dtl_DtooSQ.WF := mkQ_wf _ _ _ (by decide) (by decide)

def dtl_DtooSStd (v : Nat) : Bool := !(v == 0 || v == 7)

def dtl_DtooSSN : List SNode := [⟨[0, 7], 49, ex_spin7mGen⟩]

/-- `2 · wDtoo3C`, the path block padded into the `7`, the leaves transported into the `8`. -/
def dtl_DtooSC : Config GI := mkC
  [[[4, 0, 0, 0], [0, 0, 0, 2], [0, 2, 0, 0], [0, 0, 4, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[⟨0, 4⟩, 0, 0, 0], [0, 0, 0, ⟨0, 2⟩], [0, ⟨0, 2⟩, 0, 0], [0, 0, ⟨0, 4⟩, 0]],
   [[2, 0], [0, ⟨0, -1⟩], [0, 1], [⟨0, 2⟩, 0], [-2, 0], [0, ⟨0, -1⟩], [0, 1], [⟨0, 2⟩, 0]],
   [[2, 0], [0, ⟨0, 1⟩], [0, 1], [⟨0, -2⟩, 0], [-2, 0], [0, ⟨0, 1⟩], [0, 1], [⟨0, -2⟩, 0]],
   [[2, 0], [⟨0, 2⟩, 0], [0, 2], [0, ⟨0, 2⟩]],
   [[2, 0], [⟨0, -2⟩, 0], [0, 2], [0, ⟨0, -2⟩]]]

/-- **`D̃` chain (path 3) with a mixed `SO(7)` end** (`7` on the path, `8_s` on both leaves). -/
def dtl_wDtoo3S : ExWitness dtl_DtooSQ dtl_DtooSStd dtl_DtooSSN where
  Q := dtl_DtooSC
  s := ⟨1, true⟩
  ss := [⟨1, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 8) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

/-- **Every path length `3 + 2k`** (trunk insertion on the edge `2 – 1`). -/
def dtl_pmDtooS (k : Nat) (hk : 1 ≤ k) :
    ExWitness (insQ dtl_DtooSQ 1 8 k) (mx_insStd dtl_DtooSStd 8) dtl_DtooSSN :=
  dtl_wDtoo3S.mx_insert dtl_DtooSQ_wf 1 8 k (by decide) (by decide) hk (Or.inr (by decide))
    (by decide)

end N2.HU
