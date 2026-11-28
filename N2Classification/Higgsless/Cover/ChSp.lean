import N2Classification.Higgsless.Cover.FbSp
import N2Classification.Higgsless.Cover.ChL0F
import N2Classification.Higgsless.Mixed.HardData

/-!
# Literals of `fb_hSpRest` with exact witnesses (`ch_`)

Minimal patterns and Gaussian-integer witnesses from the `higgsless_exact` pipeline
(`scripts/chains/sp_exact.py`: minimisation, rank caps, iterative rounding with a non-zero
degree-4 invariant), padded to full ranks and placed on `fbSp i` (`scripts/chains/sp_emit.py`):
`LPat` / `LPat4` (`SO(4)` nodes), `G₂` and mixed `SO(7)` special nodes.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- Every flavor-free `D4Uniform` realisation of `fbSp i` has a Higgs witness. -/
def ChSpWit (i : Nat) : Prop :=
  ∀ {fs : List Factor} {c : List SHyper}, (∀ f ∈ fs, f.Adm) → FlavorFree fs c → D4Uniform fs c →
    Realizes (fbSp i) fs c → HasHiggsWitness fs c

/-- Witness for `F030` (`SO(8)[SU(2), USp(4)[SO(4)], USp(6)+(1/2 F)[SO(7)[USp(4)+(1/2 F)[SO(4)]]]]`). -/
def chS030WQ : OSQ := mkQ [true, false, true, false, true, true, true] [8, 6, 7, 4, 1, 1, 4] [(0, 1), (2, 1), (2, 3), (4, 1), (5, 3), (6, 3)]
/-- Ordinary nodes of `chS030WQ`. -/
def chS030WStd (v : Nat) : Bool := ([true, true, true, true, true, true, true] : List Bool).getD v true
/-- Special nodes of `chS030WQ`. -/
def chS030WSN : List SNode := []
/-- Configuration. -/
def chS030WC : Config GI := mkC
  [[[0, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
   [[0, 0, 0, 0, 0, 0], [⟨1, -2⟩, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, ⟨0, 2⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
   [[0, 0, 0, 0], [0, ⟨0, -1⟩, 0, 0], [0, 0, 0, 0], [⟨-2, 4⟩, 0, ⟨-6, 6⟩, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[⟨2, 1⟩, 0, 0, 0, 0, 0]],
   [[0, (-1), 0, 0]],
   [[⟨-4, -2⟩, 0, ⟨-6, -6⟩, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `⟨12, 16⟩`). -/
def chS030W : ExWitness chS030WQ chS030WStd chS030WSN where
  Q := chS030WC
  s := ⟨0, false⟩
  ss := [⟨0, true⟩, ⟨1, false⟩, ⟨1, true⟩]
  flat := exflat_of_B (nV := 7) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

theorem chS030WQ_wf : chS030WQ.WF := mkQ_wf _ _ _ (by decide) (by decide)

def chS030P0 : LPat (fbSp 30) (chS030WQ.take 5) where
  nV := 6
  τ v := ([0, 4, 5, 6, 0, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, true, true] : List Bool).getD v false
  σ e := ([3, 4, 5, 0, 0] : List Nat).getD e 0
  fwd e := ([true, false, true, true, true] : List Bool).getD e true
  ρ v := ([.soV 8, .uspF 3, .soV 7, .uspF 2, .soV 1, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 0, 0] : List Nat).getD v 0
  wf := by
    refine ⟨fun e he => ?_, fun v hv => ?_⟩
    · revert e; decide
    · exact chS030WQ_wf.usp_even v hv
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

def chS030P : LPat4 (fbSp 30) chS030WQ where
  n₀ := 5
  P := chS030P0
  nV := 7
  isF v := ([false, false, false, false, false, false, false] : List Bool).getD v false
  τ4 v := ([0, 0, 0, 0, 0, 0, 7] : List Nat).getD v 0
  σ4 e := ([0, 0, 0, 0, 0, 6] : List Nat).getD e 0
  rep4 v := ([0, 0, 0, 0, 0, 0, 0] : List Nat).getD v 0
  wf := chS030WQ_wf
  n₀_le := by decide
  nV_le := by decide
  e_so := by decide
  e_sp := by decide
  e_sk := by decide
  σ4_inj := by decide
  n_4 := by decide
  n_F := by decide
  n_sd := by decide

theorem chS030_wit : ChSpWit 30 := fun hfs hff hU hR => by
  refine so4_member chS030P chS030W ?_ (by decide) (by decide) hfs hff hU hR
  intro sn hsn; simp [chS030WSN] at hsn

/-- Witness for `F036` (`USp(8)[G2{F/7}, SO(7)[SU(2)+(1/2 F)], SU(4){F/L2}]`). -/
def chS036WQ : OSQ := mkQ [false, true, true, true] [8, 7, 7, 6] [(1, 0), (2, 0), (3, 0)]
/-- Ordinary nodes of `chS036WQ`. -/
def chS036WStd (v : Nat) : Bool := ([true, false, true, true] : List Bool).getD v true
/-- Special nodes of `chS036WQ`. -/
def chS036WSN : List SNode := [⟨[1], 49, ex_g2Gen⟩]
/-- Configuration. -/
def chS036WC : Config GI := mkC
  [[[0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, (-2), 0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]],
   [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, ⟨0, 2⟩, 0, 0, 0, 0, 0, 0]],
   [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, 2⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, ⟨0, -2⟩, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `(-24)`). -/
def chS036W : ExWitness chS036WQ chS036WStd chS036WSN where
  Q := chS036WC
  s := ⟨0, false⟩
  ss := [⟨0, true⟩, ⟨0, false⟩, ⟨0, true⟩]
  flat := exflat_of_B (nV := 4) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def chS036P : LPat (fbSp 36) chS036WQ where
  nV := 4
  τ v := ([0, 1, 2, 4] : List Nat).getD v 0
  virt v := ([false, false, false, false] : List Bool).getD v false
  σ e := ([0, 1, 3] : List Nat).getD e 0
  fwd e := ([false, false, false] : List Bool).getD e true
  ρ v := ([.uspF 4, .g2F, .soV 7, .soV 6] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2] : List Nat).getD v 0
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

theorem chS036_wit : ChSpWit 36 := fun hfs hff hU hR => by
  refine et_member chS036P chS036W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS036WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine et_sng2 _ ?_ ?_ ?_ <;> decide

/-- Witness for `F037` (`USp(8)[G2{F/7}, SO(7)[SU(2){S/F}], SU(4){F/L2}]`). -/
def chS037WQ : OSQ := mkQ [false, true, true, true] [8, 7, 7, 6] [(1, 0), (2, 0), (3, 0)]
/-- Ordinary nodes of `chS037WQ`. -/
def chS037WStd (v : Nat) : Bool := ([true, false, true, true] : List Bool).getD v true
/-- Special nodes of `chS037WQ`. -/
def chS037WSN : List SNode := [⟨[1], 49, ex_g2Gen⟩]
/-- Configuration. -/
def chS037WC : Config GI := mkC
  [[[0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, (-2), 0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]],
   [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, ⟨0, 2⟩, 0, 0, 0, 0, 0, 0]],
   [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, 2⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, ⟨0, -2⟩, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `(-24)`). -/
def chS037W : ExWitness chS037WQ chS037WStd chS037WSN where
  Q := chS037WC
  s := ⟨0, false⟩
  ss := [⟨0, true⟩, ⟨0, false⟩, ⟨0, true⟩]
  flat := exflat_of_B (nV := 4) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def chS037P : LPat (fbSp 37) chS037WQ where
  nV := 4
  τ v := ([0, 1, 2, 4] : List Nat).getD v 0
  virt v := ([false, false, false, false] : List Bool).getD v false
  σ e := ([0, 1, 3] : List Nat).getD e 0
  fwd e := ([false, false, false] : List Bool).getD e true
  ρ v := ([.uspF 4, .g2F, .soV 7, .soV 6] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2] : List Nat).getD v 0
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

theorem chS037_wit : ChSpWit 37 := fun hfs hff hU hR => by
  refine et_member chS037P chS037W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS037WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine et_sng2 _ ?_ ?_ ?_ <;> decide

/-- Witness for `F007` (`SO(7)[SU(2)+(1/2 F), USp(4)+(1/2 F)[SO(4)], USp(4)+(1/2 F)[SO(4)]]`). -/
def chS007WQ : OSQ := mkQ [true, false, false, true, true, true, true] [7, 4, 4, 1, 1, 4, 4] [(0, 1), (0, 2), (3, 1), (4, 2), (5, 1), (6, 2)]
/-- Ordinary nodes of `chS007WQ`. -/
def chS007WStd (v : Nat) : Bool := ([true, true, true, true, true, true, true] : List Bool).getD v true
/-- Special nodes of `chS007WQ`. -/
def chS007WSN : List SNode := []
/-- Configuration. -/
def chS007WC : Config GI := mkC
  [[[0, 0, 0, ⟨0, -2⟩], [0, 0, 1, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 0, 0, ⟨0, 1⟩], [(-1), 0, 2, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 0, ⟨0, -1⟩, 0]],
   [[⟨0, -1⟩, 0, ⟨0, 2⟩, 0]],
   [[0, 0, 0, 2], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 0, 0, (-1)], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `8`). -/
def chS007W : ExWitness chS007WQ chS007WStd chS007WSN where
  Q := chS007WC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩]
  flat := exflat_of_B (nV := 7) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

theorem chS007WQ_wf : chS007WQ.WF := mkQ_wf _ _ _ (by decide) (by decide)

def chS007P0 : LPat (fbSp 7) (chS007WQ.take 4) where
  nV := 5
  τ v := ([0, 2, 4, 0, 0] : List Nat).getD v 0
  virt v := ([false, false, false, true, true] : List Bool).getD v false
  σ e := ([1, 3, 0, 0] : List Nat).getD e 0
  fwd e := ([true, true, true, true] : List Bool).getD e true
  ρ v := ([.soV 7, .uspF 2, .uspF 2, .soV 1, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 0, 0] : List Nat).getD v 0
  wf := by
    refine ⟨fun e he => ?_, fun v hv => ?_⟩
    · revert e; decide
    · exact chS007WQ_wf.usp_even v hv
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

def chS007P : LPat4 (fbSp 7) chS007WQ where
  n₀ := 4
  P := chS007P0
  nV := 7
  isF v := ([false, false, false, false, false, false, false] : List Bool).getD v false
  τ4 v := ([0, 0, 0, 0, 0, 3, 5] : List Nat).getD v 0
  σ4 e := ([0, 0, 0, 0, 2, 4] : List Nat).getD e 0
  rep4 v := ([0, 0, 0, 0, 0, 0, 0] : List Nat).getD v 0
  wf := chS007WQ_wf
  n₀_le := by decide
  nV_le := by decide
  e_so := by decide
  e_sp := by decide
  e_sk := by decide
  σ4_inj := by decide
  n_4 := by decide
  n_F := by decide
  n_sd := by decide

theorem chS007_wit : ChSpWit 7 := fun hfs hff hU hR => by
  refine so4_member chS007P chS007W ?_ (by decide) (by decide) hfs hff hU hR
  intro sn hsn; simp [chS007WSN] at hsn

/-- Witness for `F010` (`SO(7)[SU(2){S/F}, USp(4)+(1/2 F)[SO(4)], USp(4)+(1/2 F)[SO(4)]]`). -/
def chS010WQ : OSQ := mkQ [true, false, false, true, true, true, true] [7, 4, 4, 1, 1, 4, 4] [(0, 1), (0, 2), (3, 1), (4, 2), (5, 1), (6, 2)]
/-- Ordinary nodes of `chS010WQ`. -/
def chS010WStd (v : Nat) : Bool := ([true, true, true, true, true, true, true] : List Bool).getD v true
/-- Special nodes of `chS010WQ`. -/
def chS010WSN : List SNode := []
/-- Configuration. -/
def chS010WC : Config GI := mkC
  [[[0, 0, 0, ⟨0, -2⟩], [0, 0, 1, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 0, 0, ⟨0, 1⟩], [(-1), 0, 2, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 0, ⟨0, -1⟩, 0]],
   [[⟨0, -1⟩, 0, ⟨0, 2⟩, 0]],
   [[0, 0, 0, 2], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 0, 0, (-1)], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `8`). -/
def chS010W : ExWitness chS010WQ chS010WStd chS010WSN where
  Q := chS010WC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩]
  flat := exflat_of_B (nV := 7) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

theorem chS010WQ_wf : chS010WQ.WF := mkQ_wf _ _ _ (by decide) (by decide)

def chS010P0 : LPat (fbSp 10) (chS010WQ.take 4) where
  nV := 5
  τ v := ([0, 2, 4, 0, 0] : List Nat).getD v 0
  virt v := ([false, false, false, true, true] : List Bool).getD v false
  σ e := ([1, 3, 0, 0] : List Nat).getD e 0
  fwd e := ([true, true, true, true] : List Bool).getD e true
  ρ v := ([.soV 7, .uspF 2, .uspF 2, .soV 1, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 0, 0] : List Nat).getD v 0
  wf := by
    refine ⟨fun e he => ?_, fun v hv => ?_⟩
    · revert e; decide
    · exact chS010WQ_wf.usp_even v hv
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

def chS010P : LPat4 (fbSp 10) chS010WQ where
  n₀ := 4
  P := chS010P0
  nV := 7
  isF v := ([false, false, false, false, false, false, false] : List Bool).getD v false
  τ4 v := ([0, 0, 0, 0, 0, 3, 5] : List Nat).getD v 0
  σ4 e := ([0, 0, 0, 0, 2, 4] : List Nat).getD e 0
  rep4 v := ([0, 0, 0, 0, 0, 0, 0] : List Nat).getD v 0
  wf := chS010WQ_wf
  n₀_le := by decide
  nV_le := by decide
  e_so := by decide
  e_sp := by decide
  e_sk := by decide
  σ4_inj := by decide
  n_4 := by decide
  n_F := by decide
  n_sd := by decide

theorem chS010_wit : ChSpWit 10 := fun hfs hff hU hR => by
  refine so4_member chS010P chS010W ?_ (by decide) (by decide) hfs hff hU hR
  intro sn hsn; simp [chS010WSN] at hsn

/-- Witness for `F013` (`SO(7)[SU(2)+(1/2 F), USp(4)+(1/2 F)[SO(4)], USp(4)+(1/2 F)[SU(2){L2/F}[SU(2){F/adj}]]]`). -/
def chS013WQ : OSQ := mkQ [true, false, true, false, false, true, true, true] [7, 4, 5, 4, 2, 1, 1, 4] [(0, 1), (0, 3), (2, 4), (5, 1), (6, 3), (7, 1)]
/-- Ordinary nodes of `chS013WQ`. -/
def chS013WStd (v : Nat) : Bool := ([true, true, false, false, true, true, true, true] : List Bool).getD v true
/-- Special nodes of `chS013WQ`. -/
def chS013WSN : List SNode := [⟨[2, 3], 25, ex_spin5Gen⟩]
/-- Configuration. -/
def chS013WC : Config GI := mkC
  [[[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 2], [0, 0, ⟨-3, -3⟩, 0]],
   [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, ⟨0, 1⟩, 0], [0, 0, ⟨6, -6⟩, ⟨-6, 6⟩]],
   [[0, (-6)], [0, ⟨0, -6⟩], [⟨0, 6⟩, 0], [6, 0], [0, 0]],
   [[0, 0, 0, ⟨0, -2⟩]],
   [[0, 0, 1, 0]],
   [[0, 0, ⟨3, -3⟩, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `⟨0, -144⟩`). -/
def chS013W : ExWitness chS013WQ chS013WStd chS013WSN where
  Q := chS013WC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩]
  flat := exflat_of_B (nV := 8) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

theorem chS013WQ_wf : chS013WQ.WF := mkQ_wf _ _ _ (by decide) (by decide)

def chS013P0 : LPat (fbSp 13) (chS013WQ.take 5) where
  nV := 7
  τ v := ([0, 2, 4, 4, 5, 0, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, true, true] : List Bool).getD v false
  σ e := ([1, 3, 4, 0, 0] : List Nat).getD e 0
  fwd e := ([true, true, true, true, true] : List Bool).getD e true
  ρ v := ([.soV 7, .uspF 2, .soV 5, .uspF 2, .uspF 1, .soV 1, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 2, 1, 2, 0, 0] : List Nat).getD v 0
  wf := by
    refine ⟨fun e he => ?_, fun v hv => ?_⟩
    · revert e; decide
    · exact chS013WQ_wf.usp_even v hv
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

def chS013P : LPat4 (fbSp 13) chS013WQ where
  n₀ := 5
  P := chS013P0
  nV := 8
  isF v := ([false, false, false, false, false, false, false, false] : List Bool).getD v false
  τ4 v := ([0, 0, 0, 0, 0, 0, 0, 3] : List Nat).getD v 0
  σ4 e := ([0, 0, 0, 0, 0, 2] : List Nat).getD e 0
  rep4 v := ([0, 0, 0, 0, 0, 0, 0, 0] : List Nat).getD v 0
  wf := chS013WQ_wf
  n₀_le := by decide
  nV_le := by decide
  e_so := by decide
  e_sp := by decide
  e_sk := by decide
  σ4_inj := by decide
  n_4 := by decide
  n_F := by decide
  n_sd := by decide

theorem chS013_wit : ChSpWit 13 := fun hfs hff hU hR => by
  refine so4_member chS013P chS013W ?_ (by decide) (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS013WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine so4_sn5 _ ?_ ?_ ?_ ?_ ?_ <;> decide


/-- Witness for `F019` (`SO(7)[SU(2){S/F}, USp(4)+(1/2 F)[SO(4)], USp(4)+(1/2 F)[SU(2){L2/F}[SU(2){F/adj}]]]`). -/
def chS019WQ : OSQ := mkQ [true, false, true, false, false, true, true, true] [7, 4, 5, 4, 2, 1, 1, 4] [(0, 1), (0, 3), (2, 4), (5, 1), (6, 3), (7, 1)]
/-- Ordinary nodes of `chS019WQ`. -/
def chS019WStd (v : Nat) : Bool := ([true, true, false, false, true, true, true, true] : List Bool).getD v true
/-- Special nodes of `chS019WQ`. -/
def chS019WSN : List SNode := [⟨[2, 3], 25, ex_spin5Gen⟩]
/-- Configuration. -/
def chS019WC : Config GI := mkC
  [[[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 2], [0, 0, ⟨-3, -3⟩, 0]],
   [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, ⟨0, 1⟩, 0], [0, 0, ⟨6, -6⟩, ⟨-6, 6⟩]],
   [[0, (-6)], [0, ⟨0, -6⟩], [⟨0, 6⟩, 0], [6, 0], [0, 0]],
   [[0, 0, 0, ⟨0, -2⟩]],
   [[0, 0, 1, 0]],
   [[0, 0, ⟨3, -3⟩, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `⟨0, -144⟩`). -/
def chS019W : ExWitness chS019WQ chS019WStd chS019WSN where
  Q := chS019WC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩]
  flat := exflat_of_B (nV := 8) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

theorem chS019WQ_wf : chS019WQ.WF := mkQ_wf _ _ _ (by decide) (by decide)

def chS019P0 : LPat (fbSp 19) (chS019WQ.take 5) where
  nV := 7
  τ v := ([0, 2, 4, 4, 5, 0, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, true, true] : List Bool).getD v false
  σ e := ([1, 3, 4, 0, 0] : List Nat).getD e 0
  fwd e := ([true, true, true, true, true] : List Bool).getD e true
  ρ v := ([.soV 7, .uspF 2, .soV 5, .uspF 2, .uspF 1, .soV 1, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 2, 1, 2, 0, 0] : List Nat).getD v 0
  wf := by
    refine ⟨fun e he => ?_, fun v hv => ?_⟩
    · revert e; decide
    · exact chS019WQ_wf.usp_even v hv
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

def chS019P : LPat4 (fbSp 19) chS019WQ where
  n₀ := 5
  P := chS019P0
  nV := 8
  isF v := ([false, false, false, false, false, false, false, false] : List Bool).getD v false
  τ4 v := ([0, 0, 0, 0, 0, 0, 0, 3] : List Nat).getD v 0
  σ4 e := ([0, 0, 0, 0, 0, 2] : List Nat).getD e 0
  rep4 v := ([0, 0, 0, 0, 0, 0, 0, 0] : List Nat).getD v 0
  wf := chS019WQ_wf
  n₀_le := by decide
  nV_le := by decide
  e_so := by decide
  e_sp := by decide
  e_sk := by decide
  σ4_inj := by decide
  n_4 := by decide
  n_F := by decide
  n_sd := by decide

theorem chS019_wit : ChSpWit 19 := fun hfs hff hU hR => by
  refine so4_member chS019P chS019W ?_ (by decide) (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS019WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine so4_sn5 _ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Witness for `F023` (`SO(7)[SU(2){S/F}, USp(4)[USp(4){F/L2}[SO(4)]], USp(4){S/F}[SO(4)]]`). -/
def chS023WQ : OSQ := mkQ [true, true, false, false, true, false] [7, 8, 2, 4, 5, 4] [(1, 2), (0, 3), (4, 3), (1, 5)]
/-- Ordinary nodes of `chS023WQ`. -/
def chS023WStd (v : Nat) : Bool := ([false, false, true, true, true, true] : List Bool).getD v true
/-- Special nodes of `chS023WQ`. -/
def chS023WSN : List SNode := [⟨[0, 1], 49, ex_spin7mGen⟩]
/-- Configuration. -/
def chS023WC : Config GI := mkC
  [[[0, 0], [0, 2], [0, ⟨0, -2⟩], [0, 0], [0, 0], [1, 0], [⟨0, 1⟩, 0], [0, 0]],
   [[0, 0, 0, 0], [0, 0, 0, 0], [⟨0, -1⟩, 0, 0, 0], [0, (-2), 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, ⟨0, -2⟩, 0, 0]],
   [[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 0, ⟨0, 1⟩, 0], [0, 1, 0, 0], [0, 0, (-1), 0], [0, ⟨0, 1⟩, 0, 0], [0, 0, 0, ⟨0, 1⟩], [(-1), 0, 0, 0], [0, 0, 0, (-1)], [⟨0, 1⟩, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `8`). -/
def chS023W : ExWitness chS023WQ chS023WStd chS023WSN where
  Q := chS023WC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨3, true⟩, ⟨3, false⟩]
  flat := exflat_of_B (nV := 6) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def chS023P : LPat (fbSp 23) chS023WQ where
  nV := 6
  τ v := ([0, 0, 1, 2, 3, 5] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false] : List Bool).getD v false
  σ e := ([0, 1, 2, 4] : List Nat).getD e 0
  fwd e := ([true, true, false, true] : List Bool).getD e true
  ρ v := ([.soV 7, .so7S, .uspF 1, .uspF 2, .soV 5, .uspF 2] : List Role).getD v .g2F
  rep v := ([1, 0, 0, 1, 2, 3] : List Nat).getD v 0
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

theorem chS023_wit : ChSpWit 23 := fun hfs hff hU hR => by
  refine et_member chS023P chS023W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS023WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Witness for `F028` (`SO(7)[SU(2){S/F}, USp(4)[USp(4){F/L2}[SU(2){L2/F}[SU(2){F/adj}]]], USp(4){S/F}[SO(4)]]`). -/
def chS028WQ : OSQ := mkQ [true, true, false, false, true, false] [7, 8, 2, 4, 5, 4] [(1, 2), (0, 3), (4, 3), (1, 5)]
/-- Ordinary nodes of `chS028WQ`. -/
def chS028WStd (v : Nat) : Bool := ([false, false, true, true, true, true] : List Bool).getD v true
/-- Special nodes of `chS028WQ`. -/
def chS028WSN : List SNode := [⟨[0, 1], 49, ex_spin7mGen⟩]
/-- Configuration. -/
def chS028WC : Config GI := mkC
  [[[0, 0], [0, 2], [0, ⟨0, -2⟩], [0, 0], [0, 0], [1, 0], [⟨0, 1⟩, 0], [0, 0]],
   [[0, 0, 0, 0], [0, 0, 0, 0], [⟨0, -1⟩, 0, 0, 0], [0, (-2), 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, ⟨0, -2⟩, 0, 0]],
   [[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 0, ⟨0, 1⟩, 0], [0, 1, 0, 0], [0, 0, (-1), 0], [0, ⟨0, 1⟩, 0, 0], [0, 0, 0, ⟨0, 1⟩], [(-1), 0, 0, 0], [0, 0, 0, (-1)], [⟨0, 1⟩, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `8`). -/
def chS028W : ExWitness chS028WQ chS028WStd chS028WSN where
  Q := chS028WC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨3, true⟩, ⟨3, false⟩]
  flat := exflat_of_B (nV := 6) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def chS028P : LPat (fbSp 28) chS028WQ where
  nV := 6
  τ v := ([0, 0, 1, 2, 3, 6] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false] : List Bool).getD v false
  σ e := ([0, 1, 2, 5] : List Nat).getD e 0
  fwd e := ([true, true, false, true] : List Bool).getD e true
  ρ v := ([.soV 7, .so7S, .uspF 1, .uspF 2, .soV 5, .uspF 2] : List Role).getD v .g2F
  rep v := ([1, 0, 0, 1, 2, 3] : List Nat).getD v 0
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

theorem chS028_wit : ChSpWit 28 := fun hfs hff hU hR => by
  refine et_member chS028P chS028W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS028WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Witness for `F003` (`USp(4)[G2{F/7}[USp(4){7/F}[USp(4){F/L2}[SO(4)]]], USp(4){F/L2}[SO(4)]]`). -/
def chS003WQ : OSQ := mkQ [false, true, false, true, true] [4, 7, 4, 5, 5] [(1, 0), (1, 2), (3, 2), (4, 0)]
/-- Ordinary nodes of `chS003WQ`. -/
def chS003WStd (v : Nat) : Bool := ([true, false, true, true, true] : List Bool).getD v true
/-- Special nodes of `chS003WQ`. -/
def chS003WSN : List SNode := [⟨[1], 49, ex_g2Gen⟩]
/-- Configuration. -/
def chS003WC : Config GI := mkC
  [[[0, 0, 2, 0], [⟨0, 2⟩, 0, 0, 0], [(-2), 0, 0, 0], [0, ⟨-3, -1⟩, 0, 0], [0, ⟨1, -3⟩, 0, 0], [0, 0, 0, ⟨-3, -1⟩], [0, 0, 0, ⟨1, -3⟩]],
   [[0, 1, 0, 0], [0, ⟨0, 1⟩, 0, 0], [0, 0, 1, 0], [0, 0, 0, ⟨0, -1⟩], [1, 0, 0, 0], [⟨0, -1⟩, 0, 0, 0], [0, 0, 0, (-1)]],
   [[0, 0, 0, 0], [0, 0, ⟨0, 1⟩, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 0, ⟨0, 2⟩, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `⟨-12, 36⟩`). -/
def chS003W : ExWitness chS003WQ chS003WStd chS003WSN where
  Q := chS003WC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 5) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def chS003P : LPat (fbSp 3) chS003WQ where
  nV := 5
  τ v := ([0, 1, 2, 3, 5] : List Nat).getD v 0
  virt v := ([false, false, false, false, false] : List Bool).getD v false
  σ e := ([0, 1, 2, 4] : List Nat).getD e 0
  fwd e := ([false, true, false, false] : List Bool).getD e true
  ρ v := ([.uspF 2, .g2F, .uspF 2, .soV 5, .soV 5] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3] : List Nat).getD v 0
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

theorem chS003_wit : ChSpWit 3 := fun hfs hff hU hR => by
  refine et_member chS003P chS003W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS003WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine et_sng2 _ ?_ ?_ ?_ <;> decide

/-- Witness for `F005` (`USp(4)[G2{F/7}[USp(4){7/F}[USp(4){F/L2}[SO(4)]]], USp(4){F/L2}[SU(2){L2/F}[SU(2){F/adj}]]]`). -/
def chS005WQ : OSQ := mkQ [false, true, false, true, true] [4, 7, 4, 5, 5] [(1, 0), (1, 2), (3, 2), (4, 0)]
/-- Ordinary nodes of `chS005WQ`. -/
def chS005WStd (v : Nat) : Bool := ([true, false, true, true, true] : List Bool).getD v true
/-- Special nodes of `chS005WQ`. -/
def chS005WSN : List SNode := [⟨[1], 49, ex_g2Gen⟩]
/-- Configuration. -/
def chS005WC : Config GI := mkC
  [[[0, 0, 2, 0], [⟨0, 2⟩, 0, 0, 0], [(-2), 0, 0, 0], [0, ⟨-3, -1⟩, 0, 0], [0, ⟨1, -3⟩, 0, 0], [0, 0, 0, ⟨-3, -1⟩], [0, 0, 0, ⟨1, -3⟩]],
   [[0, 1, 0, 0], [0, ⟨0, 1⟩, 0, 0], [0, 0, 1, 0], [0, 0, 0, ⟨0, -1⟩], [1, 0, 0, 0], [⟨0, -1⟩, 0, 0, 0], [0, 0, 0, (-1)]],
   [[0, 0, 0, 0], [0, 0, ⟨0, 1⟩, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 0, ⟨0, 2⟩, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `⟨-12, 36⟩`). -/
def chS005W : ExWitness chS005WQ chS005WStd chS005WSN where
  Q := chS005WC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 5) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def chS005P : LPat (fbSp 5) chS005WQ where
  nV := 5
  τ v := ([0, 1, 2, 3, 5] : List Nat).getD v 0
  virt v := ([false, false, false, false, false] : List Bool).getD v false
  σ e := ([0, 1, 2, 4] : List Nat).getD e 0
  fwd e := ([false, true, false, false] : List Bool).getD e true
  ρ v := ([.uspF 2, .g2F, .uspF 2, .soV 5, .soV 5] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3] : List Nat).getD v 0
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

theorem chS005_wit : ChSpWit 5 := fun hfs hff hU hR => by
  refine et_member chS005P chS005W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS005WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine et_sng2 _ ?_ ?_ ?_ <;> decide

/-- Witness for `F006` (`USp(4)[G2{F/7}[USp(4){7/F}[USp(4){F/L2}[SU(2){L2/F}[SU(2){F/adj}]]]], USp(4){F/L2}[SU(2){L2/F}[SU(2){F/adj}]]]`). -/
def chS006WQ : OSQ := mkQ [false, true, false, true, true] [4, 7, 4, 5, 5] [(1, 0), (1, 2), (3, 2), (4, 0)]
/-- Ordinary nodes of `chS006WQ`. -/
def chS006WStd (v : Nat) : Bool := ([true, false, true, true, true] : List Bool).getD v true
/-- Special nodes of `chS006WQ`. -/
def chS006WSN : List SNode := [⟨[1], 49, ex_g2Gen⟩]
/-- Configuration. -/
def chS006WC : Config GI := mkC
  [[[0, 0, 2, 0], [⟨0, 2⟩, 0, 0, 0], [(-2), 0, 0, 0], [0, ⟨-3, -1⟩, 0, 0], [0, ⟨1, -3⟩, 0, 0], [0, 0, 0, ⟨-3, -1⟩], [0, 0, 0, ⟨1, -3⟩]],
   [[0, 1, 0, 0], [0, ⟨0, 1⟩, 0, 0], [0, 0, 1, 0], [0, 0, 0, ⟨0, -1⟩], [1, 0, 0, 0], [⟨0, -1⟩, 0, 0, 0], [0, 0, 0, (-1)]],
   [[0, 0, 0, 0], [0, 0, ⟨0, 1⟩, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 0, ⟨0, 2⟩, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `⟨-12, 36⟩`). -/
def chS006W : ExWitness chS006WQ chS006WStd chS006WSN where
  Q := chS006WC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 5) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def chS006P : LPat (fbSp 6) chS006WQ where
  nV := 5
  τ v := ([0, 1, 2, 3, 6] : List Nat).getD v 0
  virt v := ([false, false, false, false, false] : List Bool).getD v false
  σ e := ([0, 1, 2, 5] : List Nat).getD e 0
  fwd e := ([false, true, false, false] : List Bool).getD e true
  ρ v := ([.uspF 2, .g2F, .uspF 2, .soV 5, .soV 5] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3] : List Nat).getD v 0
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

theorem chS006_wit : ChSpWit 6 := fun hfs hff hU hR => by
  refine et_member chS006P chS006W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS006WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine et_sng2 _ ?_ ?_ ?_ <;> decide


/-! ## `T1` rows through catalogue end witnesses

`F031 = trunk trkE4 #39 0` contains `tkX #39` (`TkEnd tkE39`); `F032 = trunk trkE4 #20 0` is the
base of `th3_PE4_20` (`Mixed/HardData.lean`, the `b11hand` absorber with the `trkE4` source), here
with uniform `SO(8)`. -/

def chM31 : FbEmb (tkX tkU39) (fbSp 31) where
  ι i := ([4, 4, 5, 6, 7] : List Nat).getD i 0 |> fun x => if i = 0 then 0 else x
  κ k := ([3, 4, 5, 6] : List Nat).getD k 0
  fl _ := false
  nlt := by decide
  kind := by decide
  res := by decide
  ιinj := by decide
  elt := by decide
  edge := by decide
  κinj := by decide

theorem chS031_wit : ChSpWit 31 := fun hfs hff _ hR => tkE39.fbWitness chM31 hfs hff hR

def chM32 : FbEmb (trunk trkE4 th3_U20 0) (fbSp 32) where
  ι i := i
  κ k := k
  fl _ := false
  nlt := by decide
  kind := by decide
  res := by decide
  ιinj := by decide
  elt := by decide
  edge := by decide
  κinj := by decide

theorem chS032_wit : ChSpWit 32 := fun hfs hff hU hR => by
  refine et_member (th3_PE4_20.fbmap chM32) th3_W1 (fun sn h => th3_PE4_20.fbmap_snOK chM32 ?_)
    (by decide) hfs hff hU hR
  simp only [th3_SN, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

end N2.HU
