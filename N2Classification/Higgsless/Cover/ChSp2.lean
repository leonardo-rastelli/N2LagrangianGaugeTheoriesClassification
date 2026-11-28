import N2Classification.Higgsless.Cover.ChSp

/-!
# More literals of `fb_hSpRest` with exact witnesses (`ch_`)

`SO(7)` trees (`M = 5`), second pass of `scripts/chains/sp_exact.py` (`SEEDOFF = 50`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- Witness for `F008` (`SO(7)[SU(2)+(1/2 F), USp(4)+(1/2 F)[SO(4)], USp(4){S/F}[SO(4)]]`). -/
def chS008WQ : OSQ := mkQ [true, true, false, false, true, true] [7, 8, 4, 4, 1, 4] [(0, 2), (1, 3), (4, 2), (5, 2)]
/-- Ordinary nodes of `chS008WQ`. -/
def chS008WStd (v : Nat) : Bool := ([false, false, true, true, true, true] : List Bool).getD v true
/-- Special nodes of `chS008WQ`. -/
def chS008WSN : List SNode := [⟨[0, 1], 49, ex_spin7mGen⟩]
/-- Configuration. -/
def chS008WC : Config GI := mkC
  [[[0, 0, 0, 0], [0, 0, 0, ⟨1, -1⟩], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, ⟨0, 2⟩, 0]],
   [[0, (-1), 0, 0], [0, 0, ⟨0, 1⟩, ⟨-1, 1⟩], [⟨1, -1⟩, 0, 0, 0], [0, 0, (-1), 0], [0, 0, ⟨0, 1⟩, 0], [⟨-1, -1⟩, 0, 0, 0], [0, 0, (-1), ⟨-1, -1⟩], [0, ⟨0, 1⟩, 0, 0]],
   [[0, 0, 0, ⟨-1, -1⟩]],
   [[0, 0, 2, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `⟨0, -16⟩`). -/
def chS008W : ExWitness chS008WQ chS008WStd chS008WSN where
  Q := chS008WC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩]
  flat := exflat_of_B (nV := 6) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

theorem chS008WQ_wf : chS008WQ.WF := mkQ_wf _ _ _ (by decide) (by decide)

def chS008P0 : LPat (fbSp 8) (chS008WQ.take 3) where
  nV := 5
  τ v := ([0, 0, 2, 4, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, true] : List Bool).getD v false
  σ e := ([1, 3, 0] : List Nat).getD e 0
  fwd e := ([true, true, true] : List Bool).getD e true
  ρ v := ([.soV 7, .so7S, .uspF 2, .uspF 2, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 1, 0, 1, 0] : List Nat).getD v 0
  wf := by
    refine ⟨fun e he => ?_, fun v hv => ?_⟩
    · revert e; decide
    · exact chS008WQ_wf.usp_even v hv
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

def chS008P : LPat4 (fbSp 8) chS008WQ where
  n₀ := 3
  P := chS008P0
  nV := 6
  isF v := ([false, false, false, false, false, false] : List Bool).getD v false
  τ4 v := ([0, 0, 0, 0, 0, 3] : List Nat).getD v 0
  σ4 e := ([0, 0, 0, 2] : List Nat).getD e 0
  rep4 v := ([0, 0, 0, 0, 0, 0] : List Nat).getD v 0
  wf := chS008WQ_wf
  n₀_le := by decide
  nV_le := by decide
  e_so := by decide
  e_sp := by decide
  e_sk := by decide
  σ4_inj := by decide
  n_4 := by decide
  n_F := by decide
  n_sd := by decide

theorem chS008_wit : ChSpWit 8 := fun hfs hff hU hR => by
  refine so4_member chS008P chS008W ?_ (by decide) (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS008WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine chl_so4_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Witness for `F009` (`SO(7)[SU(2)+(1/2 F), USp(4){S/F}[SO(4)], USp(4){S/F}[SO(4)]]`). -/
def chS009WQ : OSQ := mkQ [true, false, false] [8, 4, 4] [(0, 1), (0, 2)]
/-- Ordinary nodes of `chS009WQ`. -/
def chS009WStd (v : Nat) : Bool := ([false, true, true] : List Bool).getD v true
/-- Special nodes of `chS009WQ`. -/
def chS009WSN : List SNode := [⟨[0], 49, ex_spin7sGen⟩]
/-- Configuration. -/
def chS009WC : Config GI := mkC
  [[[0, 0, ⟨2, -2⟩, 0], [0, 0, ⟨2, 2⟩, 0], [0, ⟨-2, -2⟩, 0, 0], [0, ⟨2, -2⟩, 0, 0], [1, 0, 0, 0], [⟨0, 1⟩, 0, 0, 0], [0, 0, 0, ⟨0, 1⟩], [0, 0, 0, 1]],
   [[0, 0, ⟨-1, -1⟩, 0], [0, 0, 0, 2], [0, ⟨-2, 2⟩, 0, 0], [⟨0, -1⟩, 0, 0, 0], [0, ⟨2, 2⟩, 0, 0], [1, 0, 0, 0], [0, 0, ⟨-1, 1⟩, 0], [0, 0, 0, ⟨0, -2⟩]]]
/-- Higgs-branch witness (invariant value `⟨0, -64⟩`). -/
def chS009W : ExWitness chS009WQ chS009WStd chS009WSN where
  Q := chS009WC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 3) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def chS009P : LPat (fbSp 9) chS009WQ where
  nV := 3
  τ v := ([0, 2, 4] : List Nat).getD v 0
  virt v := ([false, false, false] : List Bool).getD v false
  σ e := ([1, 3] : List Nat).getD e 0
  fwd e := ([true, true] : List Bool).getD e true
  ρ v := ([.so7S, .uspF 2, .uspF 2] : List Role).getD v .g2F
  rep v := ([0, 0, 1] : List Nat).getD v 0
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

theorem chS009_wit : ChSpWit 9 := fun hfs hff hU hR => by
  refine et_member chS009P chS009W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS009WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine et_sn7s _ ?_ ?_ ?_ <;> decide

/-- Witness for `F011` (`SO(7)[SU(2){S/F}, USp(4)+(1/2 F)[SO(4)], USp(4){S/F}[SO(4)]]`). -/
def chS011WQ : OSQ := mkQ [true, true, false, false, true, true] [7, 8, 4, 4, 1, 4] [(0, 2), (1, 3), (4, 2), (5, 2)]
/-- Ordinary nodes of `chS011WQ`. -/
def chS011WStd (v : Nat) : Bool := ([false, false, true, true, true, true] : List Bool).getD v true
/-- Special nodes of `chS011WQ`. -/
def chS011WSN : List SNode := [⟨[0, 1], 49, ex_spin7mGen⟩]
/-- Configuration. -/
def chS011WC : Config GI := mkC
  [[[0, 0, 0, 0], [0, 0, 0, ⟨1, -1⟩], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, ⟨0, 2⟩, 0]],
   [[0, (-1), 0, 0], [0, 0, ⟨0, 1⟩, ⟨-1, 1⟩], [⟨1, -1⟩, 0, 0, 0], [0, 0, (-1), 0], [0, 0, ⟨0, 1⟩, 0], [⟨-1, -1⟩, 0, 0, 0], [0, 0, (-1), ⟨-1, -1⟩], [0, ⟨0, 1⟩, 0, 0]],
   [[0, 0, 0, ⟨-1, -1⟩]],
   [[0, 0, 2, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `⟨0, -16⟩`). -/
def chS011W : ExWitness chS011WQ chS011WStd chS011WSN where
  Q := chS011WC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩]
  flat := exflat_of_B (nV := 6) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

theorem chS011WQ_wf : chS011WQ.WF := mkQ_wf _ _ _ (by decide) (by decide)

def chS011P0 : LPat (fbSp 11) (chS011WQ.take 3) where
  nV := 5
  τ v := ([0, 0, 2, 4, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, true] : List Bool).getD v false
  σ e := ([1, 3, 0] : List Nat).getD e 0
  fwd e := ([true, true, true] : List Bool).getD e true
  ρ v := ([.soV 7, .so7S, .uspF 2, .uspF 2, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 1, 0, 1, 0] : List Nat).getD v 0
  wf := by
    refine ⟨fun e he => ?_, fun v hv => ?_⟩
    · revert e; decide
    · exact chS011WQ_wf.usp_even v hv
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

def chS011P : LPat4 (fbSp 11) chS011WQ where
  n₀ := 3
  P := chS011P0
  nV := 6
  isF v := ([false, false, false, false, false, false] : List Bool).getD v false
  τ4 v := ([0, 0, 0, 0, 0, 3] : List Nat).getD v 0
  σ4 e := ([0, 0, 0, 2] : List Nat).getD e 0
  rep4 v := ([0, 0, 0, 0, 0, 0] : List Nat).getD v 0
  wf := chS011WQ_wf
  n₀_le := by decide
  nV_le := by decide
  e_so := by decide
  e_sp := by decide
  e_sk := by decide
  σ4_inj := by decide
  n_4 := by decide
  n_F := by decide
  n_sd := by decide

theorem chS011_wit : ChSpWit 11 := fun hfs hff hU hR => by
  refine so4_member chS011P chS011W ?_ (by decide) (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS011WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine chl_so4_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Witness for `F012` (`SO(7)[SU(2){S/F}, USp(4){S/F}[SO(4)], USp(4){S/F}[SO(4)]]`). -/
def chS012WQ : OSQ := mkQ [true, false, false] [8, 4, 4] [(0, 1), (0, 2)]
/-- Ordinary nodes of `chS012WQ`. -/
def chS012WStd (v : Nat) : Bool := ([false, true, true] : List Bool).getD v true
/-- Special nodes of `chS012WQ`. -/
def chS012WSN : List SNode := [⟨[0], 49, ex_spin7sGen⟩]
/-- Configuration. -/
def chS012WC : Config GI := mkC
  [[[0, 0, ⟨2, -2⟩, 0], [0, 0, ⟨2, 2⟩, 0], [0, ⟨-2, -2⟩, 0, 0], [0, ⟨2, -2⟩, 0, 0], [1, 0, 0, 0], [⟨0, 1⟩, 0, 0, 0], [0, 0, 0, ⟨0, 1⟩], [0, 0, 0, 1]],
   [[0, 0, ⟨-1, -1⟩, 0], [0, 0, 0, 2], [0, ⟨-2, 2⟩, 0, 0], [⟨0, -1⟩, 0, 0, 0], [0, ⟨2, 2⟩, 0, 0], [1, 0, 0, 0], [0, 0, ⟨-1, 1⟩, 0], [0, 0, 0, ⟨0, -2⟩]]]
/-- Higgs-branch witness (invariant value `⟨0, -64⟩`). -/
def chS012W : ExWitness chS012WQ chS012WStd chS012WSN where
  Q := chS012WC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 3) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def chS012P : LPat (fbSp 12) chS012WQ where
  nV := 3
  τ v := ([0, 2, 4] : List Nat).getD v 0
  virt v := ([false, false, false] : List Bool).getD v false
  σ e := ([1, 3] : List Nat).getD e 0
  fwd e := ([true, true] : List Bool).getD e true
  ρ v := ([.so7S, .uspF 2, .uspF 2] : List Role).getD v .g2F
  rep v := ([0, 0, 1] : List Nat).getD v 0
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

theorem chS012_wit : ChSpWit 12 := fun hfs hff hU hR => by
  refine et_member chS012P chS012W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS012WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine et_sn7s _ ?_ ?_ ?_ <;> decide

/-- Witness for `F015` (`SO(7)[SU(2)+(1/2 F), USp(4)+(1/2 F)[SO(4)], USp(4){S/F}[SU(2){L2/F}[SU(2){F/adj}]]]`). -/
def chS015WQ : OSQ := mkQ [true, true, false, false, true, true] [7, 8, 4, 4, 1, 4] [(0, 2), (1, 3), (4, 2), (5, 2)]
/-- Ordinary nodes of `chS015WQ`. -/
def chS015WStd (v : Nat) : Bool := ([false, false, true, true, true, true] : List Bool).getD v true
/-- Special nodes of `chS015WQ`. -/
def chS015WSN : List SNode := [⟨[0, 1], 49, ex_spin7mGen⟩]
/-- Configuration. -/
def chS015WC : Config GI := mkC
  [[[0, 0, 0, 0], [0, 0, 0, ⟨1, -1⟩], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, ⟨0, 2⟩, 0]],
   [[0, (-1), 0, 0], [0, 0, ⟨0, 1⟩, ⟨-1, 1⟩], [⟨1, -1⟩, 0, 0, 0], [0, 0, (-1), 0], [0, 0, ⟨0, 1⟩, 0], [⟨-1, -1⟩, 0, 0, 0], [0, 0, (-1), ⟨-1, -1⟩], [0, ⟨0, 1⟩, 0, 0]],
   [[0, 0, 0, ⟨-1, -1⟩]],
   [[0, 0, 2, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `⟨0, -16⟩`). -/
def chS015W : ExWitness chS015WQ chS015WStd chS015WSN where
  Q := chS015WC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩]
  flat := exflat_of_B (nV := 6) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

theorem chS015WQ_wf : chS015WQ.WF := mkQ_wf _ _ _ (by decide) (by decide)

def chS015P0 : LPat (fbSp 15) (chS015WQ.take 3) where
  nV := 5
  τ v := ([0, 0, 2, 4, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, true] : List Bool).getD v false
  σ e := ([1, 3, 0] : List Nat).getD e 0
  fwd e := ([true, true, true] : List Bool).getD e true
  ρ v := ([.soV 7, .so7S, .uspF 2, .uspF 2, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 1, 0, 1, 0] : List Nat).getD v 0
  wf := by
    refine ⟨fun e he => ?_, fun v hv => ?_⟩
    · revert e; decide
    · exact chS015WQ_wf.usp_even v hv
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

def chS015P : LPat4 (fbSp 15) chS015WQ where
  n₀ := 3
  P := chS015P0
  nV := 6
  isF v := ([false, false, false, false, false, false] : List Bool).getD v false
  τ4 v := ([0, 0, 0, 0, 0, 3] : List Nat).getD v 0
  σ4 e := ([0, 0, 0, 2] : List Nat).getD e 0
  rep4 v := ([0, 0, 0, 0, 0, 0] : List Nat).getD v 0
  wf := chS015WQ_wf
  n₀_le := by decide
  nV_le := by decide
  e_so := by decide
  e_sp := by decide
  e_sk := by decide
  σ4_inj := by decide
  n_4 := by decide
  n_F := by decide
  n_sd := by decide

theorem chS015_wit : ChSpWit 15 := fun hfs hff hU hR => by
  refine so4_member chS015P chS015W ?_ (by decide) (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS015WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine chl_so4_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Witness for `F018` (`SO(7)[SU(2)+(1/2 F), USp(4){S/F}[SO(4)], USp(4){S/F}[SU(2){L2/F}[SU(2){F/adj}]]]`). -/
def chS018WQ : OSQ := mkQ [true, false, false] [8, 4, 4] [(0, 1), (0, 2)]
/-- Ordinary nodes of `chS018WQ`. -/
def chS018WStd (v : Nat) : Bool := ([false, true, true] : List Bool).getD v true
/-- Special nodes of `chS018WQ`. -/
def chS018WSN : List SNode := [⟨[0], 49, ex_spin7sGen⟩]
/-- Configuration. -/
def chS018WC : Config GI := mkC
  [[[0, 0, ⟨2, -2⟩, 0], [0, 0, ⟨2, 2⟩, 0], [0, ⟨-2, -2⟩, 0, 0], [0, ⟨2, -2⟩, 0, 0], [1, 0, 0, 0], [⟨0, 1⟩, 0, 0, 0], [0, 0, 0, ⟨0, 1⟩], [0, 0, 0, 1]],
   [[0, 0, ⟨-1, -1⟩, 0], [0, 0, 0, 2], [0, ⟨-2, 2⟩, 0, 0], [⟨0, -1⟩, 0, 0, 0], [0, ⟨2, 2⟩, 0, 0], [1, 0, 0, 0], [0, 0, ⟨-1, 1⟩, 0], [0, 0, 0, ⟨0, -2⟩]]]
/-- Higgs-branch witness (invariant value `⟨0, -64⟩`). -/
def chS018W : ExWitness chS018WQ chS018WStd chS018WSN where
  Q := chS018WC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 3) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def chS018P : LPat (fbSp 18) chS018WQ where
  nV := 3
  τ v := ([0, 2, 4] : List Nat).getD v 0
  virt v := ([false, false, false] : List Bool).getD v false
  σ e := ([1, 3] : List Nat).getD e 0
  fwd e := ([true, true] : List Bool).getD e true
  ρ v := ([.so7S, .uspF 2, .uspF 2] : List Role).getD v .g2F
  rep v := ([0, 0, 1] : List Nat).getD v 0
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

theorem chS018_wit : ChSpWit 18 := fun hfs hff hU hR => by
  refine et_member chS018P chS018W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS018WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine et_sn7s _ ?_ ?_ ?_ <;> decide

/-- Witness for `F020` (`SO(7)[SU(2){S/F}, USp(4)+(1/2 F)[SO(4)], USp(4)[USp(4){F/L2}[SO(4)]]]`). -/
def chS020WQ : OSQ := mkQ [true, true, false, false, false, true, true, true] [7, 8, 2, 4, 4, 5, 1, 4] [(1, 2), (0, 3), (0, 4), (5, 4), (6, 3), (7, 3)]
/-- Ordinary nodes of `chS020WQ`. -/
def chS020WStd (v : Nat) : Bool := ([false, false, true, true, true, true, true, true] : List Bool).getD v true
/-- Special nodes of `chS020WQ`. -/
def chS020WSN : List SNode := [⟨[0, 1], 49, ex_spin7mGen⟩]
/-- Configuration. -/
def chS020WC : Config GI := mkC
  [[[0, 0], [0, ⟨0, -1⟩], [0, 1], [0, 0], [0, 0], [⟨1, 1⟩, 0], [⟨1, -1⟩, 0], [0, 0]],
   [[0, 0, 0, 0], [0, 0, 0, 0], [⟨-1, -1⟩, 0, 0, 0], [0, 2, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, ⟨-1, -1⟩, 0], [0, 0, 0, (-1)], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, ⟨0, -1⟩]],
   [[0, 0, ⟨-1, 1⟩, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[⟨1, -1⟩, 0, 0, 0]],
   [[0, ⟨0, -2⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `⟨0, -16⟩`). -/
def chS020W : ExWitness chS020WQ chS020WStd chS020WSN where
  Q := chS020WC
  s := ⟨1, true⟩
  ss := [⟨1, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 8) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

theorem chS020WQ_wf : chS020WQ.WF := mkQ_wf _ _ _ (by decide) (by decide)

def chS020P0 : LPat (fbSp 20) (chS020WQ.take 5) where
  nV := 7
  τ v := ([0, 0, 1, 2, 4, 5, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, true] : List Bool).getD v false
  σ e := ([0, 1, 3, 4, 0] : List Nat).getD e 0
  fwd e := ([true, true, true, false, true] : List Bool).getD e true
  ρ v := ([.soV 7, .so7S, .uspF 1, .uspF 2, .uspF 2, .soV 5, .soV 1] : List Role).getD v .g2F
  rep v := ([1, 0, 0, 1, 2, 3, 0] : List Nat).getD v 0
  wf := by
    refine ⟨fun e he => ?_, fun v hv => ?_⟩
    · revert e; decide
    · exact chS020WQ_wf.usp_even v hv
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

def chS020P : LPat4 (fbSp 20) chS020WQ where
  n₀ := 5
  P := chS020P0
  nV := 8
  isF v := ([false, false, false, false, false, false, false, false] : List Bool).getD v false
  τ4 v := ([0, 0, 0, 0, 0, 0, 0, 3] : List Nat).getD v 0
  σ4 e := ([0, 0, 0, 0, 0, 2] : List Nat).getD e 0
  rep4 v := ([0, 0, 0, 0, 0, 0, 0, 0] : List Nat).getD v 0
  wf := chS020WQ_wf
  n₀_le := by decide
  nV_le := by decide
  e_so := by decide
  e_sp := by decide
  e_sk := by decide
  σ4_inj := by decide
  n_4 := by decide
  n_F := by decide
  n_sd := by decide

theorem chS020_wit : ChSpWit 20 := fun hfs hff hU hR => by
  refine so4_member chS020P chS020W ?_ (by decide) (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS020WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine chl_so4_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Witness for `F021` (`SO(7)[SU(2){S/F}, USp(4)+(1/2 F)[SO(4)], USp(4){S/F}[SU(2){L2/F}[SU(2){F/adj}]]]`). -/
def chS021WQ : OSQ := mkQ [true, true, false, false, true, true] [7, 8, 4, 4, 1, 4] [(0, 2), (1, 3), (4, 2), (5, 2)]
/-- Ordinary nodes of `chS021WQ`. -/
def chS021WStd (v : Nat) : Bool := ([false, false, true, true, true, true] : List Bool).getD v true
/-- Special nodes of `chS021WQ`. -/
def chS021WSN : List SNode := [⟨[0, 1], 49, ex_spin7mGen⟩]
/-- Configuration. -/
def chS021WC : Config GI := mkC
  [[[0, 0, 0, 0], [0, 0, 0, ⟨1, -1⟩], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, ⟨0, 2⟩, 0]],
   [[0, (-1), 0, 0], [0, 0, ⟨0, 1⟩, ⟨-1, 1⟩], [⟨1, -1⟩, 0, 0, 0], [0, 0, (-1), 0], [0, 0, ⟨0, 1⟩, 0], [⟨-1, -1⟩, 0, 0, 0], [0, 0, (-1), ⟨-1, -1⟩], [0, ⟨0, 1⟩, 0, 0]],
   [[0, 0, 0, ⟨-1, -1⟩]],
   [[0, 0, 2, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `⟨0, -16⟩`). -/
def chS021W : ExWitness chS021WQ chS021WStd chS021WSN where
  Q := chS021WC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩]
  flat := exflat_of_B (nV := 6) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

theorem chS021WQ_wf : chS021WQ.WF := mkQ_wf _ _ _ (by decide) (by decide)

def chS021P0 : LPat (fbSp 21) (chS021WQ.take 3) where
  nV := 5
  τ v := ([0, 0, 2, 4, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, true] : List Bool).getD v false
  σ e := ([1, 3, 0] : List Nat).getD e 0
  fwd e := ([true, true, true] : List Bool).getD e true
  ρ v := ([.soV 7, .so7S, .uspF 2, .uspF 2, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 1, 0, 1, 0] : List Nat).getD v 0
  wf := by
    refine ⟨fun e he => ?_, fun v hv => ?_⟩
    · revert e; decide
    · exact chS021WQ_wf.usp_even v hv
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

def chS021P : LPat4 (fbSp 21) chS021WQ where
  n₀ := 3
  P := chS021P0
  nV := 6
  isF v := ([false, false, false, false, false, false] : List Bool).getD v false
  τ4 v := ([0, 0, 0, 0, 0, 3] : List Nat).getD v 0
  σ4 e := ([0, 0, 0, 2] : List Nat).getD e 0
  rep4 v := ([0, 0, 0, 0, 0, 0] : List Nat).getD v 0
  wf := chS021WQ_wf
  n₀_le := by decide
  nV_le := by decide
  e_so := by decide
  e_sp := by decide
  e_sk := by decide
  σ4_inj := by decide
  n_4 := by decide
  n_F := by decide
  n_sd := by decide

theorem chS021_wit : ChSpWit 21 := fun hfs hff hU hR => by
  refine so4_member chS021P chS021W ?_ (by decide) (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS021WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine chl_so4_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Witness for `F024` (`SO(7)[SU(2){S/F}, USp(4){S/F}[SO(4)], USp(4){S/F}[SU(2){L2/F}[SU(2){F/adj}]]]`). -/
def chS024WQ : OSQ := mkQ [true, false, false] [8, 4, 4] [(0, 1), (0, 2)]
/-- Ordinary nodes of `chS024WQ`. -/
def chS024WStd (v : Nat) : Bool := ([false, true, true] : List Bool).getD v true
/-- Special nodes of `chS024WQ`. -/
def chS024WSN : List SNode := [⟨[0], 49, ex_spin7sGen⟩]
/-- Configuration. -/
def chS024WC : Config GI := mkC
  [[[0, 0, ⟨2, -2⟩, 0], [0, 0, ⟨2, 2⟩, 0], [0, ⟨-2, -2⟩, 0, 0], [0, ⟨2, -2⟩, 0, 0], [1, 0, 0, 0], [⟨0, 1⟩, 0, 0, 0], [0, 0, 0, ⟨0, 1⟩], [0, 0, 0, 1]],
   [[0, 0, ⟨-1, -1⟩, 0], [0, 0, 0, 2], [0, ⟨-2, 2⟩, 0, 0], [⟨0, -1⟩, 0, 0, 0], [0, ⟨2, 2⟩, 0, 0], [1, 0, 0, 0], [0, 0, ⟨-1, 1⟩, 0], [0, 0, 0, ⟨0, -2⟩]]]
/-- Higgs-branch witness (invariant value `⟨0, -64⟩`). -/
def chS024W : ExWitness chS024WQ chS024WStd chS024WSN where
  Q := chS024WC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 3) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def chS024P : LPat (fbSp 24) chS024WQ where
  nV := 3
  τ v := ([0, 2, 4] : List Nat).getD v 0
  virt v := ([false, false, false] : List Bool).getD v false
  σ e := ([1, 3] : List Nat).getD e 0
  fwd e := ([true, true] : List Bool).getD e true
  ρ v := ([.so7S, .uspF 2, .uspF 2] : List Role).getD v .g2F
  rep v := ([0, 0, 1] : List Nat).getD v 0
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

theorem chS024_wit : ChSpWit 24 := fun hfs hff hU hR => by
  refine et_member chS024P chS024W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS024WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine et_sn7s _ ?_ ?_ ?_ <;> decide

end N2.HU
