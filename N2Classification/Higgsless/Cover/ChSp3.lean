import N2Classification.Higgsless.Cover.ChSp2

/-!
# More literals of `fb_hSpRest` with exact witnesses (`ch_`)

`G₂` rows (`M = 4`) and `F027`, second pass of `scripts/chains/sp_exact.py`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- Witness for `F027` (`SO(7)[SU(2){S/F}, USp(4)+(1/2 F)[SO(4)], USp(4)[USp(4){F/L2}[SU(2){L2/F}[SU(2){F/adj}]]]]`). -/
def chS027WQ : OSQ := mkQ [true, true, false, false, false, true, true, true] [7, 8, 2, 4, 4, 5, 1, 4] [(1, 2), (0, 3), (0, 4), (5, 4), (6, 3), (7, 3)]
/-- Ordinary nodes of `chS027WQ`. -/
def chS027WStd (v : Nat) : Bool := ([false, false, true, true, true, true, true, true] : List Bool).getD v true
/-- Special nodes of `chS027WQ`. -/
def chS027WSN : List SNode := [⟨[0, 1], 49, ex_spin7mGen⟩]
/-- Configuration. -/
def chS027WC : Config GI := mkC
  [[[0, 0], [0, ⟨0, -1⟩], [0, 1], [0, 0], [0, 0], [⟨1, 1⟩, 0], [⟨1, -1⟩, 0], [0, 0]],
   [[0, 0, 0, 0], [0, 0, 0, 0], [⟨-1, -1⟩, 0, 0, 0], [0, 2, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, ⟨-1, -1⟩, 0], [0, 0, 0, (-1)], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, ⟨0, -1⟩]],
   [[0, 0, ⟨-1, 1⟩, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[⟨1, -1⟩, 0, 0, 0]],
   [[0, ⟨0, -2⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `⟨0, -16⟩`). -/
def chS027W : ExWitness chS027WQ chS027WStd chS027WSN where
  Q := chS027WC
  s := ⟨1, true⟩
  ss := [⟨1, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 8) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

theorem chS027WQ_wf : chS027WQ.WF := mkQ_wf _ _ _ (by decide) (by decide)

def chS027P0 : LPat (fbSp 27) (chS027WQ.take 5) where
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
    · exact chS027WQ_wf.usp_even v hv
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

def chS027P : LPat4 (fbSp 27) chS027WQ where
  n₀ := 5
  P := chS027P0
  nV := 8
  isF v := ([false, false, false, false, false, false, false, false] : List Bool).getD v false
  τ4 v := ([0, 0, 0, 0, 0, 0, 0, 3] : List Nat).getD v 0
  σ4 e := ([0, 0, 0, 0, 0, 2] : List Nat).getD e 0
  rep4 v := ([0, 0, 0, 0, 0, 0, 0, 0] : List Nat).getD v 0
  wf := chS027WQ_wf
  n₀_le := by decide
  nV_le := by decide
  e_so := by decide
  e_sp := by decide
  e_sk := by decide
  σ4_inj := by decide
  n_4 := by decide
  n_F := by decide
  n_sd := by decide

theorem chS027_wit : ChSpWit 27 := fun hfs hff hU hR => by
  refine so4_member chS027P chS027W ?_ (by decide) (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS027WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine chl_so4_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Witness for `F000` (`USp(4)[G2{F/7}[USp(4){7/F}+(1/2 F)[SO(4)]], USp(4){F/L2}[SO(4)]]`). -/
def chS000WQ : OSQ := mkQ [false, true, false, true, true] [4, 7, 4, 5, 1] [(1, 0), (1, 2), (3, 0), (4, 2)]
/-- Ordinary nodes of `chS000WQ`. -/
def chS000WStd (v : Nat) : Bool := ([true, false, true, true, true] : List Bool).getD v true
/-- Special nodes of `chS000WQ`. -/
def chS000WSN : List SNode := [⟨[1], 49, ex_g2Gen⟩]
/-- Configuration. -/
def chS000WC : Config GI := mkC
  [[[0, 0, ⟨-2, -1⟩, 0], [0, (-2), 0, 0], [0, 0, ⟨-1, 2⟩, 0], [0, 0, 0, 2], [⟨-1, 2⟩, 0, 0, 0], [0, 0, 0, ⟨0, 2⟩], [⟨2, 1⟩, 0, 0, 0]],
   [[0, ⟨-6, 1⟩, 0, 0], [0, 0, 1, 0], [0, 0, ⟨0, 1⟩, 0], [⟨0, -1⟩, 0, 0, 0], [(-1), 0, 0, 0], [0, 0, 0, ⟨-6, 1⟩], [0, 0, 0, ⟨1, 6⟩]],
   [[0, 0, 0, 0], [0, 0, 0, 0], [0, ⟨0, 2⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, ⟨1, 6⟩, 0, 0]]]
/-- Higgs-branch witness (invariant value `⟨48, -156⟩`). -/
def chS000W : ExWitness chS000WQ chS000WStd chS000WSN where
  Q := chS000WC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 5) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def chS000P : LPat (fbSp 0) chS000WQ where
  nV := 5
  τ v := ([0, 1, 2, 4, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, true] : List Bool).getD v false
  σ e := ([0, 1, 3, 0] : List Nat).getD e 0
  fwd e := ([false, true, false, true] : List Bool).getD e true
  ρ v := ([.uspF 2, .g2F, .uspF 2, .soV 5, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 0] : List Nat).getD v 0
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

theorem chS000_wit : ChSpWit 0 := fun hfs hff hU hR => by
  refine et_member chS000P chS000W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS000WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine et_sng2 _ ?_ ?_ ?_ <;> decide

/-- Witness for `F001` (`USp(4)[G2{F/7}[USp(4){7/F}+(1/2 F)[SO(4)]], USp(4){F/L2}[SU(2){L2/F}[SU(2){F/adj}]]]`). -/
def chS001WQ : OSQ := mkQ [false, true, false, true, true] [4, 7, 4, 5, 1] [(1, 0), (1, 2), (3, 0), (4, 2)]
/-- Ordinary nodes of `chS001WQ`. -/
def chS001WStd (v : Nat) : Bool := ([true, false, true, true, true] : List Bool).getD v true
/-- Special nodes of `chS001WQ`. -/
def chS001WSN : List SNode := [⟨[1], 49, ex_g2Gen⟩]
/-- Configuration. -/
def chS001WC : Config GI := mkC
  [[[0, 0, ⟨-2, -1⟩, 0], [0, (-2), 0, 0], [0, 0, ⟨-1, 2⟩, 0], [0, 0, 0, 2], [⟨-1, 2⟩, 0, 0, 0], [0, 0, 0, ⟨0, 2⟩], [⟨2, 1⟩, 0, 0, 0]],
   [[0, ⟨-6, 1⟩, 0, 0], [0, 0, 1, 0], [0, 0, ⟨0, 1⟩, 0], [⟨0, -1⟩, 0, 0, 0], [(-1), 0, 0, 0], [0, 0, 0, ⟨-6, 1⟩], [0, 0, 0, ⟨1, 6⟩]],
   [[0, 0, 0, 0], [0, 0, 0, 0], [0, ⟨0, 2⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, ⟨1, 6⟩, 0, 0]]]
/-- Higgs-branch witness (invariant value `⟨48, -156⟩`). -/
def chS001W : ExWitness chS001WQ chS001WStd chS001WSN where
  Q := chS001WC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 5) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def chS001P : LPat (fbSp 1) chS001WQ where
  nV := 5
  τ v := ([0, 1, 2, 4, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, true] : List Bool).getD v false
  σ e := ([0, 1, 3, 0] : List Nat).getD e 0
  fwd e := ([false, true, false, true] : List Bool).getD e true
  ρ v := ([.uspF 2, .g2F, .uspF 2, .soV 5, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 0] : List Nat).getD v 0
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

theorem chS001_wit : ChSpWit 1 := fun hfs hff hU hR => by
  refine et_member chS001P chS001W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS001WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine et_sng2 _ ?_ ?_ ?_ <;> decide

/-- Witness for `F002` (`USp(4)[G2{F/7}[USp(4){7/F}+(1/2 F)[SU(2){L2/F}[SU(2){F/adj}]]], USp(4){F/L2}[SO(4)]]`). -/
def chS002WQ : OSQ := mkQ [false, true, false, true, true] [4, 7, 4, 5, 1] [(1, 0), (1, 2), (3, 0), (4, 2)]
/-- Ordinary nodes of `chS002WQ`. -/
def chS002WStd (v : Nat) : Bool := ([true, false, true, true, true] : List Bool).getD v true
/-- Special nodes of `chS002WQ`. -/
def chS002WSN : List SNode := [⟨[1], 49, ex_g2Gen⟩]
/-- Configuration. -/
def chS002WC : Config GI := mkC
  [[[0, 0, ⟨-2, -1⟩, 0], [0, (-2), 0, 0], [0, 0, ⟨-1, 2⟩, 0], [0, 0, 0, 2], [⟨-1, 2⟩, 0, 0, 0], [0, 0, 0, ⟨0, 2⟩], [⟨2, 1⟩, 0, 0, 0]],
   [[0, ⟨-6, 1⟩, 0, 0], [0, 0, 1, 0], [0, 0, ⟨0, 1⟩, 0], [⟨0, -1⟩, 0, 0, 0], [(-1), 0, 0, 0], [0, 0, 0, ⟨-6, 1⟩], [0, 0, 0, ⟨1, 6⟩]],
   [[0, 0, 0, 0], [0, 0, 0, 0], [0, ⟨0, 2⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, ⟨1, 6⟩, 0, 0]]]
/-- Higgs-branch witness (invariant value `⟨48, -156⟩`). -/
def chS002W : ExWitness chS002WQ chS002WStd chS002WSN where
  Q := chS002WC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 5) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def chS002P : LPat (fbSp 2) chS002WQ where
  nV := 5
  τ v := ([0, 1, 2, 5, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, true] : List Bool).getD v false
  σ e := ([0, 1, 4, 0] : List Nat).getD e 0
  fwd e := ([false, true, false, true] : List Bool).getD e true
  ρ v := ([.uspF 2, .g2F, .uspF 2, .soV 5, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 0] : List Nat).getD v 0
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

theorem chS002_wit : ChSpWit 2 := fun hfs hff hU hR => by
  refine et_member chS002P chS002W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS002WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine et_sng2 _ ?_ ?_ ?_ <;> decide

/-- Witness for `F004` (`USp(4)[G2{F/7}[USp(4){7/F}+(1/2 F)[SU(2){L2/F}[SU(2){F/adj}]]], USp(4){F/L2}[SU(2){L2/F}[SU(2){F/adj}]]]`). -/
def chS004WQ : OSQ := mkQ [false, true, false, true, true] [4, 7, 4, 5, 1] [(1, 0), (1, 2), (3, 0), (4, 2)]
/-- Ordinary nodes of `chS004WQ`. -/
def chS004WStd (v : Nat) : Bool := ([true, false, true, true, true] : List Bool).getD v true
/-- Special nodes of `chS004WQ`. -/
def chS004WSN : List SNode := [⟨[1], 49, ex_g2Gen⟩]
/-- Configuration. -/
def chS004WC : Config GI := mkC
  [[[0, 0, ⟨-2, -1⟩, 0], [0, (-2), 0, 0], [0, 0, ⟨-1, 2⟩, 0], [0, 0, 0, 2], [⟨-1, 2⟩, 0, 0, 0], [0, 0, 0, ⟨0, 2⟩], [⟨2, 1⟩, 0, 0, 0]],
   [[0, ⟨-6, 1⟩, 0, 0], [0, 0, 1, 0], [0, 0, ⟨0, 1⟩, 0], [⟨0, -1⟩, 0, 0, 0], [(-1), 0, 0, 0], [0, 0, 0, ⟨-6, 1⟩], [0, 0, 0, ⟨1, 6⟩]],
   [[0, 0, 0, 0], [0, 0, 0, 0], [0, ⟨0, 2⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, ⟨1, 6⟩, 0, 0]]]
/-- Higgs-branch witness (invariant value `⟨48, -156⟩`). -/
def chS004W : ExWitness chS004WQ chS004WStd chS004WSN where
  Q := chS004WC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 5) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def chS004P : LPat (fbSp 4) chS004WQ where
  nV := 5
  τ v := ([0, 1, 2, 5, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, true] : List Bool).getD v false
  σ e := ([0, 1, 4, 0] : List Nat).getD e 0
  fwd e := ([false, true, false, true] : List Bool).getD e true
  ρ v := ([.uspF 2, .g2F, .uspF 2, .soV 5, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 0] : List Nat).getD v 0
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

theorem chS004_wit : ChSpWit 4 := fun hfs hff hU hR => by
  refine et_member chS004P chS004W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [chS004WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine et_sng2 _ ?_ ?_ ?_ <;> decide

end N2.HU
