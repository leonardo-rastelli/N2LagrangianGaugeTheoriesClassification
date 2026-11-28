import N2Classification.Higgsless.Cover.FbSp
import N2Classification.Higgsless.Spo2.Open
import N2Classification.Higgsless.Cover.So4Pat

/-!
# Literals of `fa_spSk` with small `sl₂` witnesses (`spJ`)

`F059 = SO(11)[USp(4)+½4, USp(6)[USp(4){F/Λ²}], USp(8)+½8[SO(8)[USp(4)[SO(4)]]]]`: the `so(3)`
witness of member 21 (`MixE2/M21X.lean`, `scripts/higgsless_mixe2/m21x.py`) on the pattern
`SO(11)[USp(4)+½4, USp(6)[SO(5)], USp(8)+½8[SO(8)]]`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxRecDepth 100000

/-- Witness for `(fbSp 59)` (F059: the `so(3)` witness of member 21 (`MixE2/M21X.lean`)). -/
def spJ59Q : OSQ := mkQ [true, false, false, true, false, true, true, true] [11, 4, 6, 5, 8, 8, 1, 1] [(0, 1), (0, 2), (3, 2), (0, 4), (5, 4), (6, 1), (7, 4)]
def spJ59Std (v : Nat) : Bool := ([true, true, true, true, true, true, true, true] : List Bool).getD v true
def spJ59SN : List SNode := []
def spJ59C : Config GI := mkC
  [[[⟨0, -2⟩, 0, 0, 0], [0, 1, 0, 0], [0, ⟨0, -1⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[⟨0, -2⟩, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, ⟨0, 1⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
   [[2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
   [[2, 0, 0, 0, 0, 0, 0, 0], [0, ⟨0, 2⟩, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[⟨0, 2⟩, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[2, 0, 0, 0]],
   [[0, 2, 0, 0, 0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `32`). -/
def spJ59W : ExWitness spJ59Q spJ59Std spJ59SN where
  Q := spJ59C
  s := ⟨3, true⟩
  ss := [⟨3, false⟩, ⟨3, true⟩, ⟨3, false⟩]
  flat := exflat_of_B (nV := 8) (by decide) (by decide +kernel)
  sflat := by intro sn h; simp only [spJ59SN, List.not_mem_nil] at h
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def spJ59P : LPat (fbSp 59) spJ59Q where
  nV := 8
  τ v := ([0, 1, 2, 3, 4, 5, 0, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, true, true] : List Bool).getD v false
  σ e := ([0, 1, 2, 3, 4, 0, 0] : List Nat).getD e 0
  fwd e := ([true, true, false, true, false, true, true] : List Bool).getD e true
  ρ v := ([.soV 11, .uspF 2, .uspF 3, .soV 5, .uspF 4, .soV 8, .soV 1, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 4, 0, 0] : List Nat).getD v 0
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

/-- **F059 has a Higgs witness in every realisation.** -/
theorem spJ59_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes (fbSp 59) fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  refine spJ59P.exWitness D hfs hff hD (spJ59P.uni_of_single D (by unfold LPat.Single4; decide)) spJ59W ?_ (by decide)
  intro sn hsn; simp only [spJ59SN, List.not_mem_nil] at hsn

/-! ## F014, F025 (`scripts/higgsless_mixe2/sp1425.py`)

`SO(7)[SU(2)+½2, USp(4)+½4[SO(4)], USp(4)[USp(4){F/Λ²}[…]]]`: `so(3)` witness at the centre, `h = e + f`:
the `SU(2)` arm and the second `USp(4)` arm are nilpotent arms (one leg each: the half fundamental, a
rank-`1` block to the `SO(5)` copy of the next `USp(4)`), the first `USp(4)` arm is semisimple (legs:
its half fundamental and a rank-`1` block to its `SO(4)`). -/

/-- Witness for `(fbSp 14)` (F014: `so(3)` witness at the `SO(7)` centre, rank-1 legs to the `SO(4)` and to the `SO(5)` copy). -/
def spJ14Q : OSQ := mkQ [true, false, false, false, true, true, true, true] [7, 2, 4, 4, 5, 1, 1, 4] [(0, 1), (0, 2), (0, 3), (4, 3), (5, 1), (6, 2), (7, 2)]
theorem spJ14Q_wf : spJ14Q.WF := mkQ_wf _ _ _ (by decide) (by decide)
def spJ14Std (v : Nat) : Bool := ([true, true, true, true, true, true, true, true] : List Bool).getD v true
def spJ14SN : List SNode := []
def spJ14C : Config GI := mkC
  [[[⟨0, -2⟩, 0], [0, 1], [0, ⟨0, -1⟩], [0, 0], [0, 0], [0, 0], [0, 0]],
   [[2, 0, 0, 0], [0, ⟨0, 2⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[⟨0, -2⟩, 0, 0, 0], [0, 1, 0, 0], [0, ⟨0, 1⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[2, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[2, 0]],
   [[0, 2, 0, 0]],
   [[⟨0, 2⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `32`). -/
def spJ14W : ExWitness spJ14Q spJ14Std spJ14SN where
  Q := spJ14C
  s := ⟨1, true⟩
  ss := [⟨1, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 8) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def spJ14P0 : LPat (fbSp 14) (spJ14Q.take 6) where
  nV := 7
  τ v := ([0, 1, 2, 4, 5, 0, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, true, true] : List Bool).getD v false
  σ e := ([0, 1, 3, 4, 0, 0] : List Nat).getD e 0
  fwd e := ([true, true, true, false, true, true] : List Bool).getD e true
  ρ v := ([.soV 7, .uspF 1, .uspF 2, .uspF 2, .soV 5, .soV 1, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 0, 0] : List Nat).getD v 0
  wf := by
    refine ⟨fun e he => ?_, fun v hv => ?_⟩
    · revert e; decide
    · exact spJ14Q_wf.usp_even v hv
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

def spJ14P : LPat4 (fbSp 14) spJ14Q where
  n₀ := 6
  P := spJ14P0
  nV := 8
  isF v := ([false, false, false, false, false, false, false, false] : List Bool).getD v false
  τ4 v := ([0, 0, 0, 0, 0, 0, 0, 3] : List Nat).getD v 0
  σ4 e := ([0, 0, 0, 0, 0, 0, 2] : List Nat).getD e 0
  rep4 v := ([0, 0, 0, 0, 0, 0, 0, 0] : List Nat).getD v 0
  wf := spJ14Q_wf
  n₀_le := by decide
  nV_le := by decide
  e_so := by decide
  e_sp := by decide
  e_sk := by decide
  σ4_inj := by decide
  n_4 := by decide
  n_F := by decide
  n_sd := by decide

theorem spJ14_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hU : D4Uniform fs c) (hR : Realizes (fbSp 14) fs c) :
    HasHiggsWitness fs c := by
  refine so4_member spJ14P spJ14W ?_ (by decide) (by decide) hfs hff hU hR
  intro sn hsn
  simp only [spJ14SN, List.not_mem_nil] at hsn


/-- Witness for `(fbSp 25)` (F025: `so(3)` witness at the `SO(7)` centre, rank-1 legs to the `SO(4)` and to the `SO(5)` copy). -/
def spJ25Q : OSQ := mkQ [true, false, false, false, true, true, true, true] [7, 2, 4, 4, 5, 1, 1, 4] [(0, 1), (0, 2), (0, 3), (4, 3), (5, 1), (6, 2), (7, 2)]
theorem spJ25Q_wf : spJ25Q.WF := mkQ_wf _ _ _ (by decide) (by decide)
def spJ25Std (v : Nat) : Bool := ([true, true, true, true, true, true, true, true] : List Bool).getD v true
def spJ25SN : List SNode := []
def spJ25C : Config GI := mkC
  [[[⟨0, -2⟩, 0], [0, 1], [0, ⟨0, -1⟩], [0, 0], [0, 0], [0, 0], [0, 0]],
   [[2, 0, 0, 0], [0, ⟨0, 2⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[⟨0, -2⟩, 0, 0, 0], [0, 1, 0, 0], [0, ⟨0, 1⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[2, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[2, 0]],
   [[0, 2, 0, 0]],
   [[⟨0, 2⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `32`). -/
def spJ25W : ExWitness spJ25Q spJ25Std spJ25SN where
  Q := spJ25C
  s := ⟨1, true⟩
  ss := [⟨1, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 8) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def spJ25P0 : LPat (fbSp 25) (spJ25Q.take 6) where
  nV := 7
  τ v := ([0, 1, 2, 4, 5, 0, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, true, true] : List Bool).getD v false
  σ e := ([0, 1, 3, 4, 0, 0] : List Nat).getD e 0
  fwd e := ([true, true, true, false, true, true] : List Bool).getD e true
  ρ v := ([.soV 7, .uspF 1, .uspF 2, .uspF 2, .soV 5, .soV 1, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 0, 0] : List Nat).getD v 0
  wf := by
    refine ⟨fun e he => ?_, fun v hv => ?_⟩
    · revert e; decide
    · exact spJ25Q_wf.usp_even v hv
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

def spJ25P : LPat4 (fbSp 25) spJ25Q where
  n₀ := 6
  P := spJ25P0
  nV := 8
  isF v := ([false, false, false, false, false, false, false, false] : List Bool).getD v false
  τ4 v := ([0, 0, 0, 0, 0, 0, 0, 3] : List Nat).getD v 0
  σ4 e := ([0, 0, 0, 0, 0, 0, 2] : List Nat).getD e 0
  rep4 v := ([0, 0, 0, 0, 0, 0, 0, 0] : List Nat).getD v 0
  wf := spJ25Q_wf
  n₀_le := by decide
  nV_le := by decide
  e_so := by decide
  e_sp := by decide
  e_sk := by decide
  σ4_inj := by decide
  n_4 := by decide
  n_F := by decide
  n_sd := by decide

theorem spJ25_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hU : D4Uniform fs c) (hR : Realizes (fbSp 25) fs c) :
    HasHiggsWitness fs c := by
  refine so4_member spJ25P spJ25W ?_ (by decide) (by decide) hfs hff hU hR
  intro sn hsn
  simp only [spJ25SN, List.not_mem_nil] at hsn



end N2.HU
