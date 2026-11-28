import N2Classification.Higgsless.Cover.EoBasic

/-!
# `Ẽ` member 9 (`eo_`)

`SO(7)[SU(2)+½𝟐, USp(4)[USp(4){F/L2}[SO(4)]]²]`.  Construction (`scripts/etopen/m9.py`): each arm
`SO(7) –A– USp(4) –C– Spin(5) –B– SO(4)` realises a nilpotent `SO(7)` moment map of type `[5,1,1]`
(`A` by a Darboux decomposition of the target, `C` from `CᵀC = -AᵀA`, `B` from the `Spin(5)`
F-term, with isotropic rows so the `SO(4)` F-term vanishes); the arm moments are `X` and
`-(X + M₀)`, `M₀ = d₀ ∧ d₁` the `SU(2)` moment (`d₁` null, `d₀ · d₀ = -(1+i)²`, cancelled by the
half-hyper).  Certified by `tr(M₁ M₂ M₁ M₂) = -2¹⁸ i`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxRecDepth 100000

/-- Member 9: `SO(7)[SU(2)+(1/2 F[2]), USp(4)[USp(4){F/L2}[SO(4)]], USp(4)[USp(4){F/L2}[SO(4)]]]`. -/
def eoM9Sk : Skeleton := ⟨[⟨.fac (.B 3), 5, 0⟩, ⟨.fac (.A 1), 2, 1⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 3, 0⟩, ⟨.so4, 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 3, 0⟩, ⟨.so4, 2, 0⟩], [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .L2, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨0, 5, .V, .F, true⟩, ⟨5, 6, .F, .L2, true⟩, ⟨6, 7, .F, .V, true⟩]⟩

/-- Witness for `eoM9`. -/
def eoM9WQ : OSQ := mkQ [true, false, false, true, false, true, true, false, true, false, true] [7, 2, 4, 5, 4, 5, 1, 4, 4, 4, 4] [(0, 1), (0, 2), (3, 2), (0, 4), (5, 4), (6, 1), (8, 7), (10, 9)]
/-- Ordinary nodes of `eoM9WQ`. -/
def eoM9WStd (v : Nat) : Bool := ([true, true, true, false, true, false, true, false, true, false, true] : List Bool).getD v true
/-- Special nodes of `eoM9WQ`. -/
def eoM9WSN : List SNode := [⟨[3, 7], 25, ex_spin5Gen⟩, ⟨[5, 9], 25, ex_spin5Gen⟩]
/-- Configuration. -/
def eoM9WC : Config GI := mkC
  [[[⟨2, -4⟩, 0], [⟨4, -2⟩, 0], [0, ⟨0, -2⟩], [0, (-2)], [(-2), 0], [⟨0, 2⟩, 0], [0, 0]],
   [[0, 2, 0, 0], [0, ⟨0, 2⟩, 0, 0], [(-4), 0, 0, 0], [⟨0, 4⟩, 0, 0, ⟨0, 8⟩], [0, 0, 0, 0], [0, 0, 0, 0], [0, (-4), (-4), 0]],
   [[4, 0, 0, 8], [0, ⟨0, 4⟩, ⟨0, 4⟩, 0], [⟨0, 4⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, ⟨0, 1⟩, 0, 0], [0, 1, 0, 0], [(-4), 0, 0, 0], [⟨0, 4⟩, 0, 0, ⟨0, -8⟩], [0, ⟨0, -1⟩, 0, 0], [0, (-1), 0, 0], [0, 4, (-4), 0]],
   [[(-4), 0, 0, 8], [0, ⟨0, -4⟩, ⟨0, 4⟩, 0], [⟨0, 4⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[⟨4, 4⟩, 0]],
   [[0, 0, ⟨0, -4⟩, 4], [(-4), ⟨0, 4⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 0, ⟨0, 4⟩, 4], [4, ⟨0, 4⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `⟨0, -262144⟩`). -/
def eoM9W : ExWitness eoM9WQ eoM9WStd eoM9WSN where
  Q := eoM9WC
  s := ⟨1, true⟩
  ss := [⟨1, false⟩, ⟨3, true⟩, ⟨3, false⟩, ⟨1, true⟩, ⟨1, false⟩, ⟨3, true⟩, ⟨3, false⟩]
  flat := exflat_of_B (nV := 11) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

theorem eoM9WQ_wf : eoM9WQ.WF := mkQ_wf _ _ _ (by decide) (by decide)

/-- Placement of the ordinary part. -/
def eoM9P0 : LPat eoM9Sk (eoM9WQ.take 6) where
  nV := 7
  τ v := ([0, 1, 2, 3, 5, 6, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, true] : List Bool).getD v false
  σ e := ([0, 1, 2, 4, 5, 0] : List Nat).getD e 0
  fwd e := ([true, true, false, true, false, true] : List Bool).getD e true
  ρ v := ([.soV 7, .uspF 1, .uspF 2, .soV 5, .uspF 2, .soV 5, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 4, 0] : List Nat).getD v 0
  wf := by
    refine ⟨fun e he => ?_, fun v hv => ?_⟩
    · revert e; decide
    · exact eoM9WQ_wf.usp_even v hv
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


/-- The pattern with its `SO(4)` nodes. -/
def eoM9P : LPat4 eoM9Sk eoM9WQ where
  n₀ := 6
  P := eoM9P0
  nV := 11
  isF v := ([false, false, false, false, false, false, false, true, false, true, false] : List Bool).getD v false
  τ4 v := ([0, 0, 0, 0, 0, 0, 0, 3, 4, 6, 7] : List Nat).getD v 0
  σ4 e := ([0, 0, 0, 0, 0, 0, 3, 6] : List Nat).getD e 0
  rep4 v := ([0, 0, 0, 0, 0, 0, 0, 6, 0, 7, 0] : List Nat).getD v 0
  wf := eoM9WQ_wf
  n₀_le := by decide
  nV_le := by decide
  e_so := by decide
  e_sp := by decide
  e_sk := by decide
  σ4_inj := by decide
  n_4 := by decide
  n_F := by decide
  n_sd := by decide

theorem eoM9_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hU : D4Uniform fs c) (hR : Realizes eoM9Sk fs c) :
    HasHiggsWitness fs c := by
  refine so4_member eoM9P eoM9W ?_ (by decide) (by decide) hfs hff hU hR
  intro sn hsn
  simp only [eoM9WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  rcases hsn with rfl | rfl
  · refine so4_sn5 _ ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine so4_sn5 _ ?_ ?_ ?_ ?_ ?_ <;> decide

end N2.HU
