import N2Classification.Higgsless.Spo.Members
import N2Classification.Higgsless.Spo2.Open

/-!
# S166, S185 in every realisation (`s11_`)

`scripts/s11/x166c.py`, `gen12x.py`.  The pattern keeps the `SO(8)` node only through its edge to
`USp(8)` (a block of rank `1`), so no uniformity is needed (`LPat.uni_of_single`):
`SO(12)[USp(4), USp(8)[SO(8)], USp(8) + ½□ [Spin(7)[SU(2)]]]`.  Everything lies in an `so(4)` of the
centre, `so(4) = sl₂ ⊕ sl₂'`: `N_c = h + e'` (`h` semisimple in `sl₂`, `e'` nilpotent in `sl₂'`),
`N_a = −f` (isotropic `USp(4)` leaf), `N_b = −(e + e')` (type `[3, 1]`, the `USp(8)` moment of its
`SO(8)` edge), `h = e + f`.  Arm `c`: the `SU(2)` leaf of the spinor copy has `Spin(7)` moment a
short-root nilpotent `n = g ∧ k` of `so(7)`; `W = g e₀ᵀ + k e₁ᵀ + k̄ e₂ᵀ` has `W J Wᵀ = n` and
`J WᵀW` a Jordan block of size `4`; with the half fundamental `v`, `J(WᵀW + vᵀv)` has type
`J₂(μ) ⊕ J₂(−μ)`, the `USp(8)` moment of `N_c`.  Invariant `tr(N_c²) ≠ 0`. -/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxRecDepth 100000

/-- Witness for `spoSk37` (S166: an `so(4)` of the centre; the `SO(8)` node through one edge). -/
def s11S166XQ : OSQ := mkQ [true, false, false, true, false, true, true, true, false] [12, 4, 8, 8, 8, 7, 1, 8, 2] [(0, 1), (0, 2), (3, 2), (0, 4), (5, 4), (6, 4), (7, 8)]
def s11S166XStd (v : Nat) : Bool := ([true, true, true, true, true, false, true, false, true] : List Bool).getD v true
def s11S166XSN : List SNode := [⟨[5, 7], 49, ex_spin7mGen⟩]
def s11S166XC : Config GI := mkC
  [[[0, ⟨0, -8⟩, 0, 0], [(-20), 0, 0, 0], [⟨0, -20⟩, 0, 0, 0], [0, 8, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 1, 0, 0, 0, 0, 0, 0], [⟨0, -160⟩, ⟨0, -1⟩, 0, 0, 0, 0, 0, 0], [(-240), (-4), 0, 0, 0, 0, 0, 0], [⟨0, -200⟩, ⟨0, -4⟩, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[210, 0, 0, 0, 0, 0, 0, 0], [⟨0, 190⟩, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[0, 20, (-10), 0, 0, 0, 0, 0], [0, ⟨0, 20⟩, ⟨0, 10⟩, 0, 0, 0, 0, 0], [20, 0, 0, 0, 0, 0, 0, 0], [⟨0, 20⟩, 0, 0, ⟨0, -20⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[⟨0, -20⟩, 0, 0, 0, 0, 0, 0, 0], [0, 20, 10, 0, 0, 0, 0, 0], [0, ⟨0, 20⟩, ⟨0, -10⟩, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[(-20), 0, 0, 20, 0, 0, 0, 0]],
   [[20, 0], [⟨0, 20⟩, 0], [0, 20], [0, ⟨0, 20⟩], [0, 0], [0, 0], [0, 0], [0, 0]]]
/-- Higgs-branch witness (invariant value `-640000`). -/
def s11S166XW : ExWitness s11S166XQ s11S166XStd s11S166XSN where
  Q := s11S166XC
  s := ⟨3, true⟩
  ss := [⟨3, false⟩, ⟨3, true⟩, ⟨3, false⟩]
  flat := exflat_of_B (nV := 9) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def s11S166XP : LPat spoSk37 s11S166XQ where
  nV := 9
  τ v := ([0, 1, 2, 3, 6, 7, 0, 7, 8] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, true, false, false] : List Bool).getD v false
  σ e := ([0, 1, 2, 5, 6, 0, 7] : List Nat).getD e 0
  fwd e := ([true, true, false, true, false, true, true] : List Bool).getD e true
  ρ v := ([.soV 12, .uspF 2, .uspF 4, .soV 8, .uspF 4, .soV 7, .soV 1, .so7S, .uspF 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 4, 0, 6, 6] : List Nat).getD v 0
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

theorem s11S166X_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes spoSk37 fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  refine s11S166XP.exWitness D hfs hff hD (s11S166XP.uni_of_single D (by unfold LPat.Single4; decide)) s11S166XW ?_ (by decide)
  intro sn hsn
  simp only [s11S166XSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Witness for `spoSk44` (S185: as S166). -/
def s11S185XQ : OSQ := mkQ [true, false, false, true, false, true, true, true, false] [12, 4, 8, 8, 8, 7, 1, 8, 2] [(0, 1), (0, 2), (3, 2), (0, 4), (5, 4), (6, 4), (7, 8)]
def s11S185XStd (v : Nat) : Bool := ([true, true, true, true, true, false, true, false, true] : List Bool).getD v true
def s11S185XSN : List SNode := [⟨[5, 7], 49, ex_spin7mGen⟩]
def s11S185XC : Config GI := mkC
  [[[0, ⟨0, -8⟩, 0, 0], [(-20), 0, 0, 0], [⟨0, -20⟩, 0, 0, 0], [0, 8, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 1, 0, 0, 0, 0, 0, 0], [⟨0, -160⟩, ⟨0, -1⟩, 0, 0, 0, 0, 0, 0], [(-240), (-4), 0, 0, 0, 0, 0, 0], [⟨0, -200⟩, ⟨0, -4⟩, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[210, 0, 0, 0, 0, 0, 0, 0], [⟨0, 190⟩, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[0, 20, (-10), 0, 0, 0, 0, 0], [0, ⟨0, 20⟩, ⟨0, 10⟩, 0, 0, 0, 0, 0], [20, 0, 0, 0, 0, 0, 0, 0], [⟨0, 20⟩, 0, 0, ⟨0, -20⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[⟨0, -20⟩, 0, 0, 0, 0, 0, 0, 0], [0, 20, 10, 0, 0, 0, 0, 0], [0, ⟨0, 20⟩, ⟨0, -10⟩, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[(-20), 0, 0, 20, 0, 0, 0, 0]],
   [[20, 0], [⟨0, 20⟩, 0], [0, 20], [0, ⟨0, 20⟩], [0, 0], [0, 0], [0, 0], [0, 0]]]
/-- Higgs-branch witness (invariant value `-640000`). -/
def s11S185XW : ExWitness s11S185XQ s11S185XStd s11S185XSN where
  Q := s11S185XC
  s := ⟨3, true⟩
  ss := [⟨3, false⟩, ⟨3, true⟩, ⟨3, false⟩]
  flat := exflat_of_B (nV := 9) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def s11S185XP : LPat spoSk44 s11S185XQ where
  nV := 9
  τ v := ([0, 1, 2, 3, 7, 8, 0, 8, 9] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, true, false, false] : List Bool).getD v false
  σ e := ([0, 1, 2, 6, 7, 0, 8] : List Nat).getD e 0
  fwd e := ([true, true, false, true, false, true, true] : List Bool).getD e true
  ρ v := ([.soV 12, .uspF 2, .uspF 4, .soV 8, .uspF 4, .soV 7, .soV 1, .so7S, .uspF 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 4, 0, 6, 6] : List Nat).getD v 0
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

theorem s11S185X_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes spoSk44 fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  refine s11S185XP.exWitness D hfs hff hD (s11S185XP.uni_of_single D (by unfold LPat.Single4; decide)) s11S185XW ?_ (by decide)
  intro sn hsn
  simp only [s11S185XSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

end N2.HU
