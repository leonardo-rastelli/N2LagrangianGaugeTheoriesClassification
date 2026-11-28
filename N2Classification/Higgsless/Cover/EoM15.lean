import N2Classification.Higgsless.Cover.EoBasic

/-!
# `Ẽ` member 15 (`eo_`)

`SO(8)[SU(2), USp(4)[SO(4)], USp(6)[SO(7){F/S}[USp(4)[USp(4){F/L2}[SO(4)]]]]]`, on the sub-pattern
without `SO(4)` edges (`minpat.json`).  Construction (`scripts/etopen/m15.py`): the `spin(7)` F-term
fixes the spinor moment `Σ = SJSᵀ` up to its `𝟕` part `Σ_u w_u L_u`; `w` is chosen so that `Σ`
has rank 6 and eigenvalues `±2i` (twice); then `S` (Darboux), `U` from `UᵀU = -SᵀS`, and the
`SU(2)`/`USp(4)` edges from the eigenplanes of `-UJUᵀ`.  Certified by `tr(J UᵀU J UᵀU)`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxRecDepth 100000

/-- Member 15: `SO(8)[SU(2), USp(4)[SO(4)], USp(6)[SO(7){F/S}[USp(4)[USp(4){F/L2}[SO(4)]]]]]`. -/
def eoM15Sk : Skeleton := ⟨[⟨.fac (.D 4), 6, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 2, 0⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.B 3), 5, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 3, 0⟩, ⟨.so4, 2, 0⟩], [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .V, .F, true⟩, ⟨4, 5, .F, .S, true⟩, ⟨5, 6, .V, .F, true⟩, ⟨6, 7, .F, .L2, true⟩, ⟨7, 8, .F, .V, true⟩]⟩

/-- Witness for `eoM15`. -/
def eoM15WQ : OSQ := mkQ [true, false, false, false, true, true, false, true] [8, 2, 4, 6, 7, 8, 4, 5] [(0, 1), (0, 2), (0, 3), (5, 3), (4, 6), (7, 6)]
/-- Ordinary nodes of `eoM15WQ`. -/
def eoM15WStd (v : Nat) : Bool := ([true, true, true, true, false, false, true, true] : List Bool).getD v true
/-- Special nodes of `eoM15WQ`. -/
def eoM15WSN : List SNode := [⟨[4, 5], 49, ex_spin7mGen⟩]
/-- Configuration. -/
def eoM15WC : Config GI := mkC
  [[[⟨0, -2⟩, ⟨0, 4⟩], [⟨0, 4⟩, ⟨0, 2⟩], [4, (-2)], [2, 4], [0, 0], [0, 0], [0, 0], [0, 0]],
   [[(-2), (-4), 0, 0], [(-4), 2, 0, 0], [⟨0, 4⟩, ⟨0, 2⟩, 0, 0], [⟨0, -2⟩, ⟨0, 4⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[⟨-4, -4⟩, 8, ⟨-8, 8⟩, ⟨4, -4⟩, ⟨0, -8⟩, ⟨-12, -4⟩], [⟨4, -4⟩, ⟨-4, 4⟩, 0, 0, ⟨4, 4⟩, ⟨12, -4⟩], [⟨0, 4⟩, ⟨0, -4⟩, ⟨0, 4⟩, 4, (-8), ⟨-4, 20⟩], [⟨0, -4⟩, ⟨0, 4⟩, ⟨0, -4⟩, 4, ⟨4, 4⟩, ⟨12, -4⟩], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
   [[0, ⟨0, -4⟩, 0, 0, 0, 0], [(-4), 0, 0, 0, 0, 0], [⟨0, 4⟩, ⟨0, -4⟩, 0, ⟨0, -4⟩, 0, 0], [4, (-4), (-4), 0, 0, 0], [⟨-4, 2⟩, ⟨0, 4⟩, ⟨4, -6⟩, ⟨0, 8⟩, 0, (-8)], [(-4), ⟨-2, -4⟩, ⟨8, 8⟩, ⟨-6, -4⟩, (-4), 0], [0, ⟨-4, -2⟩, ⟨8, 4⟩, ⟨-4, 2⟩, ⟨-8, 4⟩, ⟨0, 16⟩], [⟨2, 4⟩, 0, ⟨2, -4⟩, 4, ⟨0, 8⟩, ⟨16, 8⟩]],
   [[0, 4, 0, 0], [0, ⟨0, 4⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [4, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[⟨0, 4⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `4096`). -/
def eoM15W : ExWitness eoM15WQ eoM15WStd eoM15WSN where
  Q := eoM15WC
  s := ⟨2, false⟩
  ss := [⟨2, true⟩, ⟨2, false⟩, ⟨2, true⟩]
  flat := exflat_of_B (nV := 8) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

/-- Placement. -/
def eoM15P : LPat eoM15Sk eoM15WQ where
  nV := 8
  τ v := ([0, 1, 2, 4, 5, 5, 6, 7] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, false, false] : List Bool).getD v false
  σ e := ([0, 1, 3, 4, 5, 6] : List Nat).getD e 0
  fwd e := ([true, true, true, false, true, false] : List Bool).getD e true
  ρ v := ([.soV 8, .uspF 1, .uspF 2, .uspF 3, .soV 7, .so7S, .uspF 2, .soV 5] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 4, 3, 4, 5] : List Nat).getD v 0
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

theorem eoM15_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hU : D4Uniform fs c) (hR : Realizes eoM15Sk fs c) :
    HasHiggsWitness fs c := by
  refine et_member eoM15P eoM15W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [eoM15WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

end N2.HU
