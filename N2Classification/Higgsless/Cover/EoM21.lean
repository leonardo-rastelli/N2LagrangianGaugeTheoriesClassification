import N2Classification.Higgsless.Cover.EoBasic

/-!
# `Ẽ` member 21 (`eo_`)

`SO(11)[USp(4)+½𝟒, USp(6)[USp(4){F/L2}], USp(8)+½𝟖[SO(8)[USp(4)[SU(2){L2/F}[SU(2){F/adj}]]]]]`,
on the sub-pattern of `minpat.json`.  Construction (`scripts/etopen/m21.py`, `fix21c.py`):
`M = M₁ + M₂` (the `USp(4)+½𝟒` and `USp(6)` moments) has eigenvalues `±κ` with Jordan blocks of size
2; `A₃` = Darboux(`-M`); the `USp(8)` half-hyper `ℓ` (supported on the `±κ` block) makes
`J(A₃ᵀA₃ + ℓᵀℓ)` nilpotent; `V` from `VᵀV = -(A₃ᵀA₃ + ℓᵀℓ)` gives an `SO(8)` moment of type
`[3,1⁵]`, cancelled by the `USp(4)`–`Spin(5)`–`SU(2)` arm.  Certified by `tr(M₃²) ≠ 0`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxRecDepth 100000

/-- Member 21: `SO(11)[USp(4)+(1/2 F[4]), USp(6)[USp(4){F/L2}], USp(8)+(1/2 F[8])[SO(8)[USp(4)[SU(2){L2/F}[SU(2){F/adj}]]]]]`. -/
def eoM21Sk : Skeleton := ⟨[⟨.fac (.B 5), 9, 0⟩, ⟨.fac (.C 2), 4, 1⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.C 2), 3, 0⟩, ⟨.fac (.C 4), 8, 1⟩, ⟨.fac (.D 4), 6, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 1, 0⟩], [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .L2, true⟩, ⟨0, 4, .V, .F, true⟩, ⟨4, 5, .F, .V, true⟩, ⟨5, 6, .V, .F, true⟩, ⟨6, 7, .L2, .F, true⟩, ⟨7, 8, .F, .adj, true⟩]⟩

/-- Witness for `eoM21`. -/
def eoM21WQ : OSQ := mkQ [true, false, false, false, true, true, false, false, true, true] [11, 4, 6, 8, 8, 5, 4, 2, 1, 1] [(0, 1), (0, 2), (0, 3), (4, 3), (4, 6), (5, 7), (8, 1), (9, 3)]
/-- Ordinary nodes of `eoM21WQ`. -/
def eoM21WStd (v : Nat) : Bool := ([true, true, true, true, true, false, false, true, true, true] : List Bool).getD v true
/-- Special nodes of `eoM21WQ`. -/
def eoM21WSN : List SNode := [⟨[5, 6], 25, ex_spin5Gen⟩]
/-- Configuration. -/
def eoM21WC : Config GI := mkC
  [[[10680, ⟨0, 10680⟩, ⟨0, 10680⟩, 0], [⟨0, -10680⟩, 10680, 10680, 0], [0, ⟨0, 10680⟩, 0, ⟨0, 10680⟩], [0, 10680, 0, 10680], [0, 0, (-21360), ⟨0, -21360⟩], [0, 0, ⟨0, -21360⟩, 21360], [(-21360), 0, 0, 21360], [⟨0, -21360⟩, 0, 0, ⟨0, 21360⟩], [0, ⟨0, 10680⟩, 0, 0], [0, 10680, 0, 0], [⟨0, 21360⟩, 0, 0, 0]],
   [[⟨0, -21360⟩, 0, 0, 0, 0, 0], [21360, 0, 0, 0, 0, 0], [0, ⟨0, 10680⟩, ⟨0, -10680⟩, 0, 0, 0], [0, 10680, (-10680), 0, 0, 0], [0, ⟨0, -10680⟩, 0, 0, 0, 0], [0, (-10680), 0, 0, 0, 0], [0, 0, 0, 21360, 0, 0], [0, 0, 0, ⟨0, 21360⟩, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
   [[0, ⟨-5340, -5340⟩, 0, 0, 0, 0, 0, 0], [0, ⟨-5340, -16020⟩, 0, ⟨0, 21360⟩, 0, 0, 0, 0], [(-21360), 0, 0, 0, 0, 0, 0, 0], [⟨0, 21360⟩, 0, 0, 0, 0, 0, 0, 0], [0, ⟨0, 10680⟩, (-21360), 0, 0, 0, 0, 0], [⟨-42720, -42720⟩, (-10680), ⟨-42720, -21360⟩, ⟨-21360, 21360⟩, 0, ⟨0, 42720⟩, 0, 0], [⟨-42720, -42720⟩, 0, ⟨-42720, -42720⟩, ⟨-42720, 21360⟩, (-21360), 0, 0, 0], [⟨42720, -42720⟩, 0, ⟨42720, -42720⟩, ⟨-21360, -42720⟩, ⟨0, -21360⟩, 0, 0, 0], [⟨-10680, -10680⟩, 0, ⟨-10680, -10680⟩, ⟨-5340, 5340⟩, ⟨-5340, 5340⟩, ⟨-10680, -21360⟩, 0, ⟨5340, 5340⟩], [⟨-10680, 10680⟩, 0, ⟨-10680, 10680⟩, ⟨5340, 5340⟩, ⟨5340, 5340⟩, ⟨-21360, 10680⟩, 0, ⟨5340, -5340⟩], [⟨-21360, 21360⟩, 10680, ⟨-21360, 21360⟩, ⟨10680, 10680⟩, ⟨0, 21360⟩, (-42720), (-21360), 0]],
   [[⟨71556, 71556⟩, ⟨24030, -44589⟩, ⟨71556, 90780⟩, ⟨35778, 3471⟩, 26700, ⟨0, 8544⟩, ⟨0, 26700⟩, 0], [⟨-95408, -95408⟩, ⟨-49840, 41652⟩, ⟨-95408, -121040⟩, ⟨-47704, -4628⟩, 0, ⟨0, 95408⟩, 0, 0], [⟨-87220, 87220⟩, ⟨16020, 38270⟩, ⟨-87220, 87220⟩, ⟨22250, 43610⟩, 0, 87220, 0, 0], [⟨16020, 16020⟩, ⟨2670, 5340⟩, ⟨16020, 16020⟩, ⟨8010, -8010⟩, 0, ⟨0, -16020⟩, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[⟨0, -5616⟩, ⟨0, -21360⟩, 0, 0], [⟨0, 7488⟩, ⟨0, 28480⟩, 0, 0], [0, 39605, 0, 0], [⟨0, -19200⟩, ⟨0, 17355⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[⟨0, 5340⟩, 0], [0, 21360], [0, ⟨0, 21360⟩], [(-5340), 0], [0, 0]],
   [[21360, 0, 0, 0]],
   [[⟨-90780, 90780⟩, ⟨60075, 40050⟩, ⟨-122820, 90780⟩, ⟨-20025, 45390⟩, ⟨0, 16020⟩, 42720, (-16020), 0]]]
/-- Higgs-branch witness (invariant `tr(M₃²) ≠ 0` at `SO(11)`, checked by `ne`). -/
def eoM21W : ExWitness eoM21WQ eoM21WStd eoM21WSN where
  Q := eoM21WC
  s := ⟨2, true⟩
  ss := [⟨2, false⟩, ⟨2, true⟩, ⟨2, false⟩]
  flat := exflat_of_B (nV := 10) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

/-- Placement. -/
def eoM21P : LPat eoM21Sk eoM21WQ where
  nV := 10
  τ v := ([0, 1, 2, 4, 5, 6, 6, 7, 0, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, false, false, true, true] : List Bool).getD v false
  σ e := ([0, 1, 3, 4, 5, 6, 0, 0] : List Nat).getD e 0
  fwd e := ([true, true, true, false, true, true, true, true] : List Bool).getD e true
  ρ v := ([.soV 11, .uspF 2, .uspF 3, .uspF 4, .soV 8, .soV 5, .uspF 2, .uspF 1, .soV 1, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 5, 4, 5, 0, 0] : List Nat).getD v 0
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

theorem eoM21_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hU : D4Uniform fs c) (hR : Realizes eoM21Sk fs c) :
    HasHiggsWitness fs c := by
  refine et_member eoM21P eoM21W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [eoM21WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine tk_sn5 _ ?_ ?_ ?_ ?_ ?_ <;> decide

end N2.HU
