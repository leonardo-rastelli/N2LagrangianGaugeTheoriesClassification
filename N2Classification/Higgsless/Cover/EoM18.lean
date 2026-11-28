import N2Classification.Higgsless.Cover.EoBasic

/-!
# `Ẽ` member 18 (`eo_`)

`SO(8)[SU(2), USp(4)[SO(4)], USp(6)+½𝟔[SO(7)[USp(4)[USp(4){F/L2}[SO(4)]]]]]` (all edges).
Construction (`scripts/etopen/m18.py`): `M = M_D + M_A` (`USp(4)[SO(4)]` arm of member-12 type) has
three distinct eigenvalue pairs; `U` = Darboux(`-M`) in a symplectic eigenbasis of `J UᵀU`; the
half-hyper `ℓ` (residues of `x⁶ / det(x - JUᵀU)`) makes `J(UᵀU + ℓᵀℓ)` regular nilpotent; `V`
from `VᵀV = -(UᵀU + ℓᵀℓ)` gives a `[5,1,1]` moment at `SO(7)`, cancelled by a member-9 type arm.
Certified by `tr(J UᵀU J UᵀU)`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxRecDepth 100000

/-- Member 18: `SO(8)[SU(2), USp(4)[SO(4)], USp(6)+(1/2 F[6])[SO(7)[USp(4)[USp(4){F/L2}[SO(4)]]]]]`. -/
def eoM18Sk : Skeleton := ⟨[⟨.fac (.D 4), 6, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 2, 0⟩, ⟨.fac (.C 3), 6, 1⟩, ⟨.fac (.B 3), 5, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 3, 0⟩, ⟨.so4, 2, 0⟩], [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .V, true⟩, ⟨0, 4, .V, .F, true⟩, ⟨4, 5, .F, .V, true⟩, ⟨5, 6, .V, .F, true⟩, ⟨6, 7, .F, .L2, true⟩, ⟨7, 8, .F, .V, true⟩]⟩

/-- Witness for `eoM18`. -/
def eoM18WQ : OSQ := mkQ [true, false, false, false, true, false, true, true, true, false, true] [8, 2, 4, 6, 7, 4, 5, 1, 4, 4, 4] [(0, 1), (0, 2), (0, 3), (4, 3), (4, 5), (6, 5), (7, 3), (8, 2), (10, 9)]
/-- Ordinary nodes of `eoM18WQ`. -/
def eoM18WStd (v : Nat) : Bool := ([true, true, true, true, true, true, false, true, true, false, true] : List Bool).getD v true
/-- Special nodes of `eoM18WQ`. -/
def eoM18WSN : List SNode := [⟨[6, 9], 25, ex_spin5Gen⟩]
/-- Configuration. -/
def eoM18WC : Config GI := mkC
  [[[0, 0], [0, 0], [0, 0], [0, 0], [11560, 11560], [⟨0, -11560⟩, ⟨0, -11560⟩], [(-11560), 0], [⟨0, 11560⟩, 0]],
   [[23120, 0, 0, 0], [⟨0, 23120⟩, 0, 0, 0], [⟨-23120, 11560⟩, 0, ⟨0, -11560⟩, 0], [⟨11560, -23120⟩, 0, 34680, 0], [23120, 23120, 0, ⟨0, -23120⟩], [⟨0, 23120⟩, ⟨0, 23120⟩, 0, 23120], [0, 0, (-23120), ⟨0, 23120⟩], [0, 0, ⟨0, -23120⟩, (-23120)]],
   [[⟨-4624, -9248⟩, ⟨-2312, -6936⟩, ⟨-13872, -4624⟩, ⟨8092, 1156⟩, ⟨-4624, -13872⟩, ⟨-8092, 1156⟩], [⟨9248, -4624⟩, ⟨6936, -2312⟩, ⟨4624, -13872⟩, ⟨-1156, 8092⟩, ⟨13872, -4624⟩, ⟨-1156, -8092⟩], [⟨6936, 2312⟩, ⟨9248, 4624⟩, ⟨18496, -9248⟩, ⟨-4624, 3468⟩, ⟨18496, 9248⟩, ⟨3468, -4624⟩], [⟨2312, -6936⟩, ⟨-4624, 9248⟩, ⟨9248, 18496⟩, ⟨3468, 4624⟩, ⟨-9248, 18496⟩, ⟨-4624, -3468⟩], [⟨-39304, 25432⟩, ⟨-16184, -13872⟩, ⟨-11560, -11560⟩, ⟨15606, 6358⟩, ⟨-6936, 25432⟩, ⟨12138, -1734⟩], [⟨-11560, -34680⟩, ⟨4624, -20808⟩, ⟨25432, -6936⟩, ⟨1734, 16762⟩, ⟨-11560, -11560⟩, ⟨2890, 20230⟩], [⟨13872, 4624⟩, ⟨20808, -6936⟩, ⟨4624, 9248⟩, ⟨-9248, 6936⟩, ⟨-9248, -4624⟩, ⟨-16184, 2312⟩], [⟨23120, 23120⟩, ⟨2312, 6936⟩, ⟨0, 23120⟩, ⟨9248, -6936⟩, 23120, 0]],
   [[⟨0, 23120⟩, ⟨-13872, 13872⟩, ⟨0, 23120⟩, ⟨1156, -2312⟩, ⟨0, 23120⟩, ⟨2312, -1156⟩], [0, ⟨1156, 20808⟩, ⟨11560, -11560⟩, ⟨11560, -11560⟩, 0, 0], [0, ⟨25432, 1156⟩, ⟨11560, 11560⟩, ⟨-11560, -11560⟩, 0, 0], [0, ⟨2312, 16184⟩, 0, 0, ⟨69360, -23120⟩, ⟨-3468, -1156⟩], [0, ⟨6936, 2312⟩, 0, 0, ⟨-23120, -69360⟩, ⟨1156, -3468⟩], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
   [[0, ⟨8670, -14450⟩, 0, 0], [(-23120), 0, 0, 0], [⟨-10880, 20400⟩, (-23120), 0, ⟨20128, 21216⟩], [⟨-20128, -21216⟩, 0, (-23120), 0], [⟨-11424, 17952⟩, 0, ⟨4080, 16320⟩, ⟨0, -23120⟩], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[⟨-17408, 13056⟩, ⟨-18496, -20808⟩, ⟨17504, -5328⟩, ⟨-29648, 16320⟩], [⟨13056, 17408⟩, ⟨-10404, 40749⟩, ⟨-22668, -23284⟩, ⟨6528, 8704⟩], [0, ⟨35547, 4624⟩, ⟨-17340, 28900⟩, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[23120, ⟨-9248, -9248⟩, 23120, ⟨-2312, -1156⟩, 23120, ⟨-1156, -2312⟩]],
   [[⟨23120, 23120⟩, 0, ⟨0, 23120⟩, 0], [0, 0, ⟨0, 23120⟩, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[⟨5780, 3468⟩, ⟨-20808, -4624⟩, 0, 0], [⟨-3468, -17340⟩, ⟨27744, 48552⟩, 0, 0], [0, 0, ⟨17340, -3468⟩, ⟨48552, -27744⟩], [0, 0, ⟨3468, -5780⟩, ⟨4624, -20808⟩]]]
/-- Higgs-branch witness (invariant `tr(J UᵀU J UᵀU) ≠ 0`, checked by `ne`). -/
def eoM18W : ExWitness eoM18WQ eoM18WStd eoM18WSN where
  Q := eoM18WC
  s := ⟨2, false⟩
  ss := [⟨2, true⟩, ⟨2, false⟩, ⟨2, true⟩]
  flat := exflat_of_B (nV := 11) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

theorem eoM18WQ_wf : eoM18WQ.WF := mkQ_wf _ _ _ (by decide) (by decide)

/-- Placement of the ordinary part. -/
def eoM18P0 : LPat eoM18Sk (eoM18WQ.take 7) where
  nV := 8
  τ v := ([0, 1, 2, 4, 5, 6, 7, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, false, true] : List Bool).getD v false
  σ e := ([0, 1, 3, 4, 5, 6, 0] : List Nat).getD e 0
  fwd e := ([true, true, true, false, true, false, true] : List Bool).getD e true
  ρ v := ([.soV 8, .uspF 1, .uspF 2, .uspF 3, .soV 7, .uspF 2, .soV 5, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 4, 5, 0] : List Nat).getD v 0
  wf := by
    refine ⟨fun e he => ?_, fun v hv => ?_⟩
    · revert e; decide
    · exact eoM18WQ_wf.usp_even v hv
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
def eoM18P : LPat4 eoM18Sk eoM18WQ where
  n₀ := 7
  P := eoM18P0
  nV := 11
  isF v := ([false, false, false, false, false, false, false, false, false, true, false] : List Bool).getD v false
  τ4 v := ([0, 0, 0, 0, 0, 0, 0, 0, 3, 7, 8] : List Nat).getD v 0
  σ4 e := ([0, 0, 0, 0, 0, 0, 0, 2, 7] : List Nat).getD e 0
  rep4 v := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0] : List Nat).getD v 0
  wf := eoM18WQ_wf
  n₀_le := by decide
  nV_le := by decide
  e_so := by decide
  e_sp := by decide
  e_sk := by decide
  σ4_inj := by decide
  n_4 := by decide
  n_F := by decide
  n_sd := by decide

theorem eoM18_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hU : D4Uniform fs c) (hR : Realizes eoM18Sk fs c) :
    HasHiggsWitness fs c := by
  refine so4_member eoM18P eoM18W ?_ (by decide) (by decide) hfs hff hU hR
  intro sn hsn
  simp only [eoM18WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine so4_sn5 _ ?_ ?_ ?_ ?_ ?_ <;> decide

end N2.HU
