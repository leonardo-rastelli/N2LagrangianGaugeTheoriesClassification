import N2Classification.Higgsless.Cover.SpJ
import N2Classification.Higgsless.Cover.ETBasic
import N2Classification.Higgsless.Cover.TrunkEnds

/-!
# Literals F040, F041, F042: three nilpotent moments in an `sp(4)` of the centre (`spJ`)

`scripts/higgsless_spj/` (`spjlib.py`, `f040.py`, `gen3.py`); exact construction, no rounding.

`USp(8)[SO(7)[SU(2)+½2 | SU(2){S/F}], SO(7)[SU(2)+½2 | SU(2){S/F}], SU(4){F/Λ²}]`.  Every arm can only
emit a nilpotent moment, so there is no `sl₂` witness; the witness is a triple of nilpotent elements
of an `sp(4) ⊂ sp(8)` (`X = J G`, `G` the Gram matrix of the arm) with
`X₁ + X₂ + X₃ = 0`, `X₁`, `X₂` regular (`[4]`), `X₃` of square zero and rank `2` (`[2, 2]`)
(orbit dimensions `8 + 8 + 6 = 22 ≥ 2 dim sp(4)`), and `tr(X₁² X₂²) ≠ 0` (the degree-`4`
invariants `tr(X_i X_j)` all vanish).
* `SO(6)` arm (`SU(4)` through `Λ²`): `Q₃ = u₁ t₁ᵀ + u₂ t₂ᵀ`, `t₁, t₂` spanning a Lagrangian plane,
  so `Q₃ J Q₃ᵀ = 0`.
* `SO(7)` arm: `Q` with `QᵀQ = G` and `Q J Qᵀ = n₀ = g₀ ∧ k₀`, a short-root nilpotent of `so(7)`:
  the chain `t, Xt, X²t, X³t` goes to `w, n₀w, n₀²w, 0`, `w = α k̄₀ + (G(t,t)/2α) k₀`,
  `α² = ω(t, X³t)/(g₀·g₀)` (the triple is scaled so that `α` is rational).  The child `SU(2)`
  absorbs `n₀`: through the vector with its half fundamental (`−g₀ e₀ᵀ + k₀ e₁ᵀ`, `g₀·g₀ = −1`), or
  through the spinor by an isotropic `8 × 2` block with `Spin(7)` moment `n₀`. -/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxRecDepth 100000

/-- Witness for `(fbSp 40)` (F040: three nilpotent moments in an `sp(4)` of the centre). -/
def spJ40Q : OSQ := mkQ [false, true, false, true, false, true, true, true] [8, 7, 2, 7, 2, 6, 1, 1] [(1, 0), (1, 2), (3, 0), (3, 4), (5, 0), (6, 2), (7, 4)]
def spJ40Std (v : Nat) : Bool := ([true, true, true, true, true, true, true, true] : List Bool).getD v true
def spJ40SN : List SNode := []
def spJ40C : Config GI := mkC
  [[[0, 0, (-2), 0, 0, 0, 0, 0], [0, ⟨0, 2⟩, 0, ⟨0, -1⟩, 0, 0, 0, 0], [0, 2, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[⟨0, -2⟩, 0], [0, 1], [0, ⟨0, 1⟩], [0, 0], [0, 0], [0, 0], [0, 0]],
   [[⟨0, -2⟩, 0, 0, 0, 0, 0, 0, 0], [0, (-1), 0, 2, 0, 0, 0, 0], [0, ⟨0, -1⟩, 0, ⟨0, -2⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[⟨0, -2⟩, 0], [0, 1], [0, ⟨0, 1⟩], [0, 0], [0, 0], [0, 0], [0, 0]],
   [[2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, ⟨0, 2⟩, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[2, 0]],
   [[2, 0]]]
/-- Higgs-branch witness (invariant value `512`). -/
def spJ40W : ExWitness spJ40Q spJ40Std spJ40SN where
  Q := spJ40C
  s := ⟨0, false⟩
  ss := [⟨0, true⟩, ⟨0, false⟩, ⟨0, true⟩, ⟨2, false⟩, ⟨2, true⟩, ⟨2, false⟩, ⟨2, true⟩]
  flat := exflat_of_B (nV := 8) (by decide) (by decide +kernel)
  sflat := by intro sn h; simp only [spJ40SN, List.not_mem_nil] at h
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def spJ40P : LPat (fbSp 40) spJ40Q where
  nV := 8
  τ v := ([0, 1, 2, 3, 4, 5, 0, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, true, true] : List Bool).getD v false
  σ e := ([0, 1, 2, 3, 4, 0, 0] : List Nat).getD e 0
  fwd e := ([false, true, false, true, false, true, true] : List Bool).getD e true
  ρ v := ([.uspF 4, .soV 7, .uspF 1, .soV 7, .uspF 1, .soV 6, .soV 1, .soV 1] : List Role).getD v .g2F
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

theorem spJ40_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hU : D4Uniform fs c) (hR : Realizes (fbSp 40) fs c) :
    HasHiggsWitness fs c := by
  refine et_member spJ40P spJ40W ?_ (by decide) hfs hff hU hR
  intro sn hsn; simp only [spJ40SN, List.not_mem_nil] at hsn

/-- Witness for `(fbSp 41)` (F041: three nilpotent moments in an `sp(4)` of the centre). -/
def spJ41Q : OSQ := mkQ [false, true, false, true, true, false, true, true] [8, 7, 2, 7, 8, 2, 6, 1] [(1, 0), (1, 2), (3, 0), (4, 5), (6, 0), (7, 2)]
def spJ41Std (v : Nat) : Bool := ([true, true, true, false, false, true, true, true] : List Bool).getD v true
def spJ41SN : List SNode := [⟨[3, 4], 49, ex_spin7mGen⟩]
def spJ41C : Config GI := mkC
  [[[0, 0, (-2), 0, 0, 0, 0, 0], [0, ⟨0, 2⟩, 0, ⟨0, -1⟩, 0, 0, 0, 0], [0, 2, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[⟨0, -2⟩, 0], [0, 1], [0, ⟨0, 1⟩], [0, 0], [0, 0], [0, 0], [0, 0]],
   [[⟨0, 2⟩, 0, 0, 0, 0, 0, 0, 0], [0, (-2), 0, 1, 0, 0, 0, 0], [0, ⟨0, -2⟩, 0, ⟨0, -1⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[2, 0], [⟨0, 2⟩, 0], [0, 2], [0, ⟨0, 2⟩], [0, 0], [0, 0], [0, 0], [0, 0]],
   [[2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, ⟨0, 2⟩, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[2, 0]]]
/-- Higgs-branch witness (invariant value `512`). -/
def spJ41W : ExWitness spJ41Q spJ41Std spJ41SN where
  Q := spJ41C
  s := ⟨0, false⟩
  ss := [⟨0, true⟩, ⟨0, false⟩, ⟨0, true⟩, ⟨2, false⟩, ⟨2, true⟩, ⟨2, false⟩, ⟨2, true⟩]
  flat := exflat_of_B (nV := 8) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def spJ41P : LPat (fbSp 41) spJ41Q where
  nV := 8
  τ v := ([0, 1, 2, 3, 3, 4, 5, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, false, true] : List Bool).getD v false
  σ e := ([0, 1, 2, 3, 4, 0] : List Nat).getD e 0
  fwd e := ([false, true, false, true, false, true] : List Bool).getD e true
  ρ v := ([.uspF 4, .soV 7, .uspF 1, .soV 7, .so7S, .uspF 1, .soV 6, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 3, 4, 0] : List Nat).getD v 0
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

theorem spJ41_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hU : D4Uniform fs c) (hR : Realizes (fbSp 41) fs c) :
    HasHiggsWitness fs c := by
  refine et_member spJ41P spJ41W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [spJ41SN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Witness for `(fbSp 42)` (F042: three nilpotent moments in an `sp(4)` of the centre). -/
def spJ42Q : OSQ := mkQ [false, true, true, false, true, true, false, true] [8, 7, 8, 2, 7, 8, 2, 6] [(1, 0), (2, 3), (4, 0), (5, 6), (7, 0)]
def spJ42Std (v : Nat) : Bool := ([true, false, false, true, false, false, true, true] : List Bool).getD v true
def spJ42SN : List SNode := [⟨[1, 2], 49, ex_spin7mGen⟩, ⟨[4, 5], 49, ex_spin7mGen⟩]
def spJ42C : Config GI := mkC
  [[[0, 0, 2, 0, 0, 0, 0, 0], [0, ⟨0, 1⟩, 0, ⟨0, -2⟩, 0, 0, 0, 0], [0, 1, 0, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[2, 0], [⟨0, 2⟩, 0], [0, 2], [0, ⟨0, 2⟩], [0, 0], [0, 0], [0, 0], [0, 0]],
   [[⟨0, 2⟩, 0, 0, 0, 0, 0, 0, 0], [0, (-2), 0, 1, 0, 0, 0, 0], [0, ⟨0, -2⟩, 0, ⟨0, -1⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[2, 0], [⟨0, 2⟩, 0], [0, 2], [0, ⟨0, 2⟩], [0, 0], [0, 0], [0, 0], [0, 0]],
   [[2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, ⟨0, 2⟩, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `512`). -/
def spJ42W : ExWitness spJ42Q spJ42Std spJ42SN where
  Q := spJ42C
  s := ⟨0, false⟩
  ss := [⟨0, true⟩, ⟨0, false⟩, ⟨0, true⟩, ⟨2, false⟩, ⟨2, true⟩, ⟨2, false⟩, ⟨2, true⟩]
  flat := exflat_of_B (nV := 8) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def spJ42P : LPat (fbSp 42) spJ42Q where
  nV := 8
  τ v := ([0, 1, 1, 2, 3, 3, 4, 5] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, false, false] : List Bool).getD v false
  σ e := ([0, 1, 2, 3, 4] : List Nat).getD e 0
  fwd e := ([false, true, false, true, false] : List Bool).getD e true
  ρ v := ([.uspF 4, .soV 7, .so7S, .uspF 1, .soV 7, .so7S, .uspF 1, .soV 6] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 1, 2, 3, 3, 4] : List Nat).getD v 0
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

theorem spJ42_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hU : D4Uniform fs c) (hR : Realizes (fbSp 42) fs c) :
    HasHiggsWitness fs c := by
  refine et_member spJ42P spJ42W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [spJ42SN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  rcases hsn with rfl | rfl
  · refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

end N2.HU
