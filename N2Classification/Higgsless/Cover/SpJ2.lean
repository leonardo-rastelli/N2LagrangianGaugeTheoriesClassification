import N2Classification.Higgsless.Cover.SpJ
import N2Classification.Higgsless.Cover.ETBasic
import N2Classification.Higgsless.Cover.TrunkEnds

/-!
# Literals F016, F022: `so(3)` witnesses with spinor arms (`spJ`)

`scripts/higgsless_spj/` (`spjlib.py`, `f016.py`, `f022.py`, `gen.py`); exact constructions, no rounding.

Both have centre `SO(7)` with an arm `USp(4) + ½4` through the vector whose child `SU(2)` hangs on
the `Λ²` copy, and an arm `USp(4)` through the spinor.  The `SO(7)` node is the pair of copies
`[𝟕, 𝟖]` (`ex_spin7mGen`), the first `USp(4)` the pair `[𝟓, 𝟒]` (`ex_spin5Gen`).
* A spinor arm with an isotropic block `S` (`SᵀS = 0`) has zero moment at its `USp` node and
  `Spin(7)` moment a short-root nilpotent `n = g ∧ k` of `so(7)`.
* The `USp(4) + ½4` arm is semisimple: `Q = p tᵀ + q yᵀ` (`p·q = 0`, `ω(t, y) = 1`), moment
  `p ∧ q`, Gram matrix `(p·p) t tᵀ + (q·q) y yᵀ`; the second term is cancelled by the half
  fundamental, the first by the `SO(5)` copy: an isotropic `5 × 2` block to the child has a
  long-root moment in `so(5)`, a rank-`1` element `μ x xᵀ` of `sp(4)`, and `t = x`.
* F016: `n = N_a + N_b` in the `so(3)` of `n`, `N_a = g ∧ ½k̄` the nilpotent arm of `SU(2) + ½2`
  (Gram matrix cancelled by the half fundamental), `N_b = g ∧ (k − ½k̄)`.
* F022: two spinor arms on the same copy, `n₁ + n₂ = p ∧ q` semisimple.
The remaining nodes of the skeleta (the `SU(2)` with the adjoint, the `SO(4)`) are not used.
Invariant `tr(N_b²) ≠ 0`. -/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxRecDepth 100000

/-- Witness for `(fbSp 16)` (F016: `so(3)` witness, nilpotent `SU(2)` arm, semisimple `USp(4)` arm, one spinor arm). -/
def spJ16Q : OSQ := mkQ [true, false, false, true, false, true, false, true, true] [7, 2, 4, 5, 2, 8, 4, 1, 1] [(0, 1), (0, 2), (3, 4), (5, 6), (7, 1), (8, 2)]
def spJ16Std (v : Nat) : Bool := ([false, true, false, false, true, false, true, true, true] : List Bool).getD v true
def spJ16SN : List SNode := [⟨[0, 5], 49, ex_spin7mGen⟩, ⟨[3, 2], 25, ex_spin5Gen⟩]
def spJ16C : Config GI := mkC
  [[[⟨0, -8⟩, 0], [0, 2], [0, ⟨0, -2⟩], [0, 0], [0, 0], [0, 0], [0, 0]],
   [[⟨0, 16⟩, ⟨0, 16⟩, 0, 0], [3, 0, 0, 0], [⟨0, 5⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[(-16), 0], [⟨0, -16⟩, 0], [0, 8], [0, ⟨0, 8⟩], [0, 0]],
   [[8, 0, 0, 0], [⟨0, 8⟩, 0, 0, 0], [0, 8, 0, 0], [0, ⟨0, 8⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[8, 0]],
   [[4, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `-8192`). -/
def spJ16W : ExWitness spJ16Q spJ16Std spJ16SN where
  Q := spJ16C
  s := ⟨1, true⟩
  ss := [⟨1, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 9) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def spJ16P : LPat (fbSp 16) spJ16Q where
  nV := 9
  τ v := ([0, 1, 2, 2, 3, 0, 5, 0, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, false, true, true] : List Bool).getD v false
  σ e := ([0, 1, 2, 4, 0, 0] : List Nat).getD e 0
  fwd e := ([true, true, true, true, true, true] : List Bool).getD e true
  ρ v := ([.soV 7, .uspF 1, .uspF 2, .soV 5, .uspF 1, .so7S, .uspF 2, .soV 1, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 2, 3, 3, 0, 0] : List Nat).getD v 0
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

theorem spJ16_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hU : D4Uniform fs c) (hR : Realizes (fbSp 16) fs c) :
    HasHiggsWitness fs c := by
  refine et_member spJ16P spJ16W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [spJ16SN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  rcases hsn with rfl | rfl
  · refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine tk_sn5 _ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Witness for `(fbSp 22)` (F022: semisimple `USp(4)` arm, two spinor arms). -/
def spJ22Q : OSQ := mkQ [true, false, false, true, false, true, false, true] [7, 2, 4, 5, 2, 8, 4, 1] [(5, 1), (0, 2), (3, 4), (5, 6), (7, 2)]
def spJ22Std (v : Nat) : Bool := ([false, true, false, false, true, false, true, true] : List Bool).getD v true
def spJ22SN : List SNode := [⟨[0, 5], 49, ex_spin7mGen⟩, ⟨[3, 2], 25, ex_spin5Gen⟩]
def spJ22C : Config GI := mkC
  [[[2, 0], [⟨0, 2⟩, 0], [0, 2], [0, ⟨0, 2⟩], [0, 0], [0, 0], [0, 0], [0, 0]],
   [[⟨-1, 4⟩, ⟨0, 4⟩, 0, 0], [⟨-3, -1⟩, (-4), 0, 0], [⟨0, -3⟩, ⟨0, -4⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[(-4), 0], [⟨0, -4⟩, 0], [0, 2], [0, ⟨0, 2⟩], [0, 0]],
   [[2, 0, 0, 0], [0, 2, 0, 0], [0, ⟨0, 2⟩, 0, 0], [⟨0, 2⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[⟨1, 1⟩, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `-64*I`). -/
def spJ22W : ExWitness spJ22Q spJ22Std spJ22SN where
  Q := spJ22C
  s := ⟨1, true⟩
  ss := [⟨1, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 8) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def spJ22P : LPat (fbSp 22) spJ22Q where
  nV := 8
  τ v := ([0, 1, 2, 2, 3, 0, 5, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, false, true] : List Bool).getD v false
  σ e := ([0, 1, 2, 4, 0] : List Nat).getD e 0
  fwd e := ([true, true, true, true, true] : List Bool).getD e true
  ρ v := ([.soV 7, .uspF 1, .uspF 2, .soV 5, .uspF 1, .so7S, .uspF 2, .soV 1] : List Role).getD v .g2F
  rep v := ([1, 0, 1, 2, 2, 0, 3, 0] : List Nat).getD v 0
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

theorem spJ22_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hU : D4Uniform fs c) (hR : Realizes (fbSp 22) fs c) :
    HasHiggsWitness fs c := by
  refine et_member spJ22P spJ22W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [spJ22SN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  rcases hsn with rfl | rfl
  · refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine tk_sn5 _ ?_ ?_ ?_ ?_ ?_ <;> decide

/-! ## F017, F026 (`f017.py`)

`SO(7)[SU(2)+½2, USp(4)[USp(4){F/Λ²}[…]], USp(4){S/F}[SO(4)]]`.  The spinor arm carries a maximal
isotropic `8 × 4` block `D` (`DᵀD = 0`, no leg, the `SO(4)` is not used); for one of the two families
of maximal isotropic subspaces its `Spin(7)` moment is **semisimple** of rank `2`, `h = p ∧ q` (in the
triality frame where `Spin(7)` fixes `ε₀` the `so(8)` moment is `g' ∧ k'` of type `[3, 1⁵]`, and its
compression to `ε₀^⊥` is non-degenerate when `k'·ε₀ ≠ 0`).  With `r ⟂ p, q`, `r·r = −q·q`:
`k = q + r`, `k' = q − r` are isotropic and `h = e + f`, `e = p ∧ ½k` (the `SU(2)` arm, Gram matrix
cancelled by the half fundamental), `f = p ∧ ½k'` (the `USp(4)` arm, Gram matrix cancelled by a
rank-`1` block to the `SO(5)` copy of the next `USp(4)`).  Invariant `tr(e f) ≠ 0`. -/

/-- Witness for `(fbSp 17)` (F017: `so(3)` witness, semisimple spinor arm (maximal isotropic block), two nilpotent arms). -/
def spJ17Q : OSQ := mkQ [true, false, false, true, true, false, true] [7, 2, 4, 5, 8, 4, 1] [(0, 1), (0, 2), (3, 2), (4, 5), (6, 1)]
def spJ17Std (v : Nat) : Bool := ([false, true, true, true, false, true, true] : List Bool).getD v true
def spJ17SN : List SNode := [⟨[0, 4], 49, ex_spin7mGen⟩]
def spJ17C : Config GI := mkC
  [[[0, (-2)], [0, (-2)], [4, 0], [0, 0], [0, 0], [0, 1], [0, ⟨0, 3⟩]],
   [[0, (-2), 0, 0], [0, (-2), 0, 0], [4, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, (-1), 0, 0], [0, ⟨0, -3⟩, 0, 0]],
   [[0, 0, 0, 0], [⟨0, -4⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[4, 0, 0, 0], [⟨0, 4⟩, 0, 0, 0], [0, 4, 0, 0], [0, ⟨0, 4⟩, 0, 0], [0, 0, 4, 0], [0, 0, 0, 4], [0, 0, ⟨0, 4⟩, 0], [0, 0, 0, ⟨0, 4⟩]],
   [[⟨0, 4⟩, 0]]]
/-- Higgs-branch witness (invariant value `-512`). -/
def spJ17W : ExWitness spJ17Q spJ17Std spJ17SN where
  Q := spJ17C
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 7) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def spJ17P : LPat (fbSp 17) spJ17Q where
  nV := 7
  τ v := ([0, 1, 2, 3, 0, 5, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, true] : List Bool).getD v false
  σ e := ([0, 1, 2, 4, 0] : List Nat).getD e 0
  fwd e := ([true, true, false, true, true] : List Bool).getD e true
  ρ v := ([.soV 7, .uspF 1, .uspF 2, .soV 5, .so7S, .uspF 2, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 3, 0] : List Nat).getD v 0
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

theorem spJ17_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hU : D4Uniform fs c) (hR : Realizes (fbSp 17) fs c) :
    HasHiggsWitness fs c := by
  refine et_member spJ17P spJ17W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [spJ17SN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Witness for `(fbSp 26)` (F026: `so(3)` witness, semisimple spinor arm (maximal isotropic block), two nilpotent arms). -/
def spJ26Q : OSQ := mkQ [true, false, false, true, true, false, true] [7, 2, 4, 5, 8, 4, 1] [(0, 1), (0, 2), (3, 2), (4, 5), (6, 1)]
def spJ26Std (v : Nat) : Bool := ([false, true, true, true, false, true, true] : List Bool).getD v true
def spJ26SN : List SNode := [⟨[0, 4], 49, ex_spin7mGen⟩]
def spJ26C : Config GI := mkC
  [[[0, (-2)], [0, (-2)], [4, 0], [0, 0], [0, 0], [0, 1], [0, ⟨0, 3⟩]],
   [[0, (-2), 0, 0], [0, (-2), 0, 0], [4, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, (-1), 0, 0], [0, ⟨0, -3⟩, 0, 0]],
   [[0, 0, 0, 0], [⟨0, -4⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[4, 0, 0, 0], [⟨0, 4⟩, 0, 0, 0], [0, 4, 0, 0], [0, ⟨0, 4⟩, 0, 0], [0, 0, 4, 0], [0, 0, 0, 4], [0, 0, ⟨0, 4⟩, 0], [0, 0, 0, ⟨0, 4⟩]],
   [[⟨0, 4⟩, 0]]]
/-- Higgs-branch witness (invariant value `-512`). -/
def spJ26W : ExWitness spJ26Q spJ26Std spJ26SN where
  Q := spJ26C
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 7) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def spJ26P : LPat (fbSp 26) spJ26Q where
  nV := 7
  τ v := ([0, 1, 2, 3, 0, 6, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, true] : List Bool).getD v false
  σ e := ([0, 1, 2, 5, 0] : List Nat).getD e 0
  fwd e := ([true, true, false, true, true] : List Bool).getD e true
  ρ v := ([.soV 7, .uspF 1, .uspF 2, .soV 5, .so7S, .uspF 2, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 3, 0] : List Nat).getD v 0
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

theorem spJ26_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hU : D4Uniform fs c) (hR : Realizes (fbSp 26) fs c) :
    HasHiggsWitness fs c := by
  refine et_member spJ26P spJ26W ?_ (by decide) hfs hff hU hR
  intro sn hsn
  simp only [spJ26SN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

end N2.HU
