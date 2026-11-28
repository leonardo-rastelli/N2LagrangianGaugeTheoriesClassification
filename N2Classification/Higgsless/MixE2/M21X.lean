import N2Classification.Higgsless.Cover.EoM21
import N2Classification.Higgsless.Spo2.Open

/-!
# Member 21 in every realisation (`mx2_m21`)

`scripts/higgsless_mixe2/m21x.py`.  Pattern `SO(11)[USp(4) + ½4, USp(6)[SO(5)], USp(8) + ½8 [SO(8)]]`:
the `SO(8)` node carries one pattern edge (a block of rank `1`), so no uniformity is needed
(`LPat.uni_of_single`).  The witness lies in an `so(3)` of the centre: `N_c = h = i e₀ ∧ e₁`
(semisimple of rank `2`), `N_a = −e`, `N_b = −f` with `h = e + f`, `e = ½ e₀ ∧ (i e₁ + e₂)`,
`f = ½ e₀ ∧ (i e₁ − e₂)` nilpotent.  Each arm is `g tᵀ + k yᵀ` (`g·g = −1`, `k` isotropic,
`g·k = 0`, `ω(t, y) = 1`), with moment `g ∧ k` and Gram matrix `(g·g) t tᵀ`, cancelled by the
half fundamental `t` (arm `a`) or by a rank-`1` block to the `SO` leaf (arms `b`, `c`); arm `c` has
`Q = e₀ e₀ᵀ + i e₁ e₁ᵀ`, Gram matrix `E₀₀ − E₁₁`, cancelled by the `SO(8)` block `i e₀ e₀ᵀ` and
the half fundamental `e₁`.  Invariant `tr(N_c²) ≠ 0`. -/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxRecDepth 100000

/-- Witness for `eoM21Sk` (member 21: an `so(3)` of the centre; the `SO(8)` node through one edge). -/
def mx2M21XQ : OSQ := mkQ [true, false, false, true, false, true, true, true] [11, 4, 6, 5, 8, 8, 1, 1] [(0, 1), (0, 2), (3, 2), (0, 4), (5, 4), (6, 1), (7, 4)]
def mx2M21XStd (v : Nat) : Bool := ([true, true, true, true, true, true, true, true] : List Bool).getD v true
def mx2M21XSN : List SNode := []
def mx2M21XC : Config GI := mkC
  [[[⟨0, -2⟩, 0, 0, 0], [0, 1, 0, 0], [0, ⟨0, -1⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[⟨0, -2⟩, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, ⟨0, 1⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
   [[2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
   [[2, 0, 0, 0, 0, 0, 0, 0], [0, ⟨0, 2⟩, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[⟨0, 2⟩, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[2, 0, 0, 0]],
   [[0, 2, 0, 0, 0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `32`). -/
def mx2M21XW : ExWitness mx2M21XQ mx2M21XStd mx2M21XSN where
  Q := mx2M21XC
  s := ⟨3, true⟩
  ss := [⟨3, false⟩, ⟨3, true⟩, ⟨3, false⟩]
  flat := exflat_of_B (nV := 8) (by decide) (by decide +kernel)
  sflat := by intro sn h; simp only [mx2M21XSN, List.not_mem_nil] at h
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def mx2M21XP : LPat eoM21Sk mx2M21XQ where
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

/-- **Member 21 has a Higgs witness in every realisation.** -/
theorem mx2M21X_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes eoM21Sk fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  refine mx2M21XP.exWitness D hfs hff hD (mx2M21XP.uni_of_single D (by unfold LPat.Single4; decide)) mx2M21XW ?_ (by decide)
  intro sn hsn; simp only [mx2M21XSN, List.not_mem_nil] at hsn

end N2.HU
