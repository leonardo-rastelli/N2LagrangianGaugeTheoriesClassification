import N2Classification.Higgsless.Spo.Members
import N2Classification.Higgsless.Spo2.Open

/-!
# S154, S173 in every realisation (`s11_`)

`scripts/s11/so12s.py`: the arm `USp(8) – SO(8) – …` only through its `USp(8)` (isotropic, in a
Lagrangian `F` of `ℂ⁸ ⊂ ℂ¹²`), the `USp(4)` arm isotropic in the complementary `G`, and the arm
`USp(8) – Spin(7)` through the spinor copy alone: its moment `M ∈ (∧²F ⊕ ∧²G) ∩ 𝔭`
(`𝔭 = spin(7)^⊥ ⊂ so(8)`, so the `Spin(7)` moment vanishes), `M = N_a + N_b`, `N_c = -M`,
`tr(N_c²) ≠ 0`.  No `SO(8)` pattern node: every realisation. -/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxRecDepth 100000

/-- Witness for `spoSk36` (S154: `SO(12)` with three isotropic/spinor arms). -/
def s11S154Q : OSQ := mkQ [true, false, false, false, true] [12, 4, 8, 8, 8] [(0, 1), (0, 2), (0, 3), (4, 3)]
def s11S154Std (v : Nat) : Bool := ([true, true, true, true, false] : List Bool).getD v true
def s11S154SN : List SNode := [⟨[4], 49, ex_spin7sGen⟩]
def s11S154C : Config GI := mkC
  [[[0, 2, 0, 0], [0, ⟨0, -2⟩, 0, 0], [0, 0, 0, 2], [0, 0, 0, ⟨0, -2⟩], [0, 0, (-2), 0], [0, 0, ⟨0, 2⟩, 0], [(-2), 0, 0, 0], [⟨0, -2⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 1, 0, 0, 0, 0, 0, 0], [0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0], [0, 0, (-4), 0, 0, 0, 0, 0], [0, 0, ⟨0, -4⟩, 0, 0, 0, 0, 0], [(-4), 0, 0, 0, 0, 0, 0, 0], [⟨0, 4⟩, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[0, ⟨0, 1⟩, 0, 0, 0, ⟨0, 2⟩, 0, 0], [0, (-1), 0, 0, 0, 2, 0, 0], [0, 0, 0, ⟨0, 1⟩, 0, 0, 0, ⟨0, 2⟩], [0, 0, 0, (-1), 0, 0, 0, 2], [0, 0, ⟨0, -4⟩, 0, 0, 0, ⟨0, -2⟩, 0], [0, 0, 4, 0, 0, 0, (-2), 0], [⟨0, -4⟩, 0, 0, 0, ⟨0, -2⟩, 0, 0, 0], [(-4), 0, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[0, 1, 0, 0, 0, 2, 0, 0], [0, ⟨0, 1⟩, 0, 0, 0, ⟨0, -2⟩, 0, 0], [0, 0, 0, 1, 0, 0, 0, 2], [0, 0, 0, ⟨0, 1⟩, 0, 0, 0, ⟨0, -2⟩], [0, 0, (-4), 0, 0, 0, (-2), 0], [0, 0, ⟨0, -4⟩, 0, 0, 0, ⟨0, 2⟩, 0], [(-4), 0, 0, 0, (-2), 0, 0, 0], [⟨0, 4⟩, 0, 0, 0, ⟨0, -2⟩, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `-512`). -/
def s11S154W : ExWitness s11S154Q s11S154Std s11S154SN where
  Q := s11S154C
  s := ⟨2, true⟩
  ss := [⟨2, false⟩, ⟨2, true⟩, ⟨2, false⟩]
  flat := exflat_of_B (nV := 5) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def s11S154P : LPat spoSk36 s11S154Q where
  nV := 5
  τ v := ([0, 1, 2, 6, 7] : List Nat).getD v 0
  virt v := ([false, false, false, false, false] : List Bool).getD v false
  σ e := ([0, 1, 5, 6] : List Nat).getD e 0
  fwd e := ([true, true, true, false] : List Bool).getD e true
  ρ v := ([.soV 12, .uspF 2, .uspF 4, .uspF 4, .so7S] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3] : List Nat).getD v 0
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

theorem s11S154_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes spoSk36 fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  refine s11S154P.exWitness D hfs hff hD (s11S154P.uni_of_single D (by unfold LPat.Single4; decide)) s11S154W ?_ (by decide)
  intro sn hsn
  simp only [s11S154SN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine et_sn7s _ ?_ ?_ ?_ <;> decide

/-- Witness for `spoSk40` (S173: as S154). -/
def s11S173Q : OSQ := mkQ [true, false, false, false, true] [12, 4, 8, 8, 8] [(0, 1), (0, 2), (0, 3), (4, 3)]
def s11S173Std (v : Nat) : Bool := ([true, true, true, true, false] : List Bool).getD v true
def s11S173SN : List SNode := [⟨[4], 49, ex_spin7sGen⟩]
def s11S173C : Config GI := mkC
  [[[0, 2, 0, 0], [0, ⟨0, -2⟩, 0, 0], [0, 0, 0, 2], [0, 0, 0, ⟨0, -2⟩], [0, 0, (-2), 0], [0, 0, ⟨0, 2⟩, 0], [(-2), 0, 0, 0], [⟨0, -2⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 1, 0, 0, 0, 0, 0, 0], [0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0], [0, 0, (-4), 0, 0, 0, 0, 0], [0, 0, ⟨0, -4⟩, 0, 0, 0, 0, 0], [(-4), 0, 0, 0, 0, 0, 0, 0], [⟨0, 4⟩, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[0, ⟨0, 1⟩, 0, 0, 0, ⟨0, 2⟩, 0, 0], [0, (-1), 0, 0, 0, 2, 0, 0], [0, 0, 0, ⟨0, 1⟩, 0, 0, 0, ⟨0, 2⟩], [0, 0, 0, (-1), 0, 0, 0, 2], [0, 0, ⟨0, -4⟩, 0, 0, 0, ⟨0, -2⟩, 0], [0, 0, 4, 0, 0, 0, (-2), 0], [⟨0, -4⟩, 0, 0, 0, ⟨0, -2⟩, 0, 0, 0], [(-4), 0, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
   [[0, 1, 0, 0, 0, 2, 0, 0], [0, ⟨0, 1⟩, 0, 0, 0, ⟨0, -2⟩, 0, 0], [0, 0, 0, 1, 0, 0, 0, 2], [0, 0, 0, ⟨0, 1⟩, 0, 0, 0, ⟨0, -2⟩], [0, 0, (-4), 0, 0, 0, (-2), 0], [0, 0, ⟨0, -4⟩, 0, 0, 0, ⟨0, 2⟩, 0], [(-4), 0, 0, 0, (-2), 0, 0, 0], [⟨0, 4⟩, 0, 0, 0, ⟨0, -2⟩, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `-512`). -/
def s11S173W : ExWitness s11S173Q s11S173Std s11S173SN where
  Q := s11S173C
  s := ⟨2, true⟩
  ss := [⟨2, false⟩, ⟨2, true⟩, ⟨2, false⟩]
  flat := exflat_of_B (nV := 5) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def s11S173P : LPat spoSk40 s11S173Q where
  nV := 5
  τ v := ([0, 1, 2, 7, 8] : List Nat).getD v 0
  virt v := ([false, false, false, false, false] : List Bool).getD v false
  σ e := ([0, 1, 6, 7] : List Nat).getD e 0
  fwd e := ([true, true, true, false] : List Bool).getD e true
  ρ v := ([.soV 12, .uspF 2, .uspF 4, .uspF 4, .so7S] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3] : List Nat).getD v 0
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

theorem s11S173_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes spoSk40 fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  refine s11S173P.exWitness D hfs hff hD (s11S173P.uni_of_single D (by unfold LPat.Single4; decide)) s11S173W ?_ (by decide)
  intro sn hsn
  simp only [s11S173SN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine et_sn7s _ ?_ ?_ ?_ <;> decide

end N2.HU
