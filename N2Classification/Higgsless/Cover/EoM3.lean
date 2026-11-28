import N2Classification.Higgsless.Cover.EoBasic

/-!
# `Ẽ` member 3 (`eo_`)

`SO(7)[SU(2){S/F}, USp(4)[USp(4){F/L2}[SO(4)]]²]`: the member-9 configuration
(`scripts/etopen/m3.py`) conjugated by an orthogonal `g ∈ O(7, ℚ(i))` (Witt extension) that carries
the `SU(2)` moment `M₀` to `(1-i) · π(W₀)`, `π(W₀)` the `spin(7)` image of the spinor moment of an
isotropic pair `W₀`; overall scale `80`.  Certified by `tr(M₁ M₂ M₁ M₂)`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxRecDepth 100000

/-- Member 3: `SO(7)[SU(2){S/F}, USp(4)[USp(4){F/L2}[SO(4)]], USp(4)[USp(4){F/L2}[SO(4)]]]`. -/
def eoM3Sk : Skeleton := ⟨[⟨.fac (.B 3), 5, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 3, 0⟩, ⟨.so4, 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.C 2), 3, 0⟩, ⟨.so4, 2, 0⟩], [⟨0, 1, .S, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .L2, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨0, 5, .V, .F, true⟩, ⟨5, 6, .F, .L2, true⟩, ⟨6, 7, .F, .V, true⟩]⟩

/-- Witness for `eoM3`. -/
def eoM3WQ : OSQ := mkQ [true, true, false, false, true, false, true, false, true, false, true] [7, 8, 2, 4, 5, 4, 5, 4, 4, 4, 4] [(1, 2), (0, 3), (4, 3), (0, 5), (6, 5), (8, 7), (10, 9)]
/-- Ordinary nodes of `eoM3WQ`. -/
def eoM3WStd (v : Nat) : Bool := ([false, false, true, true, false, true, false, false, true, false, true] : List Bool).getD v true
/-- Special nodes of `eoM3WQ`. -/
def eoM3WSN : List SNode := [⟨[0, 1], 49, ex_spin7mGen⟩, ⟨[4, 7], 25, ex_spin5Gen⟩, ⟨[6, 9], 25, ex_spin5Gen⟩]
/-- Configuration. -/
def eoM3WC : Config GI := mkC
  [[[⟨80, -80⟩, 0], [⟨80, 80⟩, 0], [0, 80], [0, ⟨0, 80⟩], [0, 0], [0, 0], [0, 0], [0, 0]],
   [[0, ⟨20, 20⟩, 0, 0], [160, 0, 0, 120], [⟨0, 160⟩, 0, 0, ⟨0, 200⟩], [0, ⟨20, -20⟩, 0, 0], [0, (-80), (-80), 0], [0, ⟨-10, 10⟩, 0, 0], [0, ⟨10, 10⟩, 0, 0]],
   [[80, 0, 0, 160], [0, ⟨0, 80⟩, ⟨0, 80⟩, 0], [⟨0, 80⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, ⟨20, 20⟩, 0, 0], [160, 0, 0, (-120)], [⟨0, 160⟩, 0, 0, ⟨0, -200⟩], [0, ⟨-20, 20⟩, 0, 0], [0, 80, (-80), 0], [0, ⟨10, -10⟩, 0, 0], [0, ⟨-10, -10⟩, 0, 0]],
   [[(-80), 0, 0, 160], [0, ⟨0, -80⟩, ⟨0, 80⟩, 0], [⟨0, 80⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 0, ⟨0, -80⟩, 80], [(-80), ⟨0, 80⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 0, ⟨0, 80⟩, 80], [80, ⟨0, 80⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `⟨0, -6710886400000000⟩`). -/
def eoM3W : ExWitness eoM3WQ eoM3WStd eoM3WSN where
  Q := eoM3WC
  s := ⟨1, true⟩
  ss := [⟨1, false⟩, ⟨3, true⟩, ⟨3, false⟩, ⟨1, true⟩, ⟨1, false⟩, ⟨3, true⟩, ⟨3, false⟩]
  flat := exflat_of_B (nV := 11) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

theorem eoM3WQ_wf : eoM3WQ.WF := mkQ_wf _ _ _ (by decide) (by decide)

/-- Placement of the ordinary part. -/
def eoM3P0 : LPat eoM3Sk (eoM3WQ.take 5) where
  nV := 7
  τ v := ([0, 0, 1, 2, 3, 5, 6] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, false] : List Bool).getD v false
  σ e := ([0, 1, 2, 4, 5] : List Nat).getD e 0
  fwd e := ([true, true, false, true, false] : List Bool).getD e true
  ρ v := ([.soV 7, .so7S, .uspF 1, .uspF 2, .soV 5, .uspF 2, .soV 5] : List Role).getD v .g2F
  rep v := ([1, 0, 0, 1, 2, 3, 4] : List Nat).getD v 0
  wf := by
    refine ⟨fun e he => ?_, fun v hv => ?_⟩
    · revert e; decide
    · exact eoM3WQ_wf.usp_even v hv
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
def eoM3P : LPat4 eoM3Sk eoM3WQ where
  n₀ := 5
  P := eoM3P0
  nV := 11
  isF v := ([false, false, false, false, false, false, false, true, false, true, false] : List Bool).getD v false
  τ4 v := ([0, 0, 0, 0, 0, 0, 0, 3, 4, 6, 7] : List Nat).getD v 0
  σ4 e := ([0, 0, 0, 0, 0, 3, 6] : List Nat).getD e 0
  rep4 v := ([0, 0, 0, 0, 0, 0, 0, 5, 0, 6, 0] : List Nat).getD v 0
  wf := eoM3WQ_wf
  n₀_le := by decide
  nV_le := by decide
  e_so := by decide
  e_sp := by decide
  e_sk := by decide
  σ4_inj := by decide
  n_4 := by decide
  n_F := by decide
  n_sd := by decide

theorem eoM3_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hU : D4Uniform fs c) (hR : Realizes eoM3Sk fs c) :
    HasHiggsWitness fs c := by
  refine so4_member eoM3P eoM3W ?_ (by decide) (by decide) hfs hff hU hR
  intro sn hsn
  simp only [eoM3WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  rcases hsn with rfl | rfl | rfl
  · refine eo_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine so4_sn5 _ ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine so4_sn5 _ ?_ ?_ ?_ ?_ ?_ <;> decide

end N2.HU
