import N2Classification.Higgsless.Cover.So4Pat

/-!
# `Ẽ` members with essential `SO(4)` nodes (`so4_`)

Witnesses placed by `LPat4` (`Cover/So4Pat.lean`).

**Member 12** (`members.json`), `SO(8)[USp(4)[SO(4)], USp(4)[SO(4)], USp(4)[SO(4)]]`
(`etOpenSk[2]`).  Each arm is `A_k` (`SO(8) – USp(4)`) and `B_k` (`SO(4) – USp(4)`): the columns
`1, 3` of `A_k` span an isotropic plane orthogonal to all columns, `B_k` is supported on the
columns `0, 2` with `B_kᵀ B_k = -A_kᵀ A_k`, so the `SO(4)` and `USp(4)` F-terms vanish; the
`SO(8)` moment maps `M_k = A_k J A_kᵀ` are nilpotent of type `[3,3,1,1]` with `M₁ + M₂ + M₃ = 0`
and `tr(M₁M₂M₁M₂) = 4` (`scripts/so4/w12.py`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxRecDepth 100000

/-- Member 12: `SO(8)[USp(4)[SO(4)]³]`. -/
def so4M12Sk : Skeleton := ⟨[⟨.fac (.D 4), 6, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 2, 0⟩], [⟨0, 1, .V, .F, true⟩, ⟨1, 2, .F, .V, true⟩, ⟨0, 3, .V, .F, true⟩, ⟨3, 4, .F, .V, true⟩, ⟨0, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩]⟩

/-- The quiver: `SO(8)`, three `USp(4)`, three `SO(4)`; the `SO(4)` edges last. -/
def so4M12Q : OSQ := mkQ [true, false, false, false, true, true, true] [8, 4, 4, 4, 4, 4, 4]
  [(0, 1), (0, 2), (0, 3), (4, 1), (5, 2), (6, 3)]

def so4M12C : Config GI := mkC
  [[[(-1), 0, 0, 0], [0, (-1), 0, 0], [0, 0, 0, 1], [0, 0, 0, 0], [0, 0, ⟨0, -1⟩, 0], [0, ⟨0, -1⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, ⟨0, 1⟩]],
   [[0, 0, (-1), 0], [0, 1, 0, 0], [0, 0, 0, 0], [0, ⟨0, 1⟩, 0, 0], [⟨0, -1⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, (-1)], [0, 0, 0, ⟨0, -1⟩]],
   [[1, 0, (-1), 0], [0, 0, 0, 1], [0, 1, 0, 1], [0, ⟨0, 1⟩, 0, ⟨0, 1⟩], [0, 0, ⟨0, 1⟩, 0], [0, ⟨0, -1⟩, 0, 0], [0, (-1), 0, 0], [0, 0, 0, ⟨0, 1⟩]],
   [[⟨0, 1⟩, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[1, 0, 0, 0], [0, 0, ⟨0, 1⟩, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[⟨0, 1⟩, 0, ⟨0, -1⟩, 0], [0, 0, 1, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]

theorem so4M12Q_wf : so4M12Q.WF := mkQ_wf _ _ _ (by decide) (by decide)

/-- The witness: `tr(M₁ M₂ M₁ M₂) = 4`. -/
def so4M12W : ExWitness so4M12Q (fun _ => true) [] where
  Q := so4M12C
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨1, true⟩, ⟨1, false⟩, ⟨0, true⟩, ⟨0, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 7) (by decide) (by decide +kernel)
  sflat := by decide
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

/-- The ordinary part (the first three edges). -/
def so4M12P0 : LPat so4M12Sk (so4M12Q.take 3) where
  nV := 4
  τ v := ([0, 1, 3, 5] : List Nat).getD v 0
  virt _ := false
  σ e := ([0, 2, 4] : List Nat).getD e 0
  fwd _ := true
  ρ v := ([.soV 8, .uspF 2, .uspF 2, .uspF 2] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2] : List Nat).getD v 0
  wf := by
    refine ⟨fun e he => ?_, fun v hv => ?_⟩
    · revert e; decide
    · exact so4M12Q_wf.usp_even v hv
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

/-- The pattern with its three `SO(4)` nodes. -/
def so4M12P : LPat4 so4M12Sk so4M12Q where
  n₀ := 3
  P := so4M12P0
  nV := 7
  isF _ := false
  τ4 v := ([0, 0, 0, 0, 2, 4, 6] : List Nat).getD v 0
  σ4 e := ([0, 0, 0, 1, 3, 5] : List Nat).getD e 0
  rep4 _ := 0
  wf := so4M12Q_wf
  n₀_le := by decide
  nV_le := by decide
  e_so := by decide
  e_sp := by decide
  e_sk := by decide
  σ4_inj := by decide
  n_4 := by decide
  n_F := by decide
  n_sd := by decide

/-- **Member 12 has a Higgs-branch witness.** -/
theorem so4M12_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hU : D4Uniform fs c) (hR : Realizes so4M12Sk fs c) :
    HasHiggsWitness fs c :=
  so4_member so4M12P so4M12W (by simp) (by decide) (by decide) hfs hff hU hR

end N2.HU
