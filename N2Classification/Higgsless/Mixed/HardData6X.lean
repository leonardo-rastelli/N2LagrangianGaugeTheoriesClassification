import N2Classification.Higgsless.Mixed.HardData6W
import N2Classification.Higgsless.Mixed.Split4X

/-!
# End `#37` × `trkE1, trkE4` (`r6_`)

`… USp(6)+½□ [SO(8), SO(7){F/V}[USp(4){V/F}[USp(4){F/L2}[SO(4)]]]]`: the node `USp(4)_c` acts
through `Λ² = 5` (on `USp(4)_b`) and `4` (on its `SO(4)`), a `Spin(5)` node whose `USp(4)` copy
carries only the `SO(4)` edge, i.e. sits at an extra node (`isF`) of the `LPat4`.  The lift uses
`th3_trunk_witness4X` (`Mixed/Split4X.lean`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- **A rank-6 family from its base placement** (special copies anywhere). -/
theorem r6_fam4X {ea eb : Skeleton} {G : OSQ} {std : Nat → Bool} {sns : List SNode}
    (W : ExWitness G std sns) {L0 : LPat4 (trunk ea eb 0) G} (I : th3_TkIns4 L0 0)
    (hG : ∀ e < 3, G.dim (G.esp e) = ([6, 2, 4] : List Nat).getD e 0)
    (hQ : ∀ e < 3, W.Q e = r6_C e)
    (hws : W.s = ⟨0, true⟩) (hwss : W.ss = [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩])
    (hsn : ∀ sn ∈ sns, L0.SnOK4 std sn)
    (hcov : ∀ v < L0.nV, L0.real v = true → std v = false → ∃ sn ∈ sns, v ∈ sn.cs)
    (h8 : ∀ v < L0.P.nV, L0.P.is8 v = true → std v = true)
    (h4std : ∀ v < L0.nV, L0.P.nV ≤ v → L0.isF v = false → std v = true)
    (hsel : ∀ e < G.ne, L0.s8 e = decide (e < 3))
    {L : Nat} (hL : L % 2 = 0) {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes (trunk ea eb L) fs c) : HasHiggsWitness fs c := by
  let T : Nat → Nat → Mat GI := fun e l => if e < 3 then r6_T e l else W.Q e
  refine th3_trunk_witness4X I W hws hwss hsn hcov h8 h4std T ?_ ?_ ?_ ?_ ?_ hL hfs hff hR
  · intro e he hs l A hA
    have h3 : e < 3 := by have := hsel e he; rw [hs] at this; simpa using this
    simp only [T, h3, if_true]
    rw [hG e h3, hQ e h3]; exact r6_T_tr e l h3 hA
  · intro e he hs l a ha b hb
    have h3 : e < 3 := by have := hsel e he; rw [hs] at this; simpa using this
    rw [hG e h3] at ha hb
    simp only [T, h3, if_true]
    rw [hQ e h3]; exact r6_T_sp e l h3 ha hb
  · intro e he hs l
    have h3 : ¬ e < 3 := by have := hsel e he; rw [hs] at this; simpa using this
    simp only [T, h3, if_false]
  · intro l; simp only [T, show (0 : Nat) < 3 by omega, if_true]; rw [hQ 0 (by omega)]
    by_cases h0 : l = 0
    · simp [r6_T, h0]
    · simp [r6_T, h0]
  · intro l A hA; rw [hQ 0 (by omega)]; exact r6_Y_good l hA

/-- Witness configuration on `#37` (+ partner tail). -/
def r6_Q37 (tail : List (Mat GI)) : Config GI := fun e =>
  if e < 3 then r6_C e else ([r6_V6, r6_V4, r6_W, r6_ell] ++ tail).getD (e - 3) (fun _ _ => 0)

/-- The `Spin(5)` node `USp(4)_c` of `#37`. -/
def r6_SNc (a b : Nat) : SNode := ⟨[a, b], 25, ex_spin5Gen⟩

/-- `trkE1 × #37`: nodes `SO(8)_a, USp(6)_b, SU(2)_a, USp(4)_a, SO(7), USp(4)_b, SO(5)_c`, leaf,
`SO(5)_a, SU(2)_d', SO(3)_e'`; extra: the `USp(4)` copy of `USp(4)_c` (`11`), its `SO(4)` (`12`). -/
def r6_G1_37 : OSQ :=
  mkQ [true, false, false, false, true, false, true, true, true, false, true, false, true]
    [8, 6, 2, 4, 7, 4, 5, 1, 5, 2, 3, 4, 4]
    [(0, 1), (0, 2), (0, 3), (4, 1), (4, 5), (6, 5), (7, 1), (8, 9), (10, 9), (12, 11)]
def r6_Std1_37 (v : Nat) : Bool := !(v == 3 || v == 6 || v == 8 || v == 11)

def r6_W1_37 : ExWitness r6_G1_37 r6_Std1_37 [r6_SNc 6 11, r6_SNa 8] where
  Q := r6_Q37 [r6_W5, r6_S3A, r6_ZB]
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩]
  flat := exflat_of_B (nV := 13) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

/-- `trkE4 × #37`: nodes `0, …, 7` as above; extra: `USp(4)_c` (`8`), its `SO(4)` (`9`), the partner
`SO(4)` (`10`). -/
def r6_G4_37 : OSQ :=
  mkQ [true, false, false, false, true, false, true, true, false, true, true]
    [8, 6, 2, 4, 7, 4, 5, 1, 4, 4, 4]
    [(0, 1), (0, 2), (0, 3), (4, 1), (4, 5), (6, 5), (7, 1), (9, 8), (10, 3)]
def r6_Std4_37 (v : Nat) : Bool := !(v == 6 || v == 8)

def r6_W4_37 : ExWitness r6_G4_37 r6_Std4_37 [r6_SNc 6 8] where
  Q := r6_Q37 [r6_ZB, r6_ZA]
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩]
  flat := exflat_of_B (nV := 11) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

/-- Ordinary part: `trkE1`, end `#37`. -/
def r6_PE1_370 : LPat (trunk trkE1 r6_U37 0) (r6_G1_37.take 9) where
  nV := 11
  τ v := ([0, 5, 1, 2, 6, 7, 8, 5, 2, 3, 4] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, false, true, false, false, false] :
    List Bool).getD v false
  σ e := ([4, 0, 1, 5, 6, 7, 0, 2, 3] : List Nat).getD e 0
  fwd e := ([true, true, true, false, true, false, true, true, false] : List Bool).getD e true
  ρ v := ([.soV 8, .uspF 3, .uspF 1, .uspF 2, .soV 7, .uspF 2, .soV 5, .soV 1, .soV 5, .uspF 1,
    .soV 3] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 4, 5, 0, 7, 7, 8] : List Nat).getD v 0
  wf := th3_take_wf (mkQ_wf _ _ _ (by decide) (by decide)) (by decide)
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

/-- Placement: `trkE1`, end `#37` (extra: `USp(4)_c`'s `USp(4)` copy and its `SO(4)`). -/
def r6_PE1_37 : LPat4 (trunk trkE1 r6_U37 0) r6_G1_37 where
  n₀ := 9
  P := r6_PE1_370
  nV := 13
  isF v := v == 11
  τ4 v := if v = 11 then 8 else 9
  σ4 _ := 8
  rep4 _ := 9
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  n₀_le := by decide
  nV_le := by decide
  e_so := by decide
  e_sp := by decide
  e_sk := by decide
  σ4_inj := by decide
  n_4 := by decide
  n_F := by decide
  n_sd := by decide

theorem r6_PE1_37_ins : th3_TkIns4 r6_PE1_37 0 where
  I := ⟨(by decide), (by decide), (by decide), (by decide), (by decide), (by decide), (by decide),
    (by decide), (by decide), (by decide), (by decide), (by decide)⟩
  he0n := by decide
  hσ4 := by decide

theorem r6_PE1_37_wit {L : Nat} (hL : L % 2 = 0) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (trunk trkE1 r6_U37 L) fs c) :
    HasHiggsWitness fs c := by
  have hcv : ∀ v < 13, r6_Std1_37 v = false → v ∈ (r6_SNc 6 11).cs ∨ v ∈ (r6_SNa 8).cs := by decide
  refine r6_fam4X r6_W1_37 r6_PE1_37_ins (by decide) (fun e he => by simp [r6_W1_37, r6_Q37, he])
    rfl rfl ?_ ?_ (by decide) (by decide) (by decide) hL hfs hff hR
  · intro sn h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact so4_sn5 r6_PE1_37 (a := 6) (b := 11) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact so4_sn5 r6_PE1_37 (a := 8) (b := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro v hv _ hs
    rcases hcv v hv hs with h | h
    · exact ⟨r6_SNc 6 11, by simp, h⟩
    · exact ⟨r6_SNa 8, by simp, h⟩

/-- Ordinary part: `trkE4`, end `#37`. -/
def r6_PE4_370 : LPat (trunk trkE4 r6_U37 0) (r6_G4_37.take 7) where
  nV := 8
  τ v := ([0, 4, 1, 2, 5, 6, 7, 4] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, false, true] : List Bool).getD v false
  σ e := ([3, 0, 1, 4, 5, 6, 0] : List Nat).getD e 0
  fwd e := ([true, true, true, false, true, false, true] : List Bool).getD e true
  ρ v := ([.soV 8, .uspF 3, .uspF 1, .uspF 2, .soV 7, .uspF 2, .soV 5, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 4, 5, 0] : List Nat).getD v 0
  wf := th3_take_wf (mkQ_wf _ _ _ (by decide) (by decide)) (by decide)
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

/-- Placement: `trkE4`, end `#37` (extra: `USp(4)_c`'s copy, both `SO(4)` nodes). -/
def r6_PE4_37 : LPat4 (trunk trkE4 r6_U37 0) r6_G4_37 where
  n₀ := 7
  P := r6_PE4_370
  nV := 11
  isF v := v == 8
  τ4 v := if v = 8 then 7 else if v = 9 then 8 else 3
  σ4 e := if e = 7 then 7 else 2
  rep4 _ := 7
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  n₀_le := by decide
  nV_le := by decide
  e_so := by decide
  e_sp := by decide
  e_sk := by decide
  σ4_inj := by decide
  n_4 := by decide
  n_F := by decide
  n_sd := by decide

theorem r6_PE4_37_ins : th3_TkIns4 r6_PE4_37 0 where
  I := ⟨(by decide), (by decide), (by decide), (by decide), (by decide), (by decide), (by decide),
    (by decide), (by decide), (by decide), (by decide), (by decide)⟩
  he0n := by decide
  hσ4 := by decide

theorem r6_PE4_37_wit {L : Nat} (hL : L % 2 = 0) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (trunk trkE4 r6_U37 L) fs c) :
    HasHiggsWitness fs c := by
  have hcv : ∀ v < 11, r6_Std4_37 v = false → v ∈ (r6_SNc 6 8).cs := by decide
  refine r6_fam4X r6_W4_37 r6_PE4_37_ins (by decide) (fun e he => by simp [r6_W4_37, r6_Q37, he])
    rfl rfl ?_ ?_ (by decide) (by decide) (by decide) hL hfs hff hR
  · intro sn h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h
    exact so4_sn5 r6_PE4_37 (a := 6) (b := 8) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro v hv _ hs
    exact ⟨r6_SNc 6 8, List.mem_singleton_self _, hcv v hv hs⟩

/-- **End `#37` × `trkE1, trkE4`, every even `L`, every realisation.** -/
theorem r6_hard37 {ea : Skeleton} (hea : ea ∈ [trkE1, trkE4]) {L : Nat} (hL : L % 2 = 0)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes (trunk ea r6_U37 L) fs c) : HasHiggsWitness fs c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hea
  rcases hea with rfl | rfl
  · exact r6_PE1_37_wit hL hfs hff hR
  · exact r6_PE4_37_wit hL hfs hff hR

end N2.HU
