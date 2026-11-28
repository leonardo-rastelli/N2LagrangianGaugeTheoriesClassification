import N2Classification.Higgsless.Mixed.TrunkIns4
import N2Classification.Higgsless.Mixed.HardData

/-!
# The hard `USp(6)` end `#43` with partners `trkE1`, `trkE4` (`th3_`)

`… – USp(6)+½□ [SO(8), SO(7){F/V}[USp(4)+½□ [SO(4)]]]`, every even trunk length, every realisation.
Base pattern `th3_G43` on `trunk ea #43 0`: the chain-end leaves `mxChT0` at `SO(8)_a`, the trunk
edge `Y = mxY`, and the absorber of `scripts/trkhard2/b43hand.py` (`B43_1.pkl`): the `SO(7)` vector
blocks on `USp(6)` and `USp(4)`, the residual leaves `½ 6`, `½ 4`, and one `SO(4)` edge (a rank-one
block, isotropic on the `SO(4)` side).  `th3_trunk_witness4` lifts it to every even `L`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- `SO(7)` vector block on `USp(6)`. -/
def th3_V6 : Mat GI := (mkC [[[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, -4⟩, 0, 0],
  [0, ⟨0, 4⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, ⟨0, -2⟩, 0, 0, 0]]]) 0
/-- `SO(7)` vector block on `USp(4)`. -/
def th3_V4 : Mat GI := (mkC [[[0, 0, 0, 0], [0, 0, 0, 0], [4, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0],
  [0, 0, 0, 0], [0, (-2), 0, 0]]]) 0
/-- Leaf on `USp(6)`. -/
def th3_L6 : Mat GI := (mkC [[[⟨0, -2⟩, 0, 0, 0, 0, 0]]]) 0
/-- Leaf on `USp(4)`. -/
def th3_L4 : Mat GI := (mkC [[[⟨0, 4⟩, 0, 0, 0]]]) 0
/-- `SO(4)` block on `USp(4)`. -/
def th3_S4 : Mat GI := (mkC [[[0, 0, 0, 0], [0, 0, 0, 0], [0, ⟨0, 2⟩, 0, 0], [0, 0, 0, 0]]]) 0

/-- Base pattern for `#43`: nodes `SO(8)_a, USp(6)_b, SU(2)_a, USp(4)_a, SO(7), USp(4)_b`, two
leaves, the `SO(4)` node; the `SO(4)` edge last. -/
def th3_G43 : OSQ :=
  mkQ [true, false, false, false, true, false, true, true, true] [8, 6, 2, 4, 7, 4, 1, 1, 4]
    [(0, 1), (0, 2), (0, 3), (4, 1), (4, 5), (6, 1), (7, 5), (8, 5)]
/-- All nodes are ordinary. -/
def th3_Std43 (_ : Nat) : Bool := true
/-- Configuration. -/
def th3_C43 : Config GI := fun e =>
  if e < 3 then th3_C e else if e = 3 then th3_V6 else if e = 4 then th3_V4
  else if e = 5 then th3_L6 else if e = 6 then th3_L4 else th3_S4

/-- Witness for `#43`. -/
def th3_W43 : ExWitness th3_G43 th3_Std43 [] where
  Q := th3_C43
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩]
  flat := exflat_of_B (nV := 9) (by decide) (by decide +kernel)
  sflat := by intro sn h; simp at h
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

end N2.HU

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- **A family with `SO(4)` nodes from its base placement.** -/
theorem th3_fam4 {ea eb : Skeleton} {G : OSQ} {std : Nat → Bool} {sns : List SNode}
    (W : ExWitness G std sns) {L0 : LPat4 (trunk ea eb 0) G} (I : th3_TkIns4 L0 0)
    (hG : ∀ e < 3, G.dim (G.esp e) = ([6, 2, 4] : List Nat).getD e 0)
    (hQ : ∀ e < 3, W.Q e = th3_C e)
    (hws : W.s = ⟨0, true⟩) (hwss : W.ss = [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩])
    (hsn : ∀ sn ∈ sns, L0.SnOK4 std sn) (hcsN : ∀ sn ∈ sns, ∀ v ∈ sn.cs, v < L0.P.nV)
    (hcov : ∀ v < L0.nV, L0.real v = true → std v = false → ∃ sn ∈ sns, v ∈ sn.cs)
    (h8 : ∀ v < L0.P.nV, L0.P.is8 v = true → std v = true)
    (h4std : ∀ v < L0.nV, L0.P.nV ≤ v → L0.isF v = false → std v = true)
    (hsel : ∀ e < G.ne, L0.s8 e = decide (e < 3))
    {L : Nat} (hL : L % 2 = 0) {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes (trunk ea eb L) fs c) : HasHiggsWitness fs c := by
  let T : Nat → Nat → Mat GI := fun e l => if e < 3 then th3_T e l else W.Q e
  refine th3_trunk_witness4 I W hws hwss hsn hcsN hcov h8 h4std T ?_ ?_ ?_ ?_ ?_ hL hfs hff hR
  · intro e he hs l A hA
    have h3 : e < 3 := by have := hsel e he; rw [hs] at this; simpa using this
    simp only [T, h3, if_true]
    rw [hG e h3, hQ e h3]; exact th3_T_tr e l h3 hA
  · intro e he hs l a ha b hb
    have h3 : e < 3 := by have := hsel e he; rw [hs] at this; simpa using this
    rw [hG e h3] at ha hb
    simp only [T, h3, if_true]
    rw [hQ e h3]; exact th3_T_sp e l h3 ha hb
  · intro e he hs l
    have h3 : ¬ e < 3 := by have := hsel e he; rw [hs] at this; simpa using this
    simp only [T, h3, if_false]
  · intro l; simp only [T, show (0 : Nat) < 3 by omega, if_true]; rw [hQ 0 (by omega)]
    unfold th3_T; split <;> rfl
  · intro l A hA; rw [hQ 0 (by omega)]; exact mxY_good l hA

/-- End `#43`. -/
def th3_U43' : Skeleton := usp6Ends.getD 42 ⟨[], []⟩

/-- Ordinary part of the base placement: partner `trkE1`, end `#43`. -/
def th3_PE1_430 : LPat (trunk trkE1 th3_U43' 0) (th3_G43.take 7) where
  nV := 8
  τ v := ([0, 5, 1, 2, 6, 7, 5, 7] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, true, true] : List Bool).getD v false
  σ e := ([4, 0, 1, 5, 6, 0, 0] : List Nat).getD e 0
  fwd e := ([true, true, true, false, true, true, true] : List Bool).getD e true
  ρ v := ([.soV 8, .uspF 3, .uspF 1, .uspF 2, .soV 7, .uspF 2, .soV 1, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 4, 5, 6] : List Nat).getD v 0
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

/-- Base placement with the `SO(4)` node: partner `trkE1`, end `#43`. -/
def th3_PE1_43 : LPat4 (trunk trkE1 th3_U43' 0) th3_G43 where
  n₀ := 7
  P := th3_PE1_430
  nV := 9
  isF _ := false
  τ4 _ := 8
  σ4 _ := 7
  rep4 _ := 0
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

theorem th3_PE1_43_ins : th3_TkIns4 th3_PE1_43 0 where
  I := ⟨(by decide), (by decide), (by decide), (by decide), (by decide), (by decide), (by decide),
    (by decide), (by decide), (by decide), (by decide), (by decide)⟩
  he0n := by decide
  hσ4 := by decide

theorem th3_PE1_43_wit {L : Nat} (hL : L % 2 = 0) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (trunk trkE1 th3_U43' L) fs c) :
    HasHiggsWitness fs c :=
  th3_fam4 th3_W43 th3_PE1_43_ins (by decide) (fun e he => by simp [th3_W43, th3_C43, he]) rfl rfl
    (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ _ _ h => by simp [th3_Std43] at h)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (by decide) hL hfs hff hR

/-- Ordinary part of the base placement: partner `trkE4`, end `#43`. -/
def th3_PE4_430 : LPat (trunk trkE4 th3_U43' 0) (th3_G43.take 7) where
  nV := 8
  τ v := ([0, 4, 1, 2, 5, 6, 4, 6] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, true, true] : List Bool).getD v false
  σ e := ([3, 0, 1, 4, 5, 0, 0] : List Nat).getD e 0
  fwd e := ([true, true, true, false, true, true, true] : List Bool).getD e true
  ρ v := ([.soV 8, .uspF 3, .uspF 1, .uspF 2, .soV 7, .uspF 2, .soV 1, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 4, 5, 6] : List Nat).getD v 0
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

/-- Base placement with the `SO(4)` node: partner `trkE4`, end `#43`. -/
def th3_PE4_43 : LPat4 (trunk trkE4 th3_U43' 0) th3_G43 where
  n₀ := 7
  P := th3_PE4_430
  nV := 9
  isF _ := false
  τ4 _ := 7
  σ4 _ := 6
  rep4 _ := 0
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

theorem th3_PE4_43_ins : th3_TkIns4 th3_PE4_43 0 where
  I := ⟨(by decide), (by decide), (by decide), (by decide), (by decide), (by decide), (by decide),
    (by decide), (by decide), (by decide), (by decide), (by decide)⟩
  he0n := by decide
  hσ4 := by decide

theorem th3_PE4_43_wit {L : Nat} (hL : L % 2 = 0) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (trunk trkE4 th3_U43' L) fs c) :
    HasHiggsWitness fs c :=
  th3_fam4 th3_W43 th3_PE4_43_ins (by decide) (fun e he => by simp [th3_W43, th3_C43, he]) rfl rfl
    (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ _ _ h => by simp [th3_Std43] at h)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (by decide) hL hfs hff hR

/-- **End `#43` × `trkE1, trkE4`, every even `L`, every realisation.** -/
theorem th3_hard43 {ea : Skeleton} (hea : ea ∈ [trkE1, trkE4]) {L : Nat} (hL : L % 2 = 0)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes (trunk ea th3_U43' L) fs c) : HasHiggsWitness fs c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hea
  rcases hea with rfl | rfl
  · exact th3_PE1_43_wit hL hfs hff hR
  · exact th3_PE4_43_wit hL hfs hff hR

end N2.HU
