import N2Classification.Higgsless.Mixed.HardData6

/-!
# The rank-6 trunk ends `#34`, `#37` with partners `trkE1`, `trkE4` (`r6_`)

Base patterns on `trunk ea eb 0`: nodes `SO(8)_a, USp(6)_b, SU(2)_a, USp(4)_a` (edges `0, 1, 2`:
the trunk block `r6_Y`, the partner blocks `r6_X2`, `r6_X4`, transported by `r6_X2t`, `r6_X4t`),
then the end and the partner tails (`Mixed/HardData6.lean`, `scripts/rank6/r6_final.py`).
`th3_trunk_witness4` lifts every base witness to every even trunk length and every realisation.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The three edges at `SO(8)_a`. -/
def r6_C (e : Nat) : Mat GI := if e = 0 then r6_Y else if e = 1 then r6_X2 else r6_X4

/-- Transported configuration (label `l`). -/
def r6_T (e l : Nat) : Mat GI :=
  if l = 0 then r6_C e else if e = 1 then r6_X2t else if e = 2 then r6_X4t else r6_C e

theorem r6_Y_good (l : Nat) {A : Nat} (hA : A < 64) :
    tr 8 (mmul 8 (ml_so8Gen l A) (soC 6 r6_Y)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (soC 6 r6_Y)) := by
  by_cases h0 : l = 0
  · subst h0; rfl
  by_cases h1 : l = 1
  · subst h1; exact r6_Y_eq1 A hA
  rw [ml_so8Gen_ge2 h0 h1]; exact r6_Y_eq2 A hA

theorem r6_T_tr (e l : Nat) (he : e < 3) {A : Nat} (hA : A < 64) :
    tr 8 (mmul 8 (ml_so8Gen l A) (soC (([6, 2, 4] : List Nat).getD e 0) (r6_T e l))) =
      tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (([6, 2, 4] : List Nat).getD e 0) (r6_C e))) := by
  by_cases h0 : l = 0
  · subst h0; rfl
  match e, he with
  | 0, _ =>
    have h : r6_T 0 l = r6_Y := by simp [r6_T, r6_C, h0]
    rw [h]; exact r6_Y_good l hA
  | 1, _ =>
    have h : r6_T 1 l = r6_X2t := by simp [r6_T, h0]
    rw [h]
    show tr 8 (mmul 8 (ml_so8Gen l A) (soC 2 r6_X2t)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (soC 2 r6_X2))
    by_cases h1 : l = 1
    · subst h1; exact r6_tr1a A hA
    · rw [ml_so8Gen_ge2 h0 h1]; exact r6_tr2a A hA
  | 2, _ =>
    have h : r6_T 2 l = r6_X4t := by simp [r6_T, h0]
    rw [h]
    show tr 8 (mmul 8 (ml_so8Gen l A) (soC 4 r6_X4t)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (soC 4 r6_X4))
    by_cases h1 : l = 1
    · subst h1; exact r6_tr1b A hA
    · rw [ml_so8Gen_ge2 h0 h1]; exact r6_tr2b A hA

theorem r6_T_sp (e l : Nat) (he : e < 3) {a b : Nat} (ha : a < ([6, 2, 4] : List Nat).getD e 0)
    (hb : b < ([6, 2, 4] : List Nat).getD e 0) : spC 8 (r6_T e l) a b = spC 8 (r6_C e) a b := by
  by_cases h0 : l = 0
  · subst h0; rfl
  match e, he with
  | 0, _ =>
    have h : r6_T 0 l = r6_C 0 := by simp [r6_T, h0]
    rw [h]
  | 1, _ =>
    have h : r6_T 1 l = r6_X2t := by simp [r6_T, h0]
    rw [h]; exact r6_spa a ha b hb
  | 2, _ =>
    have h : r6_T 2 l = r6_X4t := by simp [r6_T, h0]
    rw [h]; exact r6_spb a ha b hb

/-- **A rank-6 family from its base placement.** -/
theorem r6_fam4 {ea eb : Skeleton} {G : OSQ} {std : Nat → Bool} {sns : List SNode}
    (W : ExWitness G std sns) {L0 : LPat4 (trunk ea eb 0) G} (I : th3_TkIns4 L0 0)
    (hG : ∀ e < 3, G.dim (G.esp e) = ([6, 2, 4] : List Nat).getD e 0)
    (hQ : ∀ e < 3, W.Q e = r6_C e)
    (hws : W.s = ⟨0, true⟩) (hwss : W.ss = [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩])
    (hsn : ∀ sn ∈ sns, L0.SnOK4 std sn) (hcsN : ∀ sn ∈ sns, ∀ v ∈ sn.cs, v < L0.P.nV)
    (hcov : ∀ v < L0.nV, L0.real v = true → std v = false → ∃ sn ∈ sns, v ∈ sn.cs)
    (h8 : ∀ v < L0.P.nV, L0.P.is8 v = true → std v = true)
    (h4std : ∀ v < L0.nV, L0.P.nV ≤ v → L0.isF v = false → std v = true)
    (hsel : ∀ e < G.ne, L0.s8 e = decide (e < 3))
    {L : Nat} (hL : L % 2 = 0) {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes (trunk ea eb L) fs c) : HasHiggsWitness fs c := by
  let T : Nat → Nat → Mat GI := fun e l => if e < 3 then r6_T e l else W.Q e
  refine th3_trunk_witness4 I W hws hwss hsn hcsN hcov h8 h4std T ?_ ?_ ?_ ?_ ?_ hL hfs hff hR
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


/-! ## End `#34` -/

/-- End `#34`. -/
def r6_U34 : Skeleton := usp6Ends.getD 33 ⟨[], []⟩
/-- End `#37`. -/
def r6_U37 : Skeleton := usp6Ends.getD 36 ⟨[], []⟩

/-- Witness configuration on `#34` (+ partner tail): edges `3, …` after the three `SO(8)_a` edges. -/
def r6_Q34 (tail : List (Mat GI)) : Config GI := fun e =>
  if e < 3 then r6_C e else ([r6_V6, r6_V4, r6_W, r6_U, r6_S3, r6_ell] ++ tail).getD (e - 3) (fun _ _ => 0)

/-- `trkE1 × #34`: nodes `SO(8)_a, USp(6)_b, SU(2)_a, USp(4)_a, SO(7), USp(4)_b, SO(5)_c, SU(2)_d,
`SO(3)_e`, leaf, `SO(5)_a` (the `Λ²` copy of `USp(4)_a`), `SU(2)_d'`, `SO(3)_e'`. -/
def r6_G1_34 : OSQ :=
  mkQ [true, false, false, false, true, false, true, false, true, true, true, false, true]
    [8, 6, 2, 4, 7, 4, 5, 2, 3, 1, 5, 2, 3]
    [(0, 1), (0, 2), (0, 3), (4, 1), (4, 5), (6, 5), (6, 7), (8, 7), (9, 1), (10, 11), (12, 11)]
/-- Ordinary nodes: all but the `Spin(5)` node `USp(4)_a` (copies `10`, `3`). -/
def r6_Std1_34 (v : Nat) : Bool := !(v == 10 || v == 3)
/-- The `Spin(5)` node `USp(4)_a`. -/
def r6_SNa (a : Nat) : SNode := ⟨[a, 3], 25, ex_spin5Gen⟩

def r6_W1_34 : ExWitness r6_G1_34 r6_Std1_34 [r6_SNa 10] where
  Q := r6_Q34 [r6_W5, r6_S3A]
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩]
  flat := exflat_of_B (nV := 13) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

/-- `trkE4 × #34`: nodes `0, …, 9` as above, the partner `SO(4)` node `10`. -/
def r6_G4_34 : OSQ :=
  mkQ [true, false, false, false, true, false, true, false, true, true, true]
    [8, 6, 2, 4, 7, 4, 5, 2, 3, 1, 4]
    [(0, 1), (0, 2), (0, 3), (4, 1), (4, 5), (6, 5), (6, 7), (8, 7), (9, 1), (10, 3)]

def r6_W4_34 : ExWitness r6_G4_34 (fun _ => true) [] where
  Q := r6_Q34 [r6_ZA]
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩]
  flat := exflat_of_B (nV := 11) (by decide) (by decide +kernel)
  sflat := by intro sn h; simp at h
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

/-- Ordinary part of the placement: `trkE1`, end `#34`. -/
def r6_PE1_340 : LPat (trunk trkE1 r6_U34 0) (r6_G1_34.take 11) where
  nV := 13
  τ v := ([0, 5, 1, 2, 6, 7, 8, 9, 10, 5, 2, 3, 4] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, false, false, false, true, false, false,
    false] : List Bool).getD v false
  σ e := ([4, 0, 1, 5, 6, 7, 8, 9, 0, 2, 3] : List Nat).getD e 0
  fwd e := ([true, true, true, false, true, false, true, false, true, true, false] : List Bool).getD e true
  ρ v := ([.soV 8, .uspF 3, .uspF 1, .uspF 2, .soV 7, .uspF 2, .soV 5, .uspF 1, .soV 3, .soV 1,
    .soV 5, .uspF 1, .soV 3] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 4, 5, 6, 7, 0, 9, 9, 10] : List Nat).getD v 0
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

/-- Placement (no `SO(4)` node): `trkE1`, end `#34`. -/
def r6_PE1_34 : LPat4 (trunk trkE1 r6_U34 0) r6_G1_34 where
  n₀ := 11
  P := r6_PE1_340
  nV := 13
  isF _ := false
  τ4 _ := 0
  σ4 _ := 0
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

theorem r6_PE1_34_ins : th3_TkIns4 r6_PE1_34 0 where
  I := ⟨(by decide), (by decide), (by decide), (by decide), (by decide), (by decide), (by decide),
    (by decide), (by decide), (by decide), (by decide), (by decide)⟩
  he0n := by decide
  hσ4 := by decide

theorem r6_PE1_34_wit {L : Nat} (hL : L % 2 = 0) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (trunk trkE1 r6_U34 L) fs c) :
    HasHiggsWitness fs c := by
  have hcv : ∀ v < 13, r6_Std1_34 v = false → v ∈ (r6_SNa 10).cs := by decide
  refine r6_fam4 r6_W1_34 r6_PE1_34_ins (by decide) (fun e he => by simp [r6_W1_34, r6_Q34, he])
    rfl rfl ?_ ?_ ?_ (by decide) (by decide) (by decide) hL hfs hff hR
  · intro sn h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h
    exact so4_sn5 r6_PE1_34 (a := 10) (b := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro sn h v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h
    simp only [r6_SNa, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> decide
  · intro v hv _ hs
    exact ⟨r6_SNa 10, List.mem_singleton_self _, hcv v hv hs⟩

/-- Ordinary part of the placement: `trkE4`, end `#34`. -/
def r6_PE4_340 : LPat (trunk trkE4 r6_U34 0) (r6_G4_34.take 9) where
  nV := 10
  τ v := ([0, 4, 1, 2, 5, 6, 7, 8, 9, 4] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, false, false, false, true] : List Bool).getD v false
  σ e := ([3, 0, 1, 4, 5, 6, 7, 8, 0] : List Nat).getD e 0
  fwd e := ([true, true, true, false, true, false, true, false, true] : List Bool).getD e true
  ρ v := ([.soV 8, .uspF 3, .uspF 1, .uspF 2, .soV 7, .uspF 2, .soV 5, .uspF 1, .soV 3, .soV 1] :
    List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 4, 5, 6, 7, 0] : List Nat).getD v 0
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

/-- Placement with the partner `SO(4)` node: `trkE4`, end `#34`. -/
def r6_PE4_34 : LPat4 (trunk trkE4 r6_U34 0) r6_G4_34 where
  n₀ := 9
  P := r6_PE4_340
  nV := 11
  isF _ := false
  τ4 _ := 3
  σ4 _ := 2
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

theorem r6_PE4_34_ins : th3_TkIns4 r6_PE4_34 0 where
  I := ⟨(by decide), (by decide), (by decide), (by decide), (by decide), (by decide), (by decide),
    (by decide), (by decide), (by decide), (by decide), (by decide)⟩
  he0n := by decide
  hσ4 := by decide

theorem r6_PE4_34_wit {L : Nat} (hL : L % 2 = 0) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (trunk trkE4 r6_U34 L) fs c) :
    HasHiggsWitness fs c :=
  r6_fam4 r6_W4_34 r6_PE4_34_ins (by decide) (fun e he => by simp [r6_W4_34, r6_Q34, he]) rfl rfl
    (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ _ _ h => by simp at h)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (by decide) hL hfs hff hR

/-- **End `#34` × `trkE1, trkE4`, every even `L`, every realisation.** -/
theorem r6_hard34 {ea : Skeleton} (hea : ea ∈ [trkE1, trkE4]) {L : Nat} (hL : L % 2 = 0)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes (trunk ea r6_U34 L) fs c) : HasHiggsWitness fs c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hea
  rcases hea with rfl | rfl
  · exact r6_PE1_34_wit hL hfs hff hR
  · exact r6_PE4_34_wit hL hfs hff hR

end N2.HU
