import N2Classification.Higgsless.Mixed.TrunkIns
import N2Classification.Higgsless.Mixed.Chain
import N2Classification.Higgsless.Cover.TrunkEnds

/-!
# The hard `USp(6)` ends `#11, #14, #20` with partners `trkE1`, `trkE4` (`th3_`)

`SO(8)[SU(2), USp(4)…] – USp(6) – (SO(8) – USp(6))^K – USp(6)[SO(8), SO(7){F/S}[USp(4){V/F}[X]]]`
(`trunk ea eb (2K)`), every `K`, every realisation (any `8`s at every `SO(8)`).

Base pattern `th3_GQ d` on `trunk ea eb 0` (`d = 5`: `X = USp(4)` acting through `Λ² = 5`, ends
`#11, #14`; `d = 1`: `X` = the residual `½ 4` of the `USp(4)`, end `#20`):
nodes `SO(8)_a, USp(6)_b, SU(2)_a, USp(4)_a, Spin(7) (8, 7), USp(4)_b, X`, edges
`e₀ = SO(8)_a –Y– USp(6)_b` (`Y = mxY`, `YJYᵀ = 8P` in the common equaliser `E`), the chain-end
leaves `mxChT0` at `SO(8)_a` (source `−8P`), and the absorber of `scripts/trkhard2/b11hand.py`
(`B11_0.pkl`: spinor block `th3_S`, vector block `th3_V`, the `5`/leaf row `th3_F`).
The leaves are transported by `mxChT1`; the walk runs along `e₀` (`tr((YJYᵀ)²) = −256`).
`th3_trunk_witness` lifts it to every even trunk length.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- `Spin(7)` spinor block on `USp(6)_b`. -/
def th3_S : Mat GI := (mkC [[[0, 0, 0, ⟨0, 4⟩, 0, 0], [0, 0, 0, 0, 2, 0], [⟨0, 2⟩, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, ⟨0, 2⟩], [0, 0, 0, 0, ⟨0, 2⟩, 0], [0, ⟨0, -4⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, (-2)],
  [0, 0, ⟨0, 2⟩, 0, 0, 0]]]) 0
/-- `SO(7)` vector block on `USp(4)_b`. -/
def th3_V : Mat GI := (mkC [[[0, 0, 0, 0], [2, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, (-2), 0, 0],
  [0, 0, 0, 0], [⟨0, -2⟩, 0, 0, 0]]]) 0
/-- The `5` (or leaf) row on `USp(4)_b`. -/
def th3_F : Mat GI := (mkC [[[0, ⟨0, 2⟩, 0, 0]]]) 0

/-- Base pattern (`d`: dimension of the last node, `5` or a leaf `1`). -/
def th3_GQ (d : Nat) : OSQ :=
  mkQ [true, false, false, false, true, true, false, true] [8, 6, 2, 4, 8, 7, 4, d]
    [(0, 1), (0, 2), (0, 3), (4, 1), (5, 6), (7, 6)]
/-- Ordinary nodes. -/
def th3_Std (v : Nat) : Bool := ([true, true, true, true, false, false, true, true] : List Bool).getD v true
/-- The mixed `SO(7)` node. -/
def th3_SN : List SNode := [⟨[5, 4], 49, ex_spin7mGen⟩]
/-- Configuration. -/
def th3_C : Config GI := fun e =>
  if e = 0 then mxY else if e = 1 then mxChT0 0 else if e = 2 then mxChT0 1
  else if e = 3 then th3_S else if e = 4 then th3_V else th3_F

/-- Witness, `d = 5`. -/
def th3_W5 : ExWitness (th3_GQ 5) th3_Std th3_SN where
  Q := th3_C
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩]
  flat := exflat_of_B (nV := 8) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

/-- Witness, `d = 1` (leaf). -/
def th3_W1 : ExWitness (th3_GQ 1) th3_Std th3_SN where
  Q := th3_C
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩]
  flat := exflat_of_B (nV := 8) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

end N2.HU

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- Transported configuration: the chain-end leaves move with the label. -/
def th3_T (e l : Nat) : Mat GI :=
  if l = 0 then th3_C e else if e = 1 then mxChT1 0 else if e = 2 then mxChT1 1 else th3_C e

theorem th3_T_tr (e l : Nat) (he : e < 3) {A : Nat} (hA : A < 64) :
    tr 8 (mmul 8 (ml_so8Gen l A) (soC (([6, 2, 4] : List Nat).getD e 0) (th3_T e l))) =
      tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (([6, 2, 4] : List Nat).getD e 0) (th3_C e))) := by
  by_cases h0 : l = 0
  · subst h0; rfl
  have hT : th3_T e l = th3_T e 1 := by simp [th3_T, h0]
  rw [hT]
  match e, he with
  | 0, _ =>
    show tr 8 (mmul 8 (ml_so8Gen l A) (soC 6 mxY)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (soC 6 mxY))
    exact mxY_good l hA
  | 1, _ =>
    show tr 8 (mmul 8 (ml_so8Gen l A) (soC 2 (mxChT1 0))) = tr 8 (mmul 8 (ml_so8Gen 0 A) (soC 2 (mxChT0 0)))
    by_cases h1 : l = 1
    · subst h1; exact mxCh_tr1a A hA
    · rw [ml_so8Gen_ge2 h0 h1]; exact mxCh_tr2a A hA
  | 2, _ =>
    show tr 8 (mmul 8 (ml_so8Gen l A) (soC 4 (mxChT1 1))) = tr 8 (mmul 8 (ml_so8Gen 0 A) (soC 4 (mxChT0 1)))
    by_cases h1 : l = 1
    · subst h1; exact mxCh_tr1b A hA
    · rw [ml_so8Gen_ge2 h0 h1]; exact mxCh_tr2b A hA

theorem th3_T_sp (e l : Nat) (he : e < 3) {a b : Nat} (ha : a < ([6, 2, 4] : List Nat).getD e 0)
    (hb : b < ([6, 2, 4] : List Nat).getD e 0) : spC 8 (th3_T e l) a b = spC 8 (th3_C e) a b := by
  by_cases h0 : l = 0
  · subst h0; rfl
  have hT : th3_T e l = th3_T e 1 := by simp [th3_T, h0]
  rw [hT]
  match e, he with
  | 0, _ => rfl
  | 1, _ =>
    simp only [List.getD_cons_succ, List.getD_cons_zero] at ha hb
    show spC 8 (mxChT1 0) a b = spC 8 (mxChT0 0) a b
    rw [(mxCh_iso 0 (by decide) a (by omega) b (by omega)).1,
      (mxCh_iso 0 (by decide) a (by omega) b (by omega)).2]
  | 2, _ =>
    simp only [List.getD_cons_succ, List.getD_cons_zero] at ha hb
    show spC 8 (mxChT1 1) a b = spC 8 (mxChT0 1) a b
    rw [(mxCh_iso 1 (by decide) a ha b hb).1, (mxCh_iso 1 (by decide) a ha b hb).2]

/-- **A family `trunk ea eb L`, `L` even, from its base placement.** -/
theorem th3_fam {ea eb : Skeleton} {G : OSQ} {std : Nat → Bool} {sns : List SNode}
    (W : ExWitness G std sns) {P0 : LPat (trunk ea eb 0) G} (I : th3_TkIns P0 0)
    (hG : G.ne = 6 ∧ ∀ e < 3, G.dim (G.esp e) = ([6, 2, 4] : List Nat).getD e 0)
    (hQ : W.Q = th3_C)
    (hws : W.s = ⟨0, true⟩) (hwss : W.ss = [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩])
    (hsn : ∀ sn ∈ sns, P0.SnOK std sn)
    (hcov : ∀ v < P0.nV, P0.virt v = false → std v = false → ∃ sn ∈ sns, v ∈ sn.cs)
    (h8 : ∀ v < P0.nV, P0.is8 v = true → std v = true)
    (hsel : ∀ e < 6, P0.mxSel e = decide (e < 3))
    {L : Nat} (hL : L % 2 = 0) {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes (trunk ea eb L) fs c) : HasHiggsWitness fs c := by
  refine th3_trunk_witness I W hws hwss hsn hcov h8 th3_T ?_ ?_ ?_ ?_ ?_ hL hfs hff hR
  · intro e he hs l A hA
    rw [hG.1] at he
    have h3 : e < 3 := by have := hsel e he; rw [hs] at this; simpa using this
    rw [hG.2 e h3, hQ]; exact th3_T_tr e l h3 hA
  · intro e he hs l a ha b hb
    rw [hG.1] at he
    have h3 : e < 3 := by have := hsel e he; rw [hs] at this; simpa using this
    rw [hG.2 e h3] at ha hb
    rw [hQ]; exact th3_T_sp e l h3 ha hb
  · intro e he hs l
    rw [hG.1] at he
    have h3 : ¬ e < 3 := by have := hsel e he; rw [hs] at this; simpa using this
    rw [hQ]; unfold th3_T
    split
    · rfl
    · rw [if_neg (by omega), if_neg (by omega)]
  · intro l; rw [hQ]; unfold th3_T; split <;> rfl
  · intro l A hA; rw [hQ]; exact mxY_good l hA

end N2.HU

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- End `#11`. -/
def th3_U11 : Skeleton := usp6Ends.getD 10 ⟨[], []⟩
/-- End `#14`. -/
def th3_U14 : Skeleton := usp6Ends.getD 13 ⟨[], []⟩
/-- End `#20`. -/
def th3_U20 : Skeleton := usp6Ends.getD 19 ⟨[], []⟩

/-- Base placement: partner `trkE1`, end `#11`, on `trunk trkE1 th3_U11 0`. -/
def th3_PE1_11 : LPat (trunk trkE1 th3_U11 0) (th3_GQ 5) where
  nV := 8
  τ v := ([0, 5, 1, 2, 6, 6, 7, 8] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, false, false] : List Bool).getD v false
  σ e := ([4, 0, 1, 5, 6, 7] : List Nat).getD e 0
  fwd e := ([true, true, true, false, true, false] : List Bool).getD e true
  ρ v := ([.soV 8, .uspF 3, .uspF 1, .uspF 2, .so7S, .soV 7, .uspF 2, .soV 5] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 4, 4, 5] : List Nat).getD v 0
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

theorem th3_PE1_11_ins : th3_TkIns th3_PE1_11 0 where
  he0 := by decide
  hr0 := by decide
  hσ0 := by decide
  hf0 := by decide
  hA0 := by decide
  hn := by decide
  hB0 := by decide
  hea := by decide
  hτ := by decide
  hρ := by decide
  hd := by decide
  hso := by decide

theorem th3_PE1_11_wit {L : Nat} (hL : L % 2 = 0) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (trunk trkE1 th3_U11 L) fs c) :
    HasHiggsWitness fs c := by
  refine th3_fam th3_W5 th3_PE1_11_ins ⟨by decide, by decide⟩ rfl rfl rfl ?_ (by decide) (by decide)
    (by decide) hL hfs hff hR
  intro sn hsn
  simp only [th3_SN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Base placement: partner `trkE1`, end `#14`, on `trunk trkE1 th3_U14 0`. -/
def th3_PE1_14 : LPat (trunk trkE1 th3_U14 0) (th3_GQ 5) where
  nV := 8
  τ v := ([0, 5, 1, 2, 6, 6, 7, 8] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, false, false] : List Bool).getD v false
  σ e := ([4, 0, 1, 5, 6, 7] : List Nat).getD e 0
  fwd e := ([true, true, true, false, true, false] : List Bool).getD e true
  ρ v := ([.soV 8, .uspF 3, .uspF 1, .uspF 2, .so7S, .soV 7, .uspF 2, .soV 5] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 4, 4, 5] : List Nat).getD v 0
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

theorem th3_PE1_14_ins : th3_TkIns th3_PE1_14 0 where
  he0 := by decide
  hr0 := by decide
  hσ0 := by decide
  hf0 := by decide
  hA0 := by decide
  hn := by decide
  hB0 := by decide
  hea := by decide
  hτ := by decide
  hρ := by decide
  hd := by decide
  hso := by decide

theorem th3_PE1_14_wit {L : Nat} (hL : L % 2 = 0) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (trunk trkE1 th3_U14 L) fs c) :
    HasHiggsWitness fs c := by
  refine th3_fam th3_W5 th3_PE1_14_ins ⟨by decide, by decide⟩ rfl rfl rfl ?_ (by decide) (by decide)
    (by decide) hL hfs hff hR
  intro sn hsn
  simp only [th3_SN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Base placement: partner `trkE1`, end `#20`, on `trunk trkE1 th3_U20 0`. -/
def th3_PE1_20 : LPat (trunk trkE1 th3_U20 0) (th3_GQ 1) where
  nV := 8
  τ v := ([0, 5, 1, 2, 6, 6, 7, 7] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, false, true] : List Bool).getD v false
  σ e := ([4, 0, 1, 5, 6, 7] : List Nat).getD e 0
  fwd e := ([true, true, true, false, true, false] : List Bool).getD e true
  ρ v := ([.soV 8, .uspF 3, .uspF 1, .uspF 2, .so7S, .soV 7, .uspF 2, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 4, 4, 5] : List Nat).getD v 0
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

theorem th3_PE1_20_ins : th3_TkIns th3_PE1_20 0 where
  he0 := by decide
  hr0 := by decide
  hσ0 := by decide
  hf0 := by decide
  hA0 := by decide
  hn := by decide
  hB0 := by decide
  hea := by decide
  hτ := by decide
  hρ := by decide
  hd := by decide
  hso := by decide

theorem th3_PE1_20_wit {L : Nat} (hL : L % 2 = 0) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (trunk trkE1 th3_U20 L) fs c) :
    HasHiggsWitness fs c := by
  refine th3_fam th3_W1 th3_PE1_20_ins ⟨by decide, by decide⟩ rfl rfl rfl ?_ (by decide) (by decide)
    (by decide) hL hfs hff hR
  intro sn hsn
  simp only [th3_SN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Base placement: partner `trkE4`, end `#11`, on `trunk trkE4 th3_U11 0`. -/
def th3_PE4_11 : LPat (trunk trkE4 th3_U11 0) (th3_GQ 5) where
  nV := 8
  τ v := ([0, 4, 1, 2, 5, 5, 6, 7] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, false, false] : List Bool).getD v false
  σ e := ([3, 0, 1, 4, 5, 6] : List Nat).getD e 0
  fwd e := ([true, true, true, false, true, false] : List Bool).getD e true
  ρ v := ([.soV 8, .uspF 3, .uspF 1, .uspF 2, .so7S, .soV 7, .uspF 2, .soV 5] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 4, 4, 5] : List Nat).getD v 0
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

theorem th3_PE4_11_ins : th3_TkIns th3_PE4_11 0 where
  he0 := by decide
  hr0 := by decide
  hσ0 := by decide
  hf0 := by decide
  hA0 := by decide
  hn := by decide
  hB0 := by decide
  hea := by decide
  hτ := by decide
  hρ := by decide
  hd := by decide
  hso := by decide

theorem th3_PE4_11_wit {L : Nat} (hL : L % 2 = 0) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (trunk trkE4 th3_U11 L) fs c) :
    HasHiggsWitness fs c := by
  refine th3_fam th3_W5 th3_PE4_11_ins ⟨by decide, by decide⟩ rfl rfl rfl ?_ (by decide) (by decide)
    (by decide) hL hfs hff hR
  intro sn hsn
  simp only [th3_SN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Base placement: partner `trkE4`, end `#14`, on `trunk trkE4 th3_U14 0`. -/
def th3_PE4_14 : LPat (trunk trkE4 th3_U14 0) (th3_GQ 5) where
  nV := 8
  τ v := ([0, 4, 1, 2, 5, 5, 6, 7] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, false, false] : List Bool).getD v false
  σ e := ([3, 0, 1, 4, 5, 6] : List Nat).getD e 0
  fwd e := ([true, true, true, false, true, false] : List Bool).getD e true
  ρ v := ([.soV 8, .uspF 3, .uspF 1, .uspF 2, .so7S, .soV 7, .uspF 2, .soV 5] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 4, 4, 5] : List Nat).getD v 0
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

theorem th3_PE4_14_ins : th3_TkIns th3_PE4_14 0 where
  he0 := by decide
  hr0 := by decide
  hσ0 := by decide
  hf0 := by decide
  hA0 := by decide
  hn := by decide
  hB0 := by decide
  hea := by decide
  hτ := by decide
  hρ := by decide
  hd := by decide
  hso := by decide

theorem th3_PE4_14_wit {L : Nat} (hL : L % 2 = 0) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (trunk trkE4 th3_U14 L) fs c) :
    HasHiggsWitness fs c := by
  refine th3_fam th3_W5 th3_PE4_14_ins ⟨by decide, by decide⟩ rfl rfl rfl ?_ (by decide) (by decide)
    (by decide) hL hfs hff hR
  intro sn hsn
  simp only [th3_SN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- Base placement: partner `trkE4`, end `#20`, on `trunk trkE4 th3_U20 0`. -/
def th3_PE4_20 : LPat (trunk trkE4 th3_U20 0) (th3_GQ 1) where
  nV := 8
  τ v := ([0, 4, 1, 2, 5, 5, 6, 6] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, false, true] : List Bool).getD v false
  σ e := ([3, 0, 1, 4, 5, 6] : List Nat).getD e 0
  fwd e := ([true, true, true, false, true, false] : List Bool).getD e true
  ρ v := ([.soV 8, .uspF 3, .uspF 1, .uspF 2, .so7S, .soV 7, .uspF 2, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 4, 4, 5] : List Nat).getD v 0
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

theorem th3_PE4_20_ins : th3_TkIns th3_PE4_20 0 where
  he0 := by decide
  hr0 := by decide
  hσ0 := by decide
  hf0 := by decide
  hA0 := by decide
  hn := by decide
  hB0 := by decide
  hea := by decide
  hτ := by decide
  hρ := by decide
  hd := by decide
  hso := by decide

theorem th3_PE4_20_wit {L : Nat} (hL : L % 2 = 0) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (trunk trkE4 th3_U20 L) fs c) :
    HasHiggsWitness fs c := by
  refine th3_fam th3_W1 th3_PE4_20_ins ⟨by decide, by decide⟩ rfl rfl rfl ?_ (by decide) (by decide)
    (by decide) hL hfs hff hR
  intro sn hsn
  simp only [th3_SN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

/-- **The six families `#11, #14, #20` × `trkE1, trkE4`, every even `L`, every realisation.** -/
theorem th3_hard3 {ea eb : Skeleton} (hea : ea ∈ [trkE1, trkE4]) (heb : eb ∈ [th3_U11, th3_U14, th3_U20])
    {L : Nat} (hL : L % 2 = 0) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (trunk ea eb L) fs c) :
    HasHiggsWitness fs c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hea heb
  rcases hea with rfl | rfl <;> rcases heb with rfl | rfl | rfl
  · exact th3_PE1_11_wit hL hfs hff hR
  · exact th3_PE1_14_wit hL hfs hff hR
  · exact th3_PE1_20_wit hL hfs hff hR
  · exact th3_PE4_11_wit hL hfs hff hR
  · exact th3_PE4_14_wit hL hfs hff hR
  · exact th3_PE4_20_wit hL hfs hff hR

end N2.HU
