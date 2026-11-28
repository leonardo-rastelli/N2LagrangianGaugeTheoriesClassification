import N2Classification.Higgsless.Mixed.Place

/-!
# Selective splitting of an `AdeSub` placement at its `SO(8)` nodes (`mxe_`)

`AdeSub.mxe_witness`: an `AdeSub` placement `A` of a pattern `P` (no virtual nodes) on a realised
skeleton, a reference configuration `Q₀` flat on the padded quiver `A.big` (every `SO(8)` treated
as a vector node), and per-edge transports `T e l` at the edges whose `SO` end plays `soV 8`
(`htr`: the `SO(8)` pairing through the `8` of label `l` equals the vector pairing of `Q₀ e`;
`hsp`: same `USp` moment) give a Higgs witness of **every** realisation (no `D4Uniform`), as soon
as some closed walk has a non-zero invariant for every choice of labels (`hne`).

The proof splits every edge whose `SO` end plays `soV 8` onto a private copy of that end
(`mxeQ`), so each copy carries one hyper and is uniform, and applies `mx_witness`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-! ## The selectively split quiver -/

/-- Edges whose `SO` end `v` has `sel v` move to private copies `N + e`. -/
def mxeQ (Γ : OSQ) (N : Nat) (sel : Nat → Bool) : OSQ where
  so v := if v < N then Γ.so v else true
  dim v := if v < N then Γ.dim v else Γ.dim (Γ.eso (v - N))
  edges := (List.range Γ.ne).map (fun e => (if sel (Γ.eso e) then N + e else Γ.eso e, Γ.esp e))

/-- The `SO` end after splitting. -/
def mxeSo (Γ : OSQ) (N : Nat) (sel : Nat → Bool) (e : Nat) : Nat :=
  if sel (Γ.eso e) then N + e else Γ.eso e

section
variable (Γ : OSQ) (N : Nat) (sel : Nat → Bool)

theorem mxeQ_ne : (mxeQ Γ N sel).ne = Γ.ne := by simp [mxeQ, OSQ.ne]

theorem mxeQ_edge {e : Nat} (he : e < Γ.ne) :
    (mxeQ Γ N sel).eso e = mxeSo Γ N sel e ∧ (mxeQ Γ N sel).esp e = Γ.esp e := by
  have : (mxeQ Γ N sel).edges.getD e (0, 0) = (mxeSo Γ N sel e, Γ.esp e) := by
    simp [mxeQ, mxeSo, List.getD_eq_getElem?_getD, he]
  exact ⟨by show ((mxeQ Γ N sel).edges.getD e (0, 0)).1 = _; rw [this],
    by show ((mxeQ Γ N sel).edges.getD e (0, 0)).2 = _; rw [this]⟩

theorem mxeQ_old {v : Nat} (hv : v < N) :
    (mxeQ Γ N sel).so v = Γ.so v ∧ (mxeQ Γ N sel).dim v = Γ.dim v := by
  simp [mxeQ, hv]

theorem mxeQ_copy (e : Nat) :
    (mxeQ Γ N sel).so (N + e) = true ∧ (mxeQ Γ N sel).dim (N + e) = Γ.dim (Γ.eso e) := by
  constructor <;> simp only [mxeQ, show ¬ (N + e < N) by omega, if_false,
    Nat.add_sub_cancel_left]

theorem mxeSo_so_dim (hΓ : Γ.WF) (hN : ∀ e < Γ.ne, Γ.eso e < N ∧ Γ.esp e < N) {e : Nat}
    (he : e < Γ.ne) :
    (mxeQ Γ N sel).so (mxeSo Γ N sel e) = Γ.so (Γ.eso e) ∧
    (mxeQ Γ N sel).dim (mxeSo Γ N sel e) = Γ.dim (Γ.eso e) := by
  unfold mxeSo
  split
  · rw [(mxeQ_copy Γ N sel e).1, (mxeQ_copy Γ N sel e).2]
    exact ⟨(hΓ.edge_types e he).1.symm, rfl⟩
  · exact mxeQ_old Γ N sel (hN e he).1

theorem mxeQ_wf (hΓ : Γ.WF) (hN : ∀ e < Γ.ne, Γ.eso e < N ∧ Γ.esp e < N) :
    (mxeQ Γ N sel).WF := by
  constructor
  · intro e he
    rw [mxeQ_ne] at he
    obtain ⟨h1, h2⟩ := mxeQ_edge Γ N sel he
    rw [h1, h2, (mxeSo_so_dim Γ N sel hΓ hN he).1, (mxeQ_old Γ N sel (hN e he).2).1]
    exact hΓ.edge_types e he
  · intro v hv
    by_cases h : v < N
    · rw [(mxeQ_old Γ N sel h).1] at hv; rw [(mxeQ_old Γ N sel h).2]; exact hΓ.usp_even v hv
    · simp [mxeQ, h] at hv

end

/-! ## The split placement -/

/-- A role played at `D 4` is `soV 8`. -/
theorem mxe_D4_role {w : List Nat} {ρ : Role} (h : ρ ∈ roles (.D 4) w) : ρ = .soV 8 := by
  simp only [roles] at h
  revert h; split <;> split <;> simp

namespace AdeSub
variable {s : Skeleton} {P : OSQ} (A : AdeSub s P)

/-- The pattern nodes playing `soV 8` (they sit at `SO(8)` factors). -/
def mxeSel (v : Nat) : Bool := decide (A.ρ v = .soV 8)

/-- The split quiver. -/
abbrev mxeS : OSQ := mxeQ A.big A.nV A.mxeSel

theorem mxe_bnd : ∀ e < A.big.ne, A.big.eso e < A.nV ∧ A.big.esp e < A.nV := A.bnd

theorem mxeS_ne : A.mxeS.ne = P.ne := mxeQ_ne _ _ _

theorem mxeS_edge {e : Nat} (he : e < P.ne) :
    A.mxeS.eso e = mxeSo A.big A.nV A.mxeSel e ∧ A.mxeS.esp e = P.esp e :=
  mxeQ_edge A.big A.nV A.mxeSel he

/-- The node of a split pattern node. -/
def mxeNode (v : Nat) : Nat := if v < A.nV then A.node v else A.node (P.eso (v - A.nV))

theorem mxeNode_so {e : Nat} (he : e < P.ne) :
    A.mxeNode (mxeSo A.big A.nV A.mxeSel e) = A.node (P.eso e) := by
  unfold mxeNode mxeSo
  split
  · simp only [show ¬ (A.nV + e < A.nV) by omega, if_false, Nat.add_sub_cancel_left]
  · simp only [big_eso, (A.bnd e he).1, if_true]

theorem mxeNode_sp {e : Nat} (he : e < P.ne) : A.mxeNode (P.esp e) = A.node (P.esp e) := by
  unfold mxeNode; simp only [(A.bnd e he).2, if_true]

theorem mxeSo_lt {e : Nat} (he : e < P.ne) : mxeSo A.big A.nV A.mxeSel e < A.nV + P.ne := by
  unfold mxeSo; split
  · omega
  · have := (A.bnd e he).1; simp only [big_eso]; omega

variable (hreal : ∀ v < A.nV, A.virt v = false)
include hreal

/-- The split pattern on the skeleton. -/
def mxePat : SkPat s A.mxeS where
  nV := A.nV + P.ne
  node := A.mxeNode
  virt _ := false
  sk := A.sk
  fwd := A.fwd
  wf := mxeQ_wf _ _ _ A.big_wf A.bnd
  bnd e he := by
    rw [mxeS_ne] at he
    obtain ⟨h1, h2⟩ := A.mxeS_edge he
    rw [h1, h2]; exact ⟨A.mxeSo_lt he, by have := (A.bnd e he).2; omega⟩
  vdim _ _ h := absurd h (by decide)
  node_lt v hv _ := by
    unfold mxeNode
    split
    · rename_i h; exact A.node_lt v h (hreal v h)
    · rename_i h
      have he : v - A.nV < P.ne := by omega
      exact A.node_lt _ (A.bnd _ he).1 (hreal _ (A.bnd _ he).1)
  sk_lt e he _ := by
    rw [mxeS_ne] at he
    obtain ⟨h1, h2, h3⟩ := A.sk_lt e he (hreal _ (A.bnd e he).1)
    refine ⟨h1, h2, ?_⟩
    obtain ⟨e1, e2⟩ := A.mxeS_edge he
    rw [e1, e2, A.mxeNode_so he, A.mxeNode_sp he]
    unfold EdgeOK at h3
    split at h3
    · rename_i hf; rw [if_pos hf]; exact ⟨h3.1, h3.2.1⟩
    · rename_i hf; rw [if_neg hf]; exact ⟨h3.1, h3.2.1⟩
  sk_inj e he e' he' _ _ h := by
    rw [mxeS_ne] at he he'
    exact A.sk_inj e he e' he' (hreal _ (A.bnd e he).1) (hreal _ (A.bnd e' he').1) h
  leaf_inj _ _ _ _ h := absurd h (by decide)

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)

/-- Weights of the split pattern: copies take the weight of their single hyper. -/
def mxeWt (v : Nat) : List Nat :=
  if v < A.nV then A.wt D v else wAt (D.hyp (A.sk (v - A.nV))) (D.φ (A.node (P.eso (v - A.nV))))

omit hreal in
theorem mxe_not_D4 {e : Nat} (he : e < P.ne)
    (hv : A.virt (P.eso e) = false) (hsel : A.mxeSel (P.eso e) = false) :
    fs.getD (D.φ (A.node (P.eso e))) .G2 ≠ .D 4 := by
  intro h4
  obtain ⟨-, -, -, r⟩ := A.endFacts D he hv (v := P.eso e) (Or.inl rfl)
  rw [h4] at r
  have := mxe_D4_role r
  simp [mxeSel, this] at hsel

omit hreal in
theorem mxe_wt_so {e : Nat} (he : e < P.ne) (hv : A.virt (P.eso e) = false)
    (hsel : A.mxeSel (P.eso e) = false) :
    wAt (D.hyp (A.sk e)) (D.φ (A.node (P.eso e))) = A.wt D (P.eso e) := by
  have hvn := (A.bnd e he).1
  obtain ⟨hi, hiv, hio⟩ := A.inc_ok _ hvn hv
  obtain ⟨m1, l1, t1, r1⟩ := A.endFacts D he hv (v := P.eso e) (Or.inl rfl)
  obtain ⟨m2, _, t2, r2⟩ := A.endFacts D hi hiv (v := P.eso e) (by rcases hio with h | h <;> simp [h])
  exact ade_role_uniq (A.mxe_not_D4 D he hv hsel) r1 r2 (A.sd _ hvn hv).1

/-- The content placement of the split pattern. -/
noncomputable def mxeCPat (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) : CPat A.mxeS fs c :=
  (A.mxePat hreal).toCPat D hff (A.mxeWt D) (fun _ _ h => nomatch h)
    (fun e he _ => by
      rw [mxeS_ne] at he
      obtain ⟨h1, h2⟩ := A.mxeS_edge he
      have hv := hreal _ (A.bnd e he).1
      refine ⟨?_, ?_⟩
      · show wAt (D.hyp (A.sk e)) (D.φ (A.mxeNode (A.mxeS.eso e))) = A.mxeWt D (A.mxeS.eso e)
        rw [h1, A.mxeNode_so he]
        unfold mxeSo
        split
        · rename_i hs
          simp only [mxeWt, show ¬ (A.nV + e < A.nV) by omega, if_false, Nat.add_sub_cancel_left]
        · rename_i hs
          simp only [mxeWt, big_eso, (A.bnd e he).1, if_true]
          exact A.mxe_wt_so D he hv (by simpa [big_eso] using hs)
      · show wAt (D.hyp (A.sk e)) (D.φ (A.mxeNode (A.mxeS.esp e))) = A.mxeWt D (A.mxeS.esp e)
        rw [h2, A.mxeNode_sp he]
        simp only [mxeWt, (A.bnd e he).2, if_true]
        exact A.mx_wt_sp D he hv)
    (fun v hv _ => by
      show RoleModel (fs.getD (D.φ (A.mxeNode v)) .G2) (A.mxeWt D v) (A.mxeS.so v) (A.mxeS.dim v)
      by_cases h : v < A.nV
      · rw [(mxeQ_old A.big A.nV A.mxeSel h).1, (mxeQ_old A.big A.nV A.mxeSel h).2]
        simp only [mxeNode, mxeWt, h, if_true]
        exact A.mx_hrole D hfs v h (hreal v h)
      · obtain ⟨e, rfl⟩ : ∃ e, v = A.nV + e := ⟨v - A.nV, by omega⟩
        have he : e < P.ne := by change A.nV + e < A.nV + P.ne at hv; omega
        rw [(mxeQ_copy A.big A.nV A.mxeSel e).1, (mxeQ_copy A.big A.nV A.mxeSel e).2]
        simp only [mxeNode, mxeWt, show ¬ (A.nV + e < A.nV) by omega, if_false,
          Nat.add_sub_cancel_left, big_eso]
        have hv0 := (A.bnd e he).1
        have hr := hreal _ hv0
        obtain ⟨_, l, _, r⟩ := A.endFacts D he hr (v := P.eso e) (Or.inl rfl)
        obtain ⟨hs, hso, _⟩ := A.sd _ hv0 hr
        have hd : A.big.dim (P.eso e) = roleDim (A.ρ (P.eso e)) := by
          show (if P.eso e < A.nV ∧ A.virt (P.eso e) = false then _ else _) = _
          rw [if_pos ⟨hv0, hr⟩]
        rw [hd, show true = roleSO (A.ρ (P.eso e)) from (hso.trans (A.wf.edge_types e he).1).symm]
        exact ade_role_model (cov_adm hfs l) r (ade_SD_eq hs))

theorem mxeCPat_slot (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (v : Nat) :
    (A.mxeCPat hreal D hfs hff).slot v = D.φ (A.mxeNode v) := rfl

theorem mxeCPat_wt (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (v : Nat) :
    (A.mxeCPat hreal D hfs hff).wt v = A.mxeWt D v := rfl

theorem mxeCPat_nV (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) :
    (A.mxeCPat hreal D hfs hff).nV = A.nV + P.ne := rfl

omit hreal in
theorem mxe_dim_real {v : Nat} (hv : v < A.nV) (hr : A.virt v = false) :
    A.big.dim v = roleDim (A.ρ v) := by
  show (if v < A.nV ∧ A.virt v = false then _ else _) = _
  rw [if_pos ⟨hv, hr⟩]

theorem mxe_sel_so {v : Nat} (hv : v < A.nV) (hs : A.mxeSel v = true) :
    A.big.so v = true ∧ A.big.dim v = 8 := by
  have hρ : A.ρ v = .soV 8 := by simpa [mxeSel] using hs
  obtain ⟨-, hso, -⟩ := A.sd v hv (hreal v hv)
  rw [hρ] at hso
  refine ⟨hso.symm.trans (by simp [roleSO, ade_SD, cov_roleSD]), ?_⟩
  rw [A.mxe_dim_real hv (hreal v hv), hρ]; simp [roleDim, ade_SD, cov_roleSD]

include D in
/-- **Mixed witness by selective splitting.** -/
theorem mxe_witness (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (Q0 : Config GI) (hflat : FFlat A.big Q0) (T : Nat → Nat → Mat GI)
    (htr : ∀ e < P.ne, A.mxeSel (P.eso e) = true → ∀ l A', A' < 64 →
      tr 8 (mmul 8 (ml_so8Gen l A') (soC (A.big.dim (P.esp e)) (T e l))) =
        tr 8 (mmul 8 (ml_so8Gen 0 A') (soC (A.big.dim (P.esp e)) (Q0 e))))
    (hsp : ∀ e < P.ne, A.mxeSel (P.eso e) = true → ∀ l, ∀ a < A.big.dim (P.esp e),
      ∀ b < A.big.dim (P.esp e), spC 8 (T e l) a b = spC 8 (Q0 e) a b)
    (s0 : Step) (ss : List Step) (hin : s0.e < P.ne ∧ ∀ t ∈ ss, t.e < P.ne)
    (hcl : Closed A.mxeS s0 ss)
    (hne : ∀ lab : Nat → Nat, wtrace A.mxeS
      (fun e => if A.mxeSel (P.eso e) then T e (lab e) else Q0 e) s0 ss ≠ 0) :
    HasHiggsWitness fs c := by
  have hN := A.bnd
  have hwf : A.mxeS.WF := mxeQ_wf _ _ _ A.big_wf A.bnd
  let C := A.mxeCPat hreal D hfs hff
  let lab : Nat → Nat := fun e => mx_lab (A.mxeWt D (A.nV + e))
  let Q : Config GI := fun e => if A.mxeSel (P.eso e) then T e (lab e) else Q0 e
  let std : Nat → Bool := fun v => decide (v < A.nV) || !A.mxeSel (P.eso (v - A.nV))
  have hstdN : ∀ v, v < A.nV → std v = true := fun v h => by simp [std, h]
  have hstdC : ∀ e, std (A.nV + e) = !A.mxeSel (P.eso e) := fun e => by
    simp only [std, show ¬ (A.nV + e < A.nV) by omega, decide_false, Bool.false_or,
      Nat.add_sub_cancel_left]
  -- the `SO` end of a split edge
  have hsoE : ∀ e < P.ne, A.mxeS.eso e = if A.mxeSel (P.eso e) then A.nV + e else P.eso e :=
    fun e he => (A.mxeS_edge he).1
  have hin' : s0.e < A.mxeS.ne ∧ ∀ t ∈ ss, t.e < A.mxeS.ne := by rw [mxeS_ne]; exact hin
  refine mx_witness C std Q Q0 s0 ss ?_ ?_ ?_ ?_ hin' hcl (hne lab)
  · -- the copies
    intro v hv hs
    have hvN : ¬ v < A.nV := fun h => by rw [hstdN v h] at hs; exact absurd hs (by decide)
    obtain ⟨e, rfl⟩ : ∃ e, v = A.nV + e := ⟨v - A.nV, by omega⟩
    have he : e < P.ne := by change A.nV + e < A.nV + P.ne at hv; omega
    have hsel : A.mxeSel (P.eso e) = true := by
      rw [hstdC] at hs; simpa using hs
    have hv0 := (A.bnd e he).1
    have hr := hreal _ hv0
    obtain ⟨-, l, -, r⟩ := A.endFacts D he hr (v := P.eso e) (Or.inl rfl)
    have hρ : A.ρ (P.eso e) = .soV 8 := by simpa [mxeSel] using hsel
    rw [hρ] at r
    have hD := (mx_soV8 r).1
    refine ⟨(mxeQ_copy A.big A.nV A.mxeSel e).1, ?_, ?_, ?_, ?_⟩
    · rw [(mxeQ_copy A.big A.nV A.mxeSel e).2]; exact (A.mxe_sel_so hreal hv0 hsel).2
    · rw [mxeCPat_slot]; simp only [mxeNode, show ¬ (A.nV + e < A.nV) by omega, if_false,
        Nat.add_sub_cancel_left]; exact l
    · rw [mxeCPat_slot]; simp only [mxeNode, show ¬ (A.nV + e < A.nV) by omega, if_false,
        Nat.add_sub_cancel_left]; exact hD
    · rw [mxeCPat_wt]; simp only [mxeWt, show ¬ (A.nV + e < A.nV) by omega, if_false,
        Nat.add_sub_cancel_left]; rw [← hD]; exact r
  · -- ordinary nodes
    intro v hv hs r hr t ht
    by_cases hvN : v < A.nV
    · rw [(mxeQ_old A.big A.nV A.mxeSel hvN).2] at hr ht
      by_cases hso : A.big.so v
      · have hso' : A.mxeS.so v = true := by rw [(mxeQ_old A.big A.nV A.mxeSel hvN).1]; exact hso
        rw [mx_mom_so hwf Q hso']
        have hm := hflat v r hr t ht
        rw [mx_mom_so A.big_wf Q0 hso] at hm
        by_cases hsv : A.mxeSel v
        · refine fsum_eq_zero _ fun e he => ?_
          rw [mxeS_ne] at he
          rw [hsoE e he]
          by_cases h1 : A.mxeSel (P.eso e)
          · rw [if_pos h1, if_neg (by omega)]
          · rw [if_neg h1, if_neg (fun h => by rw [← h] at hsv; exact absurd hsv (by simp [h1]))]
        · refine Eq.trans ?_ hm
          rw [mxeS_ne]
          refine fsum_congr _ fun e he => ?_
          rw [hsoE e he, (A.mxeS_edge he).2]
          by_cases h1 : A.mxeSel (P.eso e)
          · rw [if_pos h1, if_neg (by omega)]
            have : P.eso e ≠ v := fun h => by rw [h] at h1; exact absurd h1 (by simp [hsv])
            rw [if_neg (show A.big.eso e ≠ v from this)]
          · rw [if_neg h1]
            by_cases h2 : P.eso e = v
            · rw [if_pos h2, if_pos (show A.big.eso e = v from h2)]
              show soC _ (if A.mxeSel (P.eso e) then _ else Q0 e) r t = _
              rw [if_neg h1, (mxeQ_old A.big A.nV A.mxeSel (A.bnd e he).2).2]; rfl
            · rw [if_neg h2, if_neg (show ¬ A.big.eso e = v from h2)]
      · have hso' : A.mxeS.so v = false := by
          rw [(mxeQ_old A.big A.nV A.mxeSel hvN).1]; simpa using hso
        rw [mx_mom_sp hwf Q hso']
        refine Eq.trans ?_ (hflat v r hr t ht)
        rw [mx_mom_sp A.big_wf Q0 (by simpa using hso), mxeS_ne]
        refine fsum_congr _ fun e he => ?_
        obtain ⟨h1, h2⟩ := A.mxeS_edge he
        rw [h2, h1, (mxeSo_so_dim A.big A.nV A.mxeSel A.big_wf A.bnd he).2]
        by_cases hh : P.esp e = v
        · rw [if_pos hh, if_pos (show A.big.esp e = v from hh)]
          show spC _ (if A.mxeSel (P.eso e) then _ else Q0 e) r t = _
          split
          · rename_i hsel
            rw [big_eso, (A.mxe_sel_so hreal (A.bnd e he).1 hsel).2]
            subst hh
            exact hsp e he hsel _ r hr t ht
          · rfl
        · rw [if_neg hh, if_neg (show ¬ A.big.esp e = v from hh)]
    · obtain ⟨e', rfl⟩ : ∃ e', v = A.nV + e' := ⟨v - A.nV, by omega⟩
      have hs' : A.mxeSel (P.eso e') = false := by rw [hstdC] at hs; simpa using hs
      unfold mom
      refine fsum_eq_zero _ fun e he => ?_
      rw [mxeS_ne] at he
      obtain ⟨h1, h2⟩ := A.mxeS_edge he
      rw [emom_eq, h1, h2]
      have n1 : mxeSo A.big A.nV A.mxeSel e ≠ A.nV + e' := by
        unfold mxeSo; split
        · rename_i hsel
          intro h; have : e = e' := by omega
          subst this; simp [big_eso, hs'] at hsel
        · have := (A.bnd e he).1; simp only [big_eso]; omega
      have n2 : P.esp e ≠ A.nV + e' := by have := (A.bnd e he).2; omega
      rw [if_neg n1, if_neg n2]; grind
  · -- transport
    intro e he hs A' hA
    rw [mxeS_ne] at he
    have hsel : A.mxeSel (P.eso e) = true := by
      cases hc : A.mxeSel (P.eso e)
      · have : A.mxeS.eso e = P.eso e := by rw [hsoE e he]; simp [hc]
        rw [this, hstdN _ (A.bnd e he).1] at hs; exact absurd hs (by decide)
      · rfl
    rw [hsoE e he, if_pos hsel] at *
    rw [(A.mxeS_edge he).2, (mxeQ_old A.big A.nV A.mxeSel (A.bnd e he).2).2, mxeCPat_wt]
    show tr 8 (mmul 8 (ml_so8Gen (mx_lab (A.mxeWt D (A.nV + e))) A')
      (soC _ (if A.mxeSel (P.eso e) then T e (lab e) else Q0 e))) = _
    rw [if_pos hsel]
    exact htr e he hsel _ A' hA
  · -- the reference configuration is flat at every `SO(8)` factor
    intro a _ r hr t ht
    have step1 : ∀ e < A.mxeS.ne, (if C.slot (A.mxeS.eso e) = a ∧ std (A.mxeS.eso e) = false then
        soC (A.mxeS.dim (A.mxeS.esp e)) (Q0 e) r t else 0) =
        fsum A.nV (fun v => if P.eso e = v ∧ A.mxeSel v = true ∧ D.φ (A.node v) = a then
          soC (A.big.dim (P.esp e)) (Q0 e) r t else 0) := by
      intro e he
      rw [mxeS_ne] at he
      rw [fsum_single (p := P.eso e) (A.bnd e he).1 (fun v _ hv => if_neg
        (fun (h : P.eso e = v ∧ _) => hv h.1.symm))]
      rw [(A.mxeS_edge he).2, (mxeQ_old A.big A.nV A.mxeSel (A.bnd e he).2).2, hsoE e he]
      by_cases h1 : A.mxeSel (P.eso e)
      · rw [if_pos h1, mxeCPat_slot, hstdC]
        simp only [mxeNode, show ¬ (A.nV + e < A.nV) by omega, if_false, Nat.add_sub_cancel_left,
          h1, Bool.not_true, true_and]
        by_cases hh : D.φ (A.node (P.eso e)) = a <;> simp [hh]
      · rw [if_neg h1, hstdN _ (A.bnd e he).1]
        simp [h1]
    rw [fsum_congr _ step1, mxeS_ne, fsum_comm]
    refine fsum_eq_zero _ fun v hv => ?_
    by_cases hva : A.mxeSel v = true ∧ D.φ (A.node v) = a
    · obtain ⟨hso, hd⟩ := A.mxe_sel_so hreal hv hva.1
      have hm := hflat v r (by rw [hd]; exact hr) t (by rw [hd]; exact ht)
      rw [mx_mom_so A.big_wf Q0 hso] at hm
      refine Eq.trans ?_ hm
      refine fsum_congr _ fun e _ => ?_
      by_cases hh : P.eso e = v
      · rw [if_pos ⟨hh, hva⟩, if_pos (show A.big.eso e = v from hh)]; rfl
      · rw [if_neg (fun h => hh h.1), if_neg (show ¬ A.big.eso e = v from hh)]
    · exact fsum_eq_zero _ fun e _ => if_neg (fun h => hva h.2)

end AdeSub

/-! ## Closed walks in the split quiver -/

/-- Between two consecutive steps meeting at an `SO` node `v` with `al v`, the walk bounces
(both steps use the same edge). -/
def mxeMeet (q : OSQ) (al : Nat → Bool) : Step → List Step → Prop
  | _, [] => True
  | s, t :: ts => (q.so (s.tgt q) = true → al (s.tgt q) = true → s.e = t.e) ∧ mxeMeet q al t ts

theorem mxe_step_src (Γ : OSQ) (N : Nat) (sel : Nat → Bool) {t : Step} (ht : t.e < Γ.ne) :
    t.src (mxeQ Γ N sel) = if t.fwd then mxeSo Γ N sel t.e else Γ.esp t.e := by
  unfold Step.src; rw [(mxeQ_edge Γ N sel ht).1, (mxeQ_edge Γ N sel ht).2]

theorem mxe_step_tgt (Γ : OSQ) (N : Nat) (sel : Nat → Bool) {t : Step} (ht : t.e < Γ.ne) :
    t.tgt (mxeQ Γ N sel) = if t.fwd then Γ.esp t.e else mxeSo Γ N sel t.e := by
  unfold Step.tgt; rw [(mxeQ_edge Γ N sel ht).1, (mxeQ_edge Γ N sel ht).2]

/-- Two steps meeting at a node of `Γ` meet in the split quiver, unless they meet at a selected
`SO` node through different edges. -/
theorem mxe_meet (Γ : OSQ) (hΓ : Γ.WF) (N : Nat) (sel al : Nat → Bool)
    (hN : ∀ e < Γ.ne, Γ.eso e < N) (hsa : ∀ v < N, sel v = true → al v = true) {s t : Step} (hs : s.e < Γ.ne) (ht : t.e < Γ.ne)
    (h : s.tgt Γ = t.src Γ) (hb : Γ.so (s.tgt Γ) = true → al (s.tgt Γ) = true → s.e = t.e) :
    s.tgt (mxeQ Γ N sel) = t.src (mxeQ Γ N sel) := by
  rw [mxe_step_tgt Γ N sel hs, mxe_step_src Γ N sel ht]
  unfold Step.tgt Step.src at h
  unfold Step.tgt at hb
  have e1 := hΓ.edge_types s.e hs
  have e2 := hΓ.edge_types t.e ht
  cases hsf : s.fwd <;> cases htf : t.fwd <;> simp only [hsf, htf, if_true, Bool.false_eq_true,
    if_false] at h hb ⊢
  · rw [h] at e1; rw [e1.1] at e2; exact absurd e2.2 (by decide)
  · -- both at the SO end
    unfold mxeSo
    by_cases hv : sel (Γ.eso s.e)
    · have := hb e1.1 (hsa _ (hN _ hs) hv); rw [this]
    · rw [if_neg hv, if_neg (by rw [← h]; exact hv), h]
  · exact h
  · rw [← h] at e2; rw [e1.2] at e2; exact absurd e2.1 (by decide)

theorem mxe_chain (Γ : OSQ) (hΓ : Γ.WF) (N : Nat) (sel al : Nat → Bool)
    (hN : ∀ e < Γ.ne, Γ.eso e < N) (hsa : ∀ v < N, sel v = true → al v = true) :
    ∀ (s : Step) (ss : List Step), s.e < Γ.ne → (∀ t ∈ ss, t.e < Γ.ne) → Chain Γ s ss →
      mxeMeet Γ al s ss → Chain (mxeQ Γ N sel) s ss := by
  intro s ss
  induction ss generalizing s with
  | nil => intro _ _ _ _; trivial
  | cons t ts ih =>
    intro hs hts hc hm
    have ht : t.e < Γ.ne := hts t (by simp)
    obtain ⟨c1, c2⟩ := hc
    obtain ⟨m1, m2⟩ := hm
    exact ⟨mxe_meet Γ hΓ N sel al hN hsa hs ht c1 m1, ih t ht (fun u hu => hts u (by simp [hu])) c2 m2⟩

theorem mxe_chain_last (q : OSQ) (s' : Step) :
    ∀ (s : Step) (ss : List Step), Chain q s (ss ++ [s']) → Chain q s ss ∧ lastTgt q s ss = s'.src q := by
  intro s ss
  induction ss generalizing s with
  | nil => intro h; exact ⟨trivial, h.1⟩
  | cons t ts ih =>
    intro h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨i1, i2⟩ := ih t h2
    exact ⟨⟨h1, i1⟩, i2⟩

/-- **Closed walks survive the splitting** when every passage through a selectable `SO` node is a
bounce (checked on the walk closed up by its first step). -/
theorem mxe_closed (Γ : OSQ) (hΓ : Γ.WF) (N : Nat) (sel al : Nat → Bool)
    (hN : ∀ e < Γ.ne, Γ.eso e < N) (hsa : ∀ v < N, sel v = true → al v = true) (s : Step) (ss : List Step)
    (hin : s.e < Γ.ne ∧ ∀ t ∈ ss, t.e < Γ.ne) (hc : Chain Γ s (ss ++ [s]))
    (hm : mxeMeet Γ al s (ss ++ [s])) : Closed (mxeQ Γ N sel) s ss :=
  mxe_chain_last _ s s ss (mxe_chain Γ hΓ N sel al hN hsa s (ss ++ [s]) hin.1
    (fun t ht => by
      rcases List.mem_append.mp ht with h | h
      · exact hin.2 t h
      · simp at h; subst h; exact hin.1) hc hm)


/-! ## Bounce walks only see the `USp` moments -/

/-- The walk `e₁, ē₁, e₂, ē₂, …` from a `USp` node, bouncing at the `SO` ends. -/
def mxeBw : List Nat → List Step
  | [] => []
  | e :: es => ⟨e, false⟩ :: ⟨e, true⟩ :: mxeBw es

/-- The last edge of a nonempty list. -/
def mxeLast : Nat → List Nat → Nat
  | e, [] => e
  | _, x :: xs => mxeLast x xs

section
variable {R : Type} [Lean.Grind.CommRing R]

theorem mxe_Zw_bw (q q' : OSQ) (Q Q' : Config R) (m : Nat) :
    ∀ (e : Nat) (es : List Nat), (∀ x ∈ e :: es, q.so (q.eso x) = true ∧ q'.so (q'.eso x) = true ∧
      q.so (q.esp x) = false ∧ q'.so (q'.esp x) = false ∧
      q.dim (q.esp x) = m ∧ q'.dim (q'.esp x) = m ∧
      MEq m m (spC (q.dim (q.eso x)) (Q x)) (spC (q'.dim (q'.eso x)) (Q' x))) →
    MEq m m (Zw q Q ⟨e, false⟩ (⟨e, true⟩ :: mxeBw es)) (Zw q' Q' ⟨e, false⟩ (⟨e, true⟩ :: mxeBw es)) := by
  have key : ∀ (q : OSQ) (Q : Config R) (x : Nat), q.so (q.eso x) = true →
      ∀ (Z : Mat R), MEq m m (mmul (q.dim (q.eso x)) (tp (Q x)) (mmul (q.dim (q.eso x)) one
        (mmul m (Q x) Z))) (mmul m (spC (q.dim (q.eso x)) (Q x)) Z) := by
    intro q Q x _ Z
    refine MEq.trans (mmul_congr (MEq.refl _ _ _) (one_mmul _ _ _)) ?_
    rw [← mmul_assoc]; exact MEq.refl _ _ _
  intro e es
  induction es generalizing e with
  | nil =>
    intro h
    obtain ⟨h1, h1', -, -, -, -, hs⟩ := h e (by simp)
    simp only [mxeBw, Zw, X, Step.tgt, Bool.false_eq_true, if_false, if_true, pm, Pf, h1, h1']
    refine MEq.trans (mmul_congr (MEq.refl _ _ _) (one_mmul _ _ _)) ?_
    refine MEq.trans ?_ (mmul_congr (MEq.refl _ _ _) (one_mmul _ _ _)).symm
    exact hs
  | cons x xs ih =>
    intro h
    obtain ⟨h1, h1', h2, h2', d1, d1', hs⟩ := h e (by simp)
    have ih' := ih x (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [mxeBw, Zw, X, Step.tgt, Bool.false_eq_true, if_false, if_true, pm, Pf, h1, h1', h2, h2',
      d1, d1']
    refine MEq.trans (key q Q e h1 _) ?_
    refine MEq.trans ?_ (key q' Q' e h1' _).symm
    exact mmul_congr hs (mmul_congr (MEq.refl _ _ _) ih')

end


theorem mxeBw_mem : ∀ {es : List Nat} {x : Nat}, x ∈ es → (⟨x, false⟩ : Step) ∈ mxeBw es
  | [], _, h => absurd h (by simp)
  | e :: es, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [mxeBw]
    · simp only [mxeBw, List.mem_cons]; exact Or.inr (Or.inr (mxeBw_mem h))

theorem mxe_step_agree {R : Type} [Lean.Grind.CommRing R] (Γ : OSQ) (hΓ : Γ.WF) (N : Nat)
    (sel : Nat → Bool) (hN : ∀ e < Γ.ne, Γ.eso e < N ∧ Γ.esp e < N) {t : Step} (ht : t.e < Γ.ne)
    {Q Q' : Config R} (hq : Q t.e = Q' t.e) : StepAgree (mxeQ Γ N sel) Γ Q Q' t := by
  have h1 := mxeSo_so_dim Γ N sel hΓ hN ht
  have h2 := mxeQ_old Γ N sel (hN t.e ht).2
  refine ⟨hq, ?_, ?_, ?_, ?_⟩ <;> simp only [Step.src, Step.tgt] <;>
    rw [(mxeQ_edge Γ N sel ht).1, (mxeQ_edge Γ N sel ht).2] <;> split <;>
    first | exact h1.2 | exact h1.1 | exact h2.2 | exact h2.1


theorem mxe_tgt_congr {q q' : OSQ} (h : q.edges = q'.edges) (t : Step) : t.tgt q = t.tgt q' := by
  unfold Step.tgt OSQ.eso OSQ.esp; rw [h]

theorem mxe_src_congr {q q' : OSQ} (h : q.edges = q'.edges) (t : Step) : t.src q = t.src q' := by
  unfold Step.src OSQ.eso OSQ.esp; rw [h]

theorem mxe_chain_congr {q q' : OSQ} (h : q.edges = q'.edges) :
    ∀ (s : Step) (ss : List Step), Chain q s ss → Chain q' s ss := by
  intro s ss
  induction ss generalizing s with
  | nil => intro _; trivial
  | cons t ts ih =>
    intro hc
    exact ⟨by rw [← mxe_tgt_congr h, ← mxe_src_congr h]; exact hc.1, ih t hc.2⟩

theorem mxe_meet_congr {q q' : OSQ} (h : q.edges = q'.edges) (hs : ∀ v, q.so v = q'.so v)
    (al : Nat → Bool) : ∀ (s : Step) (ss : List Step), mxeMeet q al s ss → mxeMeet q' al s ss := by
  intro s ss
  induction ss generalizing s with
  | nil => intro _; trivial
  | cons t ts ih =>
    intro hc
    exact ⟨by rw [← mxe_tgt_congr h, ← hs]; exact hc.1, ih t hc.2⟩


/-- Boolean form of `mxeMeet`. -/
def mxeMeetB (q : OSQ) (al : Nat → Bool) : Step → List Step → Bool
  | _, [] => true
  | s, t :: ts => (!(q.so (s.tgt q) && al (s.tgt q)) || s.e == t.e) && mxeMeetB q al t ts

theorem mxeMeet_of_B (q : OSQ) (al : Nat → Bool) :
    ∀ (s : Step) (ss : List Step), mxeMeetB q al s ss = true → mxeMeet q al s ss := by
  intro s ss
  induction ss generalizing s with
  | nil => intro _; trivial
  | cons t ts ih =>
    intro h
    simp only [mxeMeetB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_iff_eq] at h
    refine ⟨fun h1 h2 => ?_, ih t h.2⟩
    rcases h.1 with (h3 | h3) | h3
    · rw [h1] at h3; exact absurd h3 (by decide)
    · rw [h2] at h3; exact absurd h3 (by decide)
    · exact h3

end N2.HU
