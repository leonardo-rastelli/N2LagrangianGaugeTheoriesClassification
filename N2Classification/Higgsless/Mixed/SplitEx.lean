import N2Classification.Higgsless.Mixed.Split
import N2Classification.Higgsless.Cover.TrunkLeaf

/-!
# Selective splitting of the `SO(8)` nodes of an `LPat` with special nodes (`th3_`)

`TrkPat.mx_split` (`Mixed/Split.lean`) splits *every* `SO` node of a `TrkPat`.  Here the pattern is
an `LPat` (virtual leaves allowed) carrying an `ExWitness` with special nodes (mixed `SO(7)`,
`USp(4)/SO(5)`, …), and only the real pattern nodes with role `soV 8` are split:

* `mxSelQ Γ N sel`: the edges with `sel e` get a private `SO` copy `N + e` (dimension of
  `Γ.eso e`); all other edges, and all other nodes, are unchanged;
* `LPat.mxSelPat`, `LPat.mxSelCPat`: the placement of the split pattern on the skeleton and its
  content placement (no uniformity needed: every copy carries one edge, every other node is not at
  an `SO(8)` factor, where an orthosymplectic role determines the weight);
* `LPat.mx_selSplit`: an `ExWitness` on `Γ` in which every `soV 8` node is **standard** (its
  configuration `Q₀` is flat there as a vector node), per-edge transports `T e l` of the edges at
  those nodes (`htr`, `hsp`), and an edge `e₀` with `T e₀ l = Q₀ e₀`, `tr((soC Q₀ e₀)²) ≠ 0`, give a
  Higgs witness of **every** realisation, whatever `8`s each `SO(8)` factor uses on its edges.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- Selective private copies of the `SO` ends (`sel e`: edge `e` moves to the copy `N + e`). -/
def mxSelQ (Γ : OSQ) (N : Nat) (sel : Nat → Bool) : OSQ where
  so v := if v < N then Γ.so v else true
  dim v := if v < N then Γ.dim v else Γ.dim (Γ.eso (v - N))
  edges := (List.range Γ.ne).map (fun e => (if sel e then N + e else Γ.eso e, Γ.esp e))

section
variable (Γ : OSQ) (N : Nat) (sel : Nat → Bool)

theorem mxSelQ_ne : (mxSelQ Γ N sel).ne = Γ.ne := by simp [mxSelQ, OSQ.ne]

theorem mxSelQ_edge {e : Nat} (he : e < Γ.ne) :
    (mxSelQ Γ N sel).eso e = (if sel e then N + e else Γ.eso e) ∧
      (mxSelQ Γ N sel).esp e = Γ.esp e := by
  have : (mxSelQ Γ N sel).edges.getD e (0, 0) = (if sel e then N + e else Γ.eso e, Γ.esp e) := by
    simp [mxSelQ, List.getD_eq_getElem?_getD, he]
  exact ⟨by show ((mxSelQ Γ N sel).edges.getD e (0, 0)).1 = _; rw [this],
    by show ((mxSelQ Γ N sel).edges.getD e (0, 0)).2 = _; rw [this]⟩

theorem mxSelQ_old {v : Nat} (hv : v < N) :
    (mxSelQ Γ N sel).so v = Γ.so v ∧ (mxSelQ Γ N sel).dim v = Γ.dim v := by
  simp [mxSelQ, hv]

theorem mxSelQ_copy (e : Nat) :
    (mxSelQ Γ N sel).so (N + e) = true ∧ (mxSelQ Γ N sel).dim (N + e) = Γ.dim (Γ.eso e) := by
  constructor <;> simp only [mxSelQ, show ¬ (N + e < N) by omega, if_false,
    Nat.add_sub_cancel_left]

theorem mxSelQ_wf (hΓ : Γ.WF) (hN : ∀ e < Γ.ne, Γ.eso e < N ∧ Γ.esp e < N) :
    (mxSelQ Γ N sel).WF := by
  constructor
  · intro e he
    rw [mxSelQ_ne] at he
    obtain ⟨h1, h2⟩ := mxSelQ_edge Γ N sel he
    rw [h1, h2, (mxSelQ_old Γ N sel (hN e he).2).1]
    refine ⟨?_, (hΓ.edge_types e he).2⟩
    split
    · exact (mxSelQ_copy Γ N sel e).1
    · rw [(mxSelQ_old Γ N sel (hN e he).1).1]; exact (hΓ.edge_types e he).1
  · intro v hv
    by_cases h : v < N
    · rw [(mxSelQ_old Γ N sel h).1] at hv; rw [(mxSelQ_old Γ N sel h).2]; exact hΓ.usp_even v hv
    · simp [mxSelQ, h] at hv

end

/-- `soV 8` is the only orthosymplectic role at `D 4`. -/
theorem th3_role_D4 {w : List Nat} {ρ : Role} (h : ρ ∈ roles (.D 4) w) : ρ = .soV 8 := by
  simp only [roles] at h
  revert h; split <;> split <;> simp

namespace LPat
variable {s : Skeleton} {Γ : OSQ} (P : LPat s Γ)

/-- The real `soV 8` nodes. -/
def is8 (v : Nat) : Bool := !P.virt v && decide (P.ρ v = .soV 8)
/-- The edges at real `soV 8` nodes. -/
def mxSel (e : Nat) : Bool := P.is8 (Γ.eso e)

theorem is8_true {v : Nat} (h : P.is8 v = true) : P.virt v = false ∧ P.ρ v = .soV 8 := by
  unfold is8 at h; simp at h; exact h

theorem mxSel_true {e : Nat} (h : P.mxSel e = true) :
    P.virt (Γ.eso e) = false ∧ P.ρ (Γ.eso e) = .soV 8 := P.is8_true h

theorem mxSel_false {e : Nat} (h : P.mxSel e = false) (hr : P.virt (Γ.eso e) = false) :
    P.ρ (Γ.eso e) ≠ .soV 8 := by
  unfold mxSel is8 at h; simp [hr] at h; exact h

/-- The split quiver. -/
abbrev mxSQ : OSQ := mxSelQ Γ P.nV P.mxSel

theorem mxS_bnd : ∀ e < Γ.ne, Γ.eso e < P.nV ∧ Γ.esp e < P.nV := P.bnd

theorem mxS_eso {e : Nat} (he : e < Γ.ne) :
    P.mxSQ.eso e = (if P.mxSel e then P.nV + e else Γ.eso e) := (mxSelQ_edge Γ P.nV P.mxSel he).1
theorem mxS_esp {e : Nat} (he : e < Γ.ne) : P.mxSQ.esp e = Γ.esp e :=
  (mxSelQ_edge Γ P.nV P.mxSel he).2

/-- Node map of the split pattern. -/
def mxSτ (v : Nat) : Nat := if v < P.nV then P.τ v else P.τ (Γ.eso (v - P.nV))
/-- Virtual nodes of the split pattern. -/
def mxSv (v : Nat) : Bool := if v < P.nV then P.virt v else P.virt (Γ.eso (v - P.nV))

theorem mxS_eso_data {e : Nat} (he : e < Γ.ne) :
    P.mxSτ (P.mxSQ.eso e) = P.τ (Γ.eso e) ∧ P.mxSv (P.mxSQ.eso e) = P.virt (Γ.eso e) := by
  rw [P.mxS_eso he]
  have hb := (P.bnd e he).1
  split
  · simp only [mxSτ, mxSv, show ¬ (P.nV + e < P.nV) by omega, if_false, Nat.add_sub_cancel_left]
    exact ⟨trivial, trivial⟩
  · simp [mxSτ, mxSv, hb]

theorem mxS_esp_data {e : Nat} (he : e < Γ.ne) :
    P.mxSτ (P.mxSQ.esp e) = P.τ (Γ.esp e) ∧ P.mxSv (P.mxSQ.esp e) = P.virt (Γ.esp e) := by
  rw [P.mxS_esp he]
  have hb := (P.bnd e he).2
  simp [mxSτ, mxSv, hb]

/-- The split pattern on the skeleton. -/
def mxSelPat : SkPat s P.mxSQ where
  nV := P.nV + Γ.ne
  node := P.mxSτ
  virt := P.mxSv
  sk := P.σ
  fwd := P.fwd
  wf := mxSelQ_wf Γ P.nV P.mxSel P.wf P.bnd
  bnd e he := by
    rw [mxSelQ_ne] at he
    rw [P.mxS_eso he, P.mxS_esp he]
    have := P.bnd e he
    refine ⟨?_, by omega⟩
    split <;> omega
  vdim v hv h := by
    by_cases hl : v < P.nV
    · simp only [mxSv, hl, if_true] at h
      rw [(mxSelQ_old Γ P.nV P.mxSel hl).1, (mxSelQ_old Γ P.nV P.mxSel hl).2]
      exact P.vdim v hl h
    · obtain ⟨e, rfl⟩ : ∃ e, v = P.nV + e := ⟨v - P.nV, by omega⟩
      have he : e < Γ.ne := by omega
      simp only [mxSv, hl, if_false, Nat.add_sub_cancel_left] at h
      rw [(mxSelQ_copy Γ P.nV P.mxSel e).1, (mxSelQ_copy Γ P.nV P.mxSel e).2]
      exact ⟨(P.vdim _ (P.bnd e he).1 h).1, rfl⟩
  node_lt v hv h := by
    by_cases hl : v < P.nV
    · simp only [mxSv, hl, if_true] at h; simp only [mxSτ, hl, if_true]
      exact ⟨P.nlt v hl h, P.kind v hl h⟩
    · obtain ⟨e, rfl⟩ : ∃ e, v = P.nV + e := ⟨v - P.nV, by omega⟩
      have he : e < Γ.ne := by omega
      simp only [mxSv, hl, if_false, Nat.add_sub_cancel_left] at h
      simp only [mxSτ, hl, if_false, Nat.add_sub_cancel_left]
      exact ⟨P.nlt _ (P.bnd e he).1 h, P.kind _ (P.bnd e he).1 h⟩
  sk_lt e he hr := by
    rw [mxSelQ_ne] at he
    rw [(P.mxS_eso_data he).2] at hr
    refine ⟨P.elt e he hr, P.eh e he hr, ?_⟩
    rw [(P.mxS_eso_data he).1, (P.mxS_esp_data he).1]
    have e1 := P.ea e he hr
    have e2 := P.eb e he hr
    cases hf : P.fwd e
    · simp only [hf, Bool.false_eq_true, if_false] at e1 e2 ⊢; exact ⟨e2, e1⟩
    · simp only [hf, if_true] at e1 e2 ⊢; exact ⟨e1, e2⟩
  sk_inj e he e' he' hr hr' h := by
    rw [mxSelQ_ne] at he he'
    rw [(P.mxS_eso_data he).2] at hr
    rw [(P.mxS_eso_data he').2] at hr'
    exact P.inj e he e' he' hr hr' h
  leaf_inj e he e' he' hr hr' h := by
    rw [mxSelQ_ne] at he he'
    rw [(P.mxS_eso_data he).2] at hr
    rw [(P.mxS_eso_data he').2] at hr'
    rw [(P.mxS_esp_data he).1, (P.mxS_esp_data he').1] at h
    exact P.leaf_inj e he e' he' hr hr' h

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)

/-- Weights of the split pattern. -/
def mxSWt (v : Nat) : List Nat :=
  if v < P.nV then P.wt D v else wAt (D.hyp (P.σ (v - P.nV))) (D.φ (P.τ (Γ.eso (v - P.nV))))

/-- A real node whose role is not `soV 8` is not at an `SO(8)` factor. -/
theorem not_D4 (hfs : ∀ f ∈ fs, f.Adm) {v : Nat} (hv : v < P.nV) (hr : P.virt v = false)
    (hρ : P.ρ v ≠ .soV 8) : fs.getD (D.φ (P.τ v)) .G2 ≠ .D 4 := by
  intro h4
  have m := P.wt_role D hfs hv hr
  rw [h4] at m
  exact hρ (th3_role_D4 m)

theorem w_nonD4 (hfs : ∀ f ∈ fs, f.Adm) {e v : Nat} (he : e < Γ.ne)
    (hr : P.virt (Γ.eso e) = false) (hv : TrkPat.IsEnd (Γ := Γ) e v)
    (h4 : fs.getD (D.φ (P.τ v)) .G2 ≠ .D 4) :
    wAt (D.hyp (P.σ e)) (D.φ (P.τ v)) = P.wt D v :=
  cov_role_uniq h4 (P.at_end D hfs he hr hv).2
    (P.wt_role D hfs (P.end_lt he hv) (P.end_real he hr hv))
    (by rw [P.sd v (P.end_lt he hv) (P.end_real he hr hv)]; rfl)

theorem esp_nonD4 (hfs : ∀ f ∈ fs, f.Adm) {e : Nat} (he : e < Γ.ne)
    (hr : P.virt (Γ.eso e) = false) : fs.getD (D.φ (P.τ (Γ.esp e))) .G2 ≠ .D 4 := by
  have m := (P.at_end D hfs he hr (Or.inr rfl)).2
  have hsd := P.sd _ (P.bnd e he).2 (P.esp_real he)
  rw [(P.wf.edge_types e he).2] at hsd
  exact TrkPat.mx_not_D4' m hsd

theorem mxS_leaves (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hD : D.ResEq) :
    (P.mxSelPat).Leaves D (P.mxSWt D) := by
  intro e he hv
  rw [mxSelQ_ne] at he
  change P.mxSv (P.mxSQ.eso e) = true at hv
  rw [(P.mxS_eso_data he).2] at hv
  obtain ⟨h, hm, hl, hw⟩ := P.leaves D hfs hff hD e he hv
  refine ⟨h, hm, ?_, ?_⟩
  · change LocalAt (gaugeOf fs) h (D.φ (P.mxSτ (P.mxSQ.esp e)))
    rw [(P.mxS_esp_data he).1]; exact hl
  · change wAt h (D.φ (P.mxSτ (P.mxSQ.esp e))) = P.mxSWt D (P.mxSQ.esp e)
    rw [(P.mxS_esp_data he).1, P.mxS_esp he]
    simp only [mxSWt, (P.bnd e he).2, if_true]
    exact hw

theorem mxS_hw (hfs : ∀ f ∈ fs, f.Adm) : ∀ e < P.mxSQ.ne, P.mxSelPat.virt (P.mxSQ.eso e) = false →
    wAt (D.hyp (P.mxSelPat.sk e)) (D.φ (P.mxSelPat.node (P.mxSQ.eso e))) =
      P.mxSWt D (P.mxSQ.eso e) ∧
    wAt (D.hyp (P.mxSelPat.sk e)) (D.φ (P.mxSelPat.node (P.mxSQ.esp e))) =
      P.mxSWt D (P.mxSQ.esp e) := by
  intro e he hr
  rw [mxSelQ_ne] at he
  change P.mxSv (P.mxSQ.eso e) = false at hr
  rw [(P.mxS_eso_data he).2] at hr
  change wAt (D.hyp (P.σ e)) (D.φ (P.mxSτ (P.mxSQ.eso e))) = _ ∧
    wAt (D.hyp (P.σ e)) (D.φ (P.mxSτ (P.mxSQ.esp e))) = _
  rw [(P.mxS_eso_data he).1, (P.mxS_esp_data he).1, P.mxS_esp he]
  refine ⟨?_, ?_⟩
  · rw [P.mxS_eso he]
    cases hs : P.mxSel e
    · simp only [Bool.false_eq_true, if_false, mxSWt, (P.bnd e he).1, if_true]
      exact P.w_nonD4 D hfs he hr (Or.inl rfl)
        (P.not_D4 D hfs (P.bnd e he).1 hr (P.mxSel_false hs hr))
    · simp only [if_true, mxSWt, show ¬ (P.nV + e < P.nV) by omega, if_false,
        Nat.add_sub_cancel_left]
  · simp only [mxSWt, (P.bnd e he).2, if_true]
    exact P.w_nonD4 D hfs he hr (Or.inr rfl) (P.esp_nonD4 D hfs he hr)

theorem mxS_hrole (hfs : ∀ f ∈ fs, f.Adm) : ∀ v < P.mxSelPat.nV, P.mxSelPat.virt v = false →
    RoleModel (fs.getD (D.φ (P.mxSelPat.node v)) .G2) (P.mxSWt D v) (P.mxSQ.so v)
      (P.mxSQ.dim v) := by
  intro v hv hr
  change v < P.nV + Γ.ne at hv
  change P.mxSv v = false at hr
  change RoleModel (fs.getD (D.φ (P.mxSτ v)) .G2) _ _ _
  by_cases hl : v < P.nV
  · simp only [mxSv, hl, if_true] at hr
    simp only [mxSτ, mxSWt, hl, if_true]
    rw [(mxSelQ_old Γ P.nV P.mxSel hl).1, (mxSelQ_old Γ P.nV P.mxSel hl).2]
    exact P.hrole D hfs v hl hr
  · obtain ⟨e, rfl⟩ : ∃ e, v = P.nV + e := ⟨v - P.nV, by omega⟩
    have he : e < Γ.ne := by omega
    simp only [mxSv, hl, if_false, Nat.add_sub_cancel_left] at hr
    simp only [mxSτ, mxSWt, hl, if_false, Nat.add_sub_cancel_left]
    rw [(mxSelQ_copy Γ P.nV P.mxSel e).1, (mxSelQ_copy Γ P.nV P.mxSel e).2]
    have hv0 := (P.bnd e he).1
    have m := (P.at_end D hfs he hr (Or.inl rfl)).2
    have hsd := P.sd _ hv0 hr
    rw [(P.wf.edge_types e he).1] at hsd
    exact cov_role_model (cov_adm hfs (D.φ_lt (P.nlt _ hv0 hr))) m hsd

/-- The content placement of the split pattern (no uniformity needed). -/
noncomputable def mxSelCPat (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hD : D.ResEq) :
    CPat P.mxSQ fs c :=
  P.mxSelPat.toCPat D hff (P.mxSWt D) (P.mxS_leaves D hfs hff hD) (P.mxS_hw D hfs)
    (P.mxS_hrole D hfs)

/-! ## Moment maps of the split quiver -/

section Mom
variable {Q Q0 : Config GI}

theorem mxS_mom_sp (hQ : ∀ e < Γ.ne, ∀ a < Γ.dim (Γ.esp e), ∀ b < Γ.dim (Γ.esp e),
      spC (P.mxSQ.dim (P.mxSQ.eso e)) (Q e) a b = spC (Γ.dim (Γ.eso e)) (Q0 e) a b)
    {v : Nat} (hv : v < P.nV) (hso : Γ.so v = false) {a b : Nat} (ha : a < Γ.dim v)
    (hb : b < Γ.dim v) : mom P.mxSQ Q v a b = mom Γ Q0 v a b := by
  have hwf : P.mxSQ.WF := mxSelQ_wf Γ P.nV P.mxSel P.wf P.bnd
  have hso' : P.mxSQ.so v = false := by rw [(mxSelQ_old Γ P.nV P.mxSel hv).1]; exact hso
  rw [mx_mom_sp hwf Q hso', mx_mom_sp P.wf Q0 hso, mxSelQ_ne]
  refine fsum_congr _ fun e he => ?_
  rw [P.mxS_esp he]
  by_cases h : Γ.esp e = v
  · rw [if_pos h, if_pos h]; subst h; exact hQ e he a ha b hb
  · rw [if_neg h, if_neg h]

theorem mxS_mom_so (hQ : ∀ e < Γ.ne, P.mxSel e = false → Q e = Q0 e)
    {v : Nat} (hv : v < P.nV) (hso : Γ.so v = true) (h8 : P.is8 v = false) (a b : Nat) :
    mom P.mxSQ Q v a b = mom Γ Q0 v a b := by
  have hwf : P.mxSQ.WF := mxSelQ_wf Γ P.nV P.mxSel P.wf P.bnd
  have hso' : P.mxSQ.so v = true := by rw [(mxSelQ_old Γ P.nV P.mxSel hv).1]; exact hso
  rw [mx_mom_so hwf Q hso', mx_mom_so P.wf Q0 hso, mxSelQ_ne]
  refine fsum_congr _ fun e he => ?_
  rw [P.mxS_eso he, P.mxS_esp he, (mxSelQ_old Γ P.nV P.mxSel (P.bnd e he).2).2]
  cases hs : P.mxSel e
  · simp only [Bool.false_eq_true, if_false]
    rw [hQ e he hs]
  · have : Γ.eso e ≠ v := fun h => by
      unfold mxSel at hs; rw [h, h8] at hs; exact absurd hs (by decide)
    rw [if_pos rfl, if_neg (by omega), if_neg this]

theorem mxS_mom_8 {v : Nat} (hv : v < P.nV) (hso : Γ.so v = true) (h8 : P.is8 v = true)
    (a b : Nat) : mom P.mxSQ Q v a b = 0 := by
  have hwf : P.mxSQ.WF := mxSelQ_wf Γ P.nV P.mxSel P.wf P.bnd
  have hso' : P.mxSQ.so v = true := by rw [(mxSelQ_old Γ P.nV P.mxSel hv).1]; exact hso
  rw [mx_mom_so hwf Q hso', mxSelQ_ne]
  refine fsum_eq_zero _ fun e he => ?_
  rw [P.mxS_eso he]
  cases hs : P.mxSel e
  · have : Γ.eso e ≠ v := fun h => by
      unfold mxSel at hs; rw [h, h8] at hs; exact absurd hs (by decide)
    simp only [Bool.false_eq_true, if_false, this]
  · rw [if_pos rfl, if_neg (by omega)]

theorem mxS_mom_copy {e : Nat} (he : e < Γ.ne) (a b : Nat) :
    mom P.mxSQ Q (P.nV + e) a b =
      if P.mxSel e then soC (Γ.dim (Γ.esp e)) (Q e) a b else 0 := by
  have hwf : P.mxSQ.WF := mxSelQ_wf Γ P.nV P.mxSel P.wf P.bnd
  rw [mx_mom_so hwf Q (mxSelQ_copy Γ P.nV P.mxSel e).1, mxSelQ_ne]
  have key : ∀ e' < Γ.ne, (if P.mxSQ.eso e' = P.nV + e then
      soC (P.mxSQ.dim (P.mxSQ.esp e')) (Q e') a b else 0) =
      if e' = e then (if P.mxSel e then soC (Γ.dim (Γ.esp e)) (Q e) a b else 0) else 0 := by
    intro e' he'
    rw [P.mxS_eso he', P.mxS_esp he', (mxSelQ_old Γ P.nV P.mxSel (P.bnd e' he').2).2]
    by_cases h : e' = e
    · subst h; rw [if_pos rfl]
      cases P.mxSel e'
      · have := (P.bnd e' he').1
        simp only [Bool.false_eq_true, if_false]; rw [if_neg (by omega)]
      · simp
    · rw [if_neg h]
      cases P.mxSel e'
      · have := (P.bnd e' he').1
        simp only [Bool.false_eq_true, if_false]; rw [if_neg (by omega)]
      · simp only [if_true]; rw [if_neg (by omega)]
  rw [fsum_congr _ key, fsum_single he (fun e' _ h => if_neg h), if_pos rfl]

end Mom

theorem is8_so {v : Nat} (hv : v < P.nV) (h8 : P.is8 v = true) : Γ.so v = true ∧ Γ.dim v = 8 := by
  obtain ⟨hr, hρ⟩ := P.is8_true h8
  have := P.sd v hv hr
  rw [hρ] at this
  simp only [cov_roleSD, Option.some.injEq, Prod.mk.injEq] at this
  exact ⟨this.1.symm, this.2.symm⟩

theorem is8_D4 {fs : List Factor} {c : List SHyper} (D : RealData s fs c) (hfs : ∀ f ∈ fs, f.Adm)
    {v : Nat} (hv : v < P.nV) (h8 : P.is8 v = true) :
    fs.getD (D.φ (P.τ v)) .G2 = .D 4 := by
  obtain ⟨hr, hρ⟩ := P.is8_true h8
  have m := P.wt_role D hfs hv hr
  rw [hρ] at m
  exact (mx_soV8 m).1

/-! ## The split witness -/

section Main

/-- **Selective split witness.**  Every real `soV 8` node of `P` is a standard node of the
`ExWitness` `W` (its configuration is flat there as a vector node); the edges at those nodes carry
per-edge transports `T e l` to the label `l` of the `8` used (`htr`, `hsp`); all other edges keep
`W.Q`.  Then every realisation (any `8`s at every `SO(8)` factor) has a Higgs witness. -/
theorem mx_selSplit (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hD : D.ResEq)
    {std : Nat → Bool} {sns : List SNode} (W : ExWitness Γ std sns)
    (hsn : ∀ sn ∈ sns, P.SnOK std sn)
    (hcov : ∀ v < P.nV, P.virt v = false → std v = false → ∃ sn ∈ sns, v ∈ sn.cs)
    (h8 : ∀ v < P.nV, P.is8 v = true → std v = true)
    (T : Nat → Nat → Mat GI)
    (htr : ∀ e < Γ.ne, P.mxSel e = true → ∀ l A, A < 64 →
      tr 8 (mmul 8 (ml_so8Gen l A) (soC (Γ.dim (Γ.esp e)) (T e l))) =
        tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (Γ.dim (Γ.esp e)) (W.Q e))))
    (hsp : ∀ e < Γ.ne, P.mxSel e = true → ∀ l, ∀ a < Γ.dim (Γ.esp e), ∀ b < Γ.dim (Γ.esp e),
      spC 8 (T e l) a b = spC 8 (W.Q e) a b)
    (hT : ∀ e < Γ.ne, P.mxSel e = false → ∀ l, T e l = W.Q e)
    {e₀ : Nat} (he₀ : e₀ < Γ.ne) (hT₀ : ∀ l, T e₀ l = W.Q e₀)
    (hinv : wtrace Γ W.Q ⟨e₀, true⟩ [⟨e₀, false⟩, ⟨e₀, true⟩, ⟨e₀, false⟩] ≠ 0) :
    HasHiggsWitness fs c := by
  let C := P.mxSelCPat D hfs hff hD
  let lab : Nat → Nat := fun e => mx_lab (P.mxSWt D (P.nV + e))
  let Q : Config GI := fun e => T e (lab e)
  let std' : Nat → Bool := fun v => if v < P.nV then std v else !P.mxSel (v - P.nV)
  have hslot : ∀ v, C.toQModel.slot v = if P.mxSv v then fs.length else D.φ (P.mxSτ v) :=
    fun _ => rfl
  have hwt : ∀ v, C.toQModel.w v = P.mxSWt D v := fun _ => rfl
  have hnV : C.toQModel.nV = P.nV + Γ.ne := rfl
  have hQso : ∀ e < Γ.ne, P.mxSel e = false → Q e = W.Q e := fun e he hs => hT e he hs _
  have hd8 : ∀ e < Γ.ne, P.mxSel e = true → Γ.dim (Γ.eso e) = 8 :=
    fun e he hs => (P.is8_so (P.bnd e he).1 hs).2
  have hQsp : ∀ e < Γ.ne, ∀ a < Γ.dim (Γ.esp e), ∀ b < Γ.dim (Γ.esp e),
      spC (P.mxSQ.dim (P.mxSQ.eso e)) (Q e) a b = spC (Γ.dim (Γ.eso e)) (W.Q e) a b := by
    intro e he a ha b hb
    rw [P.mxS_eso he]
    cases hs : P.mxSel e
    · simp only [Bool.false_eq_true, if_false]
      rw [(mxSelQ_old Γ P.nV P.mxSel (P.bnd e he).1).2, hQso e he hs]
    · simp only [if_true]
      rw [(mxSelQ_copy Γ P.nV P.mxSel e).2, hd8 e he hs]
      exact hsp e he hs _ a ha b hb
  have hdim_old : ∀ v < P.nV, P.mxSQ.dim v = Γ.dim v := fun v hv => (mxSelQ_old Γ P.nV P.mxSel hv).2
  have hso_old : ∀ v < P.nV, P.mxSQ.so v = Γ.so v := fun v hv => (mxSelQ_old Γ P.nV P.mxSel hv).1
  -- old nodes that are not split: the moment map is unchanged
  have hmom_old : ∀ v < P.nV, P.is8 v = false →
      MEq (Γ.dim v) (Γ.dim v) (mom P.mxSQ Q v) (mom Γ W.Q v) := by
    intro v hv h8v a ha b hb
    cases hso : Γ.so v
    · exact P.mxS_mom_sp hQsp hv hso ha hb
    · exact P.mxS_mom_so hQso hv hso h8v a b
  refine C.hasWitness Q ⟨e₀, true⟩ [⟨e₀, false⟩, ⟨e₀, true⟩, ⟨e₀, false⟩] ?_ (mx_closed1 _ _) ?_
    (C.toQModel.nodeFlat_of_tr std' ?_ ?_)
  · refine ⟨by rw [mxSelQ_ne]; exact he₀, fun t ht => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rw [mxSelQ_ne]; rcases ht with rfl | rfl | rfl <;> exact he₀
  · -- the invariant
    have hq : Q e₀ = W.Q e₀ := hT₀ _
    have hb := P.bnd e₀ he₀
    have ty := P.wf.edge_types e₀ he₀
    have d1 : P.mxSQ.dim (P.mxSQ.eso e₀) = Γ.dim (Γ.eso e₀) ∧
        P.mxSQ.so (P.mxSQ.eso e₀) = Γ.so (Γ.eso e₀) := by
      rw [P.mxS_eso he₀]
      split
      · rw [(mxSelQ_copy Γ P.nV P.mxSel e₀).1, (mxSelQ_copy Γ P.nV P.mxSel e₀).2, ty.1]
        exact ⟨rfl, rfl⟩
      · exact ⟨hdim_old _ hb.1, hso_old _ hb.1⟩
    have d2 : P.mxSQ.dim (P.mxSQ.esp e₀) = Γ.dim (Γ.esp e₀) ∧
        P.mxSQ.so (P.mxSQ.esp e₀) = Γ.so (Γ.esp e₀) := by
      rw [P.mxS_esp he₀]; exact ⟨hdim_old _ hb.2, hso_old _ hb.2⟩
    have hag : ∀ t ∈ (⟨e₀, true⟩ : Step) :: [⟨e₀, false⟩, ⟨e₀, true⟩, ⟨e₀, false⟩],
        StepAgree P.mxSQ Γ Q W.Q t := by
      intro t ht
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;>
        exact ⟨hq, by simp only [Step.src, Step.tgt, if_true, Bool.false_eq_true, if_false,
          d1.1, d1.2, d2.1, d2.2, and_self]⟩
    rw [wtrace_congr2 _ _ _ _ _ _ hag]
    exact hinv
  · -- standard nodes
    intro v hv hs r hr t ht
    change v < P.nV + Γ.ne at hv
    by_cases hl : v < P.nV
    · have hs' : std v = true := by simpa [std', hl] using hs
      rw [hdim_old v hl] at hr ht
      cases h8v : P.is8 v
      · rw [hmom_old v hl h8v r hr t ht]; exact W.flat v hs' r hr t ht
      · exact P.mxS_mom_8 hl (P.is8_so hl h8v).1 h8v r t
    · obtain ⟨e, rfl⟩ : ∃ e, v = P.nV + e := ⟨v - P.nV, by omega⟩
      have he : e < Γ.ne := by omega
      have hs' : P.mxSel e = false := by simpa [std', hl] using hs
      rw [P.mxS_mom_copy he, hs']; rfl
  · -- the non-standard nodes, factor by factor
    intro a ha A hA
    by_cases hex : ∃ sn ∈ sns, D.φ (P.τ (sn.c 0)) = a
    · obtain ⟨sn, hm, hsa⟩ := hex
      obtain ⟨hne, hnd, hlt, hiff, hng, hgen⟩ := hsn sn hm
      have hc0 := c0_mem sn hne
      have hc0r := (hiff _ (hlt _ hc0)).mp hc0
      have hρ0 : P.ρ (sn.c 0) ≠ .soV 8 := by
        intro h
        have hg := hgen 0 (List.length_pos_iff.mpr hne)
        rw [h] at hg; exact hg
      have hnot4 : fs.getD a .G2 ≠ .D 4 := by
        rw [← hsa]; exact P.not_D4 D hfs (hlt _ hc0) hc0r.1 hρ0
      have hng' : ng (fs.getD a .G2) ≤ sn.ng := by
        rw [← hsa]
        exact hng _ (mem_kindFacs (D.kind _ (P.nlt _ (hlt _ hc0) hc0r.1) _ (self_mem_nodeFacs _)))
      have hmem : ∀ v < P.nV + Γ.ne, (C.toQModel.slot v = a ∧ std' v = false) ↔ v ∈ sn.cs := by
        intro v hv
        rw [hslot]
        by_cases hl : v < P.nV
        · simp only [std', mxSv, mxSτ, hl, if_true]
          constructor
          · rintro ⟨hsl, hs⟩
            cases hr : P.virt v
            · rw [hr] at hsl; simp only [Bool.false_eq_true, if_false] at hsl
              exact (hiff v hl).mpr ⟨hr, hs, D.φ_inj (P.nlt v hl hr) (P.nlt _ (hlt _ hc0) hc0r.1)
                (by rw [hsl, hsa])⟩
            · rw [hr] at hsl; simp at hsl; omega
          · intro hv'
            obtain ⟨hr, hs, hτ⟩ := (hiff v hl).mp hv'
            rw [hr]; simp only [Bool.false_eq_true, if_false]
            exact ⟨by rw [hτ, hsa], hs⟩
        · constructor
          · rintro ⟨hsl, hs⟩
            obtain ⟨e, rfl⟩ : ∃ e, v = P.nV + e := ⟨v - P.nV, by omega⟩
            have he : e < Γ.ne := by omega
            have hs' : P.mxSel e = true := by simpa [std', hl] using hs
            obtain ⟨hr, _⟩ := P.mxSel_true hs'
            simp only [mxSv, mxSτ, hl, if_false, Nat.add_sub_cancel_left, hr,
              Bool.false_eq_true] at hsl
            exact absurd (by rw [← hsl]; exact P.is8_D4 D hfs (P.bnd e he).1 hs') hnot4
          · intro hv'; exact absurd (hlt v hv') hl
      have e1 : (fsum C.toQModel.nV fun v => if C.toQModel.slot v = a ∧ std' v = false then
            tr (P.mxSQ.dim v) (mmul (P.mxSQ.dim v) (C.toQModel.Pi v A) (mom P.mxSQ Q v)) else 0) =
          fsum C.toQModel.nV (fun v => if v ∈ sn.cs then
            tr (P.mxSQ.dim v) (mmul (P.mxSQ.dim v) (C.toQModel.Pi v A) (mom P.mxSQ Q v)) else 0) :=
        fsum_congr _ fun v hv => by
          by_cases h : C.toQModel.slot v = a ∧ std' v = false
          · rw [if_pos h, if_pos ((hmem v hv).mp h)]
          · rw [if_neg h, if_neg (fun hm => h ((hmem v hv).mpr hm))]
      rw [e1, QModel.fsum_mem_list _ sn.cs _ hnd (fun x hx => by
        have := hlt x hx; change x < P.nV + Γ.ne; omega)]
      rw [← W.sflat sn hm A (by omega)]
      unfold SNode.F
      refine fsum_congr _ fun i hi => ?_
      have hci : sn.c i ∈ sn.cs := by
        show sn.cs.getD i 0 ∈ sn.cs
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
      have hcl := hlt _ hci
      obtain ⟨hcr, _, _⟩ := (hiff _ hcl).mp hci
      have hg := hgen i hi
      have hρi : P.ρ (sn.c i) ≠ .soV 8 := by intro h; rw [h] at hg; exact hg
      have h8i : P.is8 (sn.c i) = false := by
        cases h : P.is8 (sn.c i)
        · rfl
        · exact absurd (P.is8_true h).2 hρi
      rw [hdim_old _ hcl]
      refine tr_congr (mmul_congr ?_ (hmom_old _ hcl h8i))
      have hrole := P.wt_role D hfs hcl hcr
      revert hg
      cases hMr : roleM (P.ρ (sn.c i)) with
      | none => intro hg; exact hg.elim
      | some Mo =>
        intro hg
        have hirr := tk_irrep_role hrole hMr
        have hN : nodeM fs (C.toQModel.slot (sn.c i)) (C.toQModel.w (sn.c i)) = Mo := by
          rw [hslot, hwt]
          simp only [mxSv, mxSτ, mxSWt, hcl, if_true, hcr, Bool.false_eq_true, if_false]
          unfold nodeM
          rw [if_pos (D.φ_lt (P.nlt _ hcl hcr)), hirr]; rfl
        have hgA : MEq (Γ.dim (sn.c i)) (Γ.dim (sn.c i)) (Mo.gen A) (sn.gen i A) :=
          fun r hr t ht => (hg A (by omega) r hr t ht).symm
        unfold QModel.Pi SNode.pi
        rw [hN, hso_old _ hcl, hdim_old _ hcl]
        cases Γ.so (sn.c i)
        · simp only [Bool.false_eq_true, if_false]
          exact mmul_congr (fun r hr t ht => hgA t ht r hr) (MEq.refl _ _ _)
        · simp only [if_true]; exact hgA
    · -- no special node at `a`: only the copies of the split edges
      rw [hnV, fsum_add_range]
      have z1 : (fsum P.nV fun v => if C.toQModel.slot v = a ∧ std' v = false then
          tr (P.mxSQ.dim v) (mmul (P.mxSQ.dim v) (C.toQModel.Pi v A) (mom P.mxSQ Q v)) else 0) = 0 := by
        refine fsum_eq_zero _ fun v hv => if_neg ?_
        rintro ⟨hsl, hs⟩
        rw [hslot] at hsl
        simp only [std', mxSv, mxSτ, hv, if_true] at hsl hs
        cases hr : P.virt v
        · rw [hr] at hsl; simp only [Bool.false_eq_true, if_false] at hsl
          obtain ⟨sn, hm, hvm⟩ := hcov v hv hr hs
          obtain ⟨_, _, _, hiff, _, _⟩ := hsn sn hm
          have hτ := ((hiff v hv).mp hvm).2.2
          exact hex ⟨sn, hm, by rw [← hτ, hsl]⟩
        · rw [hr] at hsl; simp at hsl; omega
      rw [z1]
      -- each split copy: transport to the vector representation
      have key : ∀ e < Γ.ne, (if C.toQModel.slot (P.nV + e) = a ∧ std' (P.nV + e) = false then
          tr (P.mxSQ.dim (P.nV + e)) (mmul (P.mxSQ.dim (P.nV + e)) (C.toQModel.Pi (P.nV + e) A)
            (mom P.mxSQ Q (P.nV + e))) else 0) =
          if P.mxSel e = true ∧ D.φ (P.τ (Γ.eso e)) = a then
            tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (Γ.dim (Γ.esp e)) (W.Q e))) else 0 := by
        intro e he
        have hl : ¬ (P.nV + e < P.nV) := by omega
        have hsl : C.toQModel.slot (P.nV + e) =
            if P.virt (Γ.eso e) then fs.length else D.φ (P.τ (Γ.eso e)) := by
          rw [hslot]; simp only [mxSv, mxSτ, hl, if_false, Nat.add_sub_cancel_left]
        have hstd : std' (P.nV + e) = !P.mxSel e := by
          simp only [std', hl, if_false, Nat.add_sub_cancel_left]
        rw [hsl, hstd]
        cases hs : P.mxSel e
        · simp
        · obtain ⟨hr, hρ⟩ := P.mxSel_true hs
          simp only [hr, Bool.false_eq_true, if_false, Bool.not_true, and_true, true_and]
          by_cases hfa : D.φ (P.τ (Γ.eso e)) = a
          · rw [if_pos hfa, if_pos hfa]
            have hv0 := (P.bnd e he).1
            have h4 := P.is8_D4 D hfs hv0 hs
            have hA64 : A < 64 := by rw [← hfa, h4] at hA; exact hA
            have m := (P.at_end D hfs he hr (Or.inl rfl)).2
            rw [hρ, h4] at m
            have hPi : MEq 8 8 (C.toQModel.Pi (P.nV + e) A)
                (ml_so8Gen (mx_lab (P.mxSWt D (P.nV + e))) A) := by
              unfold QModel.Pi
              rw [(mxSelQ_copy Γ P.nV P.mxSel e).1, if_pos rfl, hslot, hwt]
              simp only [mxSv, mxSτ, hl, if_false, Nat.add_sub_cancel_left, hr,
                Bool.false_eq_true]
              have hw' : P.mxSWt D (P.nV + e) =
                  wAt (D.hyp (P.σ e)) (D.φ (P.τ (Γ.eso e))) := by
                simp only [mxSWt, hl, if_false, Nat.add_sub_cancel_left]
              rw [hw']
              exact mx_gen (D.φ_lt (P.nlt _ hv0 hr)) h4 m A
            have hdc : P.mxSQ.dim (P.nV + e) = 8 := by
              rw [(mxSelQ_copy Γ P.nV P.mxSel e).2]; exact hd8 e he hs
            rw [hdc, tr_congr (mmul_congr hPi (MEq.refl _ _ _))]
            have hmc : mom P.mxSQ Q (P.nV + e) = soC (Γ.dim (Γ.esp e)) (Q e) := by
              funext r t; rw [P.mxS_mom_copy he, hs]; rfl
            rw [hmc]
            exact htr e he hs _ A hA64
          · rw [if_neg hfa, if_neg hfa]
      rw [fsum_congr _ key]
      -- reduce to the vector F-terms of `W.Q` at the `soV 8` nodes
      have hz : (fsum Γ.ne fun e => if P.mxSel e = true ∧ D.φ (P.τ (Γ.eso e)) = a then
            tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (Γ.dim (Γ.esp e)) (W.Q e))) else 0) =
          tr 8 (mmul 8 (ml_so8Gen 0 A) (fun r t => fsum Γ.ne (fun e =>
            (if P.mxSel e = true ∧ D.φ (P.τ (Γ.eso e)) = a then soC (Γ.dim (Γ.esp e)) (W.Q e)
              else fun _ _ => 0) r t))) := by
        rw [mx_tr_fsum]
        refine fsum_congr _ fun e _ => ?_
        split
        · rfl
        · rw [mx_tr_zero _ _ _ (fun _ _ _ _ => rfl)]
      rw [hz, show ∀ x : GI, (0 : GI) + x = x from fun x => by grind]
      refine mx_tr_zero _ _ _ (fun r hr t ht => ?_)
      have step1 : ∀ e < Γ.ne, (if P.mxSel e = true ∧ D.φ (P.τ (Γ.eso e)) = a then
          soC (Γ.dim (Γ.esp e)) (W.Q e) else fun _ _ => (0 : GI)) r t =
          fsum P.nV (fun u => if Γ.eso e = u ∧ (P.is8 u = true ∧ D.φ (P.τ u) = a) then
            soC (Γ.dim (Γ.esp e)) (W.Q e) r t else 0) := by
        intro e he
        rw [fsum_single (p := Γ.eso e) (P.bnd e he).1 (fun u _ hu => if_neg
          (fun (h : Γ.eso e = u ∧ _) => hu h.1.symm))]
        by_cases hh : P.mxSel e = true ∧ D.φ (P.τ (Γ.eso e)) = a
        · rw [if_pos hh, if_pos ⟨rfl, hh⟩]
        · rw [if_neg hh, if_neg (fun h => hh h.2)]
      rw [fsum_congr _ step1, fsum_comm]
      refine fsum_eq_zero _ fun u hu => ?_
      by_cases hc : P.is8 u = true ∧ D.φ (P.τ u) = a
      · obtain ⟨hso, hd⟩ := P.is8_so hu hc.1
        have hm := W.flat u (h8 u hu hc.1) r (by rw [hd]; exact hr) t (by rw [hd]; exact ht)
        rw [mx_mom_so P.wf W.Q hso] at hm
        refine Eq.trans ?_ hm
        refine fsum_congr _ fun e _ => ?_
        by_cases hh : Γ.eso e = u
        · rw [if_pos ⟨hh, hc⟩, if_pos hh]
        · rw [if_neg (fun h => hh h.1), if_neg hh]
      · exact fsum_eq_zero _ fun e _ => if_neg (fun h => hc h.2)

end Main

end LPat

end N2.HU
