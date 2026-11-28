import N2Classification.Higgsless.Mixed.Split
import N2Classification.Higgsless.Cover.ADEPlace

/-!
# Selective splitting at the `SO(8)` pattern nodes (`mxd_`)

A generalisation of `TrkPat.mx_split` (`Mixed/Split.lean`) for patterns that also contain
ordinary `SO(N ≠ 8)` nodes.

* `mxgSelQ Γ N sel`: only the edges whose `SO` end `v` has `sel v` are moved to a private copy
  `N + e`; the other edges keep their `SO` end.
* `TrkPat.mxd_split`: `sel v := (ρ v = soV 8)`.  A configuration `Q₀` flat on `Γ` (every `SO(8)`
  treated as a vector node), per-edge transports `T e l` at the `SO(8)` ends only (`htr`: the
  `SO(8)` pairing through the `8` of label `l` equals the vector pairing of `Q₀ e`; `hsp`: same
  `USp` moment), and **any** edge `e₀` with a non-zero single-edge invariant
  `tr((Q₀ e₀ J Q₀ e₀ᵀ)²)` give a Higgs witness of every realisation.  The invariant survives the
  transport because the single-edge walk only sees the `USp`-side moment (`mxd_wtrace1`).
* `AdeSub.mxd_trk`: an `AdeSub` placement without virtual nodes is a `TrkPat` of its padded
  quiver `big` (roles `trk_orth ∘ ρ`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-! ## The single-edge walk only sees the `USp` moment -/

section
variable {R : Type} [Lean.Grind.CommRing R]

/-- The single-edge walk `e, ē, e, ē`. -/
def mxdW1 (e : Nat) : List Step := [⟨e, false⟩, ⟨e, true⟩, ⟨e, false⟩]

theorem mxd_wtrace1_eq (q : OSQ) (Q : Config R) {e : Nat} (hso : q.so (q.eso e) = true)
    (hsp : q.so (q.esp e) = false) :
    wtrace q Q ⟨e, true⟩ (mxdW1 e) =
      tr (q.dim (q.esp e)) (mmul (q.dim (q.esp e)) Jm (mmul (q.dim (q.esp e))
        (spC (q.dim (q.eso e)) (Q e)) (mmul (q.dim (q.esp e)) Jm (spC (q.dim (q.eso e)) (Q e))))) := by
  generalize hn : q.dim (q.eso e) = n
  generalize hm : q.dim (q.esp e) = m
  generalize hB : Q e = B
  have hPs : (Pf q (q.eso e) : Mat R) = one := by unfold Pf; rw [hso]; rfl
  have hPp : (Pf q (q.esp e) : Mat R) = Jm := by unfold Pf; rw [hsp]; rfl
  have h0 : wtrace q Q ⟨e, true⟩ (mxdW1 e) = tr n (mmul n one (mmul m B (mmul m Jm
      (mmul n (tp B) (mmul n one (mmul m B (mmul m Jm (tp B)))))))) := by
    simp only [wtrace, mxdW1, Zw, pm, Step.src, Step.tgt, X, if_true, Bool.false_eq_true,
      if_false, hPs, hPp, hn, hm, hB]
  rw [h0]
  have c1 : MEq m n (mmul n (tp B) (mmul n one (mmul m B (mmul m Jm (tp B)))))
      (mmul n (tp B) (mmul m B (mmul m Jm (tp B)))) :=
    mmul_congr (MEq.refl _ _ _) (one_mmul n n _)
  have c2 : MEq n n (mmul m B (mmul m Jm
      (mmul n (tp B) (mmul n one (mmul m B (mmul m Jm (tp B)))))))
      (mmul m B (mmul m Jm (mmul n (tp B) (mmul m B (mmul m Jm (tp B)))))) :=
    mmul_congr (MEq.refl _ _ _) (mmul_congr (MEq.refl _ _ _) c1)
  rw [tr_congr ((one_mmul n n _).trans c2), tr_mmul_comm n m]
  congr 1
  rw [mmul_assoc m n, mmul_assoc n n, mmul_assoc m n, mmul_assoc m n, ← mmul_assoc n m (tp B) B]
  rfl

theorem mxd_wtrace1_congr (q : OSQ) {Q Q' : Config R} {e : Nat} (hso : q.so (q.eso e) = true)
    (hsp : q.so (q.esp e) = false)
    (h : MEq (q.dim (q.esp e)) (q.dim (q.esp e)) (spC (q.dim (q.eso e)) (Q e))
      (spC (q.dim (q.eso e)) (Q' e))) :
    wtrace q Q ⟨e, true⟩ (mxdW1 e) = wtrace q Q' ⟨e, true⟩ (mxdW1 e) := by
  rw [mxd_wtrace1_eq q Q hso hsp, mxd_wtrace1_eq q Q' hso hsp]
  exact tr_congr (mmul_congr (MEq.refl _ _ _) (mmul_congr h
    (mmul_congr (MEq.refl _ _ _) h)))

end

/-! ## The selectively split quiver -/

/-- Edges whose `SO` end `v` has `sel v` move to private copies `N + e`. -/
def mxgSelQ (Γ : OSQ) (N : Nat) (sel : Nat → Bool) : OSQ where
  so v := if v < N then Γ.so v else true
  dim v := if v < N then Γ.dim v else Γ.dim (Γ.eso (v - N))
  edges := (List.range Γ.ne).map (fun e => (if sel (Γ.eso e) then N + e else Γ.eso e, Γ.esp e))

section
variable (Γ : OSQ) (N : Nat) (sel : Nat → Bool)

theorem mxgSelQ_ne : (mxgSelQ Γ N sel).ne = Γ.ne := by simp [mxgSelQ, OSQ.ne]

/-- The `SO` end after splitting. -/
def mxSo (e : Nat) : Nat := if sel (Γ.eso e) then N + e else Γ.eso e

theorem mxgSelQ_edge {e : Nat} (he : e < Γ.ne) :
    (mxgSelQ Γ N sel).eso e = mxSo Γ N sel e ∧ (mxgSelQ Γ N sel).esp e = Γ.esp e := by
  have : (mxgSelQ Γ N sel).edges.getD e (0, 0) = (mxSo Γ N sel e, Γ.esp e) := by
    simp [mxgSelQ, mxSo, List.getD_eq_getElem?_getD, he]
  exact ⟨by show ((mxgSelQ Γ N sel).edges.getD e (0, 0)).1 = _; rw [this],
    by show ((mxgSelQ Γ N sel).edges.getD e (0, 0)).2 = _; rw [this]⟩

theorem mxgSelQ_old {v : Nat} (hv : v < N) :
    (mxgSelQ Γ N sel).so v = Γ.so v ∧ (mxgSelQ Γ N sel).dim v = Γ.dim v := by
  simp [mxgSelQ, hv]

theorem mxgSelQ_copy (e : Nat) :
    (mxgSelQ Γ N sel).so (N + e) = true ∧ (mxgSelQ Γ N sel).dim (N + e) = Γ.dim (Γ.eso e) := by
  constructor <;> simp only [mxgSelQ, show ¬ (N + e < N) by omega, if_false,
    Nat.add_sub_cancel_left]

theorem mxSo_so_dim (hΓ : Γ.WF) (hN : ∀ e < Γ.ne, Γ.eso e < N ∧ Γ.esp e < N) {e : Nat}
    (he : e < Γ.ne) :
    (mxgSelQ Γ N sel).so (mxSo Γ N sel e) = Γ.so (Γ.eso e) ∧
    (mxgSelQ Γ N sel).dim (mxSo Γ N sel e) = Γ.dim (Γ.eso e) := by
  unfold mxSo
  split
  · rw [(mxgSelQ_copy Γ N sel e).1, (mxgSelQ_copy Γ N sel e).2]
    exact ⟨(hΓ.edge_types e he).1.symm, rfl⟩
  · exact mxgSelQ_old Γ N sel (hN e he).1

theorem mxgSelQ_wf (hΓ : Γ.WF) (hN : ∀ e < Γ.ne, Γ.eso e < N ∧ Γ.esp e < N) :
    (mxgSelQ Γ N sel).WF := by
  constructor
  · intro e he
    rw [mxgSelQ_ne] at he
    obtain ⟨h1, h2⟩ := mxgSelQ_edge Γ N sel he
    rw [h1, h2, (mxSo_so_dim Γ N sel hΓ hN he).1, (mxgSelQ_old Γ N sel (hN e he).2).1]
    exact hΓ.edge_types e he
  · intro v hv
    by_cases h : v < N
    · rw [(mxgSelQ_old Γ N sel h).1] at hv; rw [(mxgSelQ_old Γ N sel h).2]; exact hΓ.usp_even v hv
    · simp [mxgSelQ, h] at hv

end

/-- Any role at `D 4` is `soV 8`. -/
theorem mxd_D4_role {w : List Nat} {ρ : Role} (h : ρ ∈ roles (.D 4) w) : ρ = .soV 8 := by
  simp only [roles] at h; revert h; split <;> split <;> simp

namespace TrkPat
variable {s : Skeleton} {Γ : OSQ} (P : TrkPat s Γ)

/-- The selection: the `SO(8)` pattern nodes. -/
noncomputable def mxdSel (v : Nat) : Bool := decide (P.ρ v = .soV 8)

theorem mxd_hN : ∀ e < Γ.ne, Γ.eso e < P.nV ∧ Γ.esp e < P.nV := P.bnd

/-- The node of the split pattern. -/
def mxdNode (v : Nat) : Nat := if v < P.nV then P.τ v else P.τ (Γ.eso (v - P.nV))

theorem mxdNode_so {e : Nat} (he : e < Γ.ne) :
    P.mxdNode (mxSo Γ P.nV P.mxdSel e) = P.τ (Γ.eso e) := by
  unfold mxdNode mxSo
  split
  · simp only [show ¬ (P.nV + e < P.nV) by omega, if_false, Nat.add_sub_cancel_left]
  · rw [if_pos (P.bnd e he).1]

/-- The split pattern on the skeleton. -/
def mxdPat : SkPat s (mxgSelQ Γ P.nV P.mxdSel) where
  nV := P.nV + Γ.ne
  node := P.mxdNode
  virt _ := false
  sk := P.σ
  fwd := P.fwd
  wf := mxgSelQ_wf Γ P.nV P.mxdSel P.wf P.bnd
  bnd e he := by
    rw [mxgSelQ_ne] at he
    obtain ⟨h1, h2⟩ := mxgSelQ_edge Γ P.nV P.mxdSel he
    rw [h1, h2]; unfold mxSo
    refine ⟨?_, by have := (P.bnd e he).2; omega⟩
    split
    · omega
    · have := (P.bnd e he).1; omega
  vdim _ _ h := absurd h (by decide)
  node_lt v hv _ := by
    unfold mxdNode
    by_cases h : v < P.nV
    · simp only [h, if_true]; exact ⟨P.nlt v h, P.kind v h⟩
    · simp only [h, if_false]
      have he : v - P.nV < Γ.ne := by omega
      have := (P.bnd _ he).1
      exact ⟨P.nlt _ this, P.kind _ this⟩
  sk_lt e he _ := by
    rw [mxgSelQ_ne] at he
    obtain ⟨h1, h2⟩ := mxgSelQ_edge Γ P.nV P.mxdSel he
    refine ⟨P.elt e he, P.eh e he, ?_⟩
    rw [h1, h2, P.mxdNode_so he]
    have e1 := P.ea e he
    have e2 := P.eb e he
    have hb : P.mxdNode (Γ.esp e) = P.τ (Γ.esp e) := by unfold mxdNode; rw [if_pos (P.bnd e he).2]
    rw [hb]
    cases hf : P.fwd e
    · simp only [hf, Bool.false_eq_true, if_false] at e1 e2 ⊢; exact ⟨e2, e1⟩
    · simp only [hf, if_true] at e1 e2 ⊢; exact ⟨e1, e2⟩
  sk_inj e he e' he' _ _ h := by
    rw [mxgSelQ_ne] at he he'
    exact P.inj e he e' he' h
  leaf_inj _ _ _ _ h := absurd h (by decide)

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)

/-- Weights of the split pattern. -/
def mxdWt (v : Nat) : List Nat :=
  if v < P.nV then P.wt D v else wAt (D.hyp (P.σ (v - P.nV))) (D.φ (P.τ (Γ.eso (v - P.nV))))

theorem mxd_end_so (hfs : ∀ f ∈ fs, f.Adm) {e : Nat} (he : e < Γ.ne) (hs : P.mxdSel (Γ.eso e) = false) :
    wAt (D.hyp (P.σ e)) (D.φ (P.τ (Γ.eso e))) = P.wt D (Γ.eso e) := by
  have r := P.rep_lt _ (P.bnd e he).1
  have hend : IsEnd (Γ := Γ) (P.rep (Γ.eso e)) (Γ.eso e) := by
    rcases r.2 with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have m1 := (P.at_end D hfs he (Or.inl rfl)).2
  have m2 := (P.at_end D hfs r.1 hend).2
  have hsd := P.sd _ (P.bnd e he).1
  have h4 : fs.getD (D.φ (P.τ (Γ.eso e))) .G2 ≠ .D 4 := by
    intro h4; rw [h4] at m1
    have := mxd_D4_role m1
    simp [mxdSel, this] at hs
  exact cov_role_uniq h4 m1 m2 (by rw [hsd]; rfl)

/-- The content placement of the selectively split pattern. -/
noncomputable def mxdCPat (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) :
    CPat (mxgSelQ Γ P.nV P.mxdSel) fs c :=
  P.mxdPat.toCPat D hff (P.mxdWt D) (fun _ _ h => nomatch h)
    (fun e he _ => by
      rw [mxgSelQ_ne] at he
      obtain ⟨h1, h2⟩ := mxgSelQ_edge Γ P.nV P.mxdSel he
      refine ⟨?_, ?_⟩
      · show wAt (D.hyp (P.σ e)) (D.φ (P.mxdNode ((mxgSelQ Γ P.nV P.mxdSel).eso e))) = _
        rw [h1, P.mxdNode_so he]
        unfold mxSo mxdWt
        cases hs : P.mxdSel (Γ.eso e)
        · simp only [Bool.false_eq_true, if_false, if_pos (P.bnd e he).1]
          exact P.mxd_end_so D hfs he hs
        · simp only [if_true, show ¬ (P.nV + e < P.nV) by omega, if_false, Nat.add_sub_cancel_left]
      · show wAt (D.hyp (P.σ e)) (D.φ (P.mxdNode ((mxgSelQ Γ P.nV P.mxdSel).esp e))) = _
        rw [h2]
        have hb := (P.bnd e he).2
        simp only [mxdNode, mxdWt, hb, if_true]; exact P.mx_end_sp D hfs he)
    (fun v hv _ => by
      by_cases h : v < P.nV
      · show RoleModel (fs.getD (D.φ (P.mxdNode v)) .G2) (P.mxdWt D v)
          ((mxgSelQ Γ P.nV P.mxdSel).so v) ((mxgSelQ Γ P.nV P.mxdSel).dim v)
        rw [(mxgSelQ_old Γ P.nV P.mxdSel h).1, (mxgSelQ_old Γ P.nV P.mxdSel h).2]
        simp only [mxdNode, mxdWt, h, if_true]
        exact P.hrole D hfs v h rfl
      · obtain ⟨e, rfl⟩ : ∃ e, v = P.nV + e := ⟨v - P.nV, by omega⟩
        have he : e < Γ.ne := by change P.nV + e < P.nV + Γ.ne at hv; omega
        show RoleModel (fs.getD (D.φ (P.mxdNode (P.nV + e))) .G2) (P.mxdWt D (P.nV + e))
          ((mxgSelQ Γ P.nV P.mxdSel).so (P.nV + e)) ((mxgSelQ Γ P.nV P.mxdSel).dim (P.nV + e))
        rw [(mxgSelQ_copy Γ P.nV P.mxdSel e).1, (mxgSelQ_copy Γ P.nV P.mxdSel e).2]
        simp only [mxdNode, mxdWt, show ¬ (P.nV + e < P.nV) by omega, if_false,
          Nat.add_sub_cancel_left]
        have hv0 := (P.bnd e he).1
        have m := (P.at_end D hfs he (Or.inl rfl)).2
        have hsd := P.sd _ hv0
        rw [(P.wf.edge_types e he).1] at hsd
        exact cov_role_model (cov_adm hfs (D.φ_lt (P.nlt _ hv0))) m hsd)

theorem mxdCPat_slot (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (v : Nat) :
    (P.mxdCPat D hfs hff).slot v = D.φ (P.mxdNode v) := rfl

theorem mxdCPat_wt (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (v : Nat) :
    (P.mxdCPat D hfs hff).wt v = P.mxdWt D v := rfl

theorem mxdCPat_nV (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) :
    (P.mxdCPat D hfs hff).nV = P.nV + Γ.ne := rfl

include D in
/-- **Selective split witness**: every `SO(8)` pattern node may use any `8` on each of its edges;
the other `SO` nodes are ordinary. -/
theorem mxd_split (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (Q0 : Config GI) (hflat : FFlat Γ Q0) (T : Nat → Nat → Mat GI)
    (htr : ∀ e < Γ.ne, P.ρ (Γ.eso e) = .soV 8 → ∀ l A, A < 64 →
      tr 8 (mmul 8 (ml_so8Gen l A) (soC (Γ.dim (Γ.esp e)) (T e l))) =
        tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (Γ.dim (Γ.esp e)) (Q0 e))))
    (hsp : ∀ e < Γ.ne, P.ρ (Γ.eso e) = .soV 8 → ∀ l, ∀ a < Γ.dim (Γ.esp e),
      ∀ b < Γ.dim (Γ.esp e), spC 8 (T e l) a b = spC 8 (Q0 e) a b)
    {e₀ : Nat} (he₀ : e₀ < Γ.ne) (hinv : wtrace Γ Q0 ⟨e₀, true⟩ (mxdW1 e₀) ≠ 0) :
    HasHiggsWitness fs c := by
  have hN : ∀ e < Γ.ne, Γ.eso e < P.nV ∧ Γ.esp e < P.nV := P.bnd
  have hd8 : ∀ e < Γ.ne, P.ρ (Γ.eso e) = .soV 8 → Γ.dim (Γ.eso e) = 8 := fun e he h8 => by
    have := P.sd _ (P.bnd e he).1
    rw [h8] at this
    simp only [cov_roleSD, Option.some.injEq, Prod.mk.injEq] at this
    exact this.2.symm
  have hsel : ∀ v, P.mxdSel v = true ↔ P.ρ v = .soV 8 := fun v => by simp [mxdSel]
  let Γ' := mxgSelQ Γ P.nV P.mxdSel
  let C := P.mxdCPat D hfs hff
  let lab : Nat → Nat := fun e => mx_lab (P.mxdWt D (P.nV + e))
  let Q : Config GI := fun e => if P.mxdSel (Γ.eso e) then T e (lab e) else Q0 e
  have hwf' : Γ'.WF := mxgSelQ_wf Γ P.nV P.mxdSel P.wf hN
  -- `std`: old nodes and unselected copies
  let std : Nat → Bool := fun v => decide (v < P.nV) || !P.mxdSel (Γ.eso (v - P.nV))
  have hstd_copy : ∀ e, std (P.nV + e) = !P.mxdSel (Γ.eso e) := fun e => by
    simp only [std, Nat.add_sub_cancel_left, show ¬ (P.nV + e < P.nV) by omega, decide_false,
      Bool.false_or]
  -- the edges of the split quiver
  have hed : ∀ e < Γ'.ne, e < Γ.ne ∧ Γ'.eso e = mxSo Γ P.nV P.mxdSel e ∧ Γ'.esp e = Γ.esp e :=
    fun e he => by
      rw [mxgSelQ_ne] at he
      exact ⟨he, mxgSelQ_edge Γ P.nV P.mxdSel he⟩
  refine mx_witness C std Q Q0 ⟨e₀, true⟩ (mxdW1 e₀) ?_ ?_ ?_ ?_ ?_ (mx_closed1 _ _) ?_
  · -- the selected copies
    intro v hv hs
    have hvN : ¬ v < P.nV := by
      intro h; simp [std, h] at hs
    obtain ⟨e, rfl⟩ : ∃ e, v = P.nV + e := ⟨v - P.nV, by omega⟩
    have he : e < Γ.ne := by change P.nV + e < P.nV + Γ.ne at hv; omega
    rw [hstd_copy] at hs
    have h8 : P.ρ (Γ.eso e) = .soV 8 := (hsel _).1 (by simpa using hs)
    have hv0 := (P.bnd e he).1
    have m := (P.at_end D hfs he (Or.inl rfl)).2
    rw [h8] at m
    have hD := (mx_soV8 m).1
    refine ⟨(mxgSelQ_copy Γ P.nV P.mxdSel e).1,
      by rw [(mxgSelQ_copy Γ P.nV P.mxdSel e).2]; exact hd8 e he h8, ?_, ?_, ?_⟩
    · rw [mxdCPat_slot]; simp only [mxdNode, hvN, if_false, Nat.add_sub_cancel_left]
      exact D.φ_lt (P.nlt _ hv0)
    · rw [mxdCPat_slot]; simp only [mxdNode, hvN, if_false, Nat.add_sub_cancel_left]; exact hD
    · rw [mxdCPat_wt]; simp only [mxdWt, hvN, if_false, Nat.add_sub_cancel_left]
      rw [← hD]; exact m
  · -- the ordinary nodes
    intro v hv hs r hr t ht
    by_cases hvN : v < P.nV
    · rw [(mxgSelQ_old Γ P.nV P.mxdSel hvN).2] at hr ht
      by_cases hso : Γ.so v
      · by_cases hsv : P.mxdSel v
        · -- selected: all its edges moved away
          unfold mom
          refine fsum_eq_zero _ fun e he => ?_
          obtain ⟨he', h1, h2⟩ := hed e he
          rw [emom_eq, h1, h2]
          have : mxSo Γ P.nV P.mxdSel e ≠ v := by
            unfold mxSo; split
            · omega
            · rename_i h; intro h'; rw [h'] at h; exact h hsv
          rw [if_neg this]
          have : Γ.esp e ≠ v := fun h => by
            have := (P.wf.edge_types e he').2; rw [h, hso] at this; exact absurd this (by decide)
          rw [if_neg this]; grind
        · -- unselected: the same edges, `Q = Q₀`
          have hso' : Γ'.so v = true := by rw [(mxgSelQ_old Γ P.nV P.mxdSel hvN).1]; exact hso
          rw [mx_mom_so hwf' Q hso']
          refine Eq.trans ?_ (hflat v r (by exact hr) t (by exact ht))
          rw [mx_mom_so P.wf Q0 hso, mxgSelQ_ne]
          refine fsum_congr _ fun e he => ?_
          obtain ⟨h1, h2⟩ := mxgSelQ_edge Γ P.nV P.mxdSel he
          rw [h1, h2]
          by_cases hh : Γ.eso e = v
          · have hmv : mxSo Γ P.nV P.mxdSel e = v := by unfold mxSo; rw [hh, if_neg hsv]
            rw [if_pos hmv, if_pos hh, (mxgSelQ_old Γ P.nV P.mxdSel (hN e he).2).2]
            show soC _ (if P.mxdSel (Γ.eso e) then _ else Q0 e) r t = _
            rw [hh, if_neg hsv]
          · have hmv : mxSo Γ P.nV P.mxdSel e ≠ v := by
              unfold mxSo; split
              · omega
              · exact hh
            rw [if_neg hmv, if_neg hh]
      · have hso' : Γ'.so v = false := by
          rw [(mxgSelQ_old Γ P.nV P.mxdSel hvN).1]; simpa using hso
        rw [mx_mom_sp hwf' Q hso']
        refine Eq.trans ?_ (hflat v r (by exact hr) t (by exact ht))
        rw [mx_mom_sp P.wf Q0 (by simpa using hso), mxgSelQ_ne]
        refine fsum_congr _ fun e he => ?_
        obtain ⟨h1, h2⟩ := mxgSelQ_edge Γ P.nV P.mxdSel he
        rw [h2, h1, (mxSo_so_dim Γ P.nV P.mxdSel P.wf hN he).2]
        by_cases hh : Γ.esp e = v
        · rw [if_pos hh, if_pos hh]
          subst hh
          show spC _ (if P.mxdSel (Γ.eso e) then _ else Q0 e) r t = _
          split
          · rename_i hs
            have h8 := (hsel _).1 hs
            rw [hd8 e he h8]
            exact hsp e he h8 _ r hr t ht
          · rfl
        · rw [if_neg hh, if_neg hh]
    · -- an unselected copy: isolated
      obtain ⟨e, rfl⟩ : ∃ e, v = P.nV + e := ⟨v - P.nV, by omega⟩
      have hns : P.mxdSel (Γ.eso e) = false := by
        have := hs; rw [hstd_copy] at this; simpa using this
      unfold mom
      refine fsum_eq_zero _ fun e' he' => ?_
      obtain ⟨he'', h1, h2⟩ := hed e' he'
      rw [emom_eq, h1, h2]
      have : mxSo Γ P.nV P.mxdSel e' ≠ P.nV + e := by
        unfold mxSo; split
        · rename_i hs'; intro h
          have : e' = e := by omega
          subst this; rw [hns] at hs'; exact absurd hs' (by decide)
        · have := (P.bnd e' he'').1; omega
      rw [if_neg this]
      have : Γ.esp e' ≠ P.nV + e := by have := (P.bnd e' he'').2; omega
      rw [if_neg this]; grind
  · -- transport
    intro e he hs A hA
    obtain ⟨he', h1, h2⟩ := hed e he
    by_cases hsel' : P.mxdSel (Γ.eso e) = true
    · have hso : Γ'.eso e = P.nV + e := by rw [h1]; unfold mxSo; rw [if_pos hsel']
      have h8 := (hsel _).1 hsel'
      have hQ : Q e = T e (lab e) := if_pos hsel'
      rw [hso, h2, (mxgSelQ_old Γ P.nV P.mxdSel (hN e he').2).2, mxdCPat_wt, hQ]
      exact htr e he' h8 (lab e) A hA
    · have hso : Γ'.eso e = Γ.eso e := by rw [h1]; unfold mxSo; rw [if_neg hsel']
      have : std (Γ.eso e) = true := by simp [std, (hN e he').1]
      rw [hso, this] at hs; exact absurd hs (by decide)
  · -- the reference configuration is flat at every `SO(8)` factor
    intro a _ r hr t ht
    have step1 : ∀ e < Γ'.ne, (if C.slot (Γ'.eso e) = a ∧ std (Γ'.eso e) = false then
        soC (Γ'.dim (Γ'.esp e)) (Q0 e) r t else 0) =
        fsum P.nV (fun v => if Γ.eso e = v ∧ P.mxdSel v = true ∧ D.φ (P.τ v) = a then
          soC (Γ.dim (Γ.esp e)) (Q0 e) r t else 0) := by
      intro e he
      obtain ⟨he', h1, h2⟩ := hed e he
      rw [h1, h2, (mxgSelQ_old Γ P.nV P.mxdSel (hN e he').2).2, mxdCPat_slot, P.mxdNode_so he']
      rw [fsum_single (p := Γ.eso e) (hN e he').1 (fun v _ hv => if_neg
        (fun (h : Γ.eso e = v ∧ _) => hv h.1.symm))]
      have hstd' : std (mxSo Γ P.nV P.mxdSel e) = !P.mxdSel (Γ.eso e) := by
        unfold mxSo; split
        · rename_i h; rw [hstd_copy, h]
        · rename_i h; simp [std, (hN e he').1, h]
      rw [hstd']
      by_cases hh : P.mxdSel (Γ.eso e) = true ∧ D.φ (P.τ (Γ.eso e)) = a
      · rw [if_pos ⟨hh.2, by rw [hh.1]; rfl⟩, if_pos ⟨rfl, hh⟩]
      · rw [if_neg (fun h => hh ⟨by simpa using h.2, h.1⟩), if_neg (fun h => hh h.2)]
    rw [fsum_congr _ step1, mxgSelQ_ne, fsum_comm]
    refine fsum_eq_zero _ fun v hv => ?_
    by_cases hva : P.mxdSel v = true ∧ D.φ (P.τ v) = a
    · by_cases hex : ∃ e < Γ.ne, Γ.eso e = v
      · obtain ⟨e1, he1, rfl⟩ := hex
        have hso := (P.wf.edge_types e1 he1).1
        have h8 := hd8 e1 he1 ((hsel _).1 hva.1)
        have hm := hflat (Γ.eso e1) r (by rw [h8]; exact hr) t (by rw [h8]; exact ht)
        rw [mx_mom_so P.wf Q0 hso] at hm
        refine Eq.trans ?_ hm
        refine fsum_congr _ fun e _ => ?_
        by_cases hh : Γ.eso e = Γ.eso e1
        · rw [if_pos ⟨hh, hva⟩, if_pos hh]
        · rw [if_neg (fun h => hh h.1), if_neg hh]
      · exact fsum_eq_zero _ fun e he => if_neg (fun h => hex ⟨e, he, h.1⟩)
    · exact fsum_eq_zero _ fun e _ => if_neg (fun h => hva h.2)
  · refine ⟨by rw [mxgSelQ_ne]; exact he₀, fun t ht => ?_⟩
    simp only [mxdW1, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rw [mxgSelQ_ne]; rcases ht with rfl | rfl | rfl <;> exact he₀
  · -- the invariant
    obtain ⟨h1, h2⟩ := mxgSelQ_edge Γ P.nV P.mxdSel he₀
    have hsd := mxSo_so_dim Γ P.nV P.mxdSel P.wf hN he₀
    have hold := mxgSelQ_old Γ P.nV P.mxdSel (hN e₀ he₀).2
    have hag : ∀ t ∈ (⟨e₀, true⟩ : Step) :: mxdW1 e₀,
        StepAgree (mxgSelQ Γ P.nV P.mxdSel) Γ Q Q t := by
      intro t ht
      simp only [mxdW1, List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;>
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Step.src, Step.tgt, if_true, Bool.false_eq_true, if_false, h1, h2, hsd.1,
          hsd.2, hold.1, hold.2]
    rw [wtrace_congr2 (mxgSelQ Γ P.nV P.mxdSel) Γ Q Q _ _ hag]
    have ety := P.wf.edge_types e₀ he₀
    rw [mxd_wtrace1_congr Γ ety.1 ety.2 (Q' := Q0) ?_]
    · exact hinv
    · intro a ha b hb
      show spC _ (if P.mxdSel (Γ.eso e₀) then _ else Q0 e₀) a b = _
      split
      · rename_i hs
        have h8 := (hsel _).1 hs
        rw [hd8 e₀ he₀ h8]
        exact hsp e₀ he₀ h8 _ a ha b hb
      · rfl

end TrkPat

/-! ## `AdeSub` placements as `TrkPat`s -/

theorem mxd_orth_SD {ρ : Role} (h : (ade_SD ρ).isSome) : cov_roleSD (trk_orth ρ) = ade_SD ρ := by
  cases ρ with
  | suF N =>
    by_cases hN : N = 2
    · subst hN; rfl
    · have : trk_orth (.suF N) = .suF N := by unfold trk_orth; split <;> simp_all
      rw [this]
      unfold ade_SD at h ⊢; split at h
      · rename_i h'; cases h'; exact absurd rfl hN
      · simp [cov_roleSD] at h
  | _ => rfl

namespace AdeSub
variable {s : Skeleton} {P : OSQ} (A : AdeSub s P)

/-- **An `AdeSub` placement without virtual nodes is a `TrkPat` of its padded quiver.** -/
def mxd_trk (hnv : ∀ v < A.nV, A.virt v = false) : TrkPat s A.big where
  nV := A.nV
  τ := A.node
  σ := A.sk
  fwd := A.fwd
  ρ v := trk_orth (A.ρ v)
  rep := A.inc
  wf := A.big_wf
  bnd := A.bnd
  nlt v hv := (A.node_lt v hv (hnv v hv)).1
  kind v hv := (A.node_lt v hv (hnv v hv)).2
  sd v hv := by
    obtain ⟨hs, hso, -⟩ := A.sd v hv (hnv v hv)
    rw [mxd_orth_SD hs, ade_SD_eq hs, hso]
    show some (P.so v, roleDim (A.ρ v)) = some (P.so v,
      if v < A.nV ∧ A.virt v = false then roleDim (A.ρ v) else P.dim v)
    rw [if_pos ⟨hv, hnv v hv⟩]
  elt e he := (A.sk_lt e he (hnv _ (A.bnd e he).1)).1
  eh e he := (A.sk_lt e he (hnv _ (A.bnd e he).1)).2.1
  ea e he := by
    have h := (A.sk_lt e he (hnv _ (A.bnd e he).1)).2.2
    unfold EdgeOK at h
    cases hf : A.fwd e <;> simp only [hf, Bool.false_eq_true, if_false, if_true] at h ⊢
    · exact h.2.1
    · exact h.1
  eb e he := by
    have h := (A.sk_lt e he (hnv _ (A.bnd e he).1)).2.2
    unfold EdgeOK at h
    cases hf : A.fwd e <;> simp only [hf, Bool.false_eq_true, if_false, if_true] at h ⊢
    · exact h.1
    · exact h.2.1
  ra e he := by
    have h := (A.sk_lt e he (hnv _ (A.bnd e he).1)).2.2
    unfold EdgeOK at h
    cases hf : A.fwd e <;> simp only [hf, Bool.false_eq_true, if_false, if_true] at h ⊢
    · exact ⟨_, h.2.2.2, rfl⟩
    · exact ⟨_, h.2.2.1, rfl⟩
  rb e he := by
    have h := (A.sk_lt e he (hnv _ (A.bnd e he).1)).2.2
    unfold EdgeOK at h
    cases hf : A.fwd e <;> simp only [hf, Bool.false_eq_true, if_false, if_true] at h ⊢
    · exact ⟨_, h.2.2.1, rfl⟩
    · exact ⟨_, h.2.2.2, rfl⟩
  inj e he e' he' h := A.sk_inj e he e' he' (hnv _ (A.bnd e he).1) (hnv _ (A.bnd e' he').1) h
  rep_lt v hv := by
    obtain ⟨h1, -, h3⟩ := A.inc_ok v hv (hnv v hv)
    exact ⟨h1, h3⟩

theorem mxd_trk_ρ (hnv : ∀ v < A.nV, A.virt v = false) (v : Nat) :
    (A.mxd_trk hnv).ρ v = trk_orth (A.ρ v) := rfl

end AdeSub

end N2.HU
