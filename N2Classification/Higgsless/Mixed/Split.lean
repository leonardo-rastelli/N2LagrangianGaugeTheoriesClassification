import N2Classification.Higgsless.Mixed.Core

/-!
# Splitting every `SO(8)` pattern node into private copies (`mx_`)

`mxSplitQ Γ N`: the pattern `Γ` (nodes `< N`) in which the `SO` end of every edge `e` is moved
to a private copy `N + e` (same type and dimension as `Γ.eso e`); the old `SO` nodes become
isolated.  On a skeleton, all copies of an old node sit at its factor, so each copy is uniform
whatever `8`s the realisation uses at that factor.

`TrkPat.mx_split`: a `TrkPat` placement of `Γ` whose `SO` nodes all play `soV 8`, a configuration
`Q₀` flat on `Γ` (all `SO(8)`s treated as vector nodes), per-edge transports `T e l` (`htr`,
`hsp`), and an edge `e₀` with `T e₀ l = Q₀ e₀` for all labels and `tr((soC Q₀ e₀)²) ≠ 0`
give a Higgs witness of **every** realisation (no uniformity at the `SO(8)` factors).  The
invariant is the walk along `e₀` alone, which survives the splitting.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- Private copies of the `SO` ends. -/
def mxSplitQ (Γ : OSQ) (N : Nat) : OSQ where
  so v := if v < N then Γ.so v else true
  dim v := if v < N then Γ.dim v else Γ.dim (Γ.eso (v - N))
  edges := (List.range Γ.ne).map (fun e => (N + e, Γ.esp e))

section
variable (Γ : OSQ) (N : Nat)

theorem mxSplitQ_ne : (mxSplitQ Γ N).ne = Γ.ne := by simp [mxSplitQ, OSQ.ne]

theorem mxSplitQ_edge {e : Nat} (he : e < Γ.ne) :
    (mxSplitQ Γ N).eso e = N + e ∧ (mxSplitQ Γ N).esp e = Γ.esp e := by
  have : (mxSplitQ Γ N).edges.getD e (0, 0) = (N + e, Γ.esp e) := by
    simp [mxSplitQ, List.getD_eq_getElem?_getD, he]
  exact ⟨by show ((mxSplitQ Γ N).edges.getD e (0, 0)).1 = _; rw [this],
    by show ((mxSplitQ Γ N).edges.getD e (0, 0)).2 = _; rw [this]⟩

theorem mxSplitQ_old {v : Nat} (hv : v < N) :
    (mxSplitQ Γ N).so v = Γ.so v ∧ (mxSplitQ Γ N).dim v = Γ.dim v := by
  simp [mxSplitQ, hv]

theorem mxSplitQ_copy (e : Nat) :
    (mxSplitQ Γ N).so (N + e) = true ∧ (mxSplitQ Γ N).dim (N + e) = Γ.dim (Γ.eso e) := by
  constructor <;> simp only [mxSplitQ, show ¬ (N + e < N) by omega, if_false,
    Nat.add_sub_cancel_left]

theorem mxSplitQ_wf (hΓ : Γ.WF) (hN : ∀ e < Γ.ne, Γ.esp e < N) : (mxSplitQ Γ N).WF := by
  constructor
  · intro e he
    rw [mxSplitQ_ne] at he
    obtain ⟨h1, h2⟩ := mxSplitQ_edge Γ N he
    rw [h1, h2, (mxSplitQ_copy Γ N e).1, (mxSplitQ_old Γ N (hN e he)).1]
    exact ⟨rfl, (hΓ.edge_types e he).2⟩
  · intro v hv
    by_cases h : v < N
    · rw [(mxSplitQ_old Γ N h).1] at hv; rw [(mxSplitQ_old Γ N h).2]; exact hΓ.usp_even v hv
    · simp [mxSplitQ, h] at hv

end

/-- A closed walk along one edge, there and back twice. -/
theorem mx_closed1 (q : OSQ) (e : Nat) :
    Closed q ⟨e, true⟩ [⟨e, false⟩, ⟨e, true⟩, ⟨e, false⟩] := by
  simp [Closed, Chain, Step.src, Step.tgt, lastTgt]

namespace TrkPat
variable {s : Skeleton} {Γ : OSQ} (P : TrkPat s Γ)

/-- The split pattern on the skeleton: copy `P.nV + e ↦ τ (eso e)`. -/
def mxSplitPat (hN : ∀ e < Γ.ne, Γ.esp e < P.nV) : SkPat s (mxSplitQ Γ P.nV) where
  nV := P.nV + Γ.ne
  node v := if v < P.nV then P.τ v else P.τ (Γ.eso (v - P.nV))
  virt _ := false
  sk := P.σ
  fwd := P.fwd
  wf := mxSplitQ_wf Γ P.nV P.wf hN
  bnd e he := by
    rw [mxSplitQ_ne] at he
    obtain ⟨h1, h2⟩ := mxSplitQ_edge Γ P.nV he
    rw [h1, h2]; exact ⟨by omega, by have := hN e he; omega⟩
  vdim _ _ h := absurd h (by decide)
  node_lt v hv _ := by
    by_cases h : v < P.nV
    · simp only [h, if_true]; exact ⟨P.nlt v h, P.kind v h⟩
    · simp only [h, if_false]
      have he : v - P.nV < Γ.ne := by omega
      have := (P.bnd _ he).1
      exact ⟨P.nlt _ this, P.kind _ this⟩
  sk_lt e he _ := by
    rw [mxSplitQ_ne] at he
    obtain ⟨h1, h2⟩ := mxSplitQ_edge Γ P.nV he
    refine ⟨P.elt e he, P.eh e he, ?_⟩
    rw [h1, h2]
    have e1 := P.ea e he
    have e2 := P.eb e he
    have hb := (P.bnd e he).2
    simp only [show ¬ (P.nV + e < P.nV) by omega, if_false, hb, if_true, Nat.add_sub_cancel_left]
    cases hf : P.fwd e
    · simp only [hf, Bool.false_eq_true, if_false] at e1 e2 ⊢; exact ⟨e2, e1⟩
    · simp only [hf, if_true] at e1 e2 ⊢; exact ⟨e1, e2⟩
  sk_inj e he e' he' _ _ h := by
    rw [mxSplitQ_ne] at he he'
    exact P.inj e he e' he' h
  leaf_inj _ _ _ _ h := absurd h (by decide)

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)

/-- Weights of the split pattern. -/
def mxWt (v : Nat) : List Nat :=
  if v < P.nV then P.wt D v else wAt (D.hyp (P.σ (v - P.nV))) (D.φ (P.τ (Γ.eso (v - P.nV))))

/-- A `USp`-type `cov` role is never played at `D 4`. -/
theorem mx_not_D4' {f : Factor} {w : List Nat} {ρ : Role} {d : Nat} (h : ρ ∈ roles f w)
    (hsd : cov_roleSD ρ = some (false, d)) : f ≠ .D 4 := by
  rintro rfl
  simp only [roles] at h
  have : ρ = .soV 8 := by revert h; split <;> split <;> simp
  subst this; simp [cov_roleSD] at hsd

theorem mx_end_sp (hfs : ∀ f ∈ fs, f.Adm) {e : Nat} (he : e < Γ.ne) :
    wAt (D.hyp (P.σ e)) (D.φ (P.τ (Γ.esp e))) = P.wt D (Γ.esp e) := by
  have r := P.rep_lt _ (P.bnd e he).2
  have hend : IsEnd (Γ := Γ) (P.rep (Γ.esp e)) (Γ.esp e) := by
    rcases r.2 with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have m1 := (P.at_end D hfs he (Or.inr rfl)).2
  have m2 := (P.at_end D hfs r.1 hend).2
  have hsd := P.sd _ (P.bnd e he).2
  rw [(P.wf.edge_types e he).2] at hsd
  exact cov_role_uniq (mx_not_D4' m1 hsd) m1 m2 (by rw [hsd]; rfl)

/-- The content placement of the split pattern (no uniformity needed). -/
noncomputable def mxSplitCPat (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hN : ∀ e < Γ.ne, Γ.esp e < P.nV) : CPat (mxSplitQ Γ P.nV) fs c :=
  (P.mxSplitPat hN).toCPat D hff (P.mxWt D) (fun _ _ h => nomatch h)
    (fun e he _ => by
      rw [mxSplitQ_ne] at he
      obtain ⟨h1, h2⟩ := mxSplitQ_edge Γ P.nV he
      have hb := hN e he
      refine ⟨?_, ?_⟩
      · show wAt (D.hyp (P.σ e)) (D.φ (if (mxSplitQ Γ P.nV).eso e < P.nV then _ else _)) = _
        rw [h1]; simp only [show ¬ (P.nV + e < P.nV) by omega, if_false, mxWt,
          Nat.add_sub_cancel_left]
      · show wAt (D.hyp (P.σ e)) (D.φ (if (mxSplitQ Γ P.nV).esp e < P.nV then _ else _)) = _
        rw [h2]; simp only [hb, if_true, mxWt]; exact P.mx_end_sp D hfs he)
    (fun v hv _ => by
      by_cases h : v < P.nV
      · show RoleModel (fs.getD (D.φ (if v < P.nV then _ else _)) .G2) (P.mxWt D v)
          ((mxSplitQ Γ P.nV).so v) ((mxSplitQ Γ P.nV).dim v)
        rw [(mxSplitQ_old Γ P.nV h).1, (mxSplitQ_old Γ P.nV h).2]
        simp only [h, if_true, mxWt]
        exact P.hrole D hfs v h rfl
      · obtain ⟨e, rfl⟩ : ∃ e, v = P.nV + e := ⟨v - P.nV, by omega⟩
        have he : e < Γ.ne := by change P.nV + e < P.nV + Γ.ne at hv; omega
        show RoleModel (fs.getD (D.φ (if P.nV + e < P.nV then _ else _)) .G2) (P.mxWt D (P.nV + e))
          ((mxSplitQ Γ P.nV).so (P.nV + e)) ((mxSplitQ Γ P.nV).dim (P.nV + e))
        rw [(mxSplitQ_copy Γ P.nV e).1, (mxSplitQ_copy Γ P.nV e).2]
        simp only [show ¬ (P.nV + e < P.nV) by omega, if_false, mxWt, Nat.add_sub_cancel_left]
        have hv0 := (P.bnd e he).1
        have m := (P.at_end D hfs he (Or.inl rfl)).2
        have hsd := P.sd _ hv0
        rw [(P.wf.edge_types e he).1] at hsd
        exact cov_role_model (cov_adm hfs (D.φ_lt (P.nlt _ hv0))) m hsd)

theorem mxSplitCPat_slot (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hN : ∀ e < Γ.ne, Γ.esp e < P.nV) (v : Nat) :
    (P.mxSplitCPat D hfs hff hN).slot v =
      D.φ (if v < P.nV then P.τ v else P.τ (Γ.eso (v - P.nV))) := rfl

theorem mxSplitCPat_wt (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hN : ∀ e < Γ.ne, Γ.esp e < P.nV) (v : Nat) :
    (P.mxSplitCPat D hfs hff hN).wt v = P.mxWt D v := rfl

theorem mxSplitCPat_nV (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hN : ∀ e < Γ.ne, Γ.esp e < P.nV) : (P.mxSplitCPat D hfs hff hN).nV = P.nV + Γ.ne := rfl

include D in
/-- **Split witness**: every `SO(8)` of the pattern may use any `8` on each of its edges. -/
theorem mx_split (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (h8 : ∀ e < Γ.ne, P.ρ (Γ.eso e) = .soV 8)
    (Q0 : Config GI) (hflat : FFlat Γ Q0) (T : Nat → Nat → Mat GI)
    (htr : ∀ e < Γ.ne, ∀ l A, A < 64 →
      tr 8 (mmul 8 (ml_so8Gen l A) (soC (Γ.dim (Γ.esp e)) (T e l))) =
        tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (Γ.dim (Γ.esp e)) (Q0 e))))
    (hsp : ∀ e < Γ.ne, ∀ l, ∀ a < Γ.dim (Γ.esp e), ∀ b < Γ.dim (Γ.esp e),
      spC 8 (T e l) a b = spC 8 (Q0 e) a b)
    {e₀ : Nat} (he₀ : e₀ < Γ.ne) (hT₀ : ∀ l, T e₀ l = Q0 e₀)
    (hinv : wtrace Γ Q0 ⟨e₀, true⟩ [⟨e₀, false⟩, ⟨e₀, true⟩, ⟨e₀, false⟩] ≠ 0) :
    HasHiggsWitness fs c := by
  have hN : ∀ e < Γ.ne, Γ.esp e < P.nV := fun e he => (P.bnd e he).2
  have hd8 : ∀ e < Γ.ne, Γ.dim (Γ.eso e) = 8 := fun e he => by
    have := P.sd _ (P.bnd e he).1
    rw [h8 e he] at this
    simp only [cov_roleSD, Option.some.injEq, Prod.mk.injEq] at this
    exact this.2.symm
  let C := P.mxSplitCPat D hfs hff hN
  let lab : Nat → Nat := fun e => mx_lab (P.mxWt D (P.nV + e))
  let Q : Config GI := fun e => T e (lab e)
  have hwf' : (mxSplitQ Γ P.nV).WF := mxSplitQ_wf Γ P.nV P.wf hN
  refine mx_witness C (fun v => decide (v < P.nV)) Q Q0 ⟨e₀, true⟩
    [⟨e₀, false⟩, ⟨e₀, true⟩, ⟨e₀, false⟩] ?_ ?_ ?_ ?_ ?_ (mx_closed1 _ _) ?_
  · -- the copies
    intro v hv hs
    have hvN : ¬ v < P.nV := by simpa using hs
    obtain ⟨e, rfl⟩ : ∃ e, v = P.nV + e := ⟨v - P.nV, by omega⟩
    have he : e < Γ.ne := by change P.nV + e < P.nV + Γ.ne at hv; omega
    have hv0 := (P.bnd e he).1
    have m := (P.at_end D hfs he (Or.inl rfl)).2
    rw [h8 e he] at m
    have hD := (mx_soV8 m).1
    refine ⟨(mxSplitQ_copy Γ P.nV e).1, by rw [(mxSplitQ_copy Γ P.nV e).2]; exact hd8 e he, ?_, ?_, ?_⟩
    · rw [mxSplitCPat_slot]; simp only [hvN, if_false, Nat.add_sub_cancel_left]
      exact D.φ_lt (P.nlt _ hv0)
    · rw [mxSplitCPat_slot]; simp only [hvN, if_false, Nat.add_sub_cancel_left]; exact hD
    · rw [mxSplitCPat_wt]; simp only [mxWt, hvN, if_false, Nat.add_sub_cancel_left]
      rw [← hD]; exact m
  · -- the old nodes
    intro v hv hs r hr t ht
    have hvN : v < P.nV := by simpa using hs
    rw [(mxSplitQ_old Γ P.nV hvN).2] at hr ht
    by_cases hso : Γ.so v
    · unfold mom
      refine fsum_eq_zero _ fun e he => ?_
      rw [mxSplitQ_ne] at he
      obtain ⟨h1, h2⟩ := mxSplitQ_edge Γ P.nV he
      rw [emom_eq, h1, h2, if_neg (by omega)]
      have : Γ.esp e ≠ v := fun h => by
        have := (P.wf.edge_types e he).2; rw [h, hso] at this; exact absurd this (by decide)
      rw [if_neg this]; grind
    · have hso' : (mxSplitQ Γ P.nV).so v = false := by
        rw [(mxSplitQ_old Γ P.nV hvN).1]; simpa using hso
      rw [mx_mom_sp hwf' Q hso']
      refine Eq.trans ?_ (hflat v r (by exact hr) t (by exact ht))
      rw [mx_mom_sp P.wf Q0 (by simpa using hso), mxSplitQ_ne]
      refine fsum_congr _ fun e he => ?_
      obtain ⟨h1, h2⟩ := mxSplitQ_edge Γ P.nV he
      rw [h2, h1, (mxSplitQ_copy Γ P.nV e).2, hd8 e he]
      by_cases hh : Γ.esp e = v
      · rw [if_pos hh, if_pos hh]
        subst hh
        exact hsp e he _ r hr t ht
      · rw [if_neg hh, if_neg hh]
  · -- transport
    intro e he _ A hA
    rw [mxSplitQ_ne] at he
    obtain ⟨h1, h2⟩ := mxSplitQ_edge Γ P.nV he
    rw [h2, (mxSplitQ_old Γ P.nV (hN e he)).2, h1, mxSplitCPat_wt]
    exact htr e he _ A hA
  · -- the reference configuration is flat at every `SO(8)` factor
    intro a _ r hr t ht
    have step1 : ∀ e < (mxSplitQ Γ P.nV).ne, (if C.slot ((mxSplitQ Γ P.nV).eso e) = a ∧ decide ((mxSplitQ Γ P.nV).eso e < P.nV) = false then
        soC ((mxSplitQ Γ P.nV).dim ((mxSplitQ Γ P.nV).esp e)) (Q0 e) r t else 0) =
        fsum P.nV (fun v => if Γ.eso e = v ∧ D.φ (P.τ v) = a then
          soC (Γ.dim (Γ.esp e)) (Q0 e) r t else 0) := by
      intro e he
      rw [mxSplitQ_ne] at he
      obtain ⟨h1, h2⟩ := mxSplitQ_edge Γ P.nV he
      rw [h1, h2, (mxSplitQ_old Γ P.nV (hN e he)).2, mxSplitCPat_slot]
      simp only [show ¬ (P.nV + e < P.nV) by omega, if_false, Nat.add_sub_cancel_left, decide_false,
        and_true]
      rw [fsum_single (p := Γ.eso e) (P.bnd e he).1 (fun v _ hv => if_neg
        (fun (h : Γ.eso e = v ∧ _) => hv h.1.symm))]
      by_cases hh : D.φ (P.τ (Γ.eso e)) = a
      · rw [if_pos hh, if_pos ⟨rfl, hh⟩]
      · rw [if_neg hh, if_neg (fun h => hh h.2)]
    rw [fsum_congr _ step1, mxSplitQ_ne, fsum_comm]
    refine fsum_eq_zero _ fun v hv => ?_
    by_cases hva : D.φ (P.τ v) = a
    · by_cases hex : ∃ e < Γ.ne, Γ.eso e = v
      · obtain ⟨e1, he1, rfl⟩ := hex
        have hso := (P.wf.edge_types e1 he1).1
        have hm := hflat (Γ.eso e1) r (by rw [hd8 e1 he1]; exact hr) t (by rw [hd8 e1 he1]; exact ht)
        rw [mx_mom_so P.wf Q0 hso] at hm
        refine Eq.trans ?_ hm
        refine fsum_congr _ fun e _ => ?_
        by_cases hh : Γ.eso e = Γ.eso e1
        · rw [if_pos ⟨hh, hva⟩, if_pos hh]
        · rw [if_neg (fun h => hh h.1), if_neg hh]
      · exact fsum_eq_zero _ fun e he => if_neg (fun h => hex ⟨e, he, h.1⟩)
    · exact fsum_eq_zero _ fun e _ => if_neg (fun h => hva h.2)
  · refine ⟨by rw [mxSplitQ_ne]; exact he₀, fun t ht => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rw [mxSplitQ_ne]; rcases ht with rfl | rfl | rfl <;> exact he₀
  · -- the invariant
    obtain ⟨h1, h2⟩ := mxSplitQ_edge Γ P.nV he₀
    have hag : ∀ t ∈ (⟨e₀, true⟩ : Step) :: [⟨e₀, false⟩, ⟨e₀, true⟩, ⟨e₀, false⟩],
        StepAgree (mxSplitQ Γ P.nV) Γ Q Q0 t := by
      intro t ht
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
      have hq : Q e₀ = Q0 e₀ := hT₀ _
      rcases ht with rfl | rfl | rfl | rfl <;>
        refine ⟨hq, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Step.src, Step.tgt, if_true, Bool.false_eq_true, if_false, h1, h2,
          (mxSplitQ_copy Γ P.nV e₀).1, (mxSplitQ_copy Γ P.nV e₀).2, (mxSplitQ_old Γ P.nV (hN e₀ he₀)).1,
          (mxSplitQ_old Γ P.nV (hN e₀ he₀)).2, (P.wf.edge_types e₀ he₀).1]
    rw [wtrace_congr2 (mxSplitQ Γ P.nV) Γ Q Q0 _ _ hag]
    exact hinv

end TrkPat

end N2.HU
