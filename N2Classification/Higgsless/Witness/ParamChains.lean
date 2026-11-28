import N2Classification.Higgsless.Witness.SpinEmb
import N2Classification.Higgsless.Witness.Chain
import N2Classification.Higgsless.Witness.ChainOne
import N2Classification.Higgsless.Witness.SpinCases
import N2Classification.Higgsless.Witness.Usp6Spin

/-!
# Parametric witnesses: every trunk length

All families below are obtained from one small kernel-checked certificate by the trunk insertion
of `Witness/Insert.lean` (block transmitted with factors `1, i, 1, …`), so they hold for **every**
length, with no cutoff.

* `pm_Dtuu k`, `pm_Dtuo k`, `pm_Dtoo k` (`k ≥ 1`): the affine `D̃` chains (paper Figure
  `fig:chain`) with path length `3 + 2k` (both ends `USp`, ranks `δ`), `2 + 2k` (mixed, `2δ`) and
  `3 + 2k` (both ends `SO`, `2δ`).  Together with `wDtuu3`, `wDtuo2`, `wDtoo3` (`k = 0`): all
  path lengths `L ≥ 2` and all end types.  Replaces `Chain.lean` (`L ≤ 11`).
* `pm_P1 k`: the pattern `P1` with `2k` trunk nodes (`ChainOne.lean` had `2k ≤ 10`).
* `pm_U6P2 k`: the two-`T2`-end `USp(6)` spinor chain
  `SO(5) – USp(4) – SO(7)_S – USp(6) – (SO(8) – USp(6))^k – SO(7)_S – USp(4) – SO(5)`
  (`Usp6Spin.lean` had `k ≤ 5`).
* `pm_spinC k`: the `SO(7)`-spinor `D_n`-type family (c) at `m = 8 + 4k`, **at its actual ranks**
  `USp(m)[SO((m+4)/2)², SO(m)[USp(m−4)[⋯ SO(12)[USp(8)[SO(7)_S]]]]]` (the `SO(7)–SU(2)` edge is
  extra matter, set to zero).  `SpinCases.lean` had `m = 8, 12, 16`.
-/

namespace N2.HW

/-! ## `D̃` chains -/

/-- `D̃` chain, both ends `USp`, path length `3 + 2k`, ranks `δ`. -/
def pm_DtuuQ (k : Nat) : OSQ := insQ wDtuu3Q 1 7 k

def pm_Dtuu (k : Nat) (hk : 1 ≤ k) : Witness GI (pm_DtuuQ k) :=
  Witness.insert wDtuu3_wf wDtuu3 1 7 k (by decide) (by decide) hk (Or.inr (by decide))

theorem pm_DtuuQ_wf (k : Nat) : (pm_DtuuQ k).WF := insQ_wf wDtuu3_wf (by decide) (by decide)

/-- `D̃` chain, one `USp` and one `SO` end, path length `2 + 2k`, ranks `2δ`. -/
def pm_DtuoQ (k : Nat) : OSQ := insQ wDtuo2Q 0 6 k

def pm_Dtuo (k : Nat) (hk : 1 ≤ k) : Witness GI (pm_DtuoQ k) :=
  Witness.insert wDtuo2_wf wDtuo2 0 6 k (by decide) (by decide) hk (Or.inr (by decide))

theorem pm_DtuoQ_wf (k : Nat) : (pm_DtuoQ k).WF := insQ_wf wDtuo2_wf (by decide) (by decide)

/-- `D̃` chain, both ends `SO`, path length `3 + 2k`, ranks `2δ`. -/
def pm_DtooQ (k : Nat) : OSQ := insQ wDtoo3Q 1 7 k

def pm_Dtoo (k : Nat) (hk : 1 ≤ k) : Witness GI (pm_DtooQ k) :=
  Witness.insert wDtoo3_wf wDtoo3 1 7 k (by decide) (by decide) hk (Or.inr (by decide))

theorem pm_DtooQ_wf (k : Nat) : (pm_DtooQ k).WF := insQ_wf wDtoo3_wf (by decide) (by decide)

/-! ## `P1` with any trunk -/

/-- `P1` with `2k` trunk nodes `(USp(4) – SO(4))^k` inserted on the edge `Y`. -/
def pm_P1Q (k : Nat) : OSQ := insQ wP1_0Q 3 9 k

def pm_P1 (k : Nat) (hk : 1 ≤ k) : Witness GI (pm_P1Q k) :=
  Witness.insert wP1_0_wf wP1_0 3 9 k (by decide) (by decide) hk (Or.inr (by decide))

theorem pm_P1Q_wf (k : Nat) : (pm_P1Q k).WF := insQ_wf wP1_0_wf (by decide) (by decide)

/-! ## `SO(7)`-spinor family (c), all `m = 8 + 4k` -/

theorem wSpinC8_wf : wSpinC8Q.WF := mkQ_wf _ _ _ (by decide) (by decide)

/-- The pattern: `wSpinC8Q` with the spinor edge replaced by a trunk of `2k` nodes of rank `8`. -/
def pm_spinCPatQ (k : Nat) : OSQ := insQ wSpinC8Q 2 4 k

def pm_spinCPat (k : Nat) (hk : 1 ≤ k) : SpinWitness (pm_spinCPatQ k) (insSpin wSpinC8S 4) :=
  SpinWitness.insert wSpinC8_wf wSpinC8 2 4 k (by decide) (by decide) hk (Or.inr (by decide))

/-- Actual ranks of family (c) at `m = 8 + 4k`: centre `USp(m)` (node 0), legs `SO((m+4)/2)`
(nodes 1, 2), `SO(7)_S` (node 3, acting on the `8`), and the trunk
`USp(8) (node 4) – SO(12) (5) – USp(12) (6) – ⋯ – USp(m−4) (2k+2) – SO(m) (2k+3)`, i.e. node
`4 + j` has rank `8 + 2j` (`j` even, `USp`) or `10 + 2j` (`j` odd, `SO`). -/
def pm_spinCDim (k v : Nat) : Nat :=
  if v = 0 then 8 + 4 * k else if v = 1 ∨ v = 2 then 6 + 2 * k else if v = 3 then 8
  else if (v - 4) % 2 = 0 then 8 + 2 * (v - 4) else 10 + 2 * (v - 4)

theorem pm_spinCDim_ge (k v : Nat) (h : 4 ≤ v) :
    pm_spinCDim k v = if (v - 4) % 2 = 0 then 8 + 2 * (v - 4) else 10 + 2 * (v - 4) := by
  simp [pm_spinCDim, show v ≠ 0 by omega, show v ≠ 1 by omega, show v ≠ 2 by omega,
    show v ≠ 3 by omega]

/-- Family (c) at `m = 8 + 4k`, actual ranks. -/
def pm_spinCQ (k : Nat) : OSQ := { pm_spinCPatQ k with dim := pm_spinCDim k }

theorem pm_spinCPatQ_wf (k : Nat) : (pm_spinCPatQ k).WF := insQ_wf wSpinC8_wf (by decide) (by decide)

theorem pm_spinCQ_wf (k : Nat) : (pm_spinCQ k).WF := by
  have h := pm_spinCPatQ_wf k
  refine ⟨h.edge_types, fun v hv => ?_⟩
  change (pm_spinCPatQ k).so v = false at hv
  simp only [pm_spinCQ, pm_spinCDim]
  by_cases h0 : v < 4
  · have : (pm_spinCPatQ k).so v = wSpinC8Q.so v := insQ_so_old _ _ _ _ h0
    rw [this] at hv
    revert hv; revert h0
    match v with
    | 0 => intro _ _; simp; omega
    | 1 => intro _ hv; exact absurd hv (by decide)
    | 2 => intro _ hv; exact absurd hv (by decide)
    | 3 => intro _ hv; exact absurd hv (by decide)
    | _ + 4 => intro h; omega
  · simp only [pm_spinCPatQ, insQ, h0, if_false] at hv
    have : (v - 4) % 2 = 0 := by simpa using hv
    show pm_spinCDim k v % 2 = 0
    rw [pm_spinCDim_ge k v (by omega), if_pos this]; omega

/-- Identity embedding with padding. -/
def pm_spinCEmb (k : Nat) : Emb (pm_spinCPatQ k) (pm_spinCQ k) where
  φ := id
  ψ := id
  ψ_lt _ h := h
  ψ_inj _ _ _ _ h := h
  h_so _ _ := rfl
  h_sp _ _ := rfl
  φ_inj_so _ _ _ _ h := h
  φ_inj_sp _ _ _ _ h := h
  dim_le v := by
    show (pm_spinCPatQ k).dim v ≤ pm_spinCDim k v
    unfold pm_spinCDim
    by_cases h0 : v < 4
    · rw [show (pm_spinCPatQ k).dim v = wSpinC8Q.dim v from insQ_dim_old _ _ _ _ h0]
      revert h0
      match v with
      | 0 => intro _; simp [wSpinC8Q, mkQ]
      | 1 => intro _; simp [wSpinC8Q, mkQ]
      | 2 => intro _; simp [wSpinC8Q, mkQ]
      | 3 => intro _; simp [wSpinC8Q, mkQ]
      | _ + 4 => intro h; omega
    · rw [← pm_spinCDim, pm_spinCDim_ge k v (by omega)]
      simp only [pm_spinCPatQ, insQ, h0, if_false]
      have e1 : wSpinC8Q.dim (wSpinC8Q.esp 2) = 8 := by decide
      have e2 : wSpinC8Q.dim (wSpinC8Q.eso 2) = 8 := by decide
      rw [e1, e2]
      split <;> omega

/-- **Family (c), every `m = 8 + 4k ≥ 12`, at its actual ranks.** -/
def pm_spinC (k : Nat) (hk : 1 ≤ k) : SpinWitness (pm_spinCQ k) (insSpin wSpinC8S 4) :=
  SpinWitness.ofEmb (pm_spinCPatQ_wf k) (pm_spinCQ_wf k) (pm_spinCEmb k) (pm_spinCPat k hk)
    (fun _ _ => ⟨rfl, rfl⟩)
    (fun v hv => by
      by_cases h0 : v < 4
      · rw [show (pm_spinCPatQ k).dim v = wSpinC8Q.dim v from insQ_dim_old _ _ _ _ h0]
        simp only [insSpin, h0, if_true] at hv
        revert hv; revert h0
        match v with
        | 0 => intro _ hv; exact absurd hv (by decide)
        | 1 => intro _ hv; exact absurd hv (by decide)
        | 2 => intro _ hv; exact absurd hv (by decide)
        | 3 => intro _ _; decide
        | _ + 4 => intro h; omega
      · simp [insSpin, h0] at hv)
    (by
      have : (pm_spinCPat k hk).s = ⟨2, true⟩ ∧ (pm_spinCPat k hk).ss = [⟨2, false⟩, ⟨2, true⟩, ⟨2, false⟩] :=
        ⟨rfl, rfl⟩
      rw [this.1, this.2, pm_spinCPatQ, insQ_ne]
      have h3 : wSpinC8Q.ne = 3 := rfl
      refine ⟨by simp only [h3]; omega, fun t ht => ?_⟩
      simp at ht; rcases ht with h | h | h <;> subst h <;> simp only [h3] <;> omega)

/-! ## Mixed `SO(7)` certificates and the `USp(6)` spinor chains -/

/-- Ordinary nodes of the inserted quiver: the old ordinary ones and all new nodes. -/
def insStd (std : Nat → Bool) (N v : Nat) : Bool := if v < N then std v else true

/-- **Trunk insertion for mixed `SO(7)` certificates** (all copies are old nodes). -/
def MixWitness.insert {q : OSQ} {std : Nat → Bool} {sv : List (Nat × Nat)} (hq : q.WF)
    (W : MixWitness q std sv) (e0 N k : Nat) (he0 : e0 < q.ne)
    (hN : ∀ e < q.ne, q.eso e < N ∧ q.esp e < N) (hk : 1 ≤ k) (hw : InsWalk q e0 W.s W.ss)
    (hsv : ∀ p ∈ sv, p.1 < N ∧ p.2 < N) :
    MixWitness (insQ q e0 N k) (insStd std N) sv where
  Q := insC W.Q e0 q.ne
  s := W.s
  ss := W.ss
  dims p hp := by
    rw [insQ_dim_old _ _ _ _ (hsv p hp).1, insQ_dim_old _ _ _ _ (hsv p hp).2,
      insQ_so_old _ _ _ _ (hsv p hp).1, insQ_so_old _ _ _ _ (hsv p hp).2]
    exact W.dims p hp
  cover v hv := by
    by_cases h : v < N
    · simp only [insStd, h, if_true] at hv; exact W.cover v hv
    · simp [insStd, h] at hv
  flat v hv a ha b hb := by
    by_cases h : v < N
    · simp only [insStd, h, if_true] at hv
      rw [insQ_dim_old _ _ _ _ h] at ha hb
      rw [mom_ins_old W.Q he0 hN hk h]; exact W.flat v hv a ha b hb
    · exact mom_ins_new W.Q he0 hN hk (by omega) a b
  mix p hp := by
    have e1 : mom (insQ q e0 N k) (insC W.Q e0 q.ne) p.1 = mom q W.Q p.1 := by
      funext a b; exact mom_ins_old W.Q he0 hN hk (hsv p hp).1 a b
    have e2 : mom (insQ q e0 N k) (insC W.Q e0 q.ne) p.2 = mom q W.Q p.2 := by
      funext a b; exact mom_ins_old W.Q he0 hN hk (hsv p hp).2 a b
    unfold MixF; rw [e1, e2]; exact W.mix p hp
  closed := (ins_agree hq W.Q he0 hN hw).2.1 W.closed
  ne := by
    rw [← wtrace_congr2 _ _ _ _ _ _ (ins_agree hq W.Q he0 hN hw).1]; exact W.ne

theorem wU6P2L0_wf : wU6P2L0Q.WF := mkQ_wf _ _ _ (by decide) (by decide)

/-- Two `T2`-type ends joined by `USp(6) – (SO(8) – USp(6))^k`. -/
def pm_U6P2Q (k : Nat) : OSQ := insQ wU6P2L0Q 3 9 k

def pm_U6P2 (k : Nat) (hk : 1 ≤ k) :
    MixWitness (pm_U6P2Q k) (insStd wU6P2L0Std 9) [(2, 3), (5, 6)] :=
  MixWitness.insert wU6P2L0_wf wU6P2L0 3 9 k (by decide) (by decide) hk (Or.inl (by decide))
    (by decide)

theorem pm_U6P2Q_wf (k : Nat) : (pm_U6P2Q k).WF := insQ_wf wU6P2L0_wf (by decide) (by decide)

end N2.HW
