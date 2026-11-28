import N2Classification.Higgsless.Mixed.Core

/-!
# Trunk insertion for `ExWitness` and for transport data (`mx_`)

`Witness/Insert.lean` replaces an edge `s – u` carrying `Y` by `s –Y– u₁ –iY– s₁ –Y– ⋯ –Y– u`.

* `ExWitness.mx_insert` (**uniform** insertion): an `ExWitness` whose special copies are old nodes
  stays a witness; the new `SO`/`USp` nodes are ordinary (`std`), the old F-terms are unchanged.
* `mx_ins_htr`, `mx_ins_hsp` (**mixed** insertion): the per-edge transport data of
  `TrkPat.mx_split` (`Mixed/Split.lean`) survive the insertion when the block `Y = Q₀ e₀` lies in
  the common equaliser of the three `8`s (`hY`: `tr(ρ_l(T)·YJYᵀ)` independent of `l`), e.g.
  `Y = q₀` of `ExLoop8P` (`ml_gen_tr`) or `mxY` (`Mixed/Chain.lean`).  Each new `SO(8)` then has
  two private copies with `−YJYᵀ`, `+YJYᵀ`, whose F-term `−φ_a(YJYᵀ) + φ_b(YJYᵀ)` vanishes for any
  labels `a, b`.  Together with `insQ_fflat` and `ins_agree` (invariants on walks avoiding `e₀`
  or running along it) this lifts a mixed-proof base witness to **every trunk length**.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-! ## Uniform insertion for `ExWitness` -/

/-- Ordinary nodes of the inserted quiver: the old ones, and all new ones. -/
def mx_insStd (std : Nat → Bool) (N : Nat) (v : Nat) : Bool := if v < N then std v else true

/-- **Trunk insertion for `ExWitness`** (all special copies are old nodes). -/
def _root_.N2.HW.ExWitness.mx_insert {q : OSQ} {std : Nat → Bool} {sns : List SNode}
    (hq : q.WF) (W : ExWitness q std sns) (e0 N k : Nat) (he0 : e0 < q.ne)
    (hN : ∀ e < q.ne, q.eso e < N ∧ q.esp e < N) (hk : 1 ≤ k) (hw : InsWalk q e0 W.s W.ss)
    (hcs : ∀ sn ∈ sns, ∀ i < sn.cs.length, sn.c i < N) :
    ExWitness (insQ q e0 N k) (mx_insStd std N) sns where
  Q := insC W.Q e0 q.ne
  s := W.s
  ss := W.ss
  flat := by
    intro v hv a ha b hb
    by_cases hvN : v < N
    · simp only [mx_insStd, hvN, if_true] at hv
      rw [insQ_dim_old q e0 N k hvN] at ha hb
      rw [mom_ins_old W.Q he0 hN hk hvN]
      exact W.flat v hv a ha b hb
    · exact mom_ins_new W.Q he0 hN hk (by omega) a b
  sflat := by
    intro sn hsn A hA
    rw [← W.sflat sn hsn A hA]
    unfold SNode.F
    refine fsum_congr _ fun i hi => ?_
    have hc := hcs sn hsn i hi
    have hm : mom (insQ q e0 N k) (insC W.Q e0 q.ne) (sn.c i) = mom q W.Q (sn.c i) := by
      funext a b; exact mom_ins_old W.Q he0 hN hk hc a b
    have hpi : sn.pi (insQ q e0 N k) i A = sn.pi q i A := by
      unfold SNode.pi; rw [insQ_so_old q e0 N k hc, insQ_dim_old q e0 N k hc]
    rw [hm, hpi, insQ_dim_old q e0 N k hc]
  inΓ := by
    have h := (ins_agree (k := k) hq W.Q he0 hN hw).2.2
    rw [insQ_ne]
    exact ⟨by have := h W.s (by simp); omega,
      fun t ht => by have := h t (List.mem_cons_of_mem _ ht); omega⟩
  closed := (ins_agree hq W.Q he0 hN hw).2.1 W.closed
  ne := by
    rw [← wtrace_congr2 _ _ _ _ _ _ (ins_agree hq W.Q he0 hN hw).1]; exact W.ne

/-! ## Mixed insertion: transport data -/

section
variable {q : OSQ} {e0 N k : Nat}

/-- Transport data after insertion: old edges keep theirs, new edges carry the block. -/
def mx_insT (T : Nat → Nat → Mat GI) (Q0 : Config GI) (e0 n : Nat) (e l : Nat) : Mat GI :=
  if e < n then T e l else insC Q0 e0 n e

theorem mx_ins_dim_esp (hq : q.WF) (he0 : e0 < q.ne) (hN : ∀ e < q.ne, q.eso e < N ∧ q.esp e < N)
    {e : Nat} (he : e < (insQ q e0 N k).ne) :
    (insQ q e0 N k).dim ((insQ q e0 N k).esp e) =
      if e < q.ne then q.dim (q.esp e) else q.dim (q.esp e0) := by
  rw [insQ_ne] at he
  by_cases hlt : e < q.ne
  · rw [if_pos hlt]
    by_cases h : e = e0
    · subst h; rw [insQ_esp_e0 q e N k hlt]; simp [insQ]
    · rw [insQ_esp_old q e0 N k hlt h, insQ_dim_old q e0 N k (hN e hlt).2]
  · rw [if_neg hlt]
    obtain ⟨j, rfl⟩ : ∃ j, e = q.ne + j := ⟨e - q.ne, by omega⟩
    rw [insQ_esp_new q e0 N k (j := j) (by omega)]
    exact insQ_dim_esp_new he0 hN (by omega)

/-- **Mixed insertion, F-terms**: if the block `Y = Q₀ e₀` is in the common equaliser and its
transport is trivial, the per-edge transport identities hold on the inserted quiver. -/
theorem mx_ins_htr (hq : q.WF) (he0 : e0 < q.ne) (hN : ∀ e < q.ne, q.eso e < N ∧ q.esp e < N)
    (Q0 : Config GI) (T : Nat → Nat → Mat GI)
    (htr : ∀ e < q.ne, ∀ l A, A < 64 →
      tr 8 (mmul 8 (ml_so8Gen l A) (soC (q.dim (q.esp e)) (T e l))) =
        tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (q.dim (q.esp e)) (Q0 e))))
    (hY : ∀ l A, A < 64 →
      tr 8 (mmul 8 (ml_so8Gen l A) (soC (q.dim (q.esp e0)) (Q0 e0))) =
        tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (q.dim (q.esp e0)) (Q0 e0)))) :
    ∀ e < (insQ q e0 N k).ne, ∀ l A, A < 64 →
      tr 8 (mmul 8 (ml_so8Gen l A) (soC ((insQ q e0 N k).dim ((insQ q e0 N k).esp e))
        (mx_insT T Q0 e0 q.ne e l))) =
      tr 8 (mmul 8 (ml_so8Gen 0 A) (soC ((insQ q e0 N k).dim ((insQ q e0 N k).esp e))
        (insC Q0 e0 q.ne e))) := by
  intro e he l A hA
  rw [mx_ins_dim_esp hq he0 hN he]
  unfold mx_insT
  by_cases hlt : e < q.ne
  · rw [if_pos hlt, if_pos hlt, insC_old Q0 hlt]; exact htr e hlt l A hA
  · rw [if_neg hlt, if_neg hlt]
    obtain ⟨j, rfl⟩ : ∃ j, e = q.ne + j := ⟨e - q.ne, by omega⟩
    rw [insC_new (q := q) Q0 j]
    split
    · rw [soC_smul, mmul_smul_right, mmul_smul_right, QModel.tr_msmul, QModel.tr_msmul, hY l A hA]
    · exact hY l A hA

/-- **Mixed insertion, `USp` sides.** -/
theorem mx_ins_hsp (hq : q.WF) (he0 : e0 < q.ne) (hN : ∀ e < q.ne, q.eso e < N ∧ q.esp e < N)
    (Q0 : Config GI) (T : Nat → Nat → Mat GI)
    (hsp : ∀ e < q.ne, ∀ l, ∀ a < q.dim (q.esp e), ∀ b < q.dim (q.esp e),
      spC 8 (T e l) a b = spC 8 (Q0 e) a b) :
    ∀ e < (insQ q e0 N k).ne, ∀ l, ∀ a < (insQ q e0 N k).dim ((insQ q e0 N k).esp e),
      ∀ b < (insQ q e0 N k).dim ((insQ q e0 N k).esp e),
      spC 8 (mx_insT T Q0 e0 q.ne e l) a b = spC 8 (insC Q0 e0 q.ne e) a b := by
  intro e he l a ha b hb
  rw [mx_ins_dim_esp hq he0 hN he] at ha hb
  unfold mx_insT
  by_cases hlt : e < q.ne
  · rw [if_pos hlt] at ha hb ⊢; rw [insC_old Q0 hlt]; exact hsp e hlt l a ha b hb
  · rw [if_neg hlt]

end

end N2.HU
