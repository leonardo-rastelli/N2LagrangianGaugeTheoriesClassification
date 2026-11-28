import N2Classification.Higgsless.Mixed.Split4
import N2Classification.Higgsless.Mixed.TrunkIns

/-!
# Trunk insertion for patterns with `SO(4)` nodes (`th3_`)

The `LPat4` analogue of `th3_trunk_witness` (`Mixed/TrunkIns.lean`).  The ordinary part
`G.take n₀` of the base pattern on `trunk ea eb 0` is lifted by `insQ` (`th3_insPat`); the
`SO(4)` (and extra) nodes and edges are appended after the inserted ones (`th3_Q4`, shift by
`2K`).  `th3_trunk_witness4` then applies `LPat4.mx_split4`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- **Congruence of placements**: only the edges and the node data of the placed nodes matter. -/
def LPat.congrQ {s : Skeleton} {Γ1 Γ2 : OSQ} (P : LPat s Γ1) (hE : Γ1.edges = Γ2.edges)
    (hso : ∀ v < P.nV, Γ2.so v = Γ1.so v) (hdim : ∀ v < P.nV, Γ2.dim v = Γ1.dim v)
    (hwf : Γ2.WF) : LPat s Γ2 where
  nV := P.nV
  τ := P.τ
  virt := P.virt
  σ := P.σ
  fwd := P.fwd
  ρ := P.ρ
  rep := P.rep
  wf := hwf
  bnd e he := by
    have : Γ2.ne = Γ1.ne := by unfold OSQ.ne; rw [hE]
    have he' : e < Γ1.ne := by omega
    have := P.bnd e he'
    unfold OSQ.eso OSQ.esp at this ⊢; rw [← hE]; exact this
  vdim v hv h := by rw [hso v hv, hdim v hv]; exact P.vdim v hv h
  nlt := P.nlt
  kind := P.kind
  sd v hv h := by rw [hso v hv, hdim v hv]; exact P.sd v hv h
  elt e he h := by
    have : Γ2.ne = Γ1.ne := by unfold OSQ.ne; rw [hE]
    unfold OSQ.eso at h; rw [← hE] at h
    exact P.elt e (by omega) h
  eh e he h := by
    have : Γ2.ne = Γ1.ne := by unfold OSQ.ne; rw [hE]
    unfold OSQ.eso at h; rw [← hE] at h
    exact P.eh e (by omega) h
  ea e he h := by
    have : Γ2.ne = Γ1.ne := by unfold OSQ.ne; rw [hE]
    unfold OSQ.eso at h; rw [← hE] at h
    have := P.ea e (by omega) h
    unfold OSQ.eso OSQ.esp at this ⊢; rw [← hE]; exact this
  eb e he h := by
    have : Γ2.ne = Γ1.ne := by unfold OSQ.ne; rw [hE]
    unfold OSQ.eso at h; rw [← hE] at h
    have := P.eb e (by omega) h
    unfold OSQ.eso OSQ.esp at this ⊢; rw [← hE]; exact this
  ra e he h := by
    have : Γ2.ne = Γ1.ne := by unfold OSQ.ne; rw [hE]
    unfold OSQ.eso at h; rw [← hE] at h
    have := P.ra e (by omega) h
    unfold OSQ.eso OSQ.esp at this ⊢; rw [← hE]; exact this
  rb e he h := by
    have : Γ2.ne = Γ1.ne := by unfold OSQ.ne; rw [hE]
    unfold OSQ.eso at h; rw [← hE] at h
    have := P.rb e (by omega) h
    unfold OSQ.eso OSQ.esp at this ⊢; rw [← hE]; exact this
  inj e he e' he' h h' hσ := by
    have : Γ2.ne = Γ1.ne := by unfold OSQ.ne; rw [hE]
    unfold OSQ.eso at h h'; rw [← hE] at h h'
    exact P.inj e (by omega) e' (by omega) h h' hσ
  leaf e he h := by
    have : Γ2.ne = Γ1.ne := by unfold OSQ.ne; rw [hE]
    unfold OSQ.eso at h; rw [← hE] at h
    have := P.leaf e (by omega) h
    unfold OSQ.esp at this ⊢; rw [← hE]; exact this
  leaf_inj e he e' he' h h' hτ := by
    have : Γ2.ne = Γ1.ne := by unfold OSQ.ne; rw [hE]
    unfold OSQ.eso at h h'; rw [← hE] at h h'
    unfold OSQ.esp at hτ; rw [← hE] at hτ
    exact P.leaf_inj e (by omega) e' (by omega) h h' hτ
  rep_lt v hv h := by
    have : Γ2.ne = Γ1.ne := by unfold OSQ.ne; rw [hE]
    have := P.rep_lt v hv h
    unfold OSQ.eso OSQ.esp at this ⊢; rw [← hE]; refine ⟨by omega, this.2⟩

end N2.HU

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- Conditions for trunk insertion of a pattern with `SO(4)` nodes. -/
structure th3_TkIns4 {ea eb : Skeleton} {G : OSQ} (L0 : LPat4 (trunk ea eb 0) G) (e0 : Nat) :
    Prop where
  I : th3_TkIns L0.P e0
  he0n : e0 < L0.n₀
  hσ4 : ∀ e < G.ne, L0.n₀ ≤ e → L0.σ4 e ≠ ea.edges.length

section Q4
variable {ea eb : Skeleton} {G : OSQ} (L0 : LPat4 (trunk ea eb 0) G) (e0 K : Nat)

/-- Shift of the `SO(4)` and extra nodes past the inserted ones. -/
def th3_sh4 (x : Nat) : Nat := if x < L0.P.nV then x else x + 2 * K

/-- The inserted quiver with its `SO(4)` part appended. -/
def th3_Q4 : OSQ where
  so v := if v < L0.P.nV + 2 * K then (th3_Q L0.P e0 K).so v else G.so (v - 2 * K)
  dim v := if v < L0.P.nV + 2 * K then (th3_Q L0.P e0 K).dim v else G.dim (v - 2 * K)
  edges := (th3_Q L0.P e0 K).edges ++ (List.range (G.ne - L0.n₀)).map
    (fun j => (G.eso (L0.n₀ + j) + 2 * K, th3_sh4 L0 K (G.esp (L0.n₀ + j))))

theorem th3_QP_ne : (th3_Q L0.P e0 K).ne = L0.n₀ + 2 * K := by
  rw [th3_Q_ne, OSQ.take_ne L0.n₀_le]

theorem th3_Q4_ne : (th3_Q4 L0 e0 K).ne = G.ne + 2 * K := by
  have h1 := th3_QP_ne L0 e0 K
  have h2 := L0.n₀_le
  have h3 : G.ne = G.edges.length := rfl
  unfold OSQ.ne at h1
  show ((th3_Q L0.P e0 K).edges ++ _).length = G.ne + 2 * K
  rw [List.length_append, List.length_map, List.length_range]; omega

theorem th3_Q4_lo {e : Nat} (he : e < L0.n₀ + 2 * K) :
    (th3_Q4 L0 e0 K).eso e = (th3_Q L0.P e0 K).eso e ∧
    (th3_Q4 L0 e0 K).esp e = (th3_Q L0.P e0 K).esp e := by
  have hl : e < (th3_Q L0.P e0 K).edges.length := by
    have := th3_QP_ne L0 e0 K; unfold OSQ.ne at this; omega
  have : (th3_Q4 L0 e0 K).edges.getD e (0, 0) = (th3_Q L0.P e0 K).edges.getD e (0, 0) := by
    simp only [th3_Q4, List.getD_eq_getElem?_getD, List.getElem?_append_left hl]
  unfold OSQ.eso OSQ.esp; rw [this]; exact ⟨rfl, rfl⟩

theorem th3_Q4_hi {j : Nat} (hj : j < G.ne - L0.n₀) :
    (th3_Q4 L0 e0 K).eso (L0.n₀ + 2 * K + j) = G.eso (L0.n₀ + j) + 2 * K ∧
    (th3_Q4 L0 e0 K).esp (L0.n₀ + 2 * K + j) = th3_sh4 L0 K (G.esp (L0.n₀ + j)) := by
  have hl : (th3_Q L0.P e0 K).edges.length = L0.n₀ + 2 * K := th3_QP_ne L0 e0 K
  have : (th3_Q4 L0 e0 K).edges.getD (L0.n₀ + 2 * K + j) (0, 0) =
      (G.eso (L0.n₀ + j) + 2 * K, th3_sh4 L0 K (G.esp (L0.n₀ + j))) := by
    simp only [th3_Q4, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]
    simp [hj]
  unfold OSQ.eso OSQ.esp; rw [this]; exact ⟨rfl, rfl⟩

theorem th3_Q4_old {v : Nat} (hv : v < L0.P.nV + 2 * K) :
    (th3_Q4 L0 e0 K).so v = (th3_Q L0.P e0 K).so v ∧
    (th3_Q4 L0 e0 K).dim v = (th3_Q L0.P e0 K).dim v := by
  simp [th3_Q4, hv]

theorem th3_Q4_up {w : Nat} (hw : L0.P.nV ≤ w) :
    (th3_Q4 L0 e0 K).so (w + 2 * K) = G.so w ∧ (th3_Q4 L0 e0 K).dim (w + 2 * K) = G.dim w := by
  simp [th3_Q4, show ¬ (w + 2 * K < L0.P.nV + 2 * K) by omega]

theorem th3_QP_lo {v : Nat} (hv : v < L0.P.nV) :
    (th3_Q L0.P e0 K).so v = G.so v ∧ (th3_Q L0.P e0 K).dim v = G.dim v :=
  ⟨insQ_so_old _ e0 L0.P.nV K hv, insQ_dim_old _ e0 L0.P.nV K hv⟩

theorem th3_sh4_so_dim (x : Nat) :
    (th3_Q4 L0 e0 K).so (th3_sh4 L0 K x) = G.so x ∧
    (th3_Q4 L0 e0 K).dim (th3_sh4 L0 K x) = G.dim x := by
  unfold th3_sh4
  split
  · rename_i h
    rw [(th3_Q4_old L0 e0 K (by omega)).1, (th3_Q4_old L0 e0 K (by omega)).2,
      (th3_QP_lo L0 e0 K h).1, (th3_QP_lo L0 e0 K h).2]; exact ⟨rfl, rfl⟩
  · rename_i h; exact th3_Q4_up L0 e0 K (by omega)

variable {L0 e0}

theorem th3_Q4_wf (I : th3_TkIns4 L0 e0) (hK : 1 ≤ K) : (th3_Q4 L0 e0 K).WF := by
  have hq : (th3_Q L0.P e0 K).WF := insQ_wf L0.P.wf I.I.he0 L0.P.bnd
  have hbnd : ∀ e < (th3_Q L0.P e0 K).ne, (th3_Q L0.P e0 K).eso e < L0.P.nV + 2 * K ∧
      (th3_Q L0.P e0 K).esp e < L0.P.nV + 2 * K := by
    intro e he
    rw [th3_Q_ne, OSQ.take_ne L0.n₀_le] at he
    rcases th3_edge_cases (e0 := e0) K (by rw [OSQ.take_ne L0.n₀_le]; exact he) with
      ⟨hl, hne⟩ | h0 | ⟨j, hj, rfl⟩
    · rw [(th3_old K hl hne).1, (th3_old K hl hne).2]; have := L0.P.bnd e hl; omega
    · subst h0; rw [(th3_e0 I.I K).1, (th3_e0 I.I K).2]
      obtain ⟨h1, _⟩ := L0.P.bnd e0 I.I.he0; exact ⟨by omega, by omega⟩
    · obtain ⟨h1, h2⟩ := th3_new (P0 := L0.P) (e0 := e0) K hj
      have := L0.P.bnd e0 I.I.he0
      rw [h1, h2]; constructor
      · split <;> omega
      · split
        · omega
        · split <;> omega
  constructor
  · intro e he
    rw [th3_Q4_ne] at he
    by_cases hl : e < L0.n₀ + 2 * K
    · rw [(th3_Q4_lo L0 e0 K hl).1, (th3_Q4_lo L0 e0 K hl).2]
      have hb := hbnd e (by rw [th3_QP_ne]; exact hl)
      rw [(th3_Q4_old L0 e0 K hb.1).1, (th3_Q4_old L0 e0 K hb.2).1]
      exact hq.edge_types e (by rw [th3_QP_ne]; exact hl)
    · obtain ⟨j, rfl⟩ : ∃ j, e = L0.n₀ + 2 * K + j := ⟨e - (L0.n₀ + 2 * K), by omega⟩
      have hj : j < G.ne - L0.n₀ := by omega
      rw [(th3_Q4_hi L0 e0 K hj).1, (th3_Q4_hi L0 e0 K hj).2, (th3_sh4_so_dim L0 e0 K _).1]
      have := (L0.e_so (L0.n₀ + j) (by omega) (by omega)).1
      rw [(th3_Q4_up L0 e0 K this).1]
      exact L0.wf.edge_types _ (by omega)
  · intro v hv
    by_cases hl : v < L0.P.nV + 2 * K
    · rw [(th3_Q4_old L0 e0 K hl).1] at hv; rw [(th3_Q4_old L0 e0 K hl).2]
      exact hq.usp_even v hv
    · obtain ⟨w, rfl⟩ : ∃ w, v = w + 2 * K := ⟨v - 2 * K, by omega⟩
      rw [(th3_Q4_up L0 e0 K (by omega)).1] at hv; rw [(th3_Q4_up L0 e0 K (by omega)).2]
      exact L0.wf.usp_even w hv

theorem th3_Q4_take_edges : ((th3_Q4 L0 e0 K).take (L0.n₀ + 2 * K)).edges =
    (th3_Q L0.P e0 K).edges := by
  have hl : (th3_Q L0.P e0 K).edges.length = L0.n₀ + 2 * K := th3_QP_ne L0 e0 K
  show List.take (L0.n₀ + 2 * K) ((th3_Q L0.P e0 K).edges ++ _) = _
  rw [← hl]; exact List.take_left

end Q4

end N2.HU

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

theorem th3_take_wf {q : OSQ} (h : q.WF) {n : Nat} (hn : n ≤ q.ne) : (q.take n).WF := by
  refine ⟨fun e he => ?_, fun v hv => h.usp_even v hv⟩
  rw [OSQ.take_ne hn] at he
  rw [OSQ.take_eso he, OSQ.take_esp he]
  exact h.edge_types e (by omega)

section L4
variable {ea eb : Skeleton} {G : OSQ} {L0 : LPat4 (trunk ea eb 0) G} {e0 : Nat}
  (I : th3_TkIns4 L0 e0) (K : Nat) (hK : 1 ≤ K)

include I hK in
/-- The ordinary part of the inserted pattern. -/
def th3_insP4 : LPat (trunk ea eb (2 * K)) ((th3_Q4 L0 e0 K).take (L0.n₀ + 2 * K)) :=
  (th3_insPat I.I K hK).congrQ (th3_Q4_take_edges (L0 := L0) (e0 := e0) K).symm
    (fun v hv => (th3_Q4_old L0 e0 K hv).1) (fun v hv => (th3_Q4_old L0 e0 K hv).2)
    (th3_take_wf (th3_Q4_wf K I hK) (by rw [th3_Q4_ne]; have := L0.n₀_le; omega))

theorem th3_insP4_nV : (th3_insP4 I K hK).nV = L0.P.nV + 2 * K := rfl

theorem th3_Q4_eso_hi {e : Nat} (he : e < G.ne + 2 * K) (h0 : L0.n₀ + 2 * K ≤ e) :
    (th3_Q4 L0 e0 K).eso e = G.eso (e - 2 * K) + 2 * K ∧
    (th3_Q4 L0 e0 K).esp e = th3_sh4 L0 K (G.esp (e - 2 * K)) := by
  obtain ⟨j, rfl⟩ : ∃ j, e = L0.n₀ + 2 * K + j := ⟨e - (L0.n₀ + 2 * K), by omega⟩
  have := th3_Q4_hi L0 e0 K (j := j) (by omega)
  rw [show L0.n₀ + 2 * K + j - 2 * K = L0.n₀ + j by omega]; exact this

include I in
theorem th3_sk4 {e : Nat} (he : e < G.ne) (h0 : L0.n₀ ≤ e) :
    (trunk ea eb (2 * K)).edges.getD (th3_shE ea.edges.length (2 * K) (L0.σ4 e)) dE =
      { (trunk ea eb 0).edges.getD (L0.σ4 e) dE with
        a := th3_sh ea.nodes.length (2 * K) ((trunk ea eb 0).edges.getD (L0.σ4 e) dE).a,
        b := th3_sh ea.nodes.length (2 * K) ((trunk ea eb 0).edges.getD (L0.σ4 e) dE).b } :=
  th3_shE_edge ea eb (2 * K) I.I.hea (L0.e_sk e he h0).1 (I.hσ4 e he h0)

include I hK in
/-- **The inserted pattern with its `SO(4)` nodes.** -/
def th3_ins4 : LPat4 (trunk ea eb (2 * K)) (th3_Q4 L0 e0 K) where
  n₀ := L0.n₀ + 2 * K
  P := th3_insP4 I K hK
  nV := L0.nV + 2 * K
  isF v := L0.isF (v - 2 * K)
  τ4 v := th3_sh ea.nodes.length (2 * K) (L0.τ4 (v - 2 * K))
  σ4 e := th3_shE ea.edges.length (2 * K) (L0.σ4 (e - 2 * K))
  rep4 v := L0.rep4 (v - 2 * K) + 2 * K
  wf := th3_Q4_wf K I hK
  n₀_le := by rw [th3_Q4_ne]; have := L0.n₀_le; omega
  nV_le := by rw [th3_insP4_nV]; have := L0.nV_le; omega
  e_so e he h0 := by
    rw [th3_Q4_ne] at he
    rw [(th3_Q4_eso_hi K he h0).1]
    obtain ⟨h1, h2, h3⟩ := L0.e_so (e - 2 * K) (by omega) (by omega)
    refine ⟨by rw [th3_insP4_nV]; omega, by omega, ?_⟩
    show L0.isF (G.eso (e - 2 * K) + 2 * K - 2 * K) = false
    rw [Nat.add_sub_cancel]; exact h3
  e_sp e he h0 := by
    rw [th3_Q4_ne] at he
    rw [(th3_Q4_eso_hi K he h0).2]
    obtain ⟨h1, h2, h3⟩ := L0.e_sp (e - 2 * K) (by omega) (by omega)
    unfold th3_sh4
    by_cases hl : G.esp (e - 2 * K) < L0.P.nV
    · rw [if_pos hl]
      obtain ⟨hv, hρ⟩ := h2 hl
      refine ⟨by show _ < L0.nV + 2 * K; omega, fun _ => ?_, fun h => ?_⟩
      · show th3_virt L0.P _ = false ∧ th3_ρ L0.P _ = _
        rw [th3_virt_old hl, th3_ρ_old hl]; exact ⟨hv, hρ⟩
      · rw [th3_insP4_nV] at h; omega
    · rw [if_neg hl]
      refine ⟨by show _ < L0.nV + 2 * K; omega, fun h => ?_, fun _ => ?_⟩
      · rw [th3_insP4_nV] at h; omega
      · show L0.isF (G.esp (e - 2 * K) + 2 * K - 2 * K) = true
        rw [Nat.add_sub_cancel]; exact h3 (by omega)
  e_sk e he h0 := by
    rw [th3_Q4_ne] at he
    have he' : e - 2 * K < G.ne := by omega
    have h0' : L0.n₀ ≤ e - 2 * K := by omega
    obtain ⟨h1, h2, h3, h4⟩ := L0.e_sk (e - 2 * K) he' h0'
    have hE := th3_sk4 I K he' h0'
    refine ⟨th3_shE_lt ea eb (2 * K) h1, by rw [hE]; exact h2, ?_, ?_⟩
    · rw [hE, (th3_Q4_eso_hi K he h0).1]
      show th3_sh _ _ _ = th3_sh _ _ (L0.τ4 (G.eso (e - 2 * K) + 2 * K - 2 * K))
      rw [Nat.add_sub_cancel, h3]
    · rw [hE, (th3_Q4_eso_hi K he h0).2]
      show th3_sh _ _ _ = _
      rw [h4]
      unfold th3_sh4
      by_cases hl : G.esp (e - 2 * K) < L0.P.nV
      · rw [if_pos hl, if_pos hl, if_pos (show G.esp (e - 2 * K) < (th3_insP4 I K hK).nV by
          rw [th3_insP4_nV]; omega)]
        show _ = th3_τ L0.P K _
        rw [th3_τ_old K hl]
      · rw [if_neg hl, if_neg hl, if_neg (show ¬ (G.esp (e - 2 * K) + 2 * K < (th3_insP4 I K hK).nV) by
          rw [th3_insP4_nV]; omega)]
        show _ = th3_sh _ _ (L0.τ4 (G.esp (e - 2 * K) + 2 * K - 2 * K))
        rw [Nat.add_sub_cancel]
  σ4_inj e he e' he' h0 h0' h := by
    rw [th3_Q4_ne] at he he'
    have := L0.σ4_inj (e - 2 * K) (by omega) (e' - 2 * K) (by omega) (by omega) (by omega)
      (th3_shE_inj h (I.hσ4 _ (by omega) (by omega)) (I.hσ4 _ (by omega) (by omega)))
    omega
  n_4 v hv h0 hF := by
    change v < L0.nV + 2 * K at hv
    rw [th3_insP4_nV] at h0
    change L0.isF (v - 2 * K) = false at hF
    obtain ⟨h1, h2⟩ := L0.n_4 (v - 2 * K) (by omega) (by omega) hF
    exact ⟨th3_sh_lt ea eb (2 * K) h1, by show kindAt _ (th3_sh _ _ _) = _; rw [th3_sh_kind]; exact h2⟩
  n_F v hv h0 hF := by
    change v < L0.nV + 2 * K at hv
    rw [th3_insP4_nV] at h0
    change L0.isF (v - 2 * K) = true at hF
    obtain ⟨h1, h2, h3, h4⟩ := L0.n_F (v - 2 * K) (by omega) (by omega) hF
    refine ⟨th3_sh_lt ea eb (2 * K) h1, by rw [th3_Q4_ne]; omega, by show _ ≤ _ + 2 * K; omega, ?_⟩
    show (th3_Q4 L0 e0 K).esp (L0.rep4 (v - 2 * K) + 2 * K) = v
    rw [(th3_Q4_eso_hi K (by omega) (by omega)).2, Nat.add_sub_cancel, h4]
    unfold th3_sh4; rw [if_neg (by omega)]; omega
  n_sd v hv h0 := by
    change v < L0.nV + 2 * K at hv
    rw [th3_insP4_nV] at h0
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 2 * K := ⟨v - 2 * K, by omega⟩
    rw [(th3_Q4_up L0 e0 K (by omega)).1, (th3_Q4_up L0 e0 K (by omega)).2]
    show G.so w = !L0.isF (w + 2 * K - 2 * K) ∧ G.dim w = 4
    rw [Nat.add_sub_cancel]; exact L0.n_sd w (by omega) (by omega)

end L4

end N2.HU

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

section Mom4
variable {ea eb : Skeleton} {G : OSQ} {L0 : LPat4 (trunk ea eb 0) G} {e0 : Nat}
  (I : th3_TkIns4 L0 e0) (K : Nat) (hK : 1 ≤ K) (Q0 : Config GI)

/-- The lifted configuration. -/
def th3_QK (L0 : LPat4 (trunk ea eb 0) G) (e0 K : Nat) (Q0 : Config GI) : Config GI := fun e =>
  if e < L0.n₀ + 2 * K then insC Q0 e0 (G.take L0.n₀).ne e else Q0 (e - 2 * K)

theorem th3_takeG_ne : (G.take L0.n₀).ne = L0.n₀ := OSQ.take_ne L0.n₀_le

include I in
theorem th3_hNP : ∀ e < (G.take L0.n₀).ne, (G.take L0.n₀).eso e < L0.P.nV ∧
    (G.take L0.n₀).esp e < L0.P.nV := L0.P.bnd

include I hK in
/-- The ordinary part of the moment map. -/
theorem th3_mom4_lo (v a b : Nat) :
    fsum (L0.n₀ + 2 * K) (fun e => emom (th3_Q4 L0 e0 K) (th3_QK L0 e0 K Q0) v e a b) =
      if v < L0.P.nV then fsum L0.n₀ (fun e => emom G Q0 v e a b) else 0 := by
  have hq := th3_QP_ne L0 e0 K
  have hbnd : ∀ e < L0.n₀ + 2 * K, (th3_Q L0.P e0 K).eso e < L0.P.nV + 2 * K ∧
      (th3_Q L0.P e0 K).esp e < L0.P.nV + 2 * K := by
    intro e he
    have := (insQ_wf (k := K) L0.P.wf I.I.he0 L0.P.bnd)
    rcases th3_edge_cases (e0 := e0) K (by rw [th3_takeG_ne]; exact he) with
      ⟨hl, hne⟩ | h0 | ⟨j, hj, rfl⟩
    · rw [(th3_old K hl hne).1, (th3_old K hl hne).2]; have := L0.P.bnd e hl; omega
    · subst h0; rw [(th3_e0 I.I K).1, (th3_e0 I.I K).2]
      obtain ⟨h1, _⟩ := L0.P.bnd e0 I.I.he0; exact ⟨by omega, by omega⟩
    · obtain ⟨h1, h2⟩ := th3_new (P0 := L0.P) (e0 := e0) K hj
      have := L0.P.bnd e0 I.I.he0
      rw [h1, h2]; constructor
      · split <;> omega
      · split
        · omega
        · split <;> omega
  have e1 : fsum (L0.n₀ + 2 * K) (fun e => emom (th3_Q4 L0 e0 K) (th3_QK L0 e0 K Q0) v e a b) =
      mom (th3_Q L0.P e0 K) (insC Q0 e0 (G.take L0.n₀).ne) v a b := by
    unfold mom; rw [hq]
    refine fsum_congr _ fun e he => ?_
    rw [emom_eq, emom_eq, (th3_Q4_lo L0 e0 K he).1, (th3_Q4_lo L0 e0 K he).2,
      (th3_Q4_old L0 e0 K (hbnd e he).1).2, (th3_Q4_old L0 e0 K (hbnd e he).2).2]
    simp only [th3_QK, he, if_true]
  rw [e1]
  by_cases hv : v < L0.P.nV
  · rw [if_pos hv, mom_ins_old Q0 I.I.he0 L0.P.bnd hK hv]
    unfold mom; rw [th3_takeG_ne]
    refine fsum_congr _ fun e he => ?_
    rw [emom_eq, emom_eq, OSQ.take_eso he, OSQ.take_esp he]; rfl
  · rw [if_neg hv]; exact mom_ins_new Q0 I.I.he0 L0.P.bnd hK (by omega) a b

theorem th3_sh4_eq {x v : Nat} (hv : v < L0.P.nV) : th3_sh4 L0 K x = v ↔ x = v := by
  unfold th3_sh4; split <;> omega

/-- The appended `SO(4)` part of the moment map. -/
theorem th3_emom4_hi {j : Nat} (hj : j < G.ne - L0.n₀) (v a b : Nat) :
    emom (th3_Q4 L0 e0 K) (th3_QK L0 e0 K Q0) v (L0.n₀ + 2 * K + j) a b =
      if v < L0.P.nV then emom G Q0 v (L0.n₀ + j) a b
      else if v < L0.P.nV + 2 * K then 0 else emom G Q0 (v - 2 * K) (L0.n₀ + j) a b := by
  have hQ : th3_QK L0 e0 K Q0 (L0.n₀ + 2 * K + j) = Q0 (L0.n₀ + j) := by
    simp only [th3_QK, show ¬ (L0.n₀ + 2 * K + j < L0.n₀ + 2 * K) by omega, if_false]
    congr 1; omega
  have hso := (L0.e_so (L0.n₀ + j) (by omega) (by omega)).1
  rw [emom_eq, emom_eq, (th3_Q4_hi L0 e0 K hj).1, (th3_Q4_hi L0 e0 K hj).2, hQ,
    (th3_sh4_so_dim L0 e0 K _).2, (th3_Q4_up L0 e0 K hso).2]
  have hA : ∀ x, (if G.eso (L0.n₀ + j) + 2 * K = x then soC (G.dim (G.esp (L0.n₀ + j)))
      (Q0 (L0.n₀ + j)) a b else 0) = (if G.eso (L0.n₀ + j) = x - 2 * K ∧ L0.P.nV + 2 * K ≤ x then
      soC (G.dim (G.esp (L0.n₀ + j))) (Q0 (L0.n₀ + j)) a b else 0) := by
    intro x
    by_cases h : G.eso (L0.n₀ + j) + 2 * K = x
    · rw [if_pos h, if_pos ⟨by omega, by omega⟩]
    · rw [if_neg h, if_neg (fun h' => h (by omega))]
  have hB : ∀ x, (if th3_sh4 L0 K (G.esp (L0.n₀ + j)) = x then spC (G.dim (G.eso (L0.n₀ + j)))
      (Q0 (L0.n₀ + j)) a b else 0) = (if (x < L0.P.nV ∧ G.esp (L0.n₀ + j) = x) ∨
        (L0.P.nV + 2 * K ≤ x ∧ G.esp (L0.n₀ + j) = x - 2 * K) then
      spC (G.dim (G.eso (L0.n₀ + j))) (Q0 (L0.n₀ + j)) a b else 0) := by
    intro x
    have : th3_sh4 L0 K (G.esp (L0.n₀ + j)) = x ↔ ((x < L0.P.nV ∧ G.esp (L0.n₀ + j) = x) ∨
        (L0.P.nV + 2 * K ≤ x ∧ G.esp (L0.n₀ + j) = x - 2 * K)) := by
      unfold th3_sh4; split <;> omega
    by_cases h : th3_sh4 L0 K (G.esp (L0.n₀ + j)) = x
    · rw [if_pos h, if_pos (this.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]
  rw [hA, hB]
  by_cases hv : v < L0.P.nV
  · rw [if_pos hv, if_neg (fun h => by omega), if_neg (fun h : G.eso (L0.n₀ + j) = v => by omega)]
    by_cases h : G.esp (L0.n₀ + j) = v
    · rw [if_pos (Or.inl ⟨hv, h⟩), if_pos h]
    · rw [if_neg (fun h' => by rcases h' with h' | h' <;> omega), if_neg h]
  · rw [if_neg hv]
    by_cases hv2 : v < L0.P.nV + 2 * K
    · rw [if_pos hv2, if_neg (fun h => by omega), if_neg (fun h' => by rcases h' with h' | h' <;> omega)]
      grind
    · rw [if_neg hv2]
      congr 1
      · by_cases h : G.eso (L0.n₀ + j) = v - 2 * K
        · rw [if_pos ⟨h, by omega⟩, if_pos h]; rfl
        · rw [if_neg (fun h' => h h'.1), if_neg h]
      · by_cases h : G.esp (L0.n₀ + j) = v - 2 * K
        · rw [if_pos (Or.inr ⟨by omega, h⟩), if_pos h]; rfl
        · rw [if_neg (fun h' => by rcases h' with h' | h' <;> omega), if_neg h]

include I hK in
theorem th3_mom4 (v a b : Nat) :
    mom (th3_Q4 L0 e0 K) (th3_QK L0 e0 K Q0) v a b =
      if v < L0.P.nV then mom G Q0 v a b
      else if v < L0.P.nV + 2 * K then 0 else mom G Q0 (v - 2 * K) a b := by
  have hn := L0.n₀_le
  unfold mom
  rw [th3_Q4_ne, show G.ne + 2 * K = (L0.n₀ + 2 * K) + (G.ne - L0.n₀) by omega, fsum_add_range,
    th3_mom4_lo I K hK Q0]
  rw [fsum_congr _ (fun j hj => th3_emom4_hi K Q0 hj v a b)]
  rw [show G.ne = L0.n₀ + (G.ne - L0.n₀) by omega, fsum_add_range]
  by_cases hv : v < L0.P.nV
  · simp only [hv, if_true]
    rw [show L0.n₀ + (G.ne - L0.n₀) - L0.n₀ = G.ne - L0.n₀ by omega]
  · simp only [hv, if_false]
    by_cases hv2 : v < L0.P.nV + 2 * K
    · simp only [hv2, if_true]; rw [fsum_const_zero]; grind
    · simp only [hv2, if_false]
      have z : fsum L0.n₀ (fun e => emom G Q0 (v - 2 * K) e a b) = 0 := by
        refine fsum_eq_zero _ fun e he => ?_
        have := L0.P_bnd he
        rw [emom_eq, if_neg (by omega), if_neg (by omega)]; grind
      rw [fsum_add_range L0.n₀ (G.ne - L0.n₀), z,
        show L0.n₀ + (G.ne - L0.n₀) - L0.n₀ = G.ne - L0.n₀ by omega]

end Mom4

end N2.HU

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

section W4
variable {ea eb : Skeleton} {G : OSQ} {L0 : LPat4 (trunk ea eb 0) G} {e0 : Nat}
  (I : th3_TkIns4 L0 e0) (K : Nat) (hK : 1 ≤ K)

/-- Ordinary nodes of the inserted quiver. -/
def th3_std4 (L0 : LPat4 (trunk ea eb 0) G) (K : Nat) (std : Nat → Bool) (v : Nat) : Bool :=
  if v < L0.P.nV then std v else if v < L0.P.nV + 2 * K then true else std (v - 2 * K)

theorem th3_Q4_lo_dim {v : Nat} (hv : v < L0.P.nV) :
    (th3_Q4 L0 e0 K).so v = G.so v ∧ (th3_Q4 L0 e0 K).dim v = G.dim v := by
  rw [(th3_Q4_old L0 e0 K (by omega)).1, (th3_Q4_old L0 e0 K (by omega)).2,
    (th3_QP_lo L0 e0 K hv).1, (th3_QP_lo L0 e0 K hv).2]; exact ⟨rfl, rfl⟩

include I hK in
/-- **The lifted `ExWitness`.** -/
def th3_W4 {std : Nat → Bool} {sns : List SNode} (W : ExWitness G std sns)
    (hws : W.s = ⟨e0, true⟩) (hwss : W.ss = [⟨e0, false⟩, ⟨e0, true⟩, ⟨e0, false⟩])
    (hcs : ∀ sn ∈ sns, ∀ i < sn.cs.length, sn.c i < L0.P.nV) :
    ExWitness (th3_Q4 L0 e0 K) (th3_std4 L0 K std) sns where
  Q := th3_QK L0 e0 K W.Q
  s := ⟨e0, true⟩
  ss := [⟨e0, false⟩, ⟨e0, true⟩, ⟨e0, false⟩]
  flat v hs a ha b hb := by
    rw [th3_mom4 I K hK]
    by_cases hl : v < L0.P.nV
    · rw [if_pos hl]
      simp only [th3_std4, hl, if_true] at hs
      rw [(th3_Q4_lo_dim K hl).2] at ha hb
      exact W.flat v hs a ha b hb
    · rw [if_neg hl]
      by_cases hl2 : v < L0.P.nV + 2 * K
      · rw [if_pos hl2]
      · rw [if_neg hl2]
        simp only [th3_std4, hl, hl2, if_false] at hs
        obtain ⟨w, rfl⟩ : ∃ w, v = w + 2 * K := ⟨v - 2 * K, by omega⟩
        rw [(th3_Q4_up L0 e0 K (by omega)).2] at ha hb
        rw [Nat.add_sub_cancel] at hs ⊢
        exact W.flat w hs a ha b hb
  sflat sn hm k hk := by
    rw [← W.sflat sn hm k hk]
    unfold SNode.F
    refine fsum_congr _ fun i hi => ?_
    have hcl := hcs sn hm i hi
    have hd := th3_Q4_lo_dim (e0 := e0) K hcl
    have hpi : sn.pi (th3_Q4 L0 e0 K) i k = sn.pi G i k := by unfold SNode.pi; rw [hd.1, hd.2]
    have hm' : mom (th3_Q4 L0 e0 K) (th3_QK L0 e0 K W.Q) (sn.c i) = mom G W.Q (sn.c i) := by
      funext a b; rw [th3_mom4 I K hK, if_pos hcl]
    rw [hd.2, hpi, hm']
  inΓ := by
    have h1 := I.he0n; have h2 := L0.n₀_le
    refine ⟨show e0 < _ by rw [th3_Q4_ne]; omega, fun t ht => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> (show e0 < _; rw [th3_Q4_ne]; omega)
  closed := mx_closed1 _ _
  ne := by
    have he0 := I.he0n
    have hq : th3_QK L0 e0 K W.Q e0 = W.Q e0 := by
      simp only [th3_QK, show e0 < L0.n₀ + 2 * K by omega, if_true]
      exact insC_old W.Q (by rw [th3_takeG_ne]; exact he0)
    have hb := L0.P_bnd he0
    have h1 : (th3_Q4 L0 e0 K).eso e0 = G.eso e0 := by
      rw [(th3_Q4_lo L0 e0 K (by omega)).1, (th3_e0 I.I K).1, OSQ.take_eso he0]
    have h2 : (th3_Q4 L0 e0 K).esp e0 = L0.P.nV := by
      rw [(th3_Q4_lo L0 e0 K (by omega)).2, (th3_e0 I.I K).2]
    have ty := L0.wf.edge_types e0 (L0.take_lt he0)
    have dN : (th3_Q4 L0 e0 K).dim L0.P.nV = G.dim (G.esp e0) ∧
        (th3_Q4 L0 e0 K).so L0.P.nV = G.so (G.esp e0) := by
      rw [(th3_Q4_old L0 e0 K (by omega)).1, (th3_Q4_old L0 e0 K (by omega)).2]
      have := th3_Q_newv I.I K 0
      simp only [Nat.add_zero] at this
      rw [this.1, this.2, ty.2]
      have hd := I.I.hd.2
      rw [OSQ.take_esp he0] at hd
      exact ⟨by simp only [Nat.zero_mod, if_true]; exact hd.symm, rfl⟩
    have hag : ∀ t ∈ (⟨e0, true⟩ : Step) :: [⟨e0, false⟩, ⟨e0, true⟩, ⟨e0, false⟩],
        StepAgree (th3_Q4 L0 e0 K) G (th3_QK L0 e0 K W.Q) W.Q t := by
      intro t ht
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;>
        exact ⟨hq, by simp only [Step.src, Step.tgt, if_true, Bool.false_eq_true, if_false, h1, h2,
          (th3_Q4_lo_dim (e0 := e0) K hb.1).1, (th3_Q4_lo_dim (e0 := e0) K hb.1).2, dN.1, dN.2,
          and_self]⟩
    rw [wtrace_congr2 _ _ _ _ _ _ hag]
    have := W.ne; rw [hws, hwss] at this; exact this

end W4

end N2.HU

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

section Wit4
variable {ea eb : Skeleton} {G : OSQ} {L0 : LPat4 (trunk ea eb 0) G} {e0 : Nat}
  (I : th3_TkIns4 L0 e0) (K : Nat) (hK : 1 ≤ K)

include I hK in
theorem th3_QP_bnd {e : Nat} (he : e < L0.n₀ + 2 * K) :
    (th3_Q L0.P e0 K).eso e < L0.P.nV + 2 * K ∧ (th3_Q L0.P e0 K).esp e < L0.P.nV + 2 * K := by
  rcases th3_edge_cases (e0 := e0) K (by rw [th3_takeG_ne]; exact he) with
    ⟨hl, hne⟩ | h0 | ⟨j, hj, rfl⟩
  · rw [(th3_old K hl hne).1, (th3_old K hl hne).2]; have := L0.P.bnd e hl; omega
  · subst h0; rw [(th3_e0 I.I K).1, (th3_e0 I.I K).2]
    obtain ⟨h1, _⟩ := L0.P.bnd e0 I.I.he0
    exact ⟨by omega, by omega⟩
  · obtain ⟨h1, h2⟩ := th3_new (P0 := L0.P) (e0 := e0) K hj
    have := L0.P.bnd e0 I.I.he0
    rw [h1, h2]; constructor
    · split <;> omega
    · split
      · omega
      · split <;> omega

theorem th3_s8_old {e : Nat} (he : e < L0.n₀) : (th3_ins4 I K hK).s8 e = L0.s8 e := by
  show (decide (e < L0.n₀ + 2 * K) && (th3_insPat I.I K hK).is8 ((th3_Q4 L0 e0 K).eso e)) =
    (decide (e < L0.n₀) && L0.P.is8 (G.eso e))
  rw [(th3_Q4_lo L0 e0 K (by omega)).1, insQ_eso_old _ e0 L0.P.nV K (by rw [th3_takeG_ne]; exact he),
    OSQ.take_eso he, th3_is8_old I.I K hK (L0.P_bnd he).1]
  simp [show e < L0.n₀ + 2 * K by omega, he]

theorem th3_s8_new {j : Nat} (hj : j < 2 * K) : (th3_ins4 I K hK).s8 (L0.n₀ + j) = true := by
  show (decide (L0.n₀ + j < L0.n₀ + 2 * K) &&
    (th3_insPat I.I K hK).is8 ((th3_Q4 L0 e0 K).eso (L0.n₀ + j))) = true
  rw [(th3_Q4_lo L0 e0 K (by omega)).1]
  have := th3_sel_new I.I K hK hj
  rw [th3_takeG_ne] at this
  simp only [show L0.n₀ + j < L0.n₀ + 2 * K by omega, decide_true, Bool.true_and]
  exact this

theorem th3_s8_hi {e : Nat} (he : L0.n₀ + 2 * K ≤ e) : (th3_ins4 I K hK).s8 e = false := by
  show (decide (e < L0.n₀ + 2 * K) && _) = false
  simp [show ¬ (e < L0.n₀ + 2 * K) by omega]

theorem th3_snOK4 {std : Nat → Bool} {sn : SNode} (h : L0.SnOK4 std sn)
    (hcs : ∀ v ∈ sn.cs, v < L0.P.nV) :
    (th3_ins4 I K hK).SnOK4 (th3_std4 L0 K std) sn := by
  obtain ⟨hne, hnd, hlt, hiff, hng, hgen⟩ := h
  have hc0 := LPat4.c0_mem' sn hne
  have hc0l := hcs _ hc0
  have hτ0 : (th3_ins4 I K hK).τ' (sn.c 0) = th3_sh ea.nodes.length (2 * K) (L0.τ' (sn.c 0)) := by
    show (if sn.c 0 < L0.P.nV + 2 * K then th3_τ L0.P K (sn.c 0) else _) = _
    rw [if_pos (by omega), th3_τ_old K hc0l]; unfold LPat4.τ'; rw [if_pos hc0l]
  refine ⟨hne, hnd, fun v hv => by have := hlt v hv; show v < L0.nV + 2 * K; omega,
    fun v hv => ?_, ?_, fun i hi => ?_⟩
  · change v < L0.nV + 2 * K at hv
    rw [hτ0]
    by_cases hl : v < L0.P.nV
    · have hr : (th3_ins4 I K hK).real v = L0.real v := by
        show (if v < L0.P.nV + 2 * K then !th3_virt L0.P v else _) = _
        rw [if_pos (by omega), th3_virt_old hl]; unfold LPat4.real; rw [if_pos hl]
      have ht : (th3_ins4 I K hK).τ' v = th3_sh ea.nodes.length (2 * K) (L0.τ' v) := by
        show (if v < L0.P.nV + 2 * K then th3_τ L0.P K v else _) = _
        rw [if_pos (by omega), th3_τ_old K hl]; unfold LPat4.τ'; rw [if_pos hl]
      have hs : th3_std4 L0 K std v = std v := by simp [th3_std4, hl]
      rw [hr, ht, hs, hiff v (by have := L0.nV_le; omega)]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [h3]⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, th3_sh_inj h3⟩
    · constructor
      · intro hvm; exact absurd (hcs v hvm) hl
      · rintro ⟨h1, h2, h3⟩
        exfalso
        by_cases hl2 : v < L0.P.nV + 2 * K
        · simp [th3_std4, hl, hl2] at h2
        · have hs : th3_std4 L0 K std v = std (v - 2 * K) := by simp [th3_std4, hl, hl2]
          rw [hs] at h2
          have hr : (th3_ins4 I K hK).real v = L0.isF (v - 2 * K) := by
            show (if v < L0.P.nV + 2 * K then _ else L0.isF (v - 2 * K)) = _
            rw [if_neg hl2]
          rw [hr] at h1
          have ht : (th3_ins4 I K hK).τ' v = th3_sh ea.nodes.length (2 * K) (L0.τ4 (v - 2 * K)) := by
            show (if v < L0.P.nV + 2 * K then _ else _) = _
            rw [if_neg hl2]; rfl
          rw [ht] at h3
          have hLr : L0.real (v - 2 * K) = true := by
            unfold LPat4.real; rw [if_neg (by omega)]; exact h1
          have hLt : L0.τ' (v - 2 * K) = L0.τ4 (v - 2 * K) := by
            unfold LPat4.τ'; rw [if_neg (by omega)]
          have := (hiff (v - 2 * K) (by omega)).mpr ⟨hLr, h2, by rw [hLt]; exact th3_sh_inj h3⟩
          have := hcs _ this
          omega
  · rw [hτ0]
    show ∀ f ∈ kindFacs (kindAt (trunk ea eb (2 * K)) (th3_sh _ _ _)), ng f ≤ sn.ng
    rw [th3_sh_kind]; exact hng
  · have hci : sn.c i ∈ sn.cs := by
      show sn.cs.getD i 0 ∈ sn.cs
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
    have hcl := hcs _ hci
    have e1 : (th3_ins4 I K hK).ρ' (sn.c i) = L0.ρ' (sn.c i) := by
      show (if sn.c i < L0.P.nV + 2 * K then th3_ρ L0.P (sn.c i) else _) = _
      rw [if_pos (by omega), th3_ρ_old hcl]; unfold LPat4.ρ'; rw [if_pos hcl]
    have e2 : (th3_Q4 L0 e0 K).dim (sn.c i) = G.dim (sn.c i) := (th3_Q4_lo_dim K hcl).2
    have hg := hgen i hi
    show match roleM ((th3_ins4 I K hK).ρ' (sn.c i)) with
      | some M => ∀ A < sn.ng, ∀ r < (th3_Q4 L0 e0 K).dim (sn.c i),
          ∀ t < (th3_Q4 L0 e0 K).dim (sn.c i), sn.gen i A r t = M.gen A r t
      | none => False
    rw [e1, e2]; exact hg

end Wit4

/-- **Every even trunk, patterns with `SO(4)` nodes.** -/
theorem th3_trunk_witness4 {ea eb : Skeleton} {G : OSQ} {L0 : LPat4 (trunk ea eb 0) G} {e0 : Nat}
    (I : th3_TkIns4 L0 e0) {std : Nat → Bool} {sns : List SNode} (W : ExWitness G std sns)
    (hws : W.s = ⟨e0, true⟩) (hwss : W.ss = [⟨e0, false⟩, ⟨e0, true⟩, ⟨e0, false⟩])
    (hsn : ∀ sn ∈ sns, L0.SnOK4 std sn) (hcsN : ∀ sn ∈ sns, ∀ v ∈ sn.cs, v < L0.P.nV)
    (hcov : ∀ v < L0.nV, L0.real v = true → std v = false → ∃ sn ∈ sns, v ∈ sn.cs)
    (h8 : ∀ v < L0.P.nV, L0.P.is8 v = true → std v = true)
    (h4std : ∀ v < L0.nV, L0.P.nV ≤ v → L0.isF v = false → std v = true)
    (T : Nat → Nat → Mat GI)
    (htr : ∀ e < G.ne, L0.s8 e = true → ∀ l A, A < 64 →
      tr 8 (mmul 8 (ml_so8Gen l A) (soC (G.dim (G.esp e)) (T e l))) =
        tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (G.dim (G.esp e)) (W.Q e))))
    (hsp : ∀ e < G.ne, L0.s8 e = true → ∀ l, ∀ a < G.dim (G.esp e), ∀ b < G.dim (G.esp e),
      spC 8 (T e l) a b = spC 8 (W.Q e) a b)
    (hT : ∀ e < G.ne, L0.s8 e = false → ∀ l, T e l = W.Q e)
    (hT0 : ∀ l, T e0 l = W.Q e0)
    (hY : ∀ l A, A < 64 → tr 8 (mmul 8 (ml_so8Gen l A) (soC 6 (W.Q e0))) =
      tr 8 (mmul 8 (ml_so8Gen 0 A) (soC 6 (W.Q e0))))
    {L : Nat} (hL : L % 2 = 0) {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes (trunk ea eb L) fs c) : HasHiggsWitness fs c := by
  obtain ⟨K, rfl⟩ : ∃ K, L = 2 * K := ⟨L / 2, by omega⟩
  obtain ⟨D, hD⟩ := tk_realData hR
  have hinv0 : wtrace G W.Q ⟨e0, true⟩ [⟨e0, false⟩, ⟨e0, true⟩, ⟨e0, false⟩] ≠ 0 := by
    have := W.ne; rw [hws, hwss] at this; exact this
  have he0 := I.he0n
  cases K with
  | zero => exact L0.mx_split4 D hfs hff hD W hsn hcsN hcov h8 h4std T htr hsp hT he0 hT0 hinv0
  | succ k =>
    have hK : 1 ≤ k + 1 := by omega
    have hcs : ∀ sn ∈ sns, ∀ i < sn.cs.length, sn.c i < L0.P.nV := by
      intro sn hm i hi
      exact hcsN sn hm _ (by
        show sn.cs.getD i 0 ∈ sn.cs
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _)
    let W' := th3_W4 I (k + 1) hK W hws hwss hcs
    let L' := th3_ins4 I (k + 1) hK
    have hQ' : W'.Q = th3_QK L0 e0 (k + 1) W.Q := rfl
    have hn := L0.n₀_le
    have htk : (G.take L0.n₀).ne = L0.n₀ := th3_takeG_ne
    let T' : Nat → Nat → Mat GI := fun e l =>
      if e < L0.n₀ + 2 * (k + 1) then mx_insT T W.Q e0 (G.take L0.n₀).ne e l else W.Q (e - 2 * (k + 1))
    have hdesp : ∀ e < L0.n₀ + 2 * (k + 1), (th3_Q4 L0 e0 (k + 1)).dim ((th3_Q4 L0 e0 (k + 1)).esp e) =
        if e < L0.n₀ then G.dim (G.esp e) else G.dim (G.esp e0) := by
      intro e he
      rw [(th3_Q4_lo L0 e0 (k + 1) he).2, (th3_Q4_old L0 e0 (k + 1) (th3_QP_bnd I (k + 1) hK he).2).2,
        mx_ins_dim_esp (k := k + 1) L0.P.wf I.I.he0 L0.P.bnd (by rw [insQ_ne, htk]; exact he), htk]
      by_cases hl : e < L0.n₀
      · rw [if_pos hl, if_pos hl, OSQ.take_esp hl]; rfl
      · rw [if_neg hl, if_neg hl, OSQ.take_esp he0]; rfl
    have hspAll : ∀ e < (G.take L0.n₀).ne, ∀ l, ∀ a < (G.take L0.n₀).dim ((G.take L0.n₀).esp e),
        ∀ b < (G.take L0.n₀).dim ((G.take L0.n₀).esp e), spC 8 (T e l) a b = spC 8 (W.Q e) a b := by
      intro e he l a ha b hb
      rw [htk] at he
      rw [OSQ.take_esp he] at ha hb
      cases hs : L0.s8 e
      · rw [hT e (by omega) hs l]
      · exact hsp e (by omega) hs l a ha b hb
    have hsp' := mx_ins_hsp (k := k + 1) L0.P.wf I.I.he0 L0.P.bnd W.Q T hspAll
    refine L'.mx_split4 D hfs hff hD W' (fun sn hm => th3_snOK4 I (k + 1) hK (hsn sn hm) (hcsN sn hm))
      (fun sn hm v hv => by have := hcsN sn hm v hv; show v < L0.P.nV + 2 * (k + 1); omega)
      ?_ ?_ ?_ T' ?_ ?_ ?_ (e₀ := e0) (show e0 < L0.n₀ + 2 * (k + 1) by omega) ?_ ?_
    · -- coverage
      intro v hv hr hs
      change v < L0.nV + 2 * (k + 1) at hv
      by_cases hl : v < L0.P.nV
      · have hr' : L0.real v = true := by
          have : L'.real v = L0.real v := by
            show (if v < L0.P.nV + 2 * (k + 1) then !th3_virt L0.P v else _) = _
            rw [if_pos (by omega), th3_virt_old hl]; unfold LPat4.real; rw [if_pos hl]
          rw [← this]; exact hr
        exact hcov v (by have := L0.nV_le; omega) hr' (by simpa [th3_std4, hl] using hs)
      · exfalso
        by_cases hl2 : v < L0.P.nV + 2 * (k + 1)
        · simp [th3_std4, hl, hl2] at hs
        · have hs' : std (v - 2 * (k + 1)) = false := by simpa [th3_std4, hl, hl2] using hs
          have hr' : L0.real (v - 2 * (k + 1)) = true := by
            have : L'.real v = L0.isF (v - 2 * (k + 1)) := by
              show (if v < L0.P.nV + 2 * (k + 1) then _ else _) = _; rw [if_neg hl2]; rfl
            unfold LPat4.real; rw [if_neg (by omega), ← this]; exact hr
          obtain ⟨sn, hm, hvm⟩ := hcov _ (by omega) hr' hs'
          have := hcsN sn hm _ hvm; omega
    · -- `soV 8` nodes are standard
      intro v hv h8v
      change v < L0.P.nV + 2 * (k + 1) at hv
      by_cases hl : v < L0.P.nV
      · have : L'.P.is8 v = L0.P.is8 v := th3_is8_old I.I (k + 1) hK hl
        simp only [th3_std4, hl, if_true]; rw [this] at h8v; exact h8 v hl h8v
      · simp [th3_std4, hl, hv]
    · -- `SO(4)` nodes are standard
      intro v hv h0 hF
      change v < L0.nV + 2 * (k + 1) at hv
      change L0.P.nV + 2 * (k + 1) ≤ v at h0
      change L0.isF (v - 2 * (k + 1)) = false at hF
      simp only [th3_std4, show ¬ (v < L0.P.nV) by omega, show ¬ (v < L0.P.nV + 2 * (k + 1)) by omega,
        if_false]
      exact h4std _ (by omega) (by omega) hF
    · -- transports
      intro e he hs l A hA
      rw [th3_Q4_ne] at he
      have hl2 : e < L0.n₀ + 2 * (k + 1) := by
        by_cases h : e < L0.n₀ + 2 * (k + 1)
        · exact h
        · rw [th3_s8_hi I (k + 1) hK (by omega)] at hs; exact absurd hs (by decide)
      rw [hdesp e hl2, hQ']
      simp only [T', th3_QK, hl2, if_true]
      unfold mx_insT
      by_cases hl : e < L0.n₀
      · have hl' : e < (G.take L0.n₀).ne := by rw [htk]; exact hl
        rw [if_pos hl', if_pos hl, insC_old (q := G.take L0.n₀) W.Q hl']
        exact htr e (by omega) (by rw [← th3_s8_old I (k + 1) hK hl]; exact hs) l A hA
      · have hl' : ¬ e < (G.take L0.n₀).ne := by rw [htk]; exact hl
        rw [if_neg hl', if_neg hl]
        have hd6 : G.dim (G.esp e0) = 6 := by
          have := I.I.hd.2; rw [OSQ.take_esp he0] at this; exact this
        rw [hd6]
        obtain ⟨j, rfl⟩ : ∃ j, e = (G.take L0.n₀).ne + j := ⟨e - (G.take L0.n₀).ne, by omega⟩
        rw [insC_new (q := G.take L0.n₀) W.Q j]
        split
        · rw [soC_smul, mmul_smul_right, mmul_smul_right, QModel.tr_msmul, QModel.tr_msmul,
            hY l A hA]
        · exact hY l A hA
    · -- `USp` sides
      intro e he hs l a ha b hb
      rw [th3_Q4_ne] at he
      have hl2 : e < L0.n₀ + 2 * (k + 1) := by
        by_cases h : e < L0.n₀ + 2 * (k + 1)
        · exact h
        · rw [th3_s8_hi I (k + 1) hK (by omega)] at hs; exact absurd hs (by decide)
      have hd := hdesp e hl2
      rw [hQ']
      simp only [T', th3_QK, hl2, if_true]
      have hd2 : (insQ (G.take L0.n₀) e0 L0.P.nV (k + 1)).dim
          ((insQ (G.take L0.n₀) e0 L0.P.nV (k + 1)).esp e) =
          (th3_Q4 L0 e0 (k + 1)).dim ((th3_Q4 L0 e0 (k + 1)).esp e) := by
        rw [(th3_Q4_lo L0 e0 (k + 1) hl2).2,
          (th3_Q4_old L0 e0 (k + 1) (th3_QP_bnd I (k + 1) hK hl2).2).2]
      exact hsp' e (by rw [insQ_ne, htk]; exact hl2) l a (by rw [hd2]; exact ha) b
        (by rw [hd2]; exact hb)
    · -- unchanged edges
      intro e he hs l
      rw [th3_Q4_ne] at he
      rw [hQ']
      by_cases hl2 : e < L0.n₀ + 2 * (k + 1)
      · have hl : e < L0.n₀ := by
          by_cases h : e < L0.n₀
          · exact h
          · obtain ⟨j, rfl⟩ : ∃ j, e = L0.n₀ + j := ⟨e - L0.n₀, by omega⟩
            rw [th3_s8_new I (k + 1) hK (by omega)] at hs; exact absurd hs (by decide)
        rw [th3_s8_old I (k + 1) hK hl] at hs
        simp only [T', th3_QK, hl2, if_true]
        unfold mx_insT
        have hl' : e < (G.take L0.n₀).ne := by rw [htk]; exact hl
        rw [if_pos hl', insC_old (q := G.take L0.n₀) W.Q hl']
        exact hT e (by omega) hs l
      · simp only [T', th3_QK, hl2, if_false]
    · intro l
      rw [hQ']
      simp only [T', th3_QK, show e0 < L0.n₀ + 2 * (k + 1) by omega, if_true]
      unfold mx_insT
      have hl' : e0 < (G.take L0.n₀).ne := by rw [htk]; exact he0
      rw [if_pos hl', insC_old (q := G.take L0.n₀) W.Q hl']
      exact hT0 l
    · have := W'.ne
      exact this

end N2.HU
