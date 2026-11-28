import N2Classification.Higgsless.Cover.TrunkSk
import N2Classification.Higgsless.Witness.D4

/-!
# Trunks with the end `SO(8)[SU(2)³]`: the 4-valent `SO(8)` (`trk_`)

The end vertex of `trkX0` is an `SO(8)` with four `USp` neighbours: its three `SU(2)` leaves and
the first trunk `USp(6)` (for `L = 0` the `USp(6)` end vertex).  The pattern
`trkD4Q = SO(8)[USp(2)³, USp(6)]` dominates the affine `D̃₄` witness `wD4o` (`SO(4)[USp(2)⁴]`),
so it has a Higgs branch as soon as the four hypers use one `8` at the `SO(8)`
(`TrkPat.Uni`; e.g. under `D4Uniform`).  This holds for **every** trunk length.

* `trk_X0L`: `trkX0` as the left end (`ea`), any right end `eb` of the right kind;
* `trk_X0R`: `trkX0` as the right end (`eb`, `SO(8) – SO(8)` trunks, `L` odd).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- `SO(8)[USp(2)³, USp(6)]` at its actual ranks. -/
def trkD4Q : OSQ := mkQ [true, false, false, false, false] [8, 2, 2, 2, 6] [(0, 1), (0, 2), (0, 3), (0, 4)]

theorem trkD4Q_wf : trkD4Q.WF := mkQ_wf _ _ _ (by decide) (by decide)

theorem trkD4Q_ne : trkD4Q.ne = 4 := rfl

/-- `wD4oQ` sits inside `trkD4Q` (same edges, larger ranks). -/
def trkD4E : Emb wD4oQ trkD4Q where
  φ := id
  ψ := id
  ψ_lt _ h := h
  ψ_inj _ _ _ _ h := h
  h_so _ _ := rfl
  h_sp _ _ := rfl
  φ_inj_so _ _ _ _ h := h
  φ_inj_sp _ _ _ _ h := h
  dim_le v := by
    match v with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | _ + 5 => simp [wD4oQ, trkD4Q, mkQ]

/-- **Witness for `SO(8)[USp(2)³, USp(6)]`.** -/
def trkD4W : Witness GI trkD4Q := Witness.ofEmb wD4o_wf trkD4Q_wf trkD4E wD4o

/-- Roles of the pattern nodes. -/
def trkD4ρ (v : Nat) : Role := ([.soV 8, .uspF 1, .uspF 1, .uspF 1, .uspF 3] : List Role).getD v (.soV 8)

theorem trkD4_sd : ∀ v < 5, cov_roleSD (trkD4ρ v) = some (trkD4Q.so v, trkD4Q.dim v) := by decide

theorem trkD4_rep : ∀ v < 5, v - 1 < trkD4Q.ne ∧ (trkD4Q.eso (v - 1) = v ∨ trkD4Q.esp (v - 1) = v) := by
  decide

theorem trkD4_bnd : ∀ e < trkD4Q.ne, trkD4Q.eso e < 5 ∧ trkD4Q.esp e < 5 := by decide

/-! ## `trkX0` on the left -/

section Left
variable {eb : Skeleton} {L : Nat}

theorem trk_X0L_kind4 (hB0 : kindAt eb 0 = kc (L + 1)) :
    kindAt (trunk trkX0 eb L) 4 = .fac (.C 3) := by
  have := trk_kind_chain (ea := trkX0) (eb := eb) (L := L) rfl (by decide) hB0 (k := 1) (by omega)
  simpa [cpos, trkX0] using this

theorem trk_X0L_edge (_hB0 : kindAt eb 0 = kc (L + 1)) {e : Nat} (he : e < 4) :
    (trunk trkX0 eb L).edges.getD e dE = ⟨0, e + 1, .V, .F, true⟩ := by
  match e, he with
  | 0, _ => exact trk_edge_left trkX0 eb L (i := 0) (by decide)
  | 1, _ => exact trk_edge_left trkX0 eb L (i := 1) (by decide)
  | 2, _ => exact trk_edge_left trkX0 eb L (i := 2) (by decide)
  | 3, _ =>
    have := trk_edge_chain trkX0 eb L (k := 0) (by omega)
    rw [show trkX0.edges.length + 0 = 3 from rfl] at this
    rw [this]; rfl

/-- **The 4-valent `SO(8)` of `trkX0`, left end.** -/
def trk_X0L (hB0 : kindAt eb 0 = kc (L + 1)) (hb : 0 < eb.nodes.length) :
    TrkPat (trunk trkX0 eb L) trkD4Q where
  nV := 5
  τ := id
  σ := id
  fwd _ := true
  ρ := trkD4ρ
  rep v := v - 1
  wf := trkD4Q_wf
  bnd := trkD4_bnd
  nlt v hv := by rw [trk_nodes_len]; simp [trkX0]; omega
  kind v hv := by
    match v, hv with
    | 0, _ => rw [trk_kind_left _ _ _ (by decide)]; decide
    | 1, _ => rw [trk_kind_left _ _ _ (by decide)]; decide
    | 2, _ => rw [trk_kind_left _ _ _ (by decide)]; decide
    | 3, _ => rw [trk_kind_left _ _ _ (by decide)]; decide
    | 4, _ => show kindAt _ 4 ≠ _; rw [trk_X0L_kind4 hB0]; decide
  sd := trkD4_sd
  elt e he := by rw [trk_edges_len]; simp [trkX0]; rw [trkD4Q_ne] at he; omega
  eh e he := by rw [trk_X0L_edge hB0 (by rw [trkD4Q_ne] at he; exact he)]
  ea e he := by
    rw [trkD4Q_ne] at he
    dsimp only [id]
    rw [trk_X0L_edge hB0 he]
    match e, he with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  eb e he := by
    rw [trkD4Q_ne] at he
    dsimp only [id]
    rw [trk_X0L_edge hB0 he]
    match e, he with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  ra e he := by
    rw [trkD4Q_ne] at he
    dsimp only [id]
    rw [trk_X0L_edge hB0 he]
    refine ⟨.soV 8, ?_, ?_⟩
    · show roleOf (kindAt _ 0) .V = _
      rw [trk_kind_left _ _ _ (by decide)]; rfl
    · match e, he with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
  rb e he := by
    rw [trkD4Q_ne] at he
    dsimp only [id]
    rw [trk_X0L_edge hB0 he]
    match e, he with
    | 0, _ => exact ⟨.suF 2, by show roleOf (kindAt _ 1) .F = _; rw [trk_kind_left _ _ _ (by decide)]; rfl, rfl⟩
    | 1, _ => exact ⟨.suF 2, by show roleOf (kindAt _ 2) .F = _; rw [trk_kind_left _ _ _ (by decide)]; rfl, rfl⟩
    | 2, _ => exact ⟨.suF 2, by show roleOf (kindAt _ 3) .F = _; rw [trk_kind_left _ _ _ (by decide)]; rfl, rfl⟩
    | 3, _ => exact ⟨.uspF 3, by show roleOf (kindAt _ 4) .F = _; rw [trk_X0L_kind4 hB0]; rfl, rfl⟩
  inj _ _ _ _ h := h
  rep_lt := trkD4_rep

end Left

/-! ## `trkX0` on the right (`SO(8) – SO(8)` trunks, `L` odd) -/

section Right
variable {ea : Skeleton} {L : Nat}

theorem trk_X0R_kindU (hA0 : kindAt ea 0 = .fac (.D 4)) (hn : 0 < ea.nodes.length)
    (hL : L % 2 = 1) : kindAt (trunk ea trkX0 L) (ea.nodes.length + L - 1) = .fac (.C 3) := by
  have := trk_kind_chain (ea := ea) (eb := trkX0) (L := L) hA0 hn
    (by show Kind.fac (.D 4) = kc (L + 1); unfold kc; rw [if_pos (by omega)]) (k := L) (by omega)
  rw [if_neg (by omega)] at this
  unfold cpos at this; rw [if_neg (by omega)] at this
  exact this

/-- The pattern edges in the skeleton. -/
def trk_X0Rσ (ea : Skeleton) (L e : Nat) : Nat :=
  if e < 3 then ea.edges.length + (L + 1) + e else ea.edges.length + L

theorem trk_X0R_edge (hL : L % 2 = 1) {e : Nat} (he : e < 4) :
    (trunk ea trkX0 L).edges.getD (trk_X0Rσ ea L e) dE =
      if e < 3 then ⟨ea.nodes.length + L, ea.nodes.length + L + (e + 1), .V, .F, true⟩
      else ⟨ea.nodes.length + L - 1, ea.nodes.length + L, .F, .V, true⟩ := by
  unfold trk_X0Rσ
  by_cases h3 : e < 3
  · rw [if_pos h3, if_pos h3, trk_edge_right ea trkX0 L (by simpa [trkX0] using h3)]
    match e, h3 with
    | 0, _ => simp [shiftE, trkX0]; omega
    | 1, _ => simp [shiftE, trkX0]; omega
    | 2, _ => simp [shiftE, trkX0]; omega
  · rw [if_neg h3, if_neg h3, trk_edge_chain ea trkX0 L (Nat.le_refl L)]
    unfold chainE; rw [if_neg (by omega)]
    unfold cpos; rw [if_neg (by omega), if_neg (by omega)]
    congr 1 <;> omega

/-- **The 4-valent `SO(8)` of `trkX0`, right end.** -/
def trk_X0R (hA0 : kindAt ea 0 = .fac (.D 4)) (hn : 0 < ea.nodes.length) (hL : L % 2 = 1) :
    TrkPat (trunk ea trkX0 L) trkD4Q where
  nV := 5
  τ v := if v = 4 then ea.nodes.length + L - 1 else ea.nodes.length + L + v
  σ := trk_X0Rσ ea L
  fwd e := decide (e < 3)
  ρ := trkD4ρ
  rep v := v - 1
  wf := trkD4Q_wf
  bnd := trkD4_bnd
  nlt v hv := by
    rw [trk_nodes_len]; simp only [trkX0, List.length_cons, List.length_nil]
    split <;> omega
  kind v hv := by
    by_cases h4 : v = 4
    · rw [if_pos h4, trk_X0R_kindU hA0 hn hL]; decide
    · rw [if_neg h4, trk_kind_right]
      match v, hv with
      | 0, _ => decide
      | 1, _ => decide
      | 2, _ => decide
      | 3, _ => decide
      | 4, _ => exact absurd rfl h4
  sd := trkD4_sd
  elt e he := by
    rw [trkD4Q_ne] at he; rw [trk_edges_len]; unfold trk_X0Rσ; simp [trkX0]; split <;> omega
  eh e he := by
    rw [trkD4Q_ne] at he; rw [trk_X0R_edge hL he]; split <;> rfl
  ea e he := by
    rw [trkD4Q_ne] at he; rw [trk_X0R_edge hL he]
    match e, he with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  eb e he := by
    rw [trkD4Q_ne] at he; rw [trk_X0R_edge hL he]
    match e, he with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  ra e he := by
    rw [trkD4Q_ne] at he; rw [trk_X0R_edge hL he]
    match e, he with
    | 0, _ => exact ⟨.soV 8, by
        show roleOf (kindAt _ (ea.nodes.length + L + 0)) .V = _; rw [trk_kind_right]; rfl, rfl⟩
    | 1, _ => exact ⟨.soV 8, by
        show roleOf (kindAt _ (ea.nodes.length + L + 0)) .V = _; rw [trk_kind_right]; rfl, rfl⟩
    | 2, _ => exact ⟨.soV 8, by
        show roleOf (kindAt _ (ea.nodes.length + L + 0)) .V = _; rw [trk_kind_right]; rfl, rfl⟩
    | 3, _ => exact ⟨.uspF 3, by
        show roleOf (kindAt _ (ea.nodes.length + L - 1)) .F = _
        rw [trk_X0R_kindU hA0 hn hL]; rfl, rfl⟩
  rb e he := by
    rw [trkD4Q_ne] at he; rw [trk_X0R_edge hL he]
    match e, he with
    | 0, _ => exact ⟨.suF 2, by
        show roleOf (kindAt _ (ea.nodes.length + L + 1)) .F = _; rw [trk_kind_right]; rfl, rfl⟩
    | 1, _ => exact ⟨.suF 2, by
        show roleOf (kindAt _ (ea.nodes.length + L + 2)) .F = _; rw [trk_kind_right]; rfl, rfl⟩
    | 2, _ => exact ⟨.suF 2, by
        show roleOf (kindAt _ (ea.nodes.length + L + 3)) .F = _; rw [trk_kind_right]; rfl, rfl⟩
    | 3, _ => exact ⟨.soV 8, by
        show roleOf (kindAt _ (ea.nodes.length + L)) .V = _
        have := trk_kind_right ea trkX0 L 0
        rw [Nat.add_zero] at this; rw [this]; rfl, rfl⟩
  inj e he e' he' h := by
    rw [trkD4Q_ne] at he he'; unfold trk_X0Rσ at h; split at h <;> split at h <;> omega
  rep_lt := trkD4_rep

end Right

end N2.HU
