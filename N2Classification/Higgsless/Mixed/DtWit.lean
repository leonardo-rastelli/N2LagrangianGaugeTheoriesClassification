import N2Classification.Higgsless.Mixed.DtTrans
import N2Classification.Higgsless.Cover.ADEDtW

/-!
# `2δ` `D̃` chain witnesses with classified moments (`mxd_`)

`MxdW Γ`: a witness on `Γ` whose invariant is a single-edge walk `e, ē, e, ē` and every edge of
which has `SO` moment (padded to the `SO` dimension) `0` or `±` a moment of `mxdTab`
(`MomOKP`).  Both properties survive embeddings (`MxdW.ofEmb`, padding) and trunk insertion
(`MxdW.insert`: the new edges carry `iY, Y`, with moments `∓ YJYᵀ`).

`mxd_dtW`: for **every** `M ≥ 1` and type `b0` of vertex `0`, an `MxdW` on the canonical
`D̃_{M+4}` pattern at the `2δ` ranks `mxdD M` (`4` on the path, `2` on the leaves).  For the
chains with an `SO` end these are the witnesses of `ade_dtW`; for the chains with both ends `USp`
(where `ade_dtW` uses ranks `δ`, whose `SO(2)` path blocks have no triality transport) a new
`2δ` certificate `mxdUUW` (the `USp` end of `wDtuo2` on both sides), lifted to every length by
insertion and embedded by `dtUUEmb` with doubled ranks.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

instance (r c : Nat) (A B : Mat GI) : Decidable (MEq r c A B) := by unfold MEq; infer_instance
instance (M : Mat GI) : Decidable (MomCls M) := by unfold MomCls; infer_instance

/-! ## The moment class -/

theorem MomCls_congr {M M' : Mat GI} (h : MEq 8 8 M M') (hM : MomCls M) : MomCls M' := by
  rcases hM with h0 | ⟨p, hp, h1 | h1⟩
  · exact Or.inl (h.symm.trans h0)
  · exact Or.inr ⟨p, hp, Or.inl (h.symm.trans h1)⟩
  · exact Or.inr ⟨p, hp, Or.inr (h.symm.trans h1)⟩

theorem MomCls_zero : MomCls (fun _ _ => 0) := Or.inl (MEq.refl _ _ _)

theorem MomCls_neg {M : Mat GI} (hM : MomCls M) : MomCls (msmul (-1) M) := by
  rcases hM with h0 | ⟨p, hp, h1 | h1⟩
  · exact Or.inl fun i hi j hj => by show (-1) * M i j = 0; rw [h0 i hi j hj]; grind
  · exact Or.inr ⟨p, hp, Or.inr fun i hi j hj => by
      show (-1) * M i j = (-1) * p.1 i j; rw [h1 i hi j hj]⟩
  · exact Or.inr ⟨p, hp, Or.inl fun i hi j hj => by
      show (-1) * M i j = p.1 i j; rw [h1 i hi j hj]; show (-1) * ((-1) * p.1 i j) = _; grind⟩

theorem mxd_pad_pad {r R : Nat} (h : r ≤ R) (X : Mat GI) : pad R R (pad r r X) = pad r r X := by
  funext i j; unfold pad
  by_cases h1 : i < r ∧ j < r
  · rw [if_pos ⟨by omega, by omega⟩, if_pos h1]
  · rw [if_neg h1]; split <;> rfl

theorem mxd_pad_smul (r : Nat) (c : GI) (X : Mat GI) : pad r r (msmul c X) = msmul c (pad r r X) := by
  funext i j
  show (if i < r ∧ j < r then c * X i j else 0) = c * (if i < r ∧ j < r then X i j else 0)
  split <;> grind

theorem mxd_soC_zero (k : Nat) : soC k (fun _ _ => (0 : GI)) = fun _ _ => 0 := by
  funext i j; unfold soC mmul tp
  exact fsum_eq_zero _ fun _ _ => by grind

/-- Every edge's `SO` moment is in the class. -/
def MomOKP (q : OSQ) (Q : Config GI) : Prop :=
  ∀ e < q.ne, MomCls (pad (q.dim (q.eso e)) (q.dim (q.eso e)) (soC (q.dim (q.esp e)) (Q e)))

theorem MomOKP.ofEmb {P Γ : OSQ} (hP : P.WF) (E : Emb P Γ) {Q : Config GI} (h : MomOKP P Q) :
    MomOKP Γ (E.ext Q) := by
  intro e he
  by_cases hx : ∃ e' < P.ne, E.ψ e' = e
  · obtain ⟨e', he', rfl⟩ := hx
    rw [E.ext_at Q he', E.h_so e' he', E.h_sp e' he']
    have hk2 : P.dim (P.esp e') % 2 = 0 := hP.usp_even _ (hP.edge_types e' he').2
    unfold soC
    rw [Emb.so_part_pad hk2 (E.dim_le _), mxd_pad_pad (E.dim_le _)]
    exact h e' he'
  · rw [E.ext_off Q (fun e' he' h => hx ⟨e', he', h⟩), mxd_soC_zero]
    have : pad (Γ.dim (Γ.eso e)) (Γ.dim (Γ.eso e)) (fun _ _ => (0 : GI)) = fun _ _ => 0 := by
      funext i j; unfold pad; split <;> rfl
    rw [this]; exact MomCls_zero

theorem mxd_insQ_dimN (q : OSQ) (e0 N k : Nat) : (insQ q e0 N k).dim N = q.dim (q.esp e0) := by
  simp [insQ]

theorem MomOKP.insert {q : OSQ} {e0 N k : Nat} (he0 : e0 < q.ne)
    (hN : ∀ e < q.ne, q.eso e < N ∧ q.esp e < N) {Q : Config GI} (h : MomOKP q Q) :
    MomOKP (insQ q e0 N k) (insC Q e0 q.ne) := by
  intro e he
  rw [insQ_ne] at he
  by_cases hlt : e < q.ne
  · rw [insC_old Q hlt, insQ_eso_old q e0 N k hlt, insQ_dim_old q e0 N k (hN e hlt).1]
    by_cases h0 : e = e0
    · subst h0
      rw [insQ_esp_e0 q e N k hlt, mxd_insQ_dimN]
      exact h e hlt
    · rw [insQ_esp_old q e0 N k hlt h0, insQ_dim_old q e0 N k (hN e hlt).2]
      exact h e hlt
  · obtain ⟨j, rfl⟩ : ∃ j, e = q.ne + j := ⟨e - q.ne, by omega⟩
    have hj : j < 2 * k := by omega
    rw [insQ_eso_new q e0 N k hj, insQ_esp_new q e0 N k hj, insQ_dim_eso_new,
      insQ_dim_esp_new he0 hN hj, insC_new]
    split
    · rw [soC_smul, GI.I_mul_I, mxd_pad_smul]
      exact MomCls_neg (h e0 he0)
    · exact h e0 he0

/-! ## Witnesses with classified moments -/

/-- The invariant is a single-edge walk. -/
def MxdWalk {q : OSQ} (W : Witness GI q) : Prop := ∃ e, W.s = ⟨e, true⟩ ∧ W.ss = mxdW1 e

structure MxdW (q : OSQ) where
  W : Witness GI q
  mom : MomOKP q W.Q
  walk : MxdWalk W

def MxdW.ofEmb {P Γ : OSQ} (hP : P.WF) (hΓ : Γ.WF) (E : Emb P Γ) (X : MxdW P) : MxdW Γ where
  W := Witness.ofEmb hP hΓ E X.W
  mom := MomOKP.ofEmb hP E X.mom
  walk := by
    obtain ⟨e, hs, hss⟩ := X.walk
    refine ⟨E.ψ e, ?_, ?_⟩
    · show E.mapS X.W.s = _; rw [hs]; rfl
    · show X.W.ss.map E.mapS = _; rw [hss]; rfl

def MxdW.insert {q : OSQ} (hq : q.WF) (X : MxdW q) (e0 N k : Nat) (he0 : e0 < q.ne)
    (hN : ∀ e < q.ne, q.eso e < N ∧ q.esp e < N) (hk : 1 ≤ k)
    (hw : InsWalk q e0 X.W.s X.W.ss) : MxdW (insQ q e0 N k) where
  W := Witness.insert hq X.W e0 N k he0 hN hk hw
  mom := MomOKP.insert he0 hN X.mom
  walk := X.walk

def MxdW.cast {q q' : OSQ} (h : q = q') (X : MxdW q) : MxdW q' := h ▸ X

/-! ## Base certificates -/

theorem mxd_mom_Dtoo3 : MomOKP wDtoo3Q wDtoo3C := by
  intro e he
  have : ∀ e < 6, MomCls (pad (wDtoo3Q.dim (wDtoo3Q.eso e)) (wDtoo3Q.dim (wDtoo3Q.eso e))
      (soC (wDtoo3Q.dim (wDtoo3Q.esp e)) (wDtoo3C e))) := by decide +kernel
  exact this e he

theorem mxd_mom_Dtuo2 : MomOKP wDtuo2Q wDtuo2C := by
  intro e he
  have : ∀ e < 5, MomCls (pad (wDtuo2Q.dim (wDtuo2Q.eso e)) (wDtuo2Q.dim (wDtuo2Q.eso e))
      (soC (wDtuo2Q.dim (wDtuo2Q.esp e)) (wDtuo2C e))) := by decide +kernel
  exact this e he

def mxd_Dtoo3 : MxdW wDtoo3Q := ⟨wDtoo3, mxd_mom_Dtoo3, ⟨1, rfl, rfl⟩⟩
def mxd_Dtuo2 : MxdW wDtuo2Q := ⟨wDtuo2, mxd_mom_Dtuo2, ⟨0, rfl, rfl⟩⟩

/-! ## Both ends `USp` at ranks `2δ` -/

/-- Doubled ranks. -/
def mxdDbl (q : OSQ) : OSQ := ⟨q.so, fun v => 2 * q.dim v, q.edges⟩

theorem mxdDbl_wf {q : OSQ} (h : q.WF) : (mxdDbl q).WF where
  edge_types := h.edge_types
  usp_even v _ := by show (2 * q.dim v) % 2 = 0; omega

def Emb.mxdDbl {P Γ : OSQ} (E : Emb P Γ) : Emb (mxdDbl P) (mxdDbl Γ) where
  φ := E.φ
  ψ := E.ψ
  ψ_lt := E.ψ_lt
  ψ_inj := E.ψ_inj
  h_so := E.h_so
  h_sp := E.h_sp
  φ_inj_so := E.φ_inj_so
  φ_inj_sp := E.φ_inj_sp
  dim_le v := Nat.mul_le_mul_left 2 (E.dim_le v)

theorem mxd_insQ_dbl (q : OSQ) (e0 N k : Nat) : insQ (mxdDbl q) e0 N k = mxdDbl (insQ q e0 N k) := by
  simp only [insQ, mxdDbl]
  congr 1
  funext v; split
  · rfl
  · split <;> rfl

/-- `wDtuu3Q` at ranks `2δ`: `USp(4) – SO(4) – USp(4)` with `SO(2)` leaves. -/
def mxdUUQ : OSQ := mkQ [false, true, false, true, true, true, true] [4, 4, 4, 2, 2, 2, 2]
  [(1, 0), (1, 2), (3, 0), (4, 0), (5, 2), (6, 2)]

theorem mxdUUQ_eq : mxdUUQ = mxdDbl wDtuu3Q := by
  simp only [mxdUUQ, mxdDbl, wDtuu3Q, mkQ, OSQ.mk.injEq, true_and, and_true]
  funext v; match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | _ + 7 => rfl

/-- `Y, iY` on the path; at each `USp` end the two `SO(2)` leaves of `wDtuo2` (times `i` on the
right). -/
def mxdUUC : Config GI := mkC
  [[[2, 0, 0, 0], [0, 0, 0, 1], [0, 1, 0, 0], [0, 0, 2, 0]],
    [[⟨0, 2⟩, 0, 0, 0], [0, 0, 0, ⟨0, 1⟩], [0, ⟨0, 1⟩, 0, 0], [0, 0, ⟨0, 2⟩, 0]],
    [[⟨0, 2⟩, 0, 0, 0], [0, 0, ⟨0, 2⟩, 0]],
    [[0, ⟨0, 1⟩, 0, 0], [0, 0, 0, ⟨0, 1⟩]],
    [[(-2), 0, 0, 0], [0, 0, (-2), 0]],
    [[0, (-1), 0, 0], [0, 0, 0, (-1)]]]

theorem mxdUUQ_wf : mxdUUQ.WF := mkQ_wf _ _ _ (by decide) (by decide)

def mxdUUW : Witness GI mxdUUQ where
  Q := mxdUUC
  s := ⟨1, true⟩
  ss := [⟨1, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := fflat_of_B (nV := 7) (by decide) (by decide +kernel)
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

theorem mxd_mom_UU : MomOKP mxdUUQ mxdUUC := by
  intro e he
  have : ∀ e < 6, MomCls (pad (mxdUUQ.dim (mxdUUQ.eso e)) (mxdUUQ.dim (mxdUUQ.eso e))
      (soC (mxdUUQ.dim (mxdUUQ.esp e)) (mxdUUC e))) := by decide +kernel
  exact this e he

def mxd_UU3 : MxdW mxdUUQ := ⟨mxdUUW, mxd_mom_UU, ⟨1, rfl, rfl⟩⟩

/-! ## All lengths, all end types -/

/-- The `2δ` ranks on `D̃_{M+4}`. -/
def mxdD (M a : Nat) : Nat := if a ≤ M then 4 else 2

theorem mxd_patQ_congr {P : Pattern} {t : Nat → Bool} {d d' : Nat → Nat} (h : ∀ a, d a = d' a) :
    patQ P t d = patQ P t d' := by
  have : d = d' := funext h
  rw [this]

def mxdOOBase : (k : Nat) → MxdW (trkDooBase k)
  | 0 => mxd_Dtoo3
  | k + 1 => mxd_Dtoo3.insert wDtoo3_wf 1 7 (k + 1) (by decide) (by decide) (by omega)
      (Or.inr (by decide))

def mxdUOBase : (k : Nat) → MxdW (dtUOBase k)
  | 0 => mxd_Dtuo2
  | k + 1 => mxd_Dtuo2.insert wDtuo2_wf 0 6 (k + 1) (by decide) (by decide) (by omega)
      (Or.inr (by decide))

def mxdUUBase : (k : Nat) → MxdW (mxdDbl (dtUUBase k))
  | 0 => mxd_UU3.cast mxdUUQ_eq
  | k + 1 => (mxd_UU3.insert mxdUUQ_wf 1 7 (k + 1) (by decide) (by decide) (by omega)
      (Or.inr (by decide))).cast (by rw [mxdUUQ_eq, mxd_insQ_dbl]; rfl)

/-- **`2δ` witnesses with classified moments on every `D̃_{M+4}`, `M ≥ 1`.** -/
theorem mxd_dtW (b0 : Bool) (M : Nat) (hM : 1 ≤ M) :
    Nonempty (MxdW (patQ (dtilde M) (dtT b0 M) (mxdD M))) := by
  by_cases hp : M % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, M = 2 * k + 2 := ⟨M / 2 - 1, by omega⟩
    cases b0
    · refine ⟨(MxdW.ofEmb (mxdDbl_wf (dtUUBase_wf k)) (mxdDbl_wf (dt_wf _ _)) (Emb.mxdDbl (dtUUEmb k))
        (mxdUUBase k)).cast ?_⟩
      show patQ (dtilde _) _ (fun v => 2 * dtD false (2 * k + 2) v) = _
      exact mxd_patQ_congr fun a => by rw [dtD_uu (by omega)]; unfold mxdD; split <;> rfl
    · refine ⟨(MxdW.ofEmb (trkDooBase_wf k) (dt_wf _ _) (dtOOEmb k) (mxdOOBase k)).cast ?_⟩
      exact mxd_patQ_congr fun a => by rw [dtD_dd (Or.inl rfl)]; rfl
  · obtain ⟨k, rfl⟩ : ∃ k, M = 2 * k + 1 := ⟨M / 2, by omega⟩
    cases b0
    · refine ⟨(MxdW.ofEmb (dtUOBase_wf k) (dt_wf _ _) (dtUOEmb k) (mxdUOBase k)).cast ?_⟩
      exact mxd_patQ_congr fun a => by rw [dtD_dd (Or.inr (by omega))]; rfl
    · refine ⟨(MxdW.ofEmb (dtUOBase_wf k) (dt_wf _ _) (dtOUEmb k) (mxdUOBase k)).cast ?_⟩
      exact mxd_patQ_congr fun a => by rw [dtD_dd (Or.inl rfl)]; rfl

end N2.HU
