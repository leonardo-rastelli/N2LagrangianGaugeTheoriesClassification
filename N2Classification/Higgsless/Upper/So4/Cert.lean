import N2Classification.Higgsless.Upper.So4.Inv

/-!
# `QModel4`: the F-flat point, the content F-terms, the certificate (`so4_`)

* `qstar Q`: `(1+i) Q e` on the hyper of an ordinary edge, `V Q e` on the `(2,2)` coordinates of
  an `SO(4)` edge; `Qx_qstar`: it reads back as `2i · Q`;
* `mu_qstar`: the content F-terms of `qstar Q` are `2i ×` the node pairings (`NF`), with
  `Xb(A)`, `Xc(A)` at the two factors of an `SO(4)` node;
* `QModel4.cert`, `QModel4.hasWitness`: closed walk with non-zero trace + `NodeFlat` ⇒
  `HiggsCert`.
-/

namespace N2.HU
open N2.HW Semisimple

theorem gi2_pow_mul_ne : ∀ (n : Nat) {z : GI}, z ≠ 0 → gi2 ^ n * z ≠ 0
  | 0, z, hz => by
    have : gi2 ^ 0 * z = z := by
      rw [show gi2 ^ 0 = 1 from Lean.Grind.Semiring.pow_zero gi2]; grind
    rw [this]; exact hz
  | n + 1, z, hz => by
    have e : gi2 ^ (n + 1) * z = gi2 ^ n * (gi2 * z) := by
      rw [Lean.Grind.Semiring.pow_succ]; grind
    rw [e]
    refine gi2_pow_mul_ne n fun h => hz ?_
    have h1 := congrArg GI.re h
    have h2 := congrArg GI.im h
    ext
    · have : (gi2 * z).im = 2 * z.re := by simp [gi2]
      rw [this] at h2; simp at h2; simp; omega
    · have : (gi2 * z).re = -(2 * z.im) := by simp [gi2]
      rw [this] at h1; simp at h1; simp; omega

namespace QModel4
variable {Γ : OSQ} {fs : List Factor} {c : List SHyper} (M : QModel4 Γ fs c)

/-- The pairing matrix of node `v` at its (first) factor. -/
def Kn (v A : Nat) : Mat GI :=
  if M.s4 v then so4Xb A
  else if Γ.so v then (nodeM fs (M.slot v) (M.w v)).gen A
  else mmul (Γ.dim v) Jm ((nodeM fs (M.slot v) (M.w v)).gen A)

/-- The node pairings at the factor `a`. -/
def NF (Q : Config GI) (a A : Nat) : GI :=
  fsum M.nV fun v =>
    (if M.slot v = a then fro (Γ.dim v) (M.Kn v A) (mom Γ Q v) else 0) +
    (if M.s4 v = true ∧ M.slot2 v = a then fro (Γ.dim v) (so4Xc A) (mom Γ Q v) else 0)

/-- **Node-level F-flatness.** -/
def NodeFlat (Q : Config GI) : Prop :=
  ∀ a < fs.length, ∀ A < ng (fs.getD a .G2), M.NF Q a A = 0

/-! ### The F-flat point -/

open Classical in
/-- `(1+i) Q e` resp. `V Q e` on the hyper `he e`, zero elsewhere. -/
noncomputable def qstar (Q : Config GI) : Cfg GI := fun n κ =>
  fsum Γ.ne fun e => if M.he e = n ∧ ValidIdx fs (hy c n) κ then
    (if M.s4 (Γ.eso e) then
      mmul 4 so4V (Q e) (2 * κ (M.slot (Γ.eso e)) + κ (M.slot2 (Γ.eso e))) (κ (M.slot (Γ.esp e)))
     else gi11 * Q e (κ (M.slot (Γ.eso e))) (κ (M.slot (Γ.esp e)))) else 0

theorem qstar_at (Q : Config GI) {e : Nat} (he : e < Γ.ne) {κ : Nat → Nat}
    (hκ : ValidIdx fs (hy c (M.he e)) κ) :
    M.qstar Q (M.he e) κ = (if M.s4 (Γ.eso e) then
      mmul 4 so4V (Q e) (2 * κ (M.slot (Γ.eso e)) + κ (M.slot2 (Γ.eso e))) (κ (M.slot (Γ.esp e)))
     else gi11 * Q e (κ (M.slot (Γ.eso e))) (κ (M.slot (Γ.esp e)))) := by
  unfold qstar
  rw [fsum_single he (fun e' he' hne => by
    have : M.he e' ≠ M.he e := fun h => hne (M.he_inj e' he' e he h)
    simp [this])]
  rw [if_pos ⟨rfl, hκ⟩]

theorem Rn_qstar (Q : Config GI) {e : Nat} (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = false) :
    MEq (Γ.dim (Γ.eso e)) (Γ.dim (Γ.esp e)) (M.Rn (M.qstar Q) e) (msmul gi11 (Q e)) := by
  intro i hi j hj
  show M.qstar Q (M.he e) _ = _
  rw [M.qstar_at Q he (M.valid_k2 he h4 hi hj), h4]
  simp only [Bool.false_eq_true, if_false, msmul]
  rw [QModel.k2_fst (M.ends e he), QModel.k2_snd]

theorem R4_qstar (Q : Config GI) {e : Nat} (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = true) :
    MEq 4 (Γ.dim (Γ.esp e)) (M.R4 (M.qstar Q) e) (mmul 4 so4V (Q e)) := by
  intro p hp j hj
  show M.qstar Q (M.he e) _ = _
  rw [M.qstar_at Q he (M.valid_j4 he h4 hp hj), h4]
  simp only [if_true]
  rw [M.j4_b he h4, M.j4_c he h4, M.j4_s]
  rw [show 2 * (p / 2) + p % 2 = p by omega]

theorem Qx_qstar (Q : Config GI) :
    CfgEq Γ (M.Qx (RHom.id GI) (M.qstar Q)) (fun e => msmul gi2 (Q e)) := by
  intro e he i hi j hj
  cases h4 : M.s4 (Γ.eso e)
  · rw [M.Qx_en _ _ he h4]
    simp only [msmul]
    rw [M.Rn_qstar Q he h4 i hi j hj]
    simp only [msmul, RHom.id]; rw [← gi11_sq]; grind
  · have hd4 : Γ.dim (Γ.eso e) = 4 := (M.s4_ok _ (M.bnd e he).1 h4).2.1
    rw [hd4] at hi
    rw [M.Qx_e4 _ _ he h4]
    have hm : mmap (RHom.id GI) so4C = so4C := rfl
    rw [hm, mmul_congr (MEq.refl 4 4 so4C) (M.R4_qstar Q he h4) i hi j hj, ← mmul_assoc,
      mmul_congr so4_CV (MEq.refl 4 _ (Q e)) i hi j hj, mmul_smul_left]
    simp only [msmul]
    rw [one_mmul 4 _ (Q e) i hi j hj]

theorem qstar_off (Q : Config GI) {n : Nat} (hn : ∀ e < Γ.ne, M.he e ≠ n) (κ : Nat → Nat) :
    M.qstar Q n κ = 0 := by
  unfold qstar; exact fsum_eq_zero _ fun e he => by simp [hn e he]

theorem qstar_supp (Q : Config GI) (n : Nat) (κ : Nat → Nat) (h : M.qstar Q n κ ≠ 0) :
    n < c.length ∧ Modelled fs (hy c n) ∧ ValidIdx fs (hy c n) κ := by
  by_cases hx : ∃ e < Γ.ne, M.he e = n ∧ ValidIdx fs (hy c n) κ
  · obtain ⟨e, he, rfl, hv⟩ := hx
    exact ⟨M.he_lt e he, M.modl e he, hv⟩
  · exfalso; apply h
    unfold qstar
    exact fsum_eq_zero _ fun e he => by
      rw [if_neg (fun h' => hx ⟨e, he, h'⟩)]

/-! ### The content F-term of one edge -/

/-- The F-term contribution of edge `e` (divided by `2i`). -/
def edgeVal (Q : Config GI) (a A e : Nat) : GI :=
  (if M.slot (Γ.eso e) = a then fro (Γ.dim (Γ.eso e)) (M.Kn (Γ.eso e) A)
      (mmul (Γ.dim (Γ.esp e)) (mmul (Γ.dim (Γ.esp e)) (Q e) Jm) (tp (Q e))) else 0) +
  (if M.s4 (Γ.eso e) = true ∧ M.slot2 (Γ.eso e) = a then fro (Γ.dim (Γ.eso e)) (so4Xc A)
      (mmul (Γ.dim (Γ.esp e)) (mmul (Γ.dim (Γ.esp e)) (Q e) Jm) (tp (Q e))) else 0) +
  (if M.slot (Γ.esp e) = a then fro (Γ.dim (Γ.esp e)) (M.Kn (Γ.esp e) A)
      (mmul (Γ.dim (Γ.eso e)) (tp (Q e)) (Q e)) else 0)

theorem Kn_sp {e : Nat} (he : e < Γ.ne) (A : Nat) :
    mmul (Γ.dim (Γ.esp e)) Jm (M.Xg (RHom.id GI) (M.slot (Γ.esp e)) A (Γ.esp e)) =
      M.Kn (Γ.esp e) A := by
  rw [M.Xg_sp_on _ he]
  simp [Kn, M.sp_n4 he, (M.wf.edge_types e he).2]; rfl

/-- The `SO`-end part of `edgeVal` from the action matrix. -/
theorem fro_so_part (Q : Config GI) {e : Nat} (he : e < Γ.ne) {a : Nat} (A : Nat) (N : Mat GI) :
    fro (Γ.dim (Γ.eso e)) (M.Xg (RHom.id GI) a A (Γ.eso e)) N =
      (if M.slot (Γ.eso e) = a then fro (Γ.dim (Γ.eso e)) (M.Kn (Γ.eso e) A) N else 0) +
      (if M.s4 (Γ.eso e) = true ∧ M.slot2 (Γ.eso e) = a then
        fro (Γ.dim (Γ.eso e)) (so4Xc A) N else 0) := by
  have hv1 := (M.bnd e he).1
  have hso := (M.wf.edge_types e he).1
  cases h4 : M.s4 (Γ.eso e)
  · by_cases h1 : M.slot (Γ.eso e) = a
    · have : M.Xg (RHom.id GI) a A (Γ.eso e) = M.Kn (Γ.eso e) A := by
        funext r t; simp [Xg, Kn, hv1, h4, h1, hso, RHom.id]
      rw [this, if_pos h1]; simp; grind
    · have : M.Xg (RHom.id GI) a A (Γ.eso e) = fun _ _ => 0 := by
        funext r t; simp [Xg, hv1, h4, h1]
      rw [this, QModel.fro_zero, if_neg h1]; simp; grind
  · have hok := M.s4_ok _ hv1 h4
    by_cases h1 : M.slot (Γ.eso e) = a
    · have : M.Xg (RHom.id GI) a A (Γ.eso e) = M.Kn (Γ.eso e) A := by
        funext r t; simp [Xg, Kn, hv1, h4, h1, RHom.id]
      have h2 : ¬ M.slot2 (Γ.eso e) = a := by rw [← h1]; exact Ne.symm hok.2.2.2.2.1
      rw [this, if_pos h1]; simp [h2]; grind
    · by_cases h2 : M.slot2 (Γ.eso e) = a
      · have : M.Xg (RHom.id GI) a A (Γ.eso e) = so4Xc A := by
          funext r t; simp [Xg, hv1, h4, h1, h2, RHom.id]
        rw [this, if_neg h1]; simp [h2]; grind
      · have : M.Xg (RHom.id GI) a A (Γ.eso e) = fun _ _ => 0 := by
          funext r t; simp [Xg, hv1, h4, h1, h2]
        rw [this, QModel.fro_zero, if_neg h1]; simp [h2]; grind

theorem fro_sp_part (Q : Config GI) {e : Nat} (he : e < Γ.ne) {a : Nat} (A : Nat) (N : Mat GI) :
    fro (Γ.dim (Γ.esp e)) (mmul (Γ.dim (Γ.esp e)) Jm (M.Xg (RHom.id GI) a A (Γ.esp e))) N =
      (if M.slot (Γ.esp e) = a then fro (Γ.dim (Γ.esp e)) (M.Kn (Γ.esp e) A) N else 0) := by
  by_cases h2 : M.slot (Γ.esp e) = a
  · subst h2; rw [if_pos rfl, M.Kn_sp he]
  · rw [if_neg h2, M.Xg_sp_off _ he h2, mmul_zero_right, QModel.fro_zero]

theorem hpair_edge (Q : Config GI) {e : Nat} (he : e < Γ.ne) {a : Nat} (ha : a < fs.length)
    {A : Nat} (hA : A < ng (fs.getD a .G2)) :
    hpair fs (RHom.id GI) (hy c (M.he e)) (M.qstar Q (M.he e))
      (gact fs (RHom.id GI) (hy c (M.he e)) a A (M.qstar Q (M.he e))) = gi2 * M.edgeVal Q a A e := by
  have hsp := (M.wf.edge_types e he).2
  have hPsp : (Pf Γ (Γ.esp e) : Mat GI) = Jm := by simp [Pf, hsp]
  -- both kinds reduce to `edge_alg`
  have key : hpair fs (RHom.id GI) (hy c (M.he e)) (M.qstar Q (M.he e))
      (gact fs (RHom.id GI) (hy c (M.he e)) a A (M.qstar Q (M.he e))) =
      gi2 * bil (Γ.dim (Γ.eso e)) (Γ.dim (Γ.esp e)) (Q e) one
        (fun i j => mmul (Γ.dim (Γ.eso e)) (M.Xg (RHom.id GI) a A (Γ.eso e)) (Q e) i j +
          mmul (Γ.dim (Γ.esp e)) (Q e) (tp (M.Xg (RHom.id GI) a A (Γ.esp e))) i j) := by
    unfold hpair
    cases h4 : M.s4 (Γ.eso e)
    · have hso := (M.wf.edge_types e he).1
      simp only [M.tsum_edge he h4]
      unfold bil
      rw [← fsum_mul_left]
      refine fsum_congr _ fun i hi => ?_
      rw [← fsum_mul_left]
      refine fsum_congr _ fun j hj => ?_
      rw [← fsum_mul_left]
      refine fsum_congr _ fun i' hi' => ?_
      rw [← fsum_mul_left]
      refine fsum_congr _ fun j' hj' => ?_
      have hq := M.Rn_qstar Q he h4 i hi j hj
      have hg := M.gact_n (RHom.id GI) (M.qstar Q) he h4 ha A hi' hj'
      simp only [Rn] at hq
      rw [hq, M.hform_edge he h4 hi hi' hj hj', hg,
        mmul_congr (MEq.refl _ _ _) (M.Rn_qstar Q he h4) i' hi' j' hj',
        mmul_congr (M.Rn_qstar Q he h4) (MEq.refl _ _ _) i' hi' j' hj',
        mmul_smul_right, mmul_smul_left, hPsp]
      simp only [msmul, RHom.id, Pf, hso, if_true]
      rw [← gi11_sq]; grind
    · have hok := M.s4_ok _ (M.bnd e he).1 h4
      have hd4 : Γ.dim (Γ.eso e) = 4 := hok.2.1
      simp only [M.tsum_e4 he h4]
      rw [hd4]
      rw [← so4_alg (Γ.dim (Γ.esp e)) (Q e)
        (fun p j => mmul 4 (M.GG (RHom.id GI) a A (Γ.eso e)) (mmul 4 so4V (Q e)) p j +
          mmul (Γ.dim (Γ.esp e)) (mmul 4 so4V (Q e)) (tp (M.Xg (RHom.id GI) a A (Γ.esp e))) p j)]
      · unfold bil
        refine fsum_congr _ fun p hp => fsum_congr _ fun j hj => fsum_congr _ fun p' hp' =>
          fsum_congr _ fun j' hj' => ?_
        have hq : M.qstar Q (M.he e) (M.j4 e p j) = mmul 4 so4V (Q e) p j :=
          M.R4_qstar Q he h4 p hp j hj
        rw [hq, M.hform_e4 he h4 hj hj', M.gact_4 (RHom.id GI) (M.qstar Q) he h4 ha A hp' hj',
          mmul_congr (MEq.refl _ _ _) (M.R4_qstar Q he h4) p' hp' j' hj',
          mmul_congr (M.R4_qstar Q he h4) (MEq.refl _ _ _) p' hp' j' hj', hPsp]
        rfl
      · -- `C W = 2i W'`
        intro r hr t ht
        simp only [msmul]
        have e1 : mmul 4 so4C (fun p j =>
            mmul 4 (M.GG (RHom.id GI) a A (Γ.eso e)) (mmul 4 so4V (Q e)) p j +
            mmul (Γ.dim (Γ.esp e)) (mmul 4 so4V (Q e)) (tp (M.Xg (RHom.id GI) a A (Γ.esp e))) p j)
            r t =
            mmul 4 (mmul 4 so4C (M.GG (RHom.id GI) a A (Γ.eso e))) (mmul 4 so4V (Q e)) r t +
            mmul (Γ.dim (Γ.esp e)) (mmul 4 (mmul 4 so4C so4V) (Q e))
              (tp (M.Xg (RHom.id GI) a A (Γ.esp e))) r t := by
          show mmul 4 so4C (madd (mmul 4 (M.GG (RHom.id GI) a A (Γ.eso e)) (mmul 4 so4V (Q e)))
            (mmul (Γ.dim (Γ.esp e)) (mmul 4 so4V (Q e))
              (tp (M.Xg (RHom.id GI) a A (Γ.esp e))))) r t = _
          rw [mmul_madd_right]; simp only [madd, mmul_assoc]
        rw [e1]
        have hCG := M.CGG (RHom.id GI) (M.bnd e he).1 h4 a hA
        have hm : mmap (RHom.id GI) so4C = so4C := rfl
        rw [hm] at hCG
        have hCVQ : MEq 4 (Γ.dim (Γ.esp e)) (mmul 4 (mmul 4 so4C so4V) (Q e)) (msmul gi2 (Q e)) :=
          fun r hr t ht => by
            rw [mmul_congr so4_CV (MEq.refl 4 _ (Q e)) r hr t ht, mmul_smul_left]
            simp only [msmul]; rw [one_mmul 4 _ (Q e) r hr t ht]
        rw [mmul_congr hCG (MEq.refl 4 _ _) r hr t ht, mmul_assoc,
          ← mmul_assoc 4 4 so4C so4V (Q e),
          mmul_congr (MEq.refl 4 4 (M.Xg (RHom.id GI) a A (Γ.eso e))) hCVQ r hr t ht,
          mmul_congr hCVQ (MEq.refl _ _ _) r hr t ht, mmul_smul_right, mmul_smul_left]
        simp only [msmul]
        grind
  rw [key]
  unfold bil
  rw [edge_alg]
  unfold edgeVal
  rw [M.fro_so_part Q he A, M.fro_sp_part Q he A]

end QModel4

end N2.HU
