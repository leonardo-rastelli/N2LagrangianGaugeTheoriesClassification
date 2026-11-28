import N2Classification.Higgsless.Upper.So4.Cert
import N2Classification.Higgsless.Upper.Adapters

/-!
# `QModel4`: content F-terms, the certificate, the `ExWitness` adapter (`so4_`)
-/

namespace N2.HU
open N2.HW Semisimple

namespace QModel4
variable {Γ : OSQ} {fs : List Factor} {c : List SHyper} (M : QModel4 Γ fs c)

open Classical in
/-- **The content F-terms of `qstar Q` are `2i ×` the node pairings.** -/
theorem mu_qstar (Q : Config GI) {a : Nat} (ha : a < fs.length) {A : Nat}
    (hA : A < ng (fs.getD a .G2)) : mu fs c (M.qstar Q) a A = gi2 * M.NF Q a A := by
  have lhs : mu fs c (M.qstar Q) a A = fsum Γ.ne fun e => gi2 * M.edgeVal Q a A e := by
    unfold mu
    have hterm : ∀ n < c.length,
        (if Modelled fs (c.getD n ⟨[], false⟩) then
          hpair fs (RHom.id GI) (c.getD n ⟨[], false⟩) (M.qstar Q n)
            (gact fs (RHom.id GI) (c.getD n ⟨[], false⟩) a A (M.qstar Q n)) else 0) =
        fsum Γ.ne fun e => if M.he e = n then gi2 * M.edgeVal Q a A e else 0 := by
      intro n _
      by_cases hx : ∃ e < Γ.ne, M.he e = n
      · obtain ⟨e, he, rfl⟩ := hx
        rw [fsum_single he (fun e' he' hne => by
          have : M.he e' ≠ M.he e := fun h => hne (M.he_inj e' he' e he h)
          simp [this])]
        have hm := M.modl e he
        simp only [hy, dH] at hm
        rw [if_pos hm, if_pos rfl]
        exact M.hpair_edge Q he ha hA
      · have hz : M.qstar Q n = fun _ => 0 :=
          funext (M.qstar_off Q fun e he h => hx ⟨e, he, h⟩)
        rw [fsum_eq_zero _ fun e he => by rw [if_neg fun h => hx ⟨e, he, h⟩]]
        split
        · rw [hz]; exact QModel.hpair_zero _ _
        · rfl
    rw [fsum_congr _ hterm, fsum_comm]
    exact fsum_congr _ fun e he => by
      rw [fsum_single (M.he_lt e he) (fun n _ hne => by simp [Ne.symm hne])]
      simp
  rw [lhs, fsum_mul_left]
  congr 1
  unfold NF
  have rhs : (fsum M.nV fun v =>
      (if M.slot v = a then fro (Γ.dim v) (M.Kn v A) (mom Γ Q v) else 0) +
      (if M.s4 v = true ∧ M.slot2 v = a then fro (Γ.dim v) (so4Xc A) (mom Γ Q v) else 0)) =
      fsum M.nV fun v => fsum Γ.ne fun e =>
        ((if Γ.eso e = v then (if M.slot v = a then fro (Γ.dim v) (M.Kn v A)
            (mmul (Γ.dim (Γ.esp e)) (mmul (Γ.dim (Γ.esp e)) (Q e) Jm) (tp (Q e))) else 0) else 0) +
          (if Γ.esp e = v then (if M.slot v = a then fro (Γ.dim v) (M.Kn v A)
            (mmul (Γ.dim (Γ.eso e)) (tp (Q e)) (Q e)) else 0) else 0)) +
        ((if Γ.eso e = v then (if M.s4 v = true ∧ M.slot2 v = a then fro (Γ.dim v) (so4Xc A)
            (mmul (Γ.dim (Γ.esp e)) (mmul (Γ.dim (Γ.esp e)) (Q e) Jm) (tp (Q e))) else 0) else 0) +
          (if Γ.esp e = v then (if M.s4 v = true ∧ M.slot2 v = a then fro (Γ.dim v) (so4Xc A)
            (mmul (Γ.dim (Γ.eso e)) (tp (Q e)) (Q e)) else 0) else 0)) := by
    refine fsum_congr _ fun v _ => ?_
    have part : ∀ (p : Prop) [Decidable p] (K : Mat GI),
        (if p then fro (Γ.dim v) K (mom Γ Q v) else 0) =
        fsum Γ.ne fun e =>
          (if Γ.eso e = v then (if p then fro (Γ.dim v) K
            (mmul (Γ.dim (Γ.esp e)) (mmul (Γ.dim (Γ.esp e)) (Q e) Jm) (tp (Q e))) else 0) else 0) +
          (if Γ.esp e = v then (if p then fro (Γ.dim v) K
            (mmul (Γ.dim (Γ.eso e)) (tp (Q e)) (Q e)) else 0) else 0) := by
      intro p _ K
      unfold mom
      rw [QModel.fro_fsum]
      split
      · refine fsum_congr _ fun e _ => ?_
        have hfa := QModel.fro_add (Γ.dim v) K
          (fun r t => if Γ.eso e = v then
            mmul (Γ.dim (Γ.esp e)) (mmul (Γ.dim (Γ.esp e)) (Q e) Jm) (tp (Q e)) r t else 0)
          (fun r t => if Γ.esp e = v then mmul (Γ.dim (Γ.eso e)) (tp (Q e)) (Q e) r t else 0)
        rw [QModel.fro_ite, QModel.fro_ite] at hfa
        unfold emom
        rw [hfa]
      · exact (fsum_eq_zero _ fun e _ => by split <;> split <;> grind).symm
    rw [part, part, ← fsum_add]
  rw [rhs, fsum_comm]
  refine fsum_congr _ fun e he => ?_
  rw [fsum_add, fsum_add, fsum_add,
    fsum_single (M.bnd e he).1 (fun v _ hne => by simp [Ne.symm hne]),
    fsum_single (M.bnd e he).2 (fun v _ hne => by simp [Ne.symm hne]),
    fsum_single (M.bnd e he).1 (fun v _ hne => by simp [Ne.symm hne]),
    fsum_single (M.bnd e he).2 (fun v _ hne => by simp [Ne.symm hne])]
  simp only [if_true, M.sp_n4 he, Bool.false_eq_true, false_and, if_false]
  unfold edgeVal
  grind

/-! ### The certificate -/

/-- **The bridge with `SO(4)` nodes.** -/
noncomputable def cert (Q : Config GI) (s : Step) (ss : List Step)
    (hin : s.e < Γ.ne ∧ ∀ t ∈ ss, t.e < Γ.ne) (hcl : Closed Γ s ss)
    (hne : wtrace Γ Q s ss ≠ 0) (hflat : M.NodeFlat Q) : HiggsCert fs c where
  P := fun S _ ι x => wtrace Γ (M.Qx ι x) s ss
  deg := ss.length + 1
  q := M.qstar Q
  deg_pos := by omega
  nat := fun S T _ _ ιS ιT φ hφ x => by
    show wtrace Γ (M.Qx ιT (fun n κ => φ.f (x n κ))) s ss = φ.f (wtrace Γ (M.Qx ιS x) s ss)
    rw [M.Qx_map ιS ιT φ hφ x, wtrace_map]
  loc := fun S _ ι x y h => wtrace_cfg_congr Γ (M.Qx_loc ι x y h) s ss hin.1 hin.2 hcl
  inv := fun S _ ι x ε hε a ha A hA => M.inv_walk s ss hin hcl ι x ε hε ha hA
  hom := fun S _ ι x t => by
    show wtrace Γ (M.Qx ι (fun n κ => t * x n κ)) s ss =
      t ^ (ss.length + 1) * wtrace Γ (M.Qx ι x) s ss
    rw [M.Qx_smul ι t x, wtrace_smul]
  supp := M.qstar_supp Q
  flat := fun a ha A hA => by rw [M.mu_qstar Q ha hA, hflat a ha A hA]; grind
  ne := by
    show wtrace Γ (M.Qx (RHom.id GI) (M.qstar Q)) s ss ≠ 0
    rw [wtrace_cfg_congr Γ (M.Qx_qstar Q) s ss hin.1 hin.2 hcl, wtrace_smul]
    exact gi2_pow_mul_ne _ hne

theorem hasWitness (Q : Config GI) (s : Step) (ss : List Step)
    (hin : s.e < Γ.ne ∧ ∀ t ∈ ss, t.e < Γ.ne) (hcl : Closed Γ s ss)
    (hne : wtrace Γ Q s ss ≠ 0) (hflat : M.NodeFlat Q) : HasHiggsWitness fs c :=
  ⟨M.cert Q s ss hin hcl hne hflat⟩

/-! ### `ExWitness` (the `SO(4)` nodes are standard) -/

/-- The trace pairing matrix of an ordinary node. -/
def Pi (v A : Nat) : Mat GI :=
  if Γ.so v then (nodeM fs (M.slot v) (M.w v)).gen A
  else mmul (Γ.dim v) (tp ((nodeM fs (M.slot v) (M.w v)).gen A)) Jm

theorem fro_Kn (Q : Config GI) {v : Nat} (h4 : M.s4 v = false) (A : Nat) :
    fro (Γ.dim v) (M.Kn v A) (mom Γ Q v) = - tr (Γ.dim v) (mmul (Γ.dim v) (M.Pi v A) (mom Γ Q v)) := by
  unfold Kn Pi
  rw [h4]
  cases h : Γ.so v
  · simp only [Bool.false_eq_true, if_false]; exact fro_sp _ _ _
  · simp only [if_true, Bool.false_eq_true, if_false]
    exact fro_so _ _ fun r _ t _ => mom_anti M.wf Q h r t

/-- **`NodeFlat` from standard nodes and trace F-terms of the special nodes.** -/
theorem nodeFlat_of_tr {Q : Config GI} (std : Nat → Bool)
    (h4std : ∀ v < M.nV, M.s4 v = true → std v = true)
    (hstd : ∀ v < M.nV, std v = true → ∀ r < Γ.dim v, ∀ t < Γ.dim v, mom Γ Q v r t = 0)
    (hsp : ∀ a < fs.length, ∀ A < ng (fs.getD a .G2),
      fsum M.nV (fun v => if M.slot v = a ∧ std v = false then
        tr (Γ.dim v) (mmul (Γ.dim v) (M.Pi v A) (mom Γ Q v)) else 0) = 0) :
    M.NodeFlat Q := by
  intro a ha A hA
  have h := hsp a ha A hA
  have hz : ∀ v < M.nV, std v = true → ∀ K : Mat GI, fro (Γ.dim v) K (mom Γ Q v) = 0 :=
    fun v hv hs K => fsum_eq_zero _ fun r hr => fsum_eq_zero _ fun t ht => by
      rw [hstd v hv hs r hr t ht]; grind
  unfold NF
  have : (fsum M.nV fun v =>
      (if M.slot v = a then fro (Γ.dim v) (M.Kn v A) (mom Γ Q v) else 0) +
      (if M.s4 v = true ∧ M.slot2 v = a then fro (Γ.dim v) (so4Xc A) (mom Γ Q v) else 0)) =
      - fsum M.nV (fun v => if M.slot v = a ∧ std v = false then
        tr (Γ.dim v) (mmul (Γ.dim v) (M.Pi v A) (mom Γ Q v)) else 0) := by
    rw [← fsum_neg]
    refine fsum_congr _ fun v hv => ?_
    cases hstdv : std v
    · have h4 : M.s4 v = false := by
        cases h' : M.s4 v
        · rfl
        · rw [h4std v hv h'] at hstdv; exact absurd hstdv (by decide)
      simp only [h4, Bool.false_eq_true, false_and, if_false]
      by_cases hs : M.slot v = a
      · simp only [hs, and_self, if_true]; rw [M.fro_Kn Q h4 A]; grind
      · simp only [hs, false_and, if_false]; grind
    · simp only [hz v hv hstdv]; simp; grind
  rw [this, h]; grind

/-- **`ExWitness` adapter** (`SO(4)` nodes standard). -/
theorem ofExWitness {std : Nat → Bool} {sns : List SNode} (W : ExWitness Γ std sns)
    (h4std : ∀ v < M.nV, M.s4 v = true → std v = true)
    (hfac : ∀ a < fs.length, (∀ v < M.nV, M.slot v = a → std v = true) ∨
      ∃ sn ∈ sns, ng (fs.getD a .G2) ≤ sn.ng ∧ sn.cs.Nodup ∧
        (∀ v, v ∈ sn.cs ↔ (v < M.nV ∧ M.slot v = a ∧ std v = false)) ∧
        ∀ i < sn.cs.length, ∀ A < ng (fs.getD a .G2),
          MEq (Γ.dim (sn.c i)) (Γ.dim (sn.c i)) (sn.gen i A)
            ((nodeM fs (M.slot (sn.c i)) (M.w (sn.c i))).gen A)) :
    HasHiggsWitness fs c := by
  refine M.hasWitness W.Q W.s W.ss W.inΓ W.closed W.ne (M.nodeFlat_of_tr std h4std
    (fun v _ hs r hr t ht => W.flat v hs r hr t ht) ?_)
  intro a ha A hA
  rcases hfac a ha with hall | ⟨sn, hsn, hng, hnd, hiff, hgen⟩
  · exact fsum_eq_zero _ fun v hv => by
      rw [if_neg]
      intro h
      have := hall v hv h.1
      rw [this] at h; exact absurd h.2 (by decide)
  · have hF := W.sflat sn hsn A (by omega)
    have e1 : (fsum M.nV fun v => if M.slot v = a ∧ std v = false then
          tr (Γ.dim v) (mmul (Γ.dim v) (M.Pi v A) (mom Γ W.Q v)) else 0) =
        fsum M.nV (fun v => if v ∈ sn.cs then
          tr (Γ.dim v) (mmul (Γ.dim v) (M.Pi v A) (mom Γ W.Q v)) else 0) :=
      fsum_congr _ fun v hv => by
        by_cases h : M.slot v = a ∧ std v = false
        · rw [if_pos h, if_pos ((hiff v).mpr ⟨hv, h⟩)]
        · rw [if_neg h, if_neg (fun hm => h ((hiff v).mp hm).2)]
    rw [e1, QModel.fsum_mem_list _ sn.cs M.nV hnd (fun x hx => ((hiff x).mp hx).1)]
    rw [← hF]
    unfold SNode.F
    refine fsum_congr _ fun i hi => ?_
    have hg := hgen i hi A hA
    show tr (Γ.dim (sn.c i)) (mmul (Γ.dim (sn.c i)) (M.Pi (sn.c i) A) (mom Γ W.Q (sn.c i))) =
      tr (Γ.dim (sn.c i)) (mmul (Γ.dim (sn.c i)) (sn.pi Γ i A) (mom Γ W.Q (sn.c i)))
    refine tr_congr (mmul_congr ?_ (MEq.refl _ _ _))
    unfold Pi SNode.pi
    cases Γ.so (sn.c i)
    · simp only [Bool.false_eq_true, if_false]
      exact mmul_congr (fun r hr t ht => (hg t ht r hr).symm) (MEq.refl _ _ _)
    · simp only [if_true]; exact MEq.symm hg

end QModel4

end N2.HU
