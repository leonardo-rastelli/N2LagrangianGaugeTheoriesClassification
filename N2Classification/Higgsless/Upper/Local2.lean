import N2Classification.Higgsless.Upper.Local

/-!
# Two local half-hypers in the bridge (`ex_`)

`Upper/Local.lean` switches on one local half-hyper next to the bifundamentals.  Here the step is
made composable (`ladd`: add a local hyper to any configuration that vanishes on it, `mu_ladd`) and
used twice: `LocWitness2 Γ v₁ Λ₁ v₂ Λ₂` is a quiver configuration flat away from two special nodes,
whose moments `−Λ₁`, `−Λ₂` are cancelled by two distinct local half-hypers (`QModel.locCert2`,
`QModel.ofLocWitness2`).  The invariant is still a closed-walk trace of the bifundamentals.
-/

namespace N2.HW

/-- **A certificate with two special nodes `v₁ ≠ v₂`, cancelled by local matter `Λ₁`, `Λ₂`.** -/
structure LocWitness2 (Γ : OSQ) (v1 : Nat) (Λ1 : Mat GI) (v2 : Nat) (Λ2 : Mat GI) where
  Q : Config GI
  s : Step
  ss : List Step
  ne12 : v1 ≠ v2
  flat : ∀ v, v ≠ v1 → v ≠ v2 → ∀ a < Γ.dim v, ∀ b < Γ.dim v, mom Γ Q v a b = 0
  sflat1 : ∀ a < Γ.dim v1, ∀ b < Γ.dim v1, mom Γ Q v1 a b + Λ1 a b = 0
  sflat2 : ∀ a < Γ.dim v2, ∀ b < Γ.dim v2, mom Γ Q v2 a b + Λ2 a b = 0
  inΓ : s.e < Γ.ne ∧ ∀ t ∈ ss, t.e < Γ.ne
  closed : Closed Γ s ss
  ne : wtrace Γ Q s ss ≠ 0

/-- `F`-flatness away from two special nodes, from a bounded check. -/
theorem loc_flat_of_B2 {q : OSQ} {nV v1 v2 : Nat} {Q : Config GI}
    (hb : ∀ e < q.ne, q.eso e < nV ∧ q.esp e < nV)
    (h : ∀ v < nV, v ≠ v1 → v ≠ v2 → ∀ a < q.dim v, ∀ b < q.dim v, mom q Q v a b = 0) :
    ∀ v, v ≠ v1 → v ≠ v2 → ∀ a < q.dim v, ∀ b < q.dim v, mom q Q v a b = 0 := by
  intro v hv1 hv2 a ha b hb'
  by_cases hvn : v < nV
  · exact h v hvn hv1 hv2 a ha b hb'
  · unfold mom
    exact fsum_eq_zero _ (fun e he => by
      have h1 : q.eso e ≠ v := by have := (hb e he).1; omega
      have h2 : q.esp e ≠ v := by have := (hb e he).2; omega
      simp [emom, h1, h2]; grind)

end N2.HW

namespace N2.HU
open N2.HW Semisimple

variable {fs : List Factor} {c : List SHyper}

open Classical in
/-- Add the local hyper `L` to a configuration. -/
noncomputable def ladd {a : Nat} (L : LocHyp fs c a) (q : Cfg GI) : Cfg GI := fun n κ =>
  q n κ + (if n = L.n then L.ql κ else 0)

theorem ladd_n {a : Nat} (L : LocHyp fs c a) (q : Cfg GI) (h0 : q L.n = fun _ => 0) :
    ladd L q L.n = L.ql := by
  funext κ; unfold ladd; rw [h0, if_pos rfl]; grind

theorem ladd_ne {a : Nat} (L : LocHyp fs c a) (q : Cfg GI) {n : Nat} (hn : n ≠ L.n) :
    ladd L q n = q n := by
  funext κ; unfold ladd; rw [if_neg hn]; grind

open Classical in
/-- **The content F-terms after adding a local hyper.** -/
theorem mu_ladd {a : Nat} (L : LocHyp fs c a) (q : Cfg GI) (h0 : q L.n = fun _ => 0)
    {a' : Nat} (ha' : a' < fs.length) (A : Nat) :
    mu fs c (ladd L q) a' A = mu fs c q a' A + if a' = a then locVal L.M L.y A else 0 := by
  unfold mu
  have hterm : ∀ n < c.length,
      (if Modelled fs (c.getD n ⟨[], false⟩) then
        hpair fs (RHom.id GI) (c.getD n ⟨[], false⟩) (ladd L q n)
          (gact fs (RHom.id GI) (c.getD n ⟨[], false⟩) a' A (ladd L q n)) else 0) =
      (if Modelled fs (c.getD n ⟨[], false⟩) then
        hpair fs (RHom.id GI) (c.getD n ⟨[], false⟩) (q n)
          (gact fs (RHom.id GI) (c.getD n ⟨[], false⟩) a' A (q n)) else 0) +
      (if n = L.n then (if a' = a then locVal L.M L.y A else 0) else 0) := by
    intro n _
    by_cases hn : n = L.n
    · subst hn
      rw [ladd_n L q h0, if_pos rfl]
      have hm := L.modl
      simp only [hy, dH] at hm
      rw [if_pos hm, if_pos hm, h0, QModel.hpair_zero]
      have := L.hpair_loc ha' A
      simp only [hy, dH] at this
      rw [this]; grind
    · rw [ladd_ne L q hn, if_neg hn]; grind
  rw [fsum_congr _ hterm, fsum_add]
  congr 1
  rw [fsum_single L.n_lt (fun n _ hn => by rw [if_neg hn]), if_pos rfl]

namespace QModel
variable {Γ : OSQ} (M : QModel Γ fs c)

/-- **The certificate with two local hypers.** -/
noncomputable def locCert2 {a1 a2 : Nat} (Q : Config GI) (s : Step) (ss : List Step)
    (hin : s.e < Γ.ne ∧ ∀ t ∈ ss, t.e < Γ.ne) (hcl : Closed Γ s ss)
    (hne : wtrace Γ Q s ss ≠ 0) (L1 : LocHyp fs c a1) (L2 : LocHyp fs c a2)
    (hn12 : L2.n ≠ L1.n)
    (hdis1 : ∀ e < Γ.ne, M.he e ≠ L1.n) (hdis2 : ∀ e < Γ.ne, M.he e ≠ L2.n)
    (hflat : ∀ a' < fs.length, ∀ A < ng (fs.getD a' .G2),
      fsum M.nV (fun v => if M.slot v = a' then fro (Γ.dim v) (M.Kn v A) (mom Γ Q v) else 0) +
        (if a' = a1 then locVal L1.M L1.y A else 0) +
        (if a' = a2 then locVal L2.M L2.y A else 0) = 0) : HiggsCert fs c where
  P := fun S _ _ x => wtrace Γ (M.Qx x) s ss
  deg := ss.length + 1
  q := ladd L2 (ladd L1 (M.qstar Q))
  deg_pos := by omega
  nat := fun S T _ _ _ _ φ _ x => by
    show wtrace Γ (M.Qx (fun n κ => φ.f (x n κ))) s ss = φ.f (wtrace Γ (M.Qx x) s ss)
    rw [M.Qx_map φ x, wtrace_map]
  loc := fun S _ _ x y h => wtrace_cfg_congr Γ (M.Qx_loc x y h) s ss hin.1 hin.2 hcl
  inv := fun S _ ι x ε hε a ha A hA => M.inv_walk s ss hin hcl ι x ε hε ha hA
  hom := fun S _ _ x t => by
    show wtrace Γ (M.Qx (fun n κ => t * x n κ)) s ss = t ^ (ss.length + 1) * wtrace Γ (M.Qx x) s ss
    rw [M.Qx_smul t x, wtrace_smul]
  supp := by
    intro n κ h
    by_cases hn2 : n = L2.n
    · subst hn2
      have h0 : ladd L1 (M.qstar Q) L2.n = fun _ => 0 := by
        rw [ladd_ne L1 _ hn12]; exact funext (M.qstar_off Q hdis2)
      rw [ladd_n L2 _ h0] at h
      unfold LocHyp.ql at h
      split at h
      · next hv => exact ⟨L2.n_lt, L2.modl, hv⟩
      · exact absurd rfl h
    · rw [ladd_ne L2 _ hn2] at h
      by_cases hn1 : n = L1.n
      · subst hn1
        rw [ladd_n L1 _ (funext (M.qstar_off Q hdis1))] at h
        unfold LocHyp.ql at h
        split at h
        · next hv => exact ⟨L1.n_lt, L1.modl, hv⟩
        · exact absurd rfl h
      · rw [ladd_ne L1 _ hn1] at h
        exact M.qstar_supp Q n κ h
  flat := fun a' ha' A hA => by
    have h0 : ladd L1 (M.qstar Q) L2.n = fun _ => 0 := by
      rw [ladd_ne L1 _ hn12]; exact funext (M.qstar_off Q hdis2)
    rw [mu_ladd L2 _ h0 ha' A, mu_ladd L1 _ (funext (M.qstar_off Q hdis1)) ha' A,
      M.mu_qstar Q ha' A]
    exact hflat a' ha' A hA
  ne := by
    show wtrace Γ (M.Qx (ladd L2 (ladd L1 (M.qstar Q)))) s ss ≠ 0
    have hQ : CfgEq Γ (M.Qx (ladd L2 (ladd L1 (M.qstar Q)))) Q := by
      intro e he i hi j hj
      simp only [Qx, if_pos he]
      rw [ladd_ne L2 _ (hdis2 e he), ladd_ne L1 _ (hdis1 e he)]
      exact M.qstar_edge Q he hi hj
    rw [wtrace_cfg_congr Γ hQ s ss hin.1 hin.2 hcl]; exact hne

/-- **A `LocWitness2` whose special nodes carry the F-terms of two local hypers.** -/
theorem ofLocWitness2 {v1 v2 : Nat} {Λ1 Λ2 : Mat GI} (W : LocWitness2 Γ v1 Λ1 v2 Λ2)
    {a1 a2 : Nat} (L1 : LocHyp fs c a1) (L2 : LocHyp fs c a2) (hn12 : L2.n ≠ L1.n)
    (hdis1 : ∀ e < Γ.ne, M.he e ≠ L1.n) (hdis2 : ∀ e < Γ.ne, M.he e ≠ L2.n)
    (hv1 : v1 < M.nV) (hv2 : v2 < M.nV) (hs1 : M.slot v1 = a1) (hs2 : M.slot v2 = a2)
    (K1 K2 : Nat → Mat GI)
    (hK1 : ∀ A < ng (fs.getD a1 .G2), MEq (Γ.dim v1) (Γ.dim v1) (M.Kn v1 A) (K1 A))
    (hK2 : ∀ A < ng (fs.getD a2 .G2), MEq (Γ.dim v2) (Γ.dim v2) (M.Kn v2 A) (K2 A))
    (hm1 : ∀ A < ng (fs.getD a1 .G2), fro (Γ.dim v1) (K1 A) Λ1 = locVal L1.M L1.y A)
    (hm2 : ∀ A < ng (fs.getD a2 .G2), fro (Γ.dim v2) (K2 A) Λ2 = locVal L2.M L2.y A) :
    HasHiggsWitness fs c := by
  refine ⟨M.locCert2 W.Q W.s W.ss W.inΓ W.closed W.ne L1 L2 hn12 hdis1 hdis2
    fun a' ha' A hA => ?_⟩
  -- split the node sum into the parts at `v1` and away from it
  let f : Nat → GI := fun v =>
    if M.slot v = a' then fro (Γ.dim v) (M.Kn v A) (mom Γ W.Q v) else 0
  have hsplit : fsum M.nV f =
      fsum M.nV (fun v => (if v = v1 then f v else 0) + (if v = v1 then 0 else f v)) :=
    fsum_congr _ fun v _ => by by_cases h : v = v1 <;> simp [h] <;> grind
  have hz : ∀ v, v ≠ v1 → v ≠ v2 → f v = 0 := by
    intro v h1 h2
    show (if M.slot v = a' then fro (Γ.dim v) (M.Kn v A) (mom Γ W.Q v) else 0) = 0
    split
    · exact fsum_eq_zero _ fun r hr => fsum_eq_zero _ fun t ht => by
        rw [W.flat v h1 h2 r hr t ht]; grind
    · rfl
  have e1 : fsum M.nV (fun v => if v = v1 then f v else 0) = f v1 := by
    rw [fsum_single hv1 (fun v _ hv => by rw [if_neg hv]), if_pos rfl]
  have e2 : fsum M.nV (fun v => if v = v1 then 0 else f v) = f v2 := by
    rw [fsum_single hv2 (fun v _ hv => by
      by_cases h : v = v1
      · rw [if_pos h]
      · rw [if_neg h]; exact hz v h hv), if_neg (Ne.symm W.ne12)]
  show fsum M.nV f + _ + _ = 0
  rw [hsplit, fsum_add, e1, e2]
  have hmom1 : MEq (Γ.dim v1) (Γ.dim v1) (mom Γ W.Q v1) (fun r t => - Λ1 r t) := by
    intro r hr t ht; have := W.sflat1 r hr t ht; grind
  have hmom2 : MEq (Γ.dim v2) (Γ.dim v2) (mom Γ W.Q v2) (fun r t => - Λ2 r t) := by
    intro r hr t ht; have := W.sflat2 r hr t ht; grind
  have t1 : f v1 + (if a' = a1 then locVal L1.M L1.y A else 0) = 0 := by
    show (if M.slot v1 = a' then _ else 0) + _ = 0
    by_cases h : a' = a1
    · subst h
      rw [if_pos hs1, if_pos rfl, fro_congr (hK1 A hA) hmom1, fro_neg, hm1 A hA]; grind
    · rw [if_neg (by rw [hs1]; exact Ne.symm h), if_neg h]; grind
  have t2 : f v2 + (if a' = a2 then locVal L2.M L2.y A else 0) = 0 := by
    show (if M.slot v2 = a' then _ else 0) + _ = 0
    by_cases h : a' = a2
    · subst h
      rw [if_pos hs2, if_pos rfl, fro_congr (hK2 A hA) hmom2, fro_neg, hm2 A hA]; grind
    · rw [if_neg (by rw [hs2]; exact Ne.symm h), if_neg h]; grind
  grind

end QModel

end N2.HU
