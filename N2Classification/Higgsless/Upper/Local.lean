import N2Classification.Higgsless.Upper.BridgeCert
import N2Classification.Higgsless.Witness.Local

/-!
# Local half-hypers in the bridge (`ex_`, branch `ub-exotic`)

The bridge (`Upper/BridgeCert.lean`) puts a quiver configuration on the bifundamental hypers of a
content.  Here one more hyper is switched on: a **local** half-hyper `L.n` (charged at the single
factor `a`, modelled by `L.M`) with value `L.y` (`LocHyp`).  Its F-term contribution at `a` is
`locVal L.M L.y A = Ω(y, ρ(T_A) y)` (`hpair_loc`), and the content F-terms of the combined
configuration `qloc` are the node pairings plus `locVal` (`mu_qloc`).  The invariant is still a
closed-walk trace of the bifundamentals (it does not read the local hyper).

* `QModel.locCert`: walk trace `≠ 0` + node pairings cancelled by `locVal` ⇒ `HiggsCert`;
* `QModel.ofLocWitness`: from a `LocWitness Γ vs Λ` (`Witness/Local.lean`) whose `Λ` matches
  the local F-term at the factor of `vs` (`fro (Kn vs A) Λ = locVal`).
-/

namespace N2.HU
open N2.HW Semisimple

/-- **Local F-term** `Ω(y, ρ(T_A) y)` of the model `M`. -/
def locVal (M : IrrepModel) (y : Nat → GI) (A : Nat) : GI :=
  fsum M.d fun r => fsum M.d fun t => y r * M.form r t * fsum M.d fun s => M.gen A t s * y s

/-- `locVal` for `y` supported below `k`. -/
theorem locVal_supp (M : IrrepModel) (y : Nat → GI) (A : Nat) {k : Nat} (hk : k ≤ M.d)
    (hy : ∀ r, k ≤ r → y r = 0) :
    locVal M y A = fsum k fun r => fsum M.d fun t => y r * M.form r t *
      fsum k fun s => M.gen A t s * y s := by
  unfold locVal
  rw [fsum_extend hk (fun r h1 _ => fsum_eq_zero _ fun t _ => by rw [hy r h1]; grind)]
  refine fsum_congr _ fun r _ => fsum_congr _ fun t _ => ?_
  rw [fsum_extend hk (fun s h1 _ => by rw [hy s h1]; grind)]

/-- **A local half-hyper** `n` of `c` at the factor `a`, modelled by `M`, with value `y`. -/
structure LocHyp (fs : List Factor) (c : List SHyper) (a : Nat) where
  n : Nat
  M : IrrepModel
  y : Nat → GI
  a_lt : a < fs.length
  n_lt : n < c.length
  modl : Modelled fs (hy c n)
  triv : ∀ b < fs.length, b ≠ a → TrivAt (gaugeOf fs) (hy c n) b
  mdl_eq : mdl fs (hy c n) a = M

namespace LocHyp
variable {fs : List Factor} {c : List SHyper} {a : Nat} (L : LocHyp fs c a)

include L in
theorem a_ne : a ≠ fs.length := Nat.ne_of_lt L.a_lt

theorem hd_other {b : Nat} (hb : b < fs.length) (hba : b ≠ a) : hd fs (hy c L.n) b = 1 := by
  unfold hd; rw [QModel.mdl_triv (L.triv b hb hba)]; rfl

theorem hd_a : hd fs (hy c L.n) a = L.M.d := by unfold hd; rw [L.mdl_eq]

theorem tsum_loc {S : Type} [Lean.Grind.CommRing S] (f : (Nat → Nat) → S) :
    tsum fs.length (hd fs (hy c L.n)) f = fsum L.M.d fun i => f (upd zidx a i) := by
  rw [tsum_two _ L.a_ne _ f (fun b hb h1 _ => L.hd_other hb h1)]
  have e1 : bd (hd fs (hy c L.n)) a fs.length = L.M.d := by
    unfold bd; rw [if_pos L.a_lt, L.hd_a]
  have e2 : bd (hd fs (hy c L.n)) fs.length fs.length = 1 := by
    unfold bd; rw [if_neg (Nat.lt_irrefl _)]
  rw [e1, e2]
  refine fsum_congr _ fun i _ => ?_
  rw [fsum_one]
  congr 1
  funext b; unfold k2 upd zidx
  by_cases hb : b = fs.length
  · subst hb; simp [Ne.symm L.a_ne]
  · simp [hb]

theorem valid (i : Nat) (hi : i < L.M.d) : ValidIdx fs (hy c L.n) (upd zidx a i) := by
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · by_cases hba : b = a
    · subst hba; rw [upd_same, L.hd_a]; exact hi
    · rw [upd_ne _ _ hba, L.hd_other hb hba]; simp [zidx]
  · rw [upd_ne _ _ (by have := L.a_lt; omega)]; rfl

theorem hform_loc (i j : Nat) :
    hform fs (hy c L.n) (upd zidx a i) (upd zidx a j) = L.M.form i j := by
  unfold hform
  rw [gprod_two _ L.a_ne _ (fun b hb h1 _ => by
    rw [upd_ne _ _ h1, upd_ne _ _ h1, QModel.mdl_triv (L.triv b hb h1)]; rfl)]
  rw [if_pos L.a_lt, if_neg (Nat.lt_irrefl _), upd_same, upd_same, L.mdl_eq]
  grind

open Classical in
/-- The content configuration of the local hyper. -/
noncomputable def ql (κ : Nat → Nat) : GI := if ValidIdx fs (hy c L.n) κ then L.y (κ a) else 0

theorem ql_at (i : Nat) (hi : i < L.M.d) : L.ql (upd zidx a i) = L.y i := by
  unfold ql; rw [if_pos (L.valid i hi), upd_same]

theorem gact_same (A i : Nat) :
    gact fs (RHom.id GI) (hy c L.n) a A L.ql (upd zidx a i) =
      fsum L.M.d fun s => L.M.gen A i s * L.y s := by
  unfold gact
  rw [L.hd_a]
  refine fsum_congr _ fun s hs => ?_
  rw [upd_upd_same, L.ql_at s hs, upd_same, L.mdl_eq]; rfl

theorem gact_other {a' : Nat} (ha' : a' < fs.length) (hne : a' ≠ a) (A : Nat) :
    gact fs (RHom.id GI) (hy c L.n) a' A L.ql = fun _ => 0 := by
  funext κ
  unfold gact
  rw [L.hd_other ha' hne, fsum_one, QModel.mdl_triv (L.triv a' ha' hne)]
  simp [trivM, RHom.id]
  grind

/-- **The F-term of the local hyper.** -/
theorem hpair_loc {a' : Nat} (ha' : a' < fs.length) (A : Nat) :
    hpair fs (RHom.id GI) (hy c L.n) L.ql (gact fs (RHom.id GI) (hy c L.n) a' A L.ql) =
      if a' = a then locVal L.M L.y A else 0 := by
  unfold hpair
  rw [L.tsum_loc]
  by_cases h : a' = a
  · subst h
    rw [if_pos rfl]
    unfold locVal
    refine fsum_congr _ fun r hr => ?_
    rw [L.tsum_loc]
    refine fsum_congr _ fun t ht => ?_
    rw [L.ql_at r hr, L.hform_loc, L.gact_same A t]; rfl
  · rw [if_neg h, L.gact_other ha' h A]
    exact fsum_eq_zero _ fun r _ => by
      rw [L.tsum_loc]; exact fsum_eq_zero _ fun t _ => by grind

end LocHyp

namespace QModel
variable {Γ : OSQ} {fs : List Factor} {c : List SHyper} (M : QModel Γ fs c)

open Classical in
/-- `qstar Q` plus the local hyper. -/
noncomputable def qloc {a : Nat} (Q : Config GI) (L : LocHyp fs c a) : Cfg GI := fun n κ =>
  M.qstar Q n κ + (if n = L.n then L.ql κ else 0)

theorem qloc_n {a : Nat} (Q : Config GI) (L : LocHyp fs c a) (hdis : ∀ e < Γ.ne, M.he e ≠ L.n) :
    M.qloc Q L L.n = L.ql := by
  funext κ; unfold qloc; rw [M.qstar_off Q hdis, if_pos rfl]; grind

theorem qloc_ne {a : Nat} (Q : Config GI) (L : LocHyp fs c a) {n : Nat} (hn : n ≠ L.n) :
    M.qloc Q L n = M.qstar Q n := by
  funext κ; unfold qloc; rw [if_neg hn]; grind

open Classical in
/-- **The content F-terms with the local hyper.** -/
theorem mu_qloc {a : Nat} (Q : Config GI) (L : LocHyp fs c a) (hdis : ∀ e < Γ.ne, M.he e ≠ L.n)
    {a' : Nat} (ha' : a' < fs.length) (A : Nat) :
    mu fs c (M.qloc Q L) a' A = mu fs c (M.qstar Q) a' A + if a' = a then locVal L.M L.y A else 0 := by
  unfold mu
  have hterm : ∀ n < c.length,
      (if Modelled fs (c.getD n ⟨[], false⟩) then
        hpair fs (RHom.id GI) (c.getD n ⟨[], false⟩) (M.qloc Q L n)
          (gact fs (RHom.id GI) (c.getD n ⟨[], false⟩) a' A (M.qloc Q L n)) else 0) =
      (if Modelled fs (c.getD n ⟨[], false⟩) then
        hpair fs (RHom.id GI) (c.getD n ⟨[], false⟩) (M.qstar Q n)
          (gact fs (RHom.id GI) (c.getD n ⟨[], false⟩) a' A (M.qstar Q n)) else 0) +
      (if n = L.n then (if a' = a then locVal L.M L.y A else 0) else 0) := by
    intro n _
    by_cases hn : n = L.n
    · subst hn
      rw [M.qloc_n Q L hdis, if_pos rfl]
      have hz : M.qstar Q L.n = fun _ => 0 := funext (M.qstar_off Q hdis)
      have hm := L.modl
      simp only [hy, dH] at hm
      rw [if_pos hm, if_pos hm, hz, hpair_zero]
      have := L.hpair_loc ha' A
      simp only [hy, dH] at this
      rw [this]; grind
    · rw [M.qloc_ne Q L hn, if_neg hn]; grind
  rw [fsum_congr _ hterm, fsum_add]
  congr 1
  rw [fsum_single L.n_lt (fun n _ hn => by rw [if_neg hn]), if_pos rfl]

/-- The bifundamental part of `qloc` is `Q`. -/
theorem Qx_qloc {a : Nat} (Q : Config GI) (L : LocHyp fs c a) (hdis : ∀ e < Γ.ne, M.he e ≠ L.n) :
    CfgEq Γ (M.Qx (M.qloc Q L)) Q := by
  intro e he i hi j hj
  simp only [Qx, if_pos he]
  rw [M.qloc_ne Q L (hdis e he)]
  exact M.qstar_edge Q he hi hj

/-- **The certificate with one local hyper.** -/
noncomputable def locCert {a : Nat} (Q : Config GI) (s : Step) (ss : List Step)
    (hin : s.e < Γ.ne ∧ ∀ t ∈ ss, t.e < Γ.ne) (hcl : Closed Γ s ss)
    (hne : wtrace Γ Q s ss ≠ 0) (L : LocHyp fs c a) (hdis : ∀ e < Γ.ne, M.he e ≠ L.n)
    (hflat : ∀ a' < fs.length, ∀ A < ng (fs.getD a' .G2),
      fsum M.nV (fun v => if M.slot v = a' then fro (Γ.dim v) (M.Kn v A) (mom Γ Q v) else 0) +
        (if a' = a then locVal L.M L.y A else 0) = 0) : HiggsCert fs c where
  P := fun S _ _ x => wtrace Γ (M.Qx x) s ss
  deg := ss.length + 1
  q := M.qloc Q L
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
    by_cases hn : n = L.n
    · subst hn
      rw [M.qloc_n Q L hdis] at h
      unfold LocHyp.ql at h
      split at h
      · next hv => exact ⟨L.n_lt, L.modl, hv⟩
      · exact absurd rfl h
    · rw [M.qloc_ne Q L hn] at h
      exact M.qstar_supp Q n κ h
  flat := fun a' ha' A hA => by
    rw [M.mu_qloc Q L hdis ha' A, M.mu_qstar Q ha' A]; exact hflat a' ha' A hA
  ne := by
    show wtrace Γ (M.Qx (M.qloc Q L)) s ss ≠ 0
    rw [wtrace_cfg_congr Γ (M.Qx_qloc Q L hdis) s ss hin.1 hin.2 hcl]; exact hne

theorem fro_congr {d : Nat} {K K' M' M'' : Mat GI} (hK : MEq d d K K') (hM : MEq d d M' M'') :
    fro d K M' = fro d K' M'' :=
  fsum_congr _ fun r hr => fsum_congr _ fun t ht => by rw [hK r hr t ht, hM r hr t ht]

theorem fro_neg (d : Nat) (K Λ : Mat GI) : fro d K (fun r t => - Λ r t) = - fro d K Λ := by
  unfold fro; rw [← fsum_neg]
  exact fsum_congr _ fun r _ => by rw [← fsum_neg]; exact fsum_congr _ fun t _ => by grind

/-- **A `LocWitness` whose special node carries the local hyper's F-term.** -/
theorem ofLocWitness {vs : Nat} {Λ : Mat GI} (W : LocWitness Γ vs Λ) {a : Nat}
    (L : LocHyp fs c a) (hdis : ∀ e < Γ.ne, M.he e ≠ L.n) (hvs : vs < M.nV) (hslot : M.slot vs = a)
    (K : Nat → Mat GI) (hK : ∀ A < ng (fs.getD a .G2), MEq (Γ.dim vs) (Γ.dim vs) (M.Kn vs A) (K A))
    (hm : ∀ A < ng (fs.getD a .G2), fro (Γ.dim vs) (K A) Λ = locVal L.M L.y A) :
    HasHiggsWitness fs c := by
  refine ⟨M.locCert W.Q W.s W.ss W.inΓ W.closed W.ne L hdis fun a' ha' A hA => ?_⟩
  have hz : ∀ v < M.nV, v ≠ vs →
      (if M.slot v = a' then fro (Γ.dim v) (M.Kn v A) (mom Γ W.Q v) else 0) = 0 := by
    intro v _ hv
    split
    · exact fsum_eq_zero _ fun r hr => fsum_eq_zero _ fun t ht => by
        rw [W.flat v hv r hr t ht]; grind
    · rfl
  rw [fsum_single hvs hz]
  by_cases h : a' = a
  · subst h
    rw [if_pos hslot, if_pos rfl]
    have hmom : MEq (Γ.dim vs) (Γ.dim vs) (mom Γ W.Q vs) (fun r t => - Λ r t) := by
      intro r hr t ht; have := W.sflat r hr t ht; grind
    rw [fro_congr (hK A hA) hmom, fro_neg, hm A hA]; grind
  · rw [if_neg (by rw [hslot]; exact Ne.symm h), if_neg h]; grind

end QModel

end N2.HU
