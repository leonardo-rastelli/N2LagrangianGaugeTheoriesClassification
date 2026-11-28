import N2Classification.Higgsless.Upper.Bridge

/-!
# The bridge theorem: `QModel` + closed walk + F-flat point ⇒ `HiggsCert`

See `Upper/Bridge.lean` for the statement in words. Main results:
* `QModel.mu_qstar`: the content F-terms of `qstar Q` (the configuration putting `Q e` on the
  hyper `he e`) are the node pairings of `NodeFlat`;
* `QModel.cert`: the certificate; `QModel.hasWitness`, `QModel.ofWitness` (ordinary
  `Witness`: `NodeFlat` from `FFlat`).
-/

namespace N2.HU
open N2.HW Semisimple

namespace QModel
variable {Γ : OSQ} {fs : List Factor} {c : List SHyper} (M : QModel Γ fs c)

/-- The quiver configuration read from a content configuration. -/
def Qx {S : Type} [Lean.Grind.CommRing S] (x : Cfg S) : Config S := fun e i j =>
  if e < Γ.ne then x (M.he e) (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j) else 0

/-- The action of `T_{a,A}` at node `v`. -/
def Xg {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) (a A v : Nat) : Mat S := fun r t =>
  if v < M.nV ∧ M.slot v = a then ι.f ((nodeM fs (M.slot v) (M.w v)).gen A r t) else 0

theorem k2_fst {s1 s2 : Nat} (h : s1 ≠ s2) (i j : Nat) : k2 s1 s2 i j s1 = i := by
  simp [k2, upd, h]
theorem k2_snd (s1 s2 i j : Nat) : k2 s1 s2 i j s2 = j := by simp [k2, upd]
theorem k2_other {s1 s2 b : Nat} (h1 : b ≠ s1) (h2 : b ≠ s2) (i j : Nat) : k2 s1 s2 i j b = 0 := by
  simp [k2, upd, h1, h2, zidx]
theorem upd_k2_fst {s1 s2 : Nat} (h : s1 ≠ s2) (i j l : Nat) :
    upd (k2 s1 s2 i j) s1 l = k2 s1 s2 l j := by
  unfold k2; rw [upd_upd_comm _ (Ne.symm h), upd_upd_same, upd_upd_comm _ h]
theorem upd_k2_snd (s1 s2 i j m : Nat) : upd (k2 s1 s2 i j) s2 m = k2 s1 s2 i m := by
  unfold k2; rw [upd_upd_same]

theorem hd_so {e : Nat} (he : e < Γ.ne) :
    hd fs (hy c (M.he e)) (M.slot (Γ.eso e)) = Γ.dim (Γ.eso e) := by
  unfold hd; rw [M.mdl_so he, M.ndim _ (M.bnd e he).1]
theorem hd_sp {e : Nat} (he : e < Γ.ne) :
    hd fs (hy c (M.he e)) (M.slot (Γ.esp e)) = Γ.dim (Γ.esp e) := by
  unfold hd; rw [M.mdl_sp he, M.ndim _ (M.bnd e he).2]

theorem sp_real {e : Nat} (he : e < Γ.ne) : M.slot (Γ.esp e) < fs.length := by
  have h1 := M.slot_le _ (M.bnd e he).2
  by_cases h : M.slot (Γ.esp e) < fs.length
  · exact h
  exfalso
  have hd2 := M.virt _ (M.bnd e he).2 (by omega)
  have := M.wf.usp_even _ (M.wf.edge_types e he).2
  omega

/-- The two-slot multi-indices in range are valid. -/
theorem valid_k2 {e : Nat} (he : e < Γ.ne) {i j : Nat} (hi : i < Γ.dim (Γ.eso e))
    (hj : j < Γ.dim (Γ.esp e)) :
    ValidIdx fs (hy c (M.he e)) (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j) := by
  have h12 := M.ends e he
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · by_cases h1 : b = M.slot (Γ.eso e)
    · subst h1; rw [k2_fst h12, M.hd_so he]; exact hi
    · by_cases h2 : b = M.slot (Γ.esp e)
      · subst h2; rw [k2_snd, M.hd_sp he]; exact hj
      · rw [k2_other h1 h2, M.hd_other he hb h1 h2]; omega
  · have := M.sp_real he
    have h2 : b ≠ M.slot (Γ.esp e) := by omega
    by_cases h1 : b = M.slot (Γ.eso e)
    · subst h1; rw [k2_fst h12]
      have := M.virt _ (M.bnd e he).1 (by have := M.slot_le _ (M.bnd e he).1; omega)
      omega
    · exact k2_other h1 h2 i j

/-- **The action of `T_{a,A}` on the hyper of edge `e`** is `Q ↦ X Q + Q Yᵀ`. -/
theorem gact_edge {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) (x : Cfg S) {e : Nat}
    (he : e < Γ.ne) {a : Nat} (ha : a < fs.length) (A : Nat) {i j : Nat}
    (hi : i < Γ.dim (Γ.eso e)) (hj : j < Γ.dim (Γ.esp e)) :
    gact fs ι (hy c (M.he e)) a A (x (M.he e)) (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j) =
      mmul (Γ.dim (Γ.eso e)) (M.Xg ι a A (Γ.eso e)) (M.Qx x e) i j +
      mmul (Γ.dim (Γ.esp e)) (M.Qx x e) (tp (M.Xg ι a A (Γ.esp e))) i j := by
  have h12 := M.ends e he
  have hv1 := (M.bnd e he).1
  have hv2 := (M.bnd e he).2
  unfold gact
  by_cases h1 : M.slot (Γ.eso e) = a
  · subst h1
    rw [M.hd_so he, M.mdl_so he]
    have z : mmul (Γ.dim (Γ.esp e)) (M.Qx x e) (tp (M.Xg ι (M.slot (Γ.eso e)) A (Γ.esp e))) i j
        = 0 := by
      unfold mmul; exact fsum_eq_zero _ fun m _ => by
        simp [tp, Xg, Ne.symm h12]; grind
    rw [z]
    unfold mmul
    have this : (fsum (Γ.dim (Γ.eso e)) fun l => M.Xg ι (M.slot (Γ.eso e)) A (Γ.eso e) i l *
        M.Qx x e l j) = fsum (Γ.dim (Γ.eso e)) fun l =>
          ι.f ((nodeM fs (M.slot (Γ.eso e)) (M.w (Γ.eso e))).gen A i l) *
            x (M.he e) (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) l j) :=
      fsum_congr _ fun l _ => by simp [Xg, Qx, hv1, he]
    rw [this, k2_fst h12]
    have e2 : (fsum (Γ.dim (Γ.eso e)) fun l =>
          ι.f ((nodeM fs (M.slot (Γ.eso e)) (M.w (Γ.eso e))).gen A i l) *
            x (M.he e) (upd (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j) (M.slot (Γ.eso e)) l))
        = fsum (Γ.dim (Γ.eso e)) fun l =>
          ι.f ((nodeM fs (M.slot (Γ.eso e)) (M.w (Γ.eso e))).gen A i l) *
            x (M.he e) (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) l j) :=
      fsum_congr _ fun l _ => by rw [upd_k2_fst h12]
    rw [e2]; grind
  · by_cases h2 : M.slot (Γ.esp e) = a
    · subst h2
      rw [M.hd_sp he, M.mdl_sp he]
      have z : mmul (Γ.dim (Γ.eso e)) (M.Xg ι (M.slot (Γ.esp e)) A (Γ.eso e)) (M.Qx x e) i j
          = 0 := by
        unfold mmul; exact fsum_eq_zero _ fun m _ => by simp [Xg, h12]; grind
      rw [z, k2_snd]
      unfold mmul
      have e2 : (fsum (Γ.dim (Γ.esp e)) fun m =>
            ι.f ((nodeM fs (M.slot (Γ.esp e)) (M.w (Γ.esp e))).gen A j m) *
              x (M.he e) (upd (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j) (M.slot (Γ.esp e)) m))
          = fsum (Γ.dim (Γ.esp e)) fun m => M.Qx x e i m *
              tp (M.Xg ι (M.slot (Γ.esp e)) A (Γ.esp e)) m j :=
        fsum_congr _ fun m _ => by
          rw [upd_k2_snd]; simp [Xg, Qx, tp, hv2, he]; grind
      rw [e2]; grind
    · have hd1 := M.hd_other he ha (Ne.symm h1) (Ne.symm h2)
      have hm := mdl_triv (M.triv e he a ha (Ne.symm h1) (Ne.symm h2))
      rw [hd1, hm]
      have z1 : mmul (Γ.dim (Γ.eso e)) (M.Xg ι a A (Γ.eso e)) (M.Qx x e) i j = 0 := by
        unfold mmul; exact fsum_eq_zero _ fun m _ => by simp [Xg, h1]; grind
      have z2 : mmul (Γ.dim (Γ.esp e)) (M.Qx x e) (tp (M.Xg ι a A (Γ.esp e))) i j = 0 := by
        unfold mmul; exact fsum_eq_zero _ fun m _ => by simp [Xg, tp, h2]; grind
      rw [z1, z2, fsum_one]
      show ι.f 0 * _ = 0 + 0
      rw [ι.map_zero]; grind

/-! ### Invariance, naturality, homogeneity, locality of the walk invariant -/

theorem mmap_madd {S T : Type} [Lean.Grind.CommRing S] [Lean.Grind.CommRing T] (φ : RHom S T)
    (A B : Mat S) : mmap φ (madd A B) = madd (mmap φ A) (mmap φ B) := by
  funext i j; exact φ.map_add _ _

theorem Xg_pres {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) {a : Nat} (ha : a < fs.length)
    {A : Nat} (hA : A < ng (fs.getD a .G2)) (v : Nat) :
    MEq (Γ.dim v) (Γ.dim v)
      (madd (mmul (Γ.dim v) (tp (M.Xg ι a A v)) (Pf Γ v)) (mmul (Γ.dim v) (Pf Γ v) (M.Xg ι a A v)))
      (fun _ _ => 0) := by
  by_cases hv : v < M.nV ∧ M.slot v = a
  · have hX : M.Xg ι a A v = mmap ι ((nodeM fs (M.slot v) (M.w v)).gen A) := by
      funext r t; simp [Xg, hv, mmap]
    rw [hX]
    have e : madd (mmul (Γ.dim v) (tp (mmap ι ((nodeM fs (M.slot v) (M.w v)).gen A))) (Pf Γ v))
        (mmul (Γ.dim v) (Pf Γ v) (mmap ι ((nodeM fs (M.slot v) (M.w v)).gen A))) =
        mmap ι (madd (mmul (Γ.dim v) (tp ((nodeM fs (M.slot v) (M.w v)).gen A)) (Pf Γ v))
          (mmul (Γ.dim v) (Pf Γ v) ((nodeM fs (M.slot v) (M.w v)).gen A))) := by
      rw [mmap_madd, mmap_mmul, mmap_mmul, mmap_Pf]; rfl
    rw [e]
    intro r hr t ht
    have h0 := M.npres v hv.1 (by rw [hv.2]; exact ha) A (by rw [hv.2]; exact hA) r hr t ht
    simp only [mmap]; rw [h0]; exact ι.map_zero
  · have hX : M.Xg ι a A v = fun _ _ => 0 := by funext r t; simp [Xg, hv]
    rw [hX]
    intro r _ t _
    simp only [madd]
    rw [show tp (fun (_ _ : Nat) => (0 : S)) = fun _ _ => 0 from rfl,
      mmul_zero_left, mmul_zero_right]
    grind

theorem inv_walk (s : Step) (ss : List Step) (hin : s.e < Γ.ne ∧ ∀ t ∈ ss, t.e < Γ.ne)
    (hcl : Closed Γ s ss) {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) (x : Cfg S) (ε : S)
    (hε : ε * ε = 0) {a : Nat} (ha : a < fs.length) {A : Nat} (hA : A < ng (fs.getD a .G2)) :
    wtrace Γ (M.Qx (fun n κ => x n κ + ε * gact fs ι (hy c n) a A (x n) κ)) s ss =
      wtrace Γ (M.Qx x) s ss := by
  let G : Nat → Mat S := fun v => madd one (msmul ε (M.Xg ι a A v))
  have hcfg : CfgEq Γ (M.Qx (fun n κ => x n κ + ε * gact fs ι (hy c n) a A (x n) κ))
      (act Γ G (M.Qx x)) := by
    intro e he i hi j hj
    show (if e < Γ.ne then _ else _) = _
    rw [if_pos he]
    dsimp only
    rw [M.gact_edge ι x he ha A hi hj]
    unfold act
    rw [act_eps (M.Qx x e) _ _ hε hi hj]
    simp [Qx, he]
  have hpres : Preserves Γ G := fun v => pres_eps (Pf Γ v) _ hε (M.Xg_pres ι ha hA v)
  rw [wtrace_cfg_congr Γ hcfg s ss hin.1 hin.2 hcl, wtrace_gauge Γ G hpres _ s ss hcl]

theorem Qx_map {S T : Type} [Lean.Grind.CommRing S] [Lean.Grind.CommRing T] (φ : RHom S T)
    (x : Cfg S) : M.Qx (fun n κ => φ.f (x n κ)) = fun e => mmap φ (M.Qx x e) := by
  funext e i j; simp only [Qx, mmap]; split
  · rfl
  · exact φ.map_zero.symm

theorem Qx_smul {S : Type} [Lean.Grind.CommRing S] (t : S) (x : Cfg S) :
    M.Qx (fun n κ => t * x n κ) = fun e => msmul t (M.Qx x e) := by
  funext e i j; simp only [Qx, msmul]; split
  · rfl
  · grind

theorem Qx_loc {S : Type} [Lean.Grind.CommRing S] (x y : Cfg S)
    (h : ∀ n < c.length, Modelled fs (hy c n) → ∀ κ, ValidIdx fs (hy c n) κ → x n κ = y n κ) :
    CfgEq Γ (M.Qx x) (M.Qx y) := by
  intro e he i hi j hj
  simp only [Qx, if_pos he]
  exact h _ (M.he_lt e he) (M.modl e he) _ (M.valid_k2 he hi hj)

/-! ### The F-flat point -/

open Classical in
/-- `Q e` on the hyper `he e`, zero elsewhere. -/
noncomputable def qstar (Q : Config GI) : Cfg GI := fun n κ =>
  fsum Γ.ne fun e => if M.he e = n ∧ ValidIdx fs (hy c n) κ then
    Q e (κ (M.slot (Γ.eso e))) (κ (M.slot (Γ.esp e))) else 0

theorem qstar_edge (Q : Config GI) {e : Nat} (he : e < Γ.ne) {i j : Nat}
    (hi : i < Γ.dim (Γ.eso e)) (hj : j < Γ.dim (Γ.esp e)) :
    M.qstar Q (M.he e) (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j) = Q e i j := by
  unfold qstar
  rw [fsum_single he (fun e' he' hne => by
    have : M.he e' ≠ M.he e := fun h => hne (M.he_inj e' he' e he h)
    simp [this])]
  rw [if_pos ⟨rfl, M.valid_k2 he hi hj⟩, k2_fst (M.ends e he), k2_snd]

theorem Qx_qstar (Q : Config GI) : CfgEq Γ (M.Qx (M.qstar Q)) Q := by
  intro e he i hi j hj
  simp only [Qx, if_pos he]
  exact M.qstar_edge Q he hi hj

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

/-! ### The content F-terms of `qstar Q` -/

theorem fro_zero {S : Type} [Lean.Grind.CommRing S] (d : Nat) (M' : Mat S) :
    fro d (fun _ _ => 0) M' = 0 :=
  fsum_eq_zero _ fun _ _ => fsum_eq_zero _ fun _ _ => by grind

theorem fro_fsum {S : Type} [Lean.Grind.CommRing S] (d n : Nat) (K : Mat S) (g : Nat → Mat S) :
    fro d K (fun r t => fsum n fun e => g e r t) = fsum n fun e => fro d K (g e) := by
  unfold fro
  calc (fsum d fun r => fsum d fun t => K r t * fsum n fun e => g e r t)
      = fsum d fun r => fsum d fun t => fsum n fun e => K r t * g e r t :=
        fsum_congr _ fun r _ => fsum_congr _ fun t _ => (fsum_mul_left _ _ _).symm
    _ = fsum d fun r => fsum n fun e => fsum d fun t => K r t * g e r t :=
        fsum_congr _ fun r _ => fsum_comm _ _ _
    _ = fsum n fun e => fsum d fun r => fsum d fun t => K r t * g e r t := fsum_comm _ _ _

theorem fro_add {S : Type} [Lean.Grind.CommRing S] (d : Nat) (K A B : Mat S) :
    fro d K (fun r t => A r t + B r t) = fro d K A + fro d K B := by
  unfold fro; rw [← fsum_add]
  exact fsum_congr _ fun r _ => by rw [← fsum_add]; exact fsum_congr _ fun t _ => by grind

theorem fro_ite {S : Type} [Lean.Grind.CommRing S] (d : Nat) (K A : Mat S) (p : Prop)
    [Decidable p] : fro d K (fun r t => if p then A r t else 0) = if p then fro d K A else 0 := by
  by_cases h : p
  · simp only [h, if_true]
  · simp only [h, if_false]
    exact fsum_eq_zero _ fun _ _ => fsum_eq_zero _ fun _ _ => by grind

/-- The F-term contribution of edge `e`. -/
def edgeVal (Q : Config GI) (a A e : Nat) : GI :=
  (if M.slot (Γ.eso e) = a then fro (Γ.dim (Γ.eso e)) (M.Kn (Γ.eso e) A)
      (mmul (Γ.dim (Γ.esp e)) (mmul (Γ.dim (Γ.esp e)) (Q e) Jm) (tp (Q e))) else 0) +
  (if M.slot (Γ.esp e) = a then fro (Γ.dim (Γ.esp e)) (M.Kn (Γ.esp e) A)
      (mmul (Γ.dim (Γ.eso e)) (tp (Q e)) (Q e)) else 0)

theorem hpair_edge (Q : Config GI) {e : Nat} (he : e < Γ.ne) {a : Nat} (ha : a < fs.length)
    (A : Nat) :
    hpair fs (RHom.id GI) (hy c (M.he e)) (M.qstar Q (M.he e))
      (gact fs (RHom.id GI) (hy c (M.he e)) a A (M.qstar Q (M.he e))) = M.edgeVal Q a A e := by
  have hso := (M.wf.edge_types e he).1
  have hsp := (M.wf.edge_types e he).2
  unfold hpair
  simp only [M.tsum_edge he]
  have step : (fsum (Γ.dim (Γ.eso e)) fun i => fsum (Γ.dim (Γ.esp e)) fun j =>
      fsum (Γ.dim (Γ.eso e)) fun i' => fsum (Γ.dim (Γ.esp e)) fun j' =>
        M.qstar Q (M.he e) (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j) *
          (RHom.id GI).f (hform fs (hy c (M.he e)) (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j)
            (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i' j')) *
          gact fs (RHom.id GI) (hy c (M.he e)) a A (M.qstar Q (M.he e))
            (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i' j')) =
      fsum (Γ.dim (Γ.eso e)) fun i => fsum (Γ.dim (Γ.esp e)) fun j =>
      fsum (Γ.dim (Γ.eso e)) fun i' => fsum (Γ.dim (Γ.esp e)) fun j' =>
        Q e i j * (one i i' * Jm j j') *
          (mmul (Γ.dim (Γ.eso e)) (M.Xg (RHom.id GI) a A (Γ.eso e)) (Q e) i' j' +
            mmul (Γ.dim (Γ.esp e)) (Q e) (tp (M.Xg (RHom.id GI) a A (Γ.esp e))) i' j') := by
    refine fsum_congr _ fun i hi => fsum_congr _ fun j hj => fsum_congr _ fun i' hi' =>
      fsum_congr _ fun j' hj' => ?_
    rw [M.qstar_edge Q he hi hj, M.hform_edge he hi hi' hj hj', M.gact_edge _ _ he ha A hi' hj']
    have c1 := mmul_congr (MEq.refl _ _ (M.Xg (RHom.id GI) a A (Γ.eso e))) (M.Qx_qstar Q e he)
      i' hi' j' hj'
    have c2 := mmul_congr (M.Qx_qstar Q e he)
      (MEq.refl (Γ.dim (Γ.esp e)) (Γ.dim (Γ.esp e)) (tp (M.Xg (RHom.id GI) a A (Γ.esp e))))
      i' hi' j' hj'
    rw [c1, c2]
    simp [RHom.id, Pf, hso, hsp]
  rw [step, edge_alg]
  unfold edgeVal
  have hv1 := (M.bnd e he).1
  have hv2 := (M.bnd e he).2
  congr 1
  · by_cases h1 : M.slot (Γ.eso e) = a
    · rw [if_pos h1]
      have : M.Xg (RHom.id GI) a A (Γ.eso e) = M.Kn (Γ.eso e) A := by
        funext r t; simp [Xg, Kn, hv1, h1, hso, RHom.id]
      rw [this]
    · rw [if_neg h1]
      have : M.Xg (RHom.id GI) a A (Γ.eso e) = fun _ _ => 0 := by funext r t; simp [Xg, h1]
      rw [this, fro_zero]
  · by_cases h2 : M.slot (Γ.esp e) = a
    · rw [if_pos h2]
      have : mmul (Γ.dim (Γ.esp e)) Jm (M.Xg (RHom.id GI) a A (Γ.esp e)) = M.Kn (Γ.esp e) A := by
        have : M.Xg (RHom.id GI) a A (Γ.esp e) = (nodeM fs (M.slot (Γ.esp e)) (M.w (Γ.esp e))).gen A := by
          funext r t; simp [Xg, hv2, h2, RHom.id]
        rw [this]; simp [Kn, hsp]
      rw [this]
    · rw [if_neg h2]
      have : M.Xg (RHom.id GI) a A (Γ.esp e) = fun _ _ => 0 := by funext r t; simp [Xg, h2]
      rw [this, mmul_zero_right, fro_zero]

theorem hpair_zero (h : SHyper) (y : (Nat → Nat) → GI) :
    hpair fs (RHom.id GI) h (fun _ => 0) y = 0 := by
  unfold hpair
  rw [tsum_congr _ _ (g := fun _ => 0) fun κ => by
    rw [tsum_congr _ _ (g := fun _ => 0) fun μ => by grind]; exact tsum_zero _ _]
  exact tsum_zero _ _

open Classical in
/-- **The content F-terms of `qstar Q` are the node pairings.** -/
theorem mu_qstar (Q : Config GI) {a : Nat} (ha : a < fs.length) (A : Nat) :
    mu fs c (M.qstar Q) a A =
      fsum M.nV (fun v => if M.slot v = a then fro (Γ.dim v) (M.Kn v A) (mom Γ Q v) else 0) := by
  have lhs : mu fs c (M.qstar Q) a A = fsum Γ.ne fun e => M.edgeVal Q a A e := by
    unfold mu
    have hterm : ∀ n < c.length,
        (if Modelled fs (c.getD n ⟨[], false⟩) then
          hpair fs (RHom.id GI) (c.getD n ⟨[], false⟩) (M.qstar Q n)
            (gact fs (RHom.id GI) (c.getD n ⟨[], false⟩) a A (M.qstar Q n)) else 0) =
        fsum Γ.ne fun e => if M.he e = n then M.edgeVal Q a A e else 0 := by
      intro n _
      by_cases hx : ∃ e < Γ.ne, M.he e = n
      · obtain ⟨e, he, rfl⟩ := hx
        rw [fsum_single he (fun e' he' hne => by
          have : M.he e' ≠ M.he e := fun h => hne (M.he_inj e' he' e he h)
          simp [this])]
        have hm := M.modl e he
        simp only [hy, dH] at hm
        rw [if_pos hm, if_pos rfl]
        exact M.hpair_edge Q he ha A
      · have hz : M.qstar Q n = fun _ => 0 :=
          funext (M.qstar_off Q fun e he h => hx ⟨e, he, h⟩)
        rw [fsum_eq_zero _ fun e he => by rw [if_neg fun h => hx ⟨e, he, h⟩]]
        split
        · rw [hz]; exact hpair_zero _ _
        · rfl
    rw [fsum_congr _ hterm, fsum_comm]
    exact fsum_congr _ fun e he => by
      rw [fsum_single (M.he_lt e he) (fun n _ hne => by simp [Ne.symm hne])]
      simp
  rw [lhs]
  have rhs : (fsum M.nV fun v => if M.slot v = a then fro (Γ.dim v) (M.Kn v A) (mom Γ Q v) else 0)
      = fsum M.nV fun v => fsum Γ.ne fun e =>
          (if Γ.eso e = v then (if M.slot v = a then fro (Γ.dim v) (M.Kn v A)
            (mmul (Γ.dim (Γ.esp e)) (mmul (Γ.dim (Γ.esp e)) (Q e) Jm) (tp (Q e))) else 0) else 0) +
          (if Γ.esp e = v then (if M.slot v = a then fro (Γ.dim v) (M.Kn v A)
            (mmul (Γ.dim (Γ.eso e)) (tp (Q e)) (Q e)) else 0) else 0) := by
    refine fsum_congr _ fun v _ => ?_
    unfold mom
    rw [fro_fsum]
    split
    · refine fsum_congr _ fun e _ => ?_
      have hfa := fro_add (Γ.dim v) (M.Kn v A)
        (fun r t => if Γ.eso e = v then
          mmul (Γ.dim (Γ.esp e)) (mmul (Γ.dim (Γ.esp e)) (Q e) Jm) (tp (Q e)) r t else 0)
        (fun r t => if Γ.esp e = v then mmul (Γ.dim (Γ.eso e)) (tp (Q e)) (Q e) r t else 0)
      rw [fro_ite, fro_ite] at hfa
      unfold emom
      rw [hfa]
    · exact (fsum_eq_zero _ fun e _ => by split <;> split <;> grind).symm
  rw [rhs, fsum_comm]
  refine fsum_congr _ fun e he => ?_
  rw [fsum_add, fsum_single (M.bnd e he).1 (fun v _ hne => by simp [Ne.symm hne]),
    fsum_single (M.bnd e he).2 (fun v _ hne => by simp [Ne.symm hne])]
  simp [edgeVal]

/-! ### The certificate -/

/-- **The bridge.** A closed walk of `Γ` whose trace is non-zero at a configuration `Q`
satisfying `NodeFlat` gives a Higgs-branch certificate of the content. -/
noncomputable def cert (Q : Config GI) (s : Step) (ss : List Step)
    (hin : s.e < Γ.ne ∧ ∀ t ∈ ss, t.e < Γ.ne) (hcl : Closed Γ s ss)
    (hne : wtrace Γ Q s ss ≠ 0) (hflat : M.NodeFlat Q) : HiggsCert fs c where
  P := fun S _ _ x => wtrace Γ (M.Qx x) s ss
  deg := ss.length + 1
  q := M.qstar Q
  deg_pos := by omega
  nat := fun S T _ _ _ _ φ _ x => by
    show wtrace Γ (M.Qx (fun n κ => φ.f (x n κ))) s ss = φ.f (wtrace Γ (M.Qx x) s ss)
    rw [M.Qx_map φ x, wtrace_map]
  loc := fun S _ _ x y h => wtrace_cfg_congr Γ (M.Qx_loc x y h) s ss hin.1 hin.2 hcl
  inv := fun S _ ι x ε hε a ha A hA => M.inv_walk s ss hin hcl ι x ε hε ha hA
  hom := fun S _ _ x t => by
    show wtrace Γ (M.Qx (fun n κ => t * x n κ)) s ss = t ^ (ss.length + 1) * wtrace Γ (M.Qx x) s ss
    rw [M.Qx_smul t x, wtrace_smul]
  supp := M.qstar_supp Q
  flat := fun a ha A hA => by rw [M.mu_qstar Q ha A]; exact hflat a ha A hA
  ne := by
    show wtrace Γ (M.Qx (M.qstar Q)) s ss ≠ 0
    rw [wtrace_cfg_congr Γ (M.Qx_qstar Q) s ss hin.1 hin.2 hcl]; exact hne

theorem hasWitness (Q : Config GI) (s : Step) (ss : List Step)
    (hin : s.e < Γ.ne ∧ ∀ t ∈ ss, t.e < Γ.ne) (hcl : Closed Γ s ss)
    (hne : wtrace Γ Q s ss ≠ 0) (hflat : M.NodeFlat Q) : HasHiggsWitness fs c :=
  ⟨M.cert Q s ss hin hcl hne hflat⟩

/-- `NodeFlat` from ordinary F-flatness (every node moment map vanishes). -/
theorem nodeFlat_of_fflat {Q : Config GI} (h : FFlat Γ Q) : M.NodeFlat Q := by
  intro a _ A _
  exact fsum_eq_zero _ fun v _ => by
    split
    · exact fsum_eq_zero _ fun r hr => fsum_eq_zero _ fun t ht => by
        rw [h v r hr t ht]; grind
    · rfl

include M in
/-- **An ordinary witness on a quiver modelled in the content.** -/
theorem ofWitness (W : Witness GI Γ) : HasHiggsWitness fs c :=
  M.hasWitness W.Q W.s W.ss W.inΓ W.closed W.ne (M.nodeFlat_of_fflat W.flat)

end QModel

end N2.HU
