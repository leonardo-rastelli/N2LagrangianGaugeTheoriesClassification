import N2Classification.Higgsless.Upper.So4.Act

/-!
# `QModel4`: invariance, naturality, homogeneity, locality of the walk invariant (`so4_`)
-/

namespace N2.HU
open N2.HW Semisimple

namespace QModel4
variable {Γ : OSQ} {fs : List Factor} {c : List SHyper} (M : QModel4 Γ fs c)

theorem ng_s4 {v : Nat} (hv : v < M.nV) (h4 : M.s4 v = true) {a : Nat}
    (ha : M.slot v = a ∨ M.slot2 v = a) : ng (fs.getD a .G2) = 9 := by
  have hok := M.s4_ok v hv h4
  rcases ha with rfl | rfl
  · rw [hok.2.2.2.2.2.1]; rfl
  · rw [hok.2.2.2.2.2.2]; rfl

/-- `C · GG = Xg · C` at an `SO(4)` node. -/
theorem CGG {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) {v : Nat} (hv : v < M.nV)
    (h4 : M.s4 v = true) (a : Nat) {A : Nat} (hA : A < ng (fs.getD a .G2)) :
    MEq 4 4 (mmul 4 (mmap ι so4C) (M.GG ι a A v)) (mmul 4 (M.Xg ι a A v) (mmap ι so4C)) := by
  by_cases h1 : M.slot v = a
  · have hA9 : A < 9 := by rw [M.ng_s4 hv h4 (Or.inl h1)] at hA; exact hA
    have eG : M.GG ι a A v = mmap ι (so4Gb A) := by funext r t; simp [GG, h1, mmap]
    have eX : M.Xg ι a A v = mmap ι (so4Xb A) := by funext r t; simp [Xg, hv, h4, h1, mmap]
    rw [eG, eX, ← mmap_mmul, ← mmap_mmul]
    intro r hr t ht; simp only [mmap]; rw [so4_CGb A hA9 r hr t ht]
  · by_cases h2 : M.slot2 v = a
    · have hA9 : A < 9 := by rw [M.ng_s4 hv h4 (Or.inr h2)] at hA; exact hA
      have eG : M.GG ι a A v = mmap ι (so4Gc A) := by funext r t; simp [GG, h1, h2, mmap]
      have eX : M.Xg ι a A v = mmap ι (so4Xc A) := by funext r t; simp [Xg, hv, h4, h1, h2, mmap]
      rw [eG, eX, ← mmap_mmul, ← mmap_mmul]
      intro r hr t ht; simp only [mmap]; rw [so4_CGc A hA9 r hr t ht]
    · have eG : M.GG ι a A v = fun _ _ => 0 := by funext r t; simp [GG, h1, h2]
      have eX : M.Xg ι a A v = fun _ _ => 0 := by funext r t; simp [Xg, hv, h4, h1, h2]
      rw [eG, eX, mmul_zero_right, mmul_zero_left]
      exact MEq.refl _ _ _

theorem Qx_e4 {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) (x : Cfg S) {e : Nat}
    (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = true) :
    M.Qx ι x e = mmul 4 (mmap ι so4C) (M.R4 x e) := by
  funext i j; simp [Qx, he, h4]

theorem Qx_en {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) (x : Cfg S) {e : Nat}
    (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = false) :
    M.Qx ι x e = msmul (ι.f gi11) (M.Rn x e) := by
  funext i j; simp [Qx, he, h4, msmul]

/-- **The action of `T_{a,A}` read on the quiver.** -/
theorem Qx_gact {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) (x : Cfg S) {e : Nat}
    (he : e < Γ.ne) {a : Nat} (ha : a < fs.length) {A : Nat} (hA : A < ng (fs.getD a .G2))
    {i j : Nat} (hi : i < Γ.dim (Γ.eso e)) (hj : j < Γ.dim (Γ.esp e)) :
    M.Qx ι (fun n κ => gact fs ι (hy c n) a A (x n) κ) e i j =
      mmul (Γ.dim (Γ.eso e)) (M.Xg ι a A (Γ.eso e)) (M.Qx ι x e) i j +
      mmul (Γ.dim (Γ.esp e)) (M.Qx ι x e) (tp (M.Xg ι a A (Γ.esp e))) i j := by
  cases h4 : M.s4 (Γ.eso e)
  · rw [M.Qx_en ι _ he h4, M.Qx_en ι _ he h4, mmul_smul_right, mmul_smul_left]
    simp only [msmul]
    rw [show M.Rn (fun n κ => gact fs ι (hy c n) a A (x n) κ) e i j =
      gact fs ι (hy c (M.he e)) a A (x (M.he e)) (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j)
      from rfl, M.gact_n ι x he h4 ha A hi hj]
    grind
  · have hok := M.s4_ok _ (M.bnd e he).1 h4
    have hd4 : Γ.dim (Γ.eso e) = 4 := hok.2.1
    rw [M.Qx_e4 ι _ he h4, M.Qx_e4 ι _ he h4, hd4]
    rw [hd4] at hi
    have hR : MEq 4 (Γ.dim (Γ.esp e)) (M.R4 (fun n κ => gact fs ι (hy c n) a A (x n) κ) e)
        (madd (mmul 4 (M.GG ι a A (Γ.eso e)) (M.R4 x e))
          (mmul (Γ.dim (Γ.esp e)) (M.R4 x e) (tp (M.Xg ι a A (Γ.esp e))))) :=
      fun p hp m hm => M.gact_4 ι x he h4 ha A hp hm
    rw [mmul_congr (MEq.refl 4 4 (mmap ι so4C)) hR i hi j hj, mmul_madd_right]
    simp only [madd]
    rw [← mmul_assoc, ← mmul_assoc,
      mmul_congr (M.CGG ι (M.bnd e he).1 h4 a hA) (MEq.refl 4 (Γ.dim (Γ.esp e)) (M.R4 x e)) i hi j hj,
      mmul_assoc]

theorem mmap_madd' {S T : Type} [Lean.Grind.CommRing S] [Lean.Grind.CommRing T] (φ : RHom S T)
    (A B : Mat S) : mmap φ (madd A B) = madd (mmap φ A) (mmap φ B) := by
  funext i j; exact φ.map_add _ _

theorem Xg_pres {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) {a : Nat} (ha : a < fs.length)
    {A : Nat} (hA : A < ng (fs.getD a .G2)) (v : Nat) :
    MEq (Γ.dim v) (Γ.dim v)
      (madd (mmul (Γ.dim v) (tp (M.Xg ι a A v)) (Pf Γ v)) (mmul (Γ.dim v) (Pf Γ v) (M.Xg ι a A v)))
      (fun _ _ => 0) := by
  by_cases hv : v < M.nV
  · cases h4 : M.s4 v
    · by_cases hs : M.slot v = a
      · have hX : M.Xg ι a A v = mmap ι ((nodeM fs (M.slot v) (M.w v)).gen A) := by
          funext r t; simp [Xg, hv, h4, hs, mmap]
        rw [hX]
        have e : madd (mmul (Γ.dim v) (tp (mmap ι ((nodeM fs (M.slot v) (M.w v)).gen A))) (Pf Γ v))
            (mmul (Γ.dim v) (Pf Γ v) (mmap ι ((nodeM fs (M.slot v) (M.w v)).gen A))) =
            mmap ι (madd (mmul (Γ.dim v) (tp ((nodeM fs (M.slot v) (M.w v)).gen A)) (Pf Γ v))
              (mmul (Γ.dim v) (Pf Γ v) ((nodeM fs (M.slot v) (M.w v)).gen A))) := by
          rw [mmap_madd', mmap_mmul, mmap_mmul, mmap_Pf]; rfl
        rw [e]
        intro r hr t ht
        have h0 := M.npres v hv h4 (by rw [hs]; exact ha) A (by rw [hs]; exact hA) r hr t ht
        simp only [mmap]; rw [h0]; exact ι.map_zero
      · have hX : M.Xg ι a A v = fun _ _ => 0 := by funext r t; simp [Xg, hv, h4, hs]
        rw [hX]
        intro r _ t _
        simp only [madd]
        rw [show tp (fun (_ _ : Nat) => (0 : S)) = fun _ _ => 0 from rfl,
          mmul_zero_left, mmul_zero_right]
        grind
    · have hok := M.s4_ok v hv h4
      have hP : (Pf Γ v : Mat S) = one := by simp [Pf, hok.1]
      rw [hP, hok.2.1]
      intro r hr t ht
      simp only [madd]
      rw [mmul_one 4 4 _ r hr t ht, one_mmul 4 4 _ r hr t ht]
      simp only [tp, Xg, hv, h4, if_true]
      by_cases h1 : M.slot v = a
      · have hA9 : A < 9 := by rw [M.ng_s4 hv h4 (Or.inl h1)] at hA; exact hA
        simp only [h1, if_true]
        rw [← ι.map_add]
        have := so4_Xb_anti A hA9 r hr t ht
        simp only [madd, tp] at this
        rw [this]; exact ι.map_zero
      · by_cases h2 : M.slot2 v = a
        · have hA9 : A < 9 := by rw [M.ng_s4 hv h4 (Or.inr h2)] at hA; exact hA
          simp only [h1, h2, if_true, if_false]
          rw [← ι.map_add]
          have := so4_Xc_anti A hA9 r hr t ht
          simp only [madd, tp] at this
          rw [this]; exact ι.map_zero
        · simp only [h1, h2, if_false]; grind
  · have hX : M.Xg ι a A v = fun _ _ => 0 := by funext r t; simp [Xg, hv]
    rw [hX]
    intro r _ t _
    simp only [madd]
    rw [show tp (fun (_ _ : Nat) => (0 : S)) = fun _ _ => 0 from rfl,
      mmul_zero_left, mmul_zero_right]
    grind

theorem Qx_lin {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) (x y : Cfg S) (ε : S) (e i j : Nat) :
    M.Qx ι (fun n κ => x n κ + ε * y n κ) e i j = M.Qx ι x e i j + ε * M.Qx ι y e i j := by
  unfold Qx
  split
  · split
    · unfold mmul R4
      rw [← fsum_mul_left, ← fsum_add]
      exact fsum_congr _ fun l _ => by grind
    · unfold Rn; grind
  · grind

theorem inv_walk (s : Step) (ss : List Step) (hin : s.e < Γ.ne ∧ ∀ t ∈ ss, t.e < Γ.ne)
    (hcl : Closed Γ s ss) {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) (x : Cfg S) (ε : S)
    (hε : ε * ε = 0) {a : Nat} (ha : a < fs.length) {A : Nat} (hA : A < ng (fs.getD a .G2)) :
    wtrace Γ (M.Qx ι (fun n κ => x n κ + ε * gact fs ι (hy c n) a A (x n) κ)) s ss =
      wtrace Γ (M.Qx ι x) s ss := by
  let G : Nat → Mat S := fun v => madd one (msmul ε (M.Xg ι a A v))
  have hcfg : CfgEq Γ (M.Qx ι (fun n κ => x n κ + ε * gact fs ι (hy c n) a A (x n) κ))
      (act Γ G (M.Qx ι x)) := by
    intro e he i hi j hj
    rw [M.Qx_lin ι x (fun n κ => gact fs ι (hy c n) a A (x n) κ) ε e i j,
      M.Qx_gact ι x he ha hA hi hj]
    unfold act
    rw [act_eps (M.Qx ι x e) _ _ hε hi hj]
  have hpres : Preserves Γ G := fun v => pres_eps (Pf Γ v) _ hε (M.Xg_pres ι ha hA v)
  rw [wtrace_cfg_congr Γ hcfg s ss hin.1 hin.2 hcl, wtrace_gauge Γ G hpres _ s ss hcl]

theorem Qx_map {S T : Type} [Lean.Grind.CommRing S] [Lean.Grind.CommRing T] (ιS : RHom GI S)
    (ιT : RHom GI T) (φ : RHom S T) (hφ : ∀ z, φ.f (ιS.f z) = ιT.f z) (x : Cfg S) :
    M.Qx ιT (fun n κ => φ.f (x n κ)) = fun e => mmap φ (M.Qx ιS x e) := by
  funext e i j; simp only [Qx, mmap]
  split
  · split
    · unfold mmul R4 mmap; rw [φ.map_fsum]
      exact fsum_congr _ fun l _ => by rw [φ.map_mul, hφ]
    · unfold Rn; rw [φ.map_mul, hφ]
  · exact φ.map_zero.symm

theorem Qx_smul {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) (t : S) (x : Cfg S) :
    M.Qx ι (fun n κ => t * x n κ) = fun e => msmul t (M.Qx ι x e) := by
  funext e i j; simp only [Qx, msmul]
  split
  · split
    · unfold mmul R4; rw [← fsum_mul_left]; exact fsum_congr _ fun l _ => by grind
    · unfold Rn; grind
  · grind

theorem Qx_loc {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) (x y : Cfg S)
    (h : ∀ n < c.length, Modelled fs (hy c n) → ∀ κ, ValidIdx fs (hy c n) κ → x n κ = y n κ) :
    CfgEq Γ (M.Qx ι x) (M.Qx ι y) := by
  intro e he i _ j hj
  simp only [Qx, if_pos he]
  cases h4 : M.s4 (Γ.eso e)
  · simp only [Bool.false_eq_true, if_false]
    rw [show M.Rn x e i j = M.Rn y e i j from
      h _ (M.he_lt e he) (M.modl e he) _ (M.valid_k2 he h4 ‹_› hj)]
  · simp only [if_true]
    unfold mmul R4
    exact fsum_congr _ fun p hp => by
      rw [h _ (M.he_lt e he) (M.modl e he) _ (M.valid_j4 he h4 hp hj)]

end QModel4

end N2.HU
