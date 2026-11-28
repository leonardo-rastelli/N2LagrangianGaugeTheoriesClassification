import N2Classification.Higgsless.Upper.So4.Alg

/-!
# `QModel4`: reading map, gauge action (`so4_`)

* `Qx ι x`: the quiver configuration read from a content configuration (`(1+i) ·` reindexing on
  ordinary edges, `C ·` the `(2,2)` coordinates on `SO(4)` edges);
* `Xg ι a A v`: the action of `T_{a,A}` at node `v` (`Xb(A)`, `Xc(A)` at an `SO(4)` node);
* `Qx_gact`: `ρ(T_{a,A})` on the content becomes `Q ↦ X Q + Q Yᵀ` on the quiver.
-/

namespace N2.HU
open N2.HW Semisimple

namespace QModel4
variable {Γ : OSQ} {fs : List Factor} {c : List SHyper} (M : QModel4 Γ fs c)

/-- Raw reading of an ordinary edge. -/
def Rn {S : Type} (x : Cfg S) (e : Nat) : Mat S := fun i j =>
  x (M.he e) (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j)
/-- Raw reading of an `SO(4)` edge (`4 × d`). -/
def R4 {S : Type} (x : Cfg S) (e : Nat) : Mat S := fun p j => x (M.he e) (M.j4 e p j)

/-- **The quiver configuration read from a content configuration.** -/
def Qx {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) (x : Cfg S) : Config S := fun e i j =>
  if e < Γ.ne then
    (if M.s4 (Γ.eso e) then mmul 4 (mmap ι so4C) (M.R4 x e) i j
     else ι.f gi11 * M.Rn x e i j)
  else 0

/-- The action of `T_{a,A}` at node `v`. -/
def Xg {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) (a A v : Nat) : Mat S := fun r t =>
  if v < M.nV then
    (if M.s4 v then
      (if M.slot v = a then ι.f (so4Xb A r t) else if M.slot2 v = a then ι.f (so4Xc A r t) else 0)
     else if M.slot v = a then ι.f ((nodeM fs (M.slot v) (M.w v)).gen A r t) else 0)
  else 0

/-- The action of `T_{a,A}` on the `(2,2)` index of an `SO(4)` node. -/
def GG {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) (a A v : Nat) : Mat S := fun r t =>
  if M.slot v = a then ι.f (so4Gb A r t) else if M.slot2 v = a then ι.f (so4Gc A r t) else 0

theorem zero_mmul {S : Type} [Lean.Grind.CommRing S] (k : Nat) (B : Mat S) (i j : Nat) :
    mmul k (fun _ _ => (0 : S)) B i j = 0 := by rw [mmul_zero_left]
theorem mmul_zero {S : Type} [Lean.Grind.CommRing S] (k : Nat) (A : Mat S) (i j : Nat) :
    mmul k A (tp (fun _ _ => (0 : S))) i j = 0 := by
  rw [show tp (fun (_ _ : Nat) => (0 : S)) = fun _ _ => 0 from rfl, mmul_zero_right]
theorem zero_add' {S : Type} [Lean.Grind.CommRing S] (y : S) : 0 + y = y := by grind

theorem Xg_sp_off {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) {e : Nat} (he : e < Γ.ne)
    {a : Nat} (h : M.slot (Γ.esp e) ≠ a) (A : Nat) : M.Xg ι a A (Γ.esp e) = fun _ _ => 0 := by
  funext r t; simp [Xg, M.sp_n4 he, h]

theorem Xg_sp_on {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) {e : Nat} (he : e < Γ.ne)
    (A : Nat) : M.Xg ι (M.slot (Γ.esp e)) A (Γ.esp e) =
      mmap ι ((nodeM fs (M.slot (Γ.esp e)) (M.w (Γ.esp e))).gen A) := by
  funext r t; simp [Xg, M.sp_n4 he, (M.bnd e he).2, mmap]

/-! ### Ordinary edges -/

/-- The action on the raw reading of an ordinary edge. -/
theorem gact_n {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) (x : Cfg S) {e : Nat}
    (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = false) {a : Nat} (ha : a < fs.length) (A : Nat)
    {i j : Nat} (hi : i < Γ.dim (Γ.eso e)) (hj : j < Γ.dim (Γ.esp e)) :
    gact fs ι (hy c (M.he e)) a A (x (M.he e)) (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j) =
      mmul (Γ.dim (Γ.eso e)) (M.Xg ι a A (Γ.eso e)) (M.Rn x e) i j +
      mmul (Γ.dim (Γ.esp e)) (M.Rn x e) (tp (M.Xg ι a A (Γ.esp e))) i j := by
  have h12 := M.ends e he
  have hv1 := (M.bnd e he).1
  have hv2 := (M.bnd e he).2
  have h3 : ∀ b, M.s4 (Γ.eso e) = true → b ≠ M.slot2 (Γ.eso e) :=
    fun _ h => by rw [h4] at h; exact absurd h (by decide)
  unfold gact
  by_cases h1 : M.slot (Γ.eso e) = a
  · subst h1
    rw [M.hd_so he h4, M.mdl_so he h4, M.Xg_sp_off ι he (Ne.symm h12), mmul_zero]
    unfold mmul
    have e2 : (fsum (Γ.dim (Γ.eso e)) fun l =>
          ι.f ((nodeM fs (M.slot (Γ.eso e)) (M.w (Γ.eso e))).gen A
            (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j (M.slot (Γ.eso e))) l) *
            x (M.he e) (upd (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j) (M.slot (Γ.eso e)) l))
        = fsum (Γ.dim (Γ.eso e)) fun l => M.Xg ι (M.slot (Γ.eso e)) A (Γ.eso e) i l * M.Rn x e l j :=
      fsum_congr _ fun l _ => by
        rw [QModel.upd_k2_fst h12, QModel.k2_fst h12]; simp [Xg, hv1, h4, Rn]
    rw [e2]; grind
  · by_cases h2 : M.slot (Γ.esp e) = a
    · subst h2
      rw [M.hd_sp he, M.mdl_sp he]
      have z : M.Xg ι (M.slot (Γ.esp e)) A (Γ.eso e) = fun _ _ => 0 := by
        funext r t; simp [Xg, h4, h12]
      rw [z, zero_mmul, QModel.k2_snd, M.Xg_sp_on ι he]
      unfold mmul
      have e2 : (fsum (Γ.dim (Γ.esp e)) fun m =>
            ι.f ((nodeM fs (M.slot (Γ.esp e)) (M.w (Γ.esp e))).gen A j m) *
              x (M.he e) (upd (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j) (M.slot (Γ.esp e)) m))
          = fsum (Γ.dim (Γ.esp e)) fun m => M.Rn x e i m *
              tp (mmap ι ((nodeM fs (M.slot (Γ.esp e)) (M.w (Γ.esp e))).gen A)) m j :=
        fsum_congr _ fun m _ => by
          rw [QModel.upd_k2_snd]; simp only [Rn, tp, mmap]; grind
      rw [e2]; grind
    · have hd1 := M.hd_other he ha (Ne.symm h1) (Ne.symm h2) (h3 a)
      have hm := QModel.mdl_triv (M.triv e he a ha (Ne.symm h1) (Ne.symm h2) (h3 a))
      rw [hd1, hm]
      have z1 : M.Xg ι a A (Γ.eso e) = fun _ _ => 0 := by funext r t; simp [Xg, h4, h1]
      rw [z1, M.Xg_sp_off ι he h2, zero_mmul, mmul_zero, fsum_one]
      show ι.f 0 * _ = 0 + 0
      rw [ι.map_zero]; grind

/-! ### `SO(4)` edges -/

/-- The action on the raw reading of an `SO(4)` edge. -/
theorem gact_4 {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) (x : Cfg S) {e : Nat}
    (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = true) {a : Nat} (ha : a < fs.length) (A : Nat)
    {p j : Nat} (hp : p < 4) (hj : j < Γ.dim (Γ.esp e)) :
    gact fs ι (hy c (M.he e)) a A (x (M.he e)) (M.j4 e p j) =
      mmul 4 (M.GG ι a A (Γ.eso e)) (M.R4 x e) p j +
      mmul (Γ.dim (Γ.esp e)) (M.R4 x e) (tp (M.Xg ι a A (Γ.esp e))) p j := by
  obtain ⟨hbc, hbs, hcs⟩ := M.e4_ne he h4
  unfold gact
  by_cases h1 : M.slot (Γ.eso e) = a
  · subst h1
    rw [M.hd_b he h4, M.mdl_b he h4, M.Xg_sp_off ι he (Ne.symm hbs), mmul_zero, M.j4_b he h4]
    have e2 : (fsum 2 fun l => ι.f (a1M.gen A (p / 2) l) *
          x (M.he e) (upd (M.j4 e p j) (M.slot (Γ.eso e)) l)) =
        fsum 2 fun l => ι.f (a1M.gen A (p / 2) l) * M.R4 x e (2 * l + p % 2) j :=
      fsum_congr _ fun l _ => by rw [M.upd_j4_b he h4]; rfl
    rw [e2]
    unfold mmul GG
    simp only [if_true]
    rw [fsum2, fsum4]
    rcases p_cases hp with rfl | rfl | rfl | rfl <;>
      simp [so4Gb, ι.map_zero] <;> grind
  · by_cases h2 : M.slot2 (Γ.eso e) = a
    · subst h2
      rw [M.hd_c he h4, M.mdl_c he h4, M.Xg_sp_off ι he (Ne.symm hcs), mmul_zero, M.j4_c he h4]
      have e2 : (fsum 2 fun l => ι.f (a1M.gen A (p % 2) l) *
            x (M.he e) (upd (M.j4 e p j) (M.slot2 (Γ.eso e)) l)) =
          fsum 2 fun l => ι.f (a1M.gen A (p % 2) l) * M.R4 x e (2 * (p / 2) + l) j :=
        fsum_congr _ fun l hl => by rw [M.upd_j4_c he h4 p j hl]; rfl
      rw [e2]
      unfold mmul GG
      simp only [h1, if_false, if_true]
      rw [fsum2, fsum4]
      rcases p_cases hp with rfl | rfl | rfl | rfl <;>
        simp [so4Gc, ι.map_zero] <;> grind
    · have zG : M.GG ι a A (Γ.eso e) = fun _ _ => 0 := by
        funext r t; simp [GG, h1, h2]
      rw [zG, zero_mmul]
      by_cases h3 : M.slot (Γ.esp e) = a
      · subst h3
        rw [M.hd_sp he, M.mdl_sp he, M.j4_s, M.Xg_sp_on ι he]
        rw [zero_add']
        unfold mmul
        exact fsum_congr _ fun m _ => by
          rw [M.upd_j4_s]; simp only [R4, tp, mmap]; grind
      · have hd1 := M.hd_other he ha (Ne.symm h1) (Ne.symm h3) (fun _ => Ne.symm h2)
        have hm := QModel.mdl_triv (M.triv e he a ha (Ne.symm h1) (Ne.symm h3) (fun _ => Ne.symm h2))
        rw [hd1, hm, M.Xg_sp_off ι he h3, mmul_zero, fsum_one]
        show ι.f 0 * _ = 0 + 0
        rw [ι.map_zero]; grind

end QModel4

end N2.HU
