import N2Classification.Higgsless.Spo3.AdjCore
import N2Classification.Higgsless.Upper.So4.Main

/-!
# Higgs certificates from frame-converted walks at a mixed `SO(8)` factor (`sp3_`)

For a quiver `Γ` modelled in the content (`QModel4`), closed walks `w₁, …, wₙ` starting (and
ending) at `SO(8)` nodes `v₁, …, vₙ` that all sit at the **same** `SO(8)` factor `a₀` (each with
its own label `lab vₖ`, i.e. its own `8`), the invariant

  `P(x) = tr(K_{lab v₁}(Z_{w₁}) ⋯ K_{lab vₙ}(Z_{wₙ}))`     (`sp3Inv`)

is gauge invariant: at the other factors every `Z_{wₖ}` is invariant (closed walks), and at
`a₀` each `Z_{wₖ}` is rotated by its own `ρ_{lab vₖ}(T_A)`, which `K` turns into the common
`ρ_v(T_A)` (`sp3K_equiv`), so the product is conjugated by `1 + ε ρ_v(T_A)` and its trace is
unchanged.  With an F-flat point at which `P ≠ 0` this is a `HiggsCert` (`QModel4.sp3_cert`).
-/

namespace N2.HU
open N2.HW Semisimple

section
variable {S : Type} [Lean.Grind.CommRing S]

/-- Product of a list of `8 × 8` matrices. -/
def sp3Prod : List (Mat S) → Mat S
  | [] => one
  | K :: Ks => mmul 8 K (sp3Prod Ks)

/-- The invariant. -/
def sp3Inv (Γ : OSQ) (ι : RHom GI S) (lab : Nat → Nat) (ws : List (Step × List Step))
    (Q : Config S) : S :=
  tr 8 (sp3Prod (ws.map fun w => sp3K ι (lab (w.1.src Γ)) (Zw Γ Q w.1 w.2)))

/-- Its degree. -/
def sp3Deg (ws : List (Step × List Step)) : Nat := (ws.map fun w => w.2.length + 1).sum

theorem sp3Prod_congr {L L' : List (Mat S)} (h : L = L') : sp3Prod L = sp3Prod L' := by rw [h]

theorem sp3Inv_congr (Γ : OSQ) (ι : RHom GI S) (lab : Nat → Nat) (ws : List (Step × List Step))
    {Q Q' : Config S} (h : ∀ w ∈ ws, MEq 8 8 (Zw Γ Q w.1 w.2) (Zw Γ Q' w.1 w.2)) :
    sp3Inv Γ ι lab ws Q = sp3Inv Γ ι lab ws Q' := by
  unfold sp3Inv
  congr 2
  exact List.map_congr_left fun w hw => sp3K_congr ι _ (h w hw)

/-! ### Naturality -/

theorem sp3_mmap_one {T : Type} [Lean.Grind.CommRing T] (φ : RHom S T) :
    mmap φ (one : Mat S) = one := by
  funext i j; unfold mmap one; split
  · exact φ.map_one
  · exact φ.map_zero

theorem sp3Prod_map {T : Type} [Lean.Grind.CommRing T] (φ : RHom S T) :
    ∀ L : List (Mat S), sp3Prod (L.map (mmap φ)) = mmap φ (sp3Prod L)
  | [] => (sp3_mmap_one φ).symm
  | K :: Ks => by
    simp only [List.map_cons, sp3Prod]
    rw [sp3Prod_map φ Ks, mmap_mmul]

theorem sp3_tr_map {T : Type} [Lean.Grind.CommRing T] (φ : RHom S T) (n : Nat) (A : Mat S) :
    tr n (mmap φ A) = φ.f (tr n A) := by
  unfold tr mmap; rw [φ.map_fsum]

theorem sp3K_map {T : Type} [Lean.Grind.CommRing T] (ιS : RHom GI S) (ιT : RHom GI T)
    (φ : RHom S T) (hφ : ∀ z, φ.f (ιS.f z) = ιT.f z) (l : Nat) (Y : Mat S) :
    sp3K ιT l (mmap φ Y) = mmap φ (sp3K ιS l Y) := by
  funext p q
  unfold sp3K
  have : mmap ιT (ml_so8Gen l (8 * p + q)) = mmap φ (mmap ιS (ml_so8Gen l (8 * p + q))) := by
    funext r s; unfold mmap; rw [hφ]
  rw [this, ← mmap_mmul, sp3_tr_map]; rfl

theorem sp3Inv_map {T : Type} [Lean.Grind.CommRing T] (Γ : OSQ) (ιS : RHom GI S)
    (ιT : RHom GI T) (φ : RHom S T) (hφ : ∀ z, φ.f (ιS.f z) = ιT.f z) (lab : Nat → Nat)
    (ws : List (Step × List Step)) (Q : Config S) :
    sp3Inv Γ ιT lab ws (fun e => mmap φ (Q e)) = φ.f (sp3Inv Γ ιS lab ws Q) := by
  unfold sp3Inv
  rw [← sp3_tr_map, ← sp3Prod_map, List.map_map]
  congr 2
  refine List.map_congr_left fun w _ => ?_
  simp only [Function.comp, Zw_map, sp3K_map ιS ιT φ hφ]

/-! ### Homogeneity -/

theorem sp3K_smul (ι : RHom GI S) (l : Nat) (c : S) (Y : Mat S) :
    sp3K ι l (msmul c Y) = msmul c (sp3K ι l Y) := by
  funext p q
  show tr 8 (mmul 8 (mmap ι (ml_so8Gen l (8 * p + q))) (msmul c Y)) =
    c * tr 8 (mmul 8 (mmap ι (ml_so8Gen l (8 * p + q))) Y)
  rw [mmul_smul_right]; unfold tr msmul; rw [fsum_mul_left]

theorem sp3Inv_smul (Γ : OSQ) (ι : RHom GI S) (lab : Nat → Nat) (ws : List (Step × List Step))
    (t : S) (Q : Config S) :
    sp3Inv Γ ι lab ws (fun e => msmul t (Q e)) = t ^ sp3Deg ws * sp3Inv Γ ι lab ws Q := by
  have key : ∀ ws : List (Step × List Step),
      sp3Prod (ws.map fun w => sp3K ι (lab (w.1.src Γ)) (Zw Γ (fun e => msmul t (Q e)) w.1 w.2)) =
        msmul (t ^ sp3Deg ws) (sp3Prod (ws.map fun w => sp3K ι (lab (w.1.src Γ)) (Zw Γ Q w.1 w.2))) := by
    intro ws
    induction ws with
    | nil =>
      funext i j; simp only [List.map_nil, sp3Prod, sp3Deg, List.sum_nil, msmul]
      rw [Lean.Grind.Semiring.pow_zero]; grind
    | cons w ws ih =>
      simp only [List.map_cons, sp3Prod]
      rw [ih, Zw_smul, sp3K_smul, mmul_smul_left, mmul_smul_right, msmul_msmul]
      congr 1
      simp only [sp3Deg, List.map_cons, List.sum_cons]
      rw [Lean.Grind.Semiring.pow_add]; grind
  unfold sp3Inv
  rw [key]; unfold tr msmul; rw [fsum_mul_left]

/-! ### Conjugation -/

theorem sp3Prod_conj (G : Mat S) (hG : MEq 8 8 (mmul 8 (tp G) G) one)
    (hG' : MEq 8 8 (mmul 8 G (tp G)) one) :
    ∀ L : List (Mat S), MEq 8 8 (sp3Prod (L.map fun K => mmul 8 G (mmul 8 K (tp G))))
      (mmul 8 G (mmul 8 (sp3Prod L) (tp G)))
  | [] => by
    simp only [List.map_nil, sp3Prod]
    intro i hi j hj
    rw [(mmul_congr (MEq.refl _ _ G) (one_mmul 8 8 (tp G))) i hi j hj]
    exact (hG' i hi j hj).symm
  | K :: L => by
    simp only [List.map_cons, sp3Prod]
    have ih := sp3Prod_conj G hG hG' L
    refine MEq.trans (mmul_congr (MEq.refl _ _ _) ih) ?_
    -- G K Gᵀ G P Gᵀ = G K P Gᵀ
    have e1 : mmul 8 (mmul 8 G (mmul 8 K (tp G))) (mmul 8 G (mmul 8 (sp3Prod L) (tp G))) =
        mmul 8 G (mmul 8 K (mmul 8 (mmul 8 (tp G) G) (mmul 8 (sp3Prod L) (tp G)))) := by
      simp only [mmul_assoc]
    rw [e1]
    refine MEq.trans (mmul_congr (MEq.refl _ _ _) (mmul_congr (MEq.refl _ _ _)
      (mmul_congr hG (MEq.refl _ _ _)))) ?_
    refine MEq.trans (mmul_congr (MEq.refl _ _ _) (mmul_congr (MEq.refl _ _ _)
      (one_mmul 8 8 _))) ?_
    simp only [mmul_assoc]
    exact MEq.refl _ _ _

theorem sp3_tr_conj (G P : Mat S) (hG : MEq 8 8 (mmul 8 (tp G) G) one) :
    tr 8 (mmul 8 G (mmul 8 P (tp G))) = tr 8 P := by
  rw [← mmul_assoc, tr_mmul_comm, ← mmul_assoc]
  rw [tr_congr (mmul_congr hG (MEq.refl _ _ _))]
  exact tr_congr (one_mmul 8 8 P)

theorem sp3Prod_meq : ∀ {L L' : List (Mat S)}, L.length = L'.length →
    (∀ i < L.length, MEq 8 8 (L.getD i one) (L'.getD i one)) → MEq 8 8 (sp3Prod L) (sp3Prod L')
  | [], [], _, _ => MEq.refl _ _ _
  | K :: L, K' :: L', hl, h => by
    simp only [sp3Prod]
    refine mmul_congr (h 0 (by simp)) (sp3Prod_meq (by simpa using hl) fun i hi => ?_)
    have := h (i + 1) (by simp at hl ⊢; omega)
    simpa using this
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem sp3Prod_map_meq {α : Type} (ws : List α) (f g : α → Mat S)
    (h : ∀ w ∈ ws, MEq 8 8 (f w) (g w)) : MEq 8 8 (sp3Prod (ws.map f)) (sp3Prod (ws.map g)) := by
  refine sp3Prod_meq (by simp) fun i hi => ?_
  simp only [List.length_map] at hi
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_map, List.getElem?_eq_getElem hi]
  exact h _ (List.getElem_mem hi)

/-- `sp3K` is additive in the form used below. -/
theorem sp3K_eps (ι : RHom GI S) (l : Nat) (Z W : Mat S) (ε : S) :
    sp3K ι l (fun r t => Z r t + ε * W r t) =
      fun p q => sp3K ι l Z p q + ε * sp3K ι l W p q := by
  funext p q; unfold sp3K tr mmul
  rw [← fsum_mul_left, ← fsum_add]
  refine fsum_congr _ fun i _ => ?_
  rw [← fsum_mul_left, ← fsum_add]
  exact fsum_congr _ fun j _ => by grind

/-- `ρ_v(T_A)` is antisymmetric. -/
theorem sp3_vec_tp (ι : RHom GI S) (A : Nat) :
    MEq 8 8 (madd (mmul 8 (tp (mmap ι (ml_so8Gen 0 A))) one) (mmul 8 one (mmap ι (ml_so8Gen 0 A))))
      (fun _ _ => 0) := by
  intro r hr t ht
  simp only [madd]
  rw [mmul_one 8 8 _ r hr t ht, one_mmul 8 8 _ r hr t ht]
  simp only [tp, mmap]
  rw [← ι.map_add]
  show ι.f (ex_vecGen 8 A t r + ex_vecGen 8 A r t) = 0
  unfold ex_vecGen
  by_cases h1 : A / 8 ≠ A % 8 ∧ t = A / 8 ∧ r = A % 8
  · rw [if_pos h1, if_neg (fun h => by omega), if_pos ⟨h1.1, h1.2.2, h1.2.1⟩]
    rw [show (2 : GI) + -2 = 0 by decide]; exact ι.map_zero
  · rw [if_neg h1]
    by_cases h2 : A / 8 ≠ A % 8 ∧ t = A % 8 ∧ r = A / 8
    · rw [if_pos h2, if_pos ⟨h2.1, h2.2.2, h2.2.1⟩]
      rw [show (-2 : GI) + 2 = 0 by decide]; exact ι.map_zero
    · rw [if_neg h2, if_neg (fun h => h2 ⟨h.1, h.2.2, h.2.1⟩),
        if_neg (fun h => h1 ⟨h.1, h.2.2, h.2.1⟩)]
      rw [show (0 : GI) + 0 = 0 by decide]; exact ι.map_zero

/-- `(1 + εV)(1 + εV)ᵀ = 1` for antisymmetric `V`, `ε² = 0`. -/
theorem sp3_orth' (V : Mat S) {ε : S} (hε : ε * ε = 0)
    (hV : MEq 8 8 (madd (mmul 8 (tp V) one) (mmul 8 one V)) (fun _ _ => 0)) :
    MEq 8 8 (mmul 8 (madd one (msmul ε V)) (tp (madd one (msmul ε V)))) one := by
  intro i hi j hj
  have h := act_eps (d1 := 8) (d2 := 8) one V V hε hi hj
  have e : mmul 8 (madd one (msmul ε V)) (mmul 8 one (tp (madd one (msmul ε V)))) i j =
      mmul 8 (madd one (msmul ε V)) (tp (madd one (msmul ε V))) i j :=
    mmul_congr (MEq.refl _ _ _) (one_mmul 8 8 _) i hi j hj
  rw [← e, h]
  have h1 := mmul_one 8 8 V i hi j hj
  have h2 : mmul 8 one (tp V) i j = tp V i j := one_mmul 8 8 _ i hi j hj
  have h3 := hV j hj i hi
  simp only [madd] at h3
  rw [mmul_one 8 8 _ j hj i hi, one_mmul 8 8 _ j hj i hi] at h3
  rw [mmul_one 8 8 V i hi j hj, h2]
  simp only [tp] at h3 ⊢
  grind

/-- `(1 + εV)ᵀ(1 + εV) = 1` for antisymmetric `V`, `ε² = 0`. -/
theorem sp3_orth (V : Mat S) {ε : S} (hε : ε * ε = 0)
    (hV : MEq 8 8 (madd (mmul 8 (tp V) one) (mmul 8 one V)) (fun _ _ => 0)) :
    MEq 8 8 (mmul 8 (tp (madd one (msmul ε V))) (madd one (msmul ε V))) one := by
  intro i hi j hj
  have h := pres_eps (d := 8) one V hε hV i hi j hj
  rw [← h]
  exact (mmul_congr (MEq.refl _ _ _) (one_mmul 8 8 _) i hi j hj).symm

end

namespace QModel4
variable {Γ : OSQ} {fs : List Factor} {c : List SHyper} (M : QModel4 Γ fs c)

/-- **Walk data for the frame-converted invariant** at the `SO(8)` factor `a₀`. -/
structure Sp3Walks (lab : Nat → Nat) (a₀ : Nat) (ws : List (Step × List Step)) : Prop where
  ne : ws ≠ []
  fac : a₀ < fs.length ∧ fs.getD a₀ .G2 = .D 4
  inΓ : ∀ w ∈ ws, w.1.e < Γ.ne ∧ ∀ t ∈ w.2, t.e < Γ.ne
  closed : ∀ w ∈ ws, Closed Γ w.1 w.2
  node : ∀ w ∈ ws, w.1.src Γ < M.nV ∧ M.s4 (w.1.src Γ) = false ∧ Γ.so (w.1.src Γ) = true ∧
    Γ.dim (w.1.src Γ) = 8 ∧ M.slot (w.1.src Γ) = a₀ ∧ lab (w.1.src Γ) < 3 ∧
    ∀ A r s, r < 8 → s < 8 →
      (nodeM fs a₀ (M.w (w.1.src Γ))).gen A r s = ml_so8Gen (lab (w.1.src Γ)) A r s

variable {M}

theorem Sp3Walks.Zw_act {lab : Nat → Nat} {a₀ : Nat} {ws : List (Step × List Step)}
    (H : M.Sp3Walks lab a₀ ws) {S : Type} [Lean.Grind.CommRing S] (G : Nat → Mat S)
    (hG : Preserves Γ G) {Q Q' : Config S} (hQ : CfgEq Γ Q' (act Γ G Q)) {w : Step × List Step}
    (hw : w ∈ ws) :
    MEq 8 8 (Zw Γ Q' w.1 w.2)
      (mmul 8 (G (w.1.src Γ)) (mmul 8 (Zw Γ Q w.1 w.2) (tp (G (w.1.src Γ))))) := by
  have hin := H.inΓ w hw
  have hcl := H.closed w hw
  have h8 := (H.node w hw).2.2.2.1
  have h1 := Zw_cfg_congr Γ hQ w.1 w.2 hin.1 hin.2 hcl.1
  have h2 := N2.HW.Zw_act Γ G hG Q w.1 w.2 hcl.1
  rw [hcl.2, h8] at h1 h2
  exact MEq.trans h1 h2

/-- **Gauge invariance.** -/
theorem sp3_inv {lab : Nat → Nat} {a₀ : Nat} {ws : List (Step × List Step)}
    (H : M.Sp3Walks lab a₀ ws) {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) (x : Cfg S)
    (ε : S) (hε : ε * ε = 0) {a : Nat} (ha : a < fs.length) {A : Nat}
    (hA : A < ng (fs.getD a .G2)) :
    sp3Inv Γ ι lab ws (M.Qx ι (fun n κ => x n κ + ε * gact fs ι (hy c n) a A (x n) κ)) =
      sp3Inv Γ ι lab ws (M.Qx ι x) := by
  let G : Nat → Mat S := fun v => madd one (msmul ε (M.Xg ι a A v))
  have hcfg : CfgEq Γ (M.Qx ι (fun n κ => x n κ + ε * gact fs ι (hy c n) a A (x n) κ))
      (act Γ G (M.Qx ι x)) := by
    intro e he i hi j hj
    rw [M.Qx_lin ι x (fun n κ => gact fs ι (hy c n) a A (x n) κ) ε e i j,
      M.Qx_gact ι x he ha hA hi hj]
    unfold act
    rw [act_eps (M.Qx ι x e) _ _ hε hi hj]
  have hpres : Preserves Γ G := fun v => pres_eps (Pf Γ v) _ hε (M.Xg_pres ι ha hA v)
  have hZ := fun w (hw : w ∈ ws) => H.Zw_act G hpres hcfg hw
  by_cases hfa : a = a₀
  · subst hfa
    have hA64 : A < 64 := by rw [H.fac.2] at hA; exact hA
    let V : Mat S := mmap ι (ml_so8Gen 0 A)
    let GV : Mat S := madd one (msmul ε V)
    have key : ∀ w ∈ ws, MEq 8 8
        (sp3K ι (lab (w.1.src Γ)) (Zw Γ (M.Qx ι (fun n κ => x n κ +
          ε * gact fs ι (hy c n) a A (x n) κ)) w.1 w.2))
        (mmul 8 GV (mmul 8 (sp3K ι (lab (w.1.src Γ)) (Zw Γ (M.Qx ι x) w.1 w.2)) (tp GV))) := by
      intro w hw
      obtain ⟨hv, h4, hso, h8, hsl, hl, hgen⟩ := H.node w hw
      have hX : MEq 8 8 (M.Xg ι a A (w.1.src Γ)) (mmap ι (ml_so8Gen (lab (w.1.src Γ)) A)) := by
        intro r hr t ht
        show M.Xg ι a A (w.1.src Γ) r t = ι.f (ml_so8Gen (lab (w.1.src Γ)) A r t)
        simp only [Xg, hv, h4, hsl, if_true, Bool.false_eq_true, if_false]
        rw [hgen A r t hr ht]
      have hXa : ∀ r < 8, ∀ t < 8, M.Xg ι a A (w.1.src Γ) t r = - M.Xg ι a A (w.1.src Γ) r t := by
        intro r hr t ht
        have := M.Xg_pres ι ha hA (w.1.src Γ) r (by rw [h8]; exact hr) t (by rw [h8]; exact ht)
        simp only [madd] at this
        have hP : (Pf Γ (w.1.src Γ) : Mat S) = one := by simp [Pf, hso]
        rw [hP, h8, mmul_one 8 8 _ r hr t ht, one_mmul 8 8 _ r hr t ht] at this
        simp only [tp] at this
        grind
      have h1 : MEq 8 8 (Zw Γ (M.Qx ι (fun n κ => x n κ + ε * gact fs ι (hy c n) a A (x n) κ))
          w.1 w.2) (fun r t => Zw Γ (M.Qx ι x) w.1 w.2 r t + ε *
            (mmul 8 (mmap ι (ml_so8Gen (lab (w.1.src Γ)) A)) (Zw Γ (M.Qx ι x) w.1 w.2) r t -
              mmul 8 (Zw Γ (M.Qx ι x) w.1 w.2) (mmap ι (ml_so8Gen (lab (w.1.src Γ)) A)) r t)) := by
        refine MEq.trans (hZ w hw) ?_
        intro r hr t ht
        show mmul 8 (madd one (msmul ε (M.Xg ι a A (w.1.src Γ))))
          (mmul 8 (Zw Γ (M.Qx ι x) w.1 w.2) (tp (madd one (msmul ε (M.Xg ι a A (w.1.src Γ)))))) r t = _
        rw [h8] at *
        rw [act_eps _ _ _ hε hr ht]
        have e1 : mmul 8 (M.Xg ι a A (w.1.src Γ)) (Zw Γ (M.Qx ι x) w.1 w.2) r t =
            mmul 8 (mmap ι (ml_so8Gen (lab (w.1.src Γ)) A)) (Zw Γ (M.Qx ι x) w.1 w.2) r t :=
          mmul_congr hX (MEq.refl _ _ _) r hr t ht
        have e2 : mmul 8 (Zw Γ (M.Qx ι x) w.1 w.2) (tp (M.Xg ι a A (w.1.src Γ))) r t =
            - mmul 8 (Zw Γ (M.Qx ι x) w.1 w.2) (mmap ι (ml_so8Gen (lab (w.1.src Γ)) A)) r t := by
          unfold mmul; rw [← fsum_neg]
          exact fsum_congr _ fun s hs => by
            show Zw Γ (M.Qx ι x) w.1 w.2 r s * M.Xg ι a A (w.1.src Γ) t s =
              -(Zw Γ (M.Qx ι x) w.1 w.2 r s * mmap ι (ml_so8Gen (lab (w.1.src Γ)) A) s t)
            rw [hXa s hs t ht, hX s hs t ht]; grind
        rw [e1, e2]; grind
      rw [sp3K_congr ι _ h1, sp3K_eps]
      intro p hp q hq
      show sp3K ι (lab (w.1.src Γ)) (Zw Γ (M.Qx ι x) w.1 w.2) p q + ε *
          sp3K ι (lab (w.1.src Γ)) (fun r t =>
            mmul 8 (mmap ι (ml_so8Gen (lab (w.1.src Γ)) A)) (Zw Γ (M.Qx ι x) w.1 w.2) r t -
            mmul 8 (Zw Γ (M.Qx ι x) w.1 w.2) (mmap ι (ml_so8Gen (lab (w.1.src Γ)) A)) r t) p q = _
      rw [sp3K_equiv ι hl hA64 _ hp hq]
      show _ = mmul 8 (madd one (msmul ε V)) (mmul 8 (sp3K ι (lab (w.1.src Γ)) (Zw Γ (M.Qx ι x) w.1 w.2))
        (tp (madd one (msmul ε V)))) p q
      rw [act_eps _ V V hε hp hq]
      have hVa := sp3_vec_tp ι A
      have e3 : mmul 8 (sp3K ι (lab (w.1.src Γ)) (Zw Γ (M.Qx ι x) w.1 w.2)) (tp V) p q =
          - mmul 8 (sp3K ι (lab (w.1.src Γ)) (Zw Γ (M.Qx ι x) w.1 w.2)) V p q := by
        unfold mmul; rw [← fsum_neg]
        exact fsum_congr _ fun s hs => by
          have := hVa s hs q hq
          simp only [madd] at this
          rw [mmul_one 8 8 _ s hs q hq, one_mmul 8 8 _ s hs q hq] at this
          simp only [tp] at this ⊢
          grind
      rw [e3]; show _ = _ + ε * (mmul 8 V _ p q + _); grind
    unfold sp3Inv
    rw [tr_congr (sp3Prod_map_meq ws _ _ key)]
    rw [show (ws.map fun w => mmul 8 GV (mmul 8 (sp3K ι (lab (w.1.src Γ))
        (Zw Γ (M.Qx ι x) w.1 w.2)) (tp GV))) =
        (ws.map fun w => sp3K ι (lab (w.1.src Γ)) (Zw Γ (M.Qx ι x) w.1 w.2)).map
          (fun K => mmul 8 GV (mmul 8 K (tp GV))) by rw [List.map_map]; rfl]
    rw [tr_congr (sp3Prod_conj GV (sp3_orth V hε (sp3_vec_tp ι A)) (sp3_orth' V hε (sp3_vec_tp ι A)) _)]
    exact sp3_tr_conj GV _ (sp3_orth V hε (sp3_vec_tp ι A))
  · refine sp3Inv_congr Γ ι lab ws fun w hw => ?_
    obtain ⟨hv, h4, hso, h8, hsl, hl, hgen⟩ := H.node w hw
    refine MEq.trans (hZ w hw) ?_
    have hX0 : M.Xg ι a A (w.1.src Γ) = fun _ _ => 0 := by
      funext r t; simp only [Xg, hv, h4, if_true, Bool.false_eq_true, if_false]
      rw [if_neg (by rw [hsl]; exact Ne.symm hfa)]
    show MEq 8 8 (mmul 8 (madd one (msmul ε (M.Xg ι a A (w.1.src Γ))))
      (mmul 8 (Zw Γ (M.Qx ι x) w.1 w.2) (tp (madd one (msmul ε (M.Xg ι a A (w.1.src Γ)))))))
      (Zw Γ (M.Qx ι x) w.1 w.2)
    intro r hr t ht
    rw [act_eps _ _ _ hε hr ht, hX0, mmul_zero_left]
    have : mmul 8 (Zw Γ (M.Qx ι x) w.1 w.2) (tp (fun _ _ => (0 : S))) = fun _ _ => 0 :=
      mmul_zero_right _ _
    rw [this]; grind

variable (M)

/-- **The certificate.** -/
noncomputable def sp3_cert {lab : Nat → Nat} {a₀ : Nat} {ws : List (Step × List Step)}
    (H : M.Sp3Walks lab a₀ ws) (Q : Config GI) (hne : sp3Inv Γ (RHom.id GI) lab ws Q ≠ 0)
    (hflat : M.NodeFlat Q) : HiggsCert fs c where
  P := fun S _ ι x => sp3Inv Γ ι lab ws (M.Qx ι x)
  deg := sp3Deg ws
  q := M.qstar Q
  deg_pos := by
    obtain ⟨w, ws', rfl⟩ := List.exists_cons_of_ne_nil H.ne
    simp [sp3Deg]; omega
  nat := fun S T _ _ ιS ιT φ hφ x => by
    show sp3Inv Γ ιT lab ws (M.Qx ιT (fun n κ => φ.f (x n κ))) =
      φ.f (sp3Inv Γ ιS lab ws (M.Qx ιS x))
    rw [M.Qx_map ιS ιT φ hφ x, sp3Inv_map Γ ιS ιT φ hφ]
  loc := fun S _ ι x y h => by
    refine sp3Inv_congr Γ ι lab ws fun w hw => ?_
    have hin := H.inΓ w hw
    have hcl := H.closed w hw
    have := Zw_cfg_congr Γ (M.Qx_loc ι x y h) w.1 w.2 hin.1 hin.2 hcl.1
    rw [hcl.2, (H.node w hw).2.2.2.1] at this
    exact this
  inv := fun S _ ι x ε hε a ha A hA => sp3_inv H ι x ε hε ha hA
  hom := fun S _ ι x t => by
    show sp3Inv Γ ι lab ws (M.Qx ι (fun n κ => t * x n κ)) =
      t ^ sp3Deg ws * sp3Inv Γ ι lab ws (M.Qx ι x)
    rw [M.Qx_smul ι t x, sp3Inv_smul]
  supp := M.qstar_supp Q
  flat := fun a ha A hA => by rw [M.mu_qstar Q ha hA, hflat a ha A hA]; grind
  ne := by
    show sp3Inv Γ (RHom.id GI) lab ws (M.Qx (RHom.id GI) (M.qstar Q)) ≠ 0
    have e : sp3Inv Γ (RHom.id GI) lab ws (M.Qx (RHom.id GI) (M.qstar Q)) =
        sp3Inv Γ (RHom.id GI) lab ws (fun e => msmul gi2 (Q e)) := by
      refine sp3Inv_congr Γ _ lab ws fun w hw => ?_
      have hin := H.inΓ w hw
      have hcl := H.closed w hw
      have := Zw_cfg_congr Γ (M.Qx_qstar Q) w.1 w.2 hin.1 hin.2 hcl.1
      rw [hcl.2, (H.node w hw).2.2.2.1] at this
      exact this
    rw [e, sp3Inv_smul]
    exact gi2_pow_mul_ne _ hne

theorem sp3_hasWitness {lab : Nat → Nat} {a₀ : Nat} {ws : List (Step × List Step)}
    (H : M.Sp3Walks lab a₀ ws) (Q : Config GI) (hne : sp3Inv Γ (RHom.id GI) lab ws Q ≠ 0)
    (hflat : M.NodeFlat Q) : HasHiggsWitness fs c :=
  ⟨M.sp3_cert H Q hne hflat⟩

end QModel4

end N2.HU
