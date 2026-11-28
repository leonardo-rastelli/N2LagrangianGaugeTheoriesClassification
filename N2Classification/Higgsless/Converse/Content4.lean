import N2Classification.Higgsless.Converse.Span5
import N2Classification.Higgsless.Upper.So4.Main

/-!
# The converse on contents with `SO(4)` nodes (`cvc4_`)

The analogue of `Converse/Content.lean` for `QModel4` (`Upper/So4/`): an `SO(4)` node of the quiver
sits at two `SU(2)` factors, and the reading map `Qx` carries the factor `1 + i` on ordinary
edges and the change of basis `so4C` on `SO(4)` edges, so that `qstar (Qx q) = 2i · q` on the
valid coordinates (`QModel4.cvc_agree`).  With `mu_smul` (the F-terms are quadratic) and
`QModel4.mu_qstar`, an F-flat point of the content gives an F-flat configuration of the quiver
(`QModel4.cvc_flat`); at an `SO(4)` node the generators `so4Xb`, `so4Xc` of the two `SU(2)`s
detect an antisymmetric `4 × 4` matrix (`cvc_span_so4`).

`QModel4.Whole`, `CvFFT4`, `CvClassical4`: the presentation hypotheses and the classical input in
this setting (the same classical theorem as `CvClassical`); `QModel4.cv_noWitness`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

theorem tsum_mul_left' {S : Type} [Lean.Grind.CommRing S] :
    ∀ (k : Nat) (d : Nat → Nat) (t : S) (f : (Nat → Nat) → S),
      tsum k d (fun κ => t * f κ) = t * tsum k d f
  | 0, _, _, _ => rfl
  | k + 1, d, t, f => by
    show fsum (d k) (fun i => tsum k d (fun κ => t * f (upd κ k i))) =
      t * fsum (d k) (fun i => tsum k d (fun κ => f (upd κ k i)))
    rw [← fsum_mul_left]
    exact fsum_congr _ (fun i _ => tsum_mul_left' k d t _)

open Classical in
/-- **The content F-terms are quadratic.** -/
theorem mu_smul (fs : List Factor) (c : List SHyper) (t : GI) (x : Cfg GI) (a A : Nat) :
    mu fs c (fun n κ => t * x n κ) a A = t * t * mu fs c x a A := by
  unfold mu
  rw [← fsum_mul_left]
  refine fsum_congr _ (fun n _ => ?_)
  by_cases hm : Modelled fs (c.getD n ⟨[], false⟩)
  · rw [if_pos hm, if_pos hm]
    have hg : ∀ μ, gact fs (RHom.id GI) (c.getD n ⟨[], false⟩) a A (fun κ => t * x n κ) μ =
        t * gact fs (RHom.id GI) (c.getD n ⟨[], false⟩) a A (x n) μ := by
      intro μ
      unfold gact
      rw [← fsum_mul_left]
      exact fsum_congr _ (fun j _ => by grind)
    unfold hpair
    rw [← tsum_mul_left']
    refine tsum_congr _ _ (fun κ => ?_)
    rw [← tsum_mul_left']
    refine tsum_congr _ _ (fun μ => ?_)
    rw [hg μ]; grind
  · rw [if_neg hm, if_neg hm]; grind

theorem cvc_gi2_ne {z : GI} (h : gi2 * z = 0) : z = 0 := by
  have h1 : (0 : Int) * z.re - 2 * z.im = 0 := congrArg GI.re h
  have h2 : (0 : Int) * z.im + 2 * z.re = 0 := congrArg GI.im h
  ext
  · show z.re = 0; omega
  · show z.im = 0; omega

theorem so4_VC : MEq 4 4 (mmul 4 so4V so4C) (msmul gi2 one) := by
  unfold MEq; decide +kernel

theorem cvc_so4Xb_1 : so4Xb 1 0 0 = 0 ∧ so4Xb 1 0 1 = 0 ∧ so4Xb 1 0 2 = 1 ∧ so4Xb 1 0 3 = 0 ∧ so4Xb 1 1 0 = 0 ∧ so4Xb 1 1 1 = 0 ∧ so4Xb 1 1 2 = 0 ∧ so4Xb 1 1 3 = (-1) ∧ so4Xb 1 2 0 = (-1) ∧ so4Xb 1 2 1 = 0 ∧ so4Xb 1 2 2 = 0 ∧ so4Xb 1 2 3 = 0 ∧ so4Xb 1 3 0 = 0 ∧ so4Xb 1 3 1 = 1 ∧ so4Xb 1 3 2 = 0 ∧ so4Xb 1 3 3 = 0 := by decide

theorem cvc_so4Xb_2 : so4Xb 2 0 0 = 0 ∧ so4Xb 2 0 1 = 0 ∧ so4Xb 2 0 2 = 0 ∧ so4Xb 2 0 3 = 1 ∧ so4Xb 2 1 0 = 0 ∧ so4Xb 2 1 1 = 0 ∧ so4Xb 2 1 2 = 1 ∧ so4Xb 2 1 3 = 0 ∧ so4Xb 2 2 0 = 0 ∧ so4Xb 2 2 1 = (-1) ∧ so4Xb 2 2 2 = 0 ∧ so4Xb 2 2 3 = 0 ∧ so4Xb 2 3 0 = (-1) ∧ so4Xb 2 3 1 = 0 ∧ so4Xb 2 3 2 = 0 ∧ so4Xb 2 3 3 = 0 := by decide

theorem cvc_so4Xb_5 : so4Xb 5 0 0 = 0 ∧ so4Xb 5 0 1 = 1 ∧ so4Xb 5 0 2 = 0 ∧ so4Xb 5 0 3 = 0 ∧ so4Xb 5 1 0 = (-1) ∧ so4Xb 5 1 1 = 0 ∧ so4Xb 5 1 2 = 0 ∧ so4Xb 5 1 3 = 0 ∧ so4Xb 5 2 0 = 0 ∧ so4Xb 5 2 1 = 0 ∧ so4Xb 5 2 2 = 0 ∧ so4Xb 5 2 3 = 1 ∧ so4Xb 5 3 0 = 0 ∧ so4Xb 5 3 1 = 0 ∧ so4Xb 5 3 2 = (-1) ∧ so4Xb 5 3 3 = 0 := by decide

theorem cvc_so4Xc_1 : so4Xc 1 0 0 = 0 ∧ so4Xc 1 0 1 = ((2) * GI.I) ∧ so4Xc 1 0 2 = 3 ∧ so4Xc 1 0 3 = ((2) * GI.I) ∧ so4Xc 1 1 0 = ((-2) * GI.I) ∧ so4Xc 1 1 1 = 0 ∧ so4Xc 1 1 2 = ((-2) * GI.I) ∧ so4Xc 1 1 3 = 3 ∧ so4Xc 1 2 0 = (-3) ∧ so4Xc 1 2 1 = ((2) * GI.I) ∧ so4Xc 1 2 2 = 0 ∧ so4Xc 1 2 3 = ((-2) * GI.I) ∧ so4Xc 1 3 0 = ((-2) * GI.I) ∧ so4Xc 1 3 1 = (-3) ∧ so4Xc 1 3 2 = ((2) * GI.I) ∧ so4Xc 1 3 3 = 0 := by decide

theorem cvc_so4Xc_2 : so4Xc 2 0 0 = 0 ∧ so4Xc 2 0 1 = (-1) ∧ so4Xc 2 0 2 = ((2) * GI.I) ∧ so4Xc 2 0 3 = (-2) ∧ so4Xc 2 1 0 = 1 ∧ so4Xc 2 1 1 = 0 ∧ so4Xc 2 1 2 = 2 ∧ so4Xc 2 1 3 = ((2) * GI.I) ∧ so4Xc 2 2 0 = ((-2) * GI.I) ∧ so4Xc 2 2 1 = (-2) ∧ so4Xc 2 2 2 = 0 ∧ so4Xc 2 2 3 = 1 ∧ so4Xc 2 3 0 = 2 ∧ so4Xc 2 3 1 = ((-2) * GI.I) ∧ so4Xc 2 3 2 = (-1) ∧ so4Xc 2 3 3 = 0 := by decide

theorem cvc_so4Xc_5 : so4Xc 5 0 0 = 0 ∧ so4Xc 5 0 1 = 2 ∧ so4Xc 5 0 2 = ((-2) * GI.I) ∧ so4Xc 5 0 3 = 1 ∧ so4Xc 5 1 0 = (-2) ∧ so4Xc 5 1 1 = 0 ∧ so4Xc 5 1 2 = (-1) ∧ so4Xc 5 1 3 = ((-2) * GI.I) ∧ so4Xc 5 2 0 = ((2) * GI.I) ∧ so4Xc 5 2 1 = 1 ∧ so4Xc 5 2 2 = 0 ∧ so4Xc 5 2 3 = (-2) ∧ so4Xc 5 3 0 = (-1) ∧ so4Xc 5 3 1 = ((2) * GI.I) ∧ so4Xc 5 3 2 = 2 ∧ so4Xc 5 3 3 = 0 := by decide

theorem cvc_gi_six {x : GI} (h : 6 * x = 0) : x = 0 := by
  have h1 : (6 : Int) * x.re - 0 * x.im = 0 := congrArg GI.re h
  have h2 : (6 : Int) * x.im + 0 * x.re = 0 := congrArg GI.im h
  ext
  · show x.re = 0; omega
  · show x.im = 0; omega
theorem cvc_eq_of_sub {x y : GI} (h : x - y = 0) : x = y := by grind
theorem cvc_neg_of_add {x y : GI} (h : x + y = 0) : -x = y := by grind

theorem cvc_fro4_anti (K X : Mat GI) (hX : ∀ i j, X j i = - X i j) : fro 4 K X =
    (K 0 1 - K 1 0) * X 0 1 + (K 0 2 - K 2 0) * X 0 2 + (K 0 3 - K 3 0) * X 0 3 +
    (K 1 2 - K 2 1) * X 1 2 + (K 1 3 - K 3 1) * X 1 3 + (K 2 3 - K 3 2) * X 2 3 := by
  have z0 : X 0 0 = 0 := cvc_gi_two (by have := hX 0 0; grind)
  have z1 : X 1 1 = 0 := cvc_gi_two (by have := hX 1 1; grind)
  have z2 : X 2 2 = 0 := cvc_gi_two (by have := hX 2 2; grind)
  have z3 : X 3 3 = 0 := cvc_gi_two (by have := hX 3 3; grind)
  rw [cvc_fro4, z0, z1, z2, z3, hX 0 1, hX 0 2, hX 0 3, hX 1 2, hX 1 3, hX 2 3]
  grind

theorem cvc_so4Xb_eq1 (X : Mat GI) (hX : ∀ i j, X j i = - X i j) (h : fro 4 (so4Xb 1) X = 0) :
    (0) * X 0 1 + (2) * X 0 2 + (0) * X 0 3 + (0) * X 1 2 + (-2) * X 1 3 + (0) * X 2 3 = 0 := by
  rw [cvc_fro4_anti _ X hX] at h
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ := cvc_so4Xb_1
  rw [h01, h10, h02, h20, h03, h30, h12, h21, h13, h31, h23, h32] at h
  rw [← h]; grind

theorem cvc_so4Xb_eq2 (X : Mat GI) (hX : ∀ i j, X j i = - X i j) (h : fro 4 (so4Xb 2) X = 0) :
    (0) * X 0 1 + (0) * X 0 2 + (2) * X 0 3 + (2) * X 1 2 + (0) * X 1 3 + (0) * X 2 3 = 0 := by
  rw [cvc_fro4_anti _ X hX] at h
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ := cvc_so4Xb_2
  rw [h01, h10, h02, h20, h03, h30, h12, h21, h13, h31, h23, h32] at h
  rw [← h]; grind

theorem cvc_so4Xb_eq5 (X : Mat GI) (hX : ∀ i j, X j i = - X i j) (h : fro 4 (so4Xb 5) X = 0) :
    (2) * X 0 1 + (0) * X 0 2 + (0) * X 0 3 + (0) * X 1 2 + (0) * X 1 3 + (2) * X 2 3 = 0 := by
  rw [cvc_fro4_anti _ X hX] at h
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ := cvc_so4Xb_5
  rw [h01, h10, h02, h20, h03, h30, h12, h21, h13, h31, h23, h32] at h
  rw [← h]; grind

theorem cvc_so4Xc_eq1 (X : Mat GI) (hX : ∀ i j, X j i = - X i j) (h : fro 4 (so4Xc 1) X = 0) :
    ((4) * GI.I) * X 0 1 + (6) * X 0 2 + ((4) * GI.I) * X 0 3 + ((-4) * GI.I) * X 1 2 + (6) * X 1 3 + ((-4) * GI.I) * X 2 3 = 0 := by
  rw [cvc_fro4_anti _ X hX] at h
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ := cvc_so4Xc_1
  rw [h01, h10, h02, h20, h03, h30, h12, h21, h13, h31, h23, h32] at h
  rw [← h]; grind

theorem cvc_so4Xc_eq2 (X : Mat GI) (hX : ∀ i j, X j i = - X i j) (h : fro 4 (so4Xc 2) X = 0) :
    (-2) * X 0 1 + ((4) * GI.I) * X 0 2 + (-4) * X 0 3 + (4) * X 1 2 + ((4) * GI.I) * X 1 3 + (2) * X 2 3 = 0 := by
  rw [cvc_fro4_anti _ X hX] at h
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ := cvc_so4Xc_2
  rw [h01, h10, h02, h20, h03, h30, h12, h21, h13, h31, h23, h32] at h
  rw [← h]; grind

theorem cvc_so4Xc_eq5 (X : Mat GI) (hX : ∀ i j, X j i = - X i j) (h : fro 4 (so4Xc 5) X = 0) :
    (4) * X 0 1 + ((-4) * GI.I) * X 0 2 + (2) * X 0 3 + (-2) * X 1 2 + ((-4) * GI.I) * X 1 3 + (-4) * X 2 3 = 0 := by
  rw [cvc_fro4_anti _ X hX] at h
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ := cvc_so4Xc_5
  rw [h01, h10, h02, h20, h03, h30, h12, h21, h13, h31, h23, h32] at h
  rw [← h]; grind

/-- The linear system of the six generators: `a = X₀₁, b = X₀₂, c = X₀₃, d = X₁₂, e = X₁₃,
f = X₂₃`. -/
theorem cvc_so4_lin (a b c d e f : GI)
    (h0 : (0) * a + (2) * b + (0) * c + (0) * d + (-2) * e + (0) * f = 0) (h1 : (0) * a + (0) * b + (2) * c + (2) * d + (0) * e + (0) * f = 0) (h2 : (2) * a + (0) * b + (0) * c + (0) * d + (0) * e + (2) * f = 0) (h3 : ((4) * GI.I) * a + (6) * b + ((4) * GI.I) * c + ((-4) * GI.I) * d + (6) * e + ((-4) * GI.I) * f = 0) (h4 : (-2) * a + ((4) * GI.I) * b + (-4) * c + (4) * d + ((4) * GI.I) * e + (2) * f = 0) (h5 : (4) * a + ((-4) * GI.I) * b + (2) * c + (-2) * d + ((-4) * GI.I) * e + (-4) * f = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have hI := cvc_I_sq
  have r1 : b - e = 0 := cvc_gi_two (by grind)
  have r2 : c + d = 0 := cvc_gi_two (by grind)
  have r3 : a + f = 0 := cvc_gi_two (by grind)
  have e1 : b = e := cvc_eq_of_sub r1
  have d1 : -c = d := cvc_neg_of_add r2
  have f1 : -a = f := cvc_neg_of_add r3
  subst e1 d1 f1
  have c1 : 4 * GI.I * a + 6 * b + 4 * GI.I * c = 0 := cvc_gi_two (by grind)
  have c2 : -(2 * a) + 4 * GI.I * b - 4 * c = 0 := cvc_gi_two (by grind)
  have c5 : 4 * a - 4 * GI.I * b + 2 * c = 0 := cvc_gi_two (by grind)
  clear h0 h1 h2 h3 h4 h5 r1 r2 r3
  have hac : a - c = 0 := cvc_gi_two (by grind)
  have ac : a = c := cvc_eq_of_sub hac
  subst ac
  have za : a = 0 := by
    have m1 := congrArg (HMul.hMul (2 * GI.I : GI)) c1
    have m5 := congrArg (HMul.hMul (3 : GI)) c5
    exact cvc_gi_two (cvc_gi_two (by grind))
  subst za
  have zb : b = 0 := cvc_gi_six (by grind)
  subst zb
  refine ⟨rfl, rfl, rfl, ?_, rfl, ?_⟩ <;> decide

/-- **`SO(4) = SU(2) × SU(2)`**: the generators of the two factors detect an antisymmetric
`4 × 4` matrix. -/
theorem cvc_span_so4 (X : Mat GI) (hX : ∀ i j, X j i = - X i j)
    (hb : ∀ A < 9, fro 4 (so4Xb A) X = 0) (hc : ∀ A < 9, fro 4 (so4Xc A) X = 0) :
    ∀ i < 4, ∀ j < 4, X i j = 0 := by
  obtain ⟨z01, z02, z03, z12, z13, z23⟩ := cvc_so4_lin (X 0 1) (X 0 2) (X 0 3) (X 1 2) (X 1 3) (X 2 3)
    (cvc_so4Xb_eq1 X hX (hb 1 (by omega))) (cvc_so4Xb_eq2 X hX (hb 2 (by omega)))
    (cvc_so4Xb_eq5 X hX (hb 5 (by omega))) (cvc_so4Xc_eq1 X hX (hc 1 (by omega)))
    (cvc_so4Xc_eq2 X hX (hc 2 (by omega))) (cvc_so4Xc_eq5 X hX (hc 5 (by omega)))
  have z00 : X 0 0 = 0 := cvc_gi_two (by have := hX 0 0; grind)
  have z11 : X 1 1 = 0 := cvc_gi_two (by have := hX 1 1; grind)
  have z22 : X 2 2 = 0 := cvc_gi_two (by have := hX 2 2; grind)
  have z33 : X 3 3 = 0 := cvc_gi_two (by have := hX 3 3; grind)
  intro i hi j hj
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
  first | assumption | (rw [hX]; grind)

namespace QModel4
variable {Γ : OSQ} {fs : List Factor} {c : List SHyper} (M : QModel4 Γ fs c)

/-- **`qstar (Qx q) = 2i · q`** on the valid coordinates, if every hyper is an edge. -/
theorem cvc_agree (hcov : ∀ n < c.length, ∃ e < Γ.ne, M.he e = n) (q : Cfg GI) :
    ∀ n < c.length, Modelled fs (c.getD n ⟨[], false⟩) →
      ∀ κ, ValidIdx fs (c.getD n ⟨[], false⟩) κ →
        gi2 * q n κ = M.qstar (M.Qx (RHom.id GI) q) n κ := by
  intro n hn _ κ hκ
  obtain ⟨e, he, rfl⟩ := hcov n hn
  cases h4 : M.s4 (Γ.eso e)
  · rw [M.qstar_at _ he hκ, h4]
    simp only [Bool.false_eq_true, if_false]
    rw [M.Qx_en (RHom.id GI) q he h4]
    have hk : k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) (κ (M.slot (Γ.eso e)))
        (κ (M.slot (Γ.esp e))) = κ := by
      funext b
      by_cases h2 : b = M.slot (Γ.esp e)
      · rw [h2, QModel.k2_snd]
      · by_cases h1 : b = M.slot (Γ.eso e)
        · rw [h1, QModel.k2_fst (M.ends e he)]
        · rw [QModel.k2_other h1 h2]
          by_cases hb : b < fs.length
          · have := hκ.1 b hb
            rw [show hd fs (c.getD (M.he e) ⟨[], false⟩) b = 1 from
              M.hd_other he hb h1 h2 (fun h => by rw [h4] at h; cases h)] at this
            omega
          · exact (hκ.2 b (by omega)).symm
    show gi2 * q (M.he e) κ = gi11 * (gi11 * M.Rn q e (κ (M.slot (Γ.eso e))) (κ (M.slot (Γ.esp e))))
    unfold Rn
    rw [hk, ← gi11_sq]; grind
  · rw [M.qstar_at _ he hκ, h4]
    simp only [if_true]
    rw [M.Qx_e4 (RHom.id GI) q he h4]
    obtain ⟨hbc, hbs, hcs⟩ := M.e4_ne he h4
    have hok := M.s4_ok _ (M.bnd e he).1 h4
    have hb2 : κ (M.slot (Γ.eso e)) < 2 := by
      have := hκ.1 _ hok.2.2.1
      rw [show hd fs (c.getD (M.he e) ⟨[], false⟩) (M.slot (Γ.eso e)) = 2 from M.hd_b he h4] at this
      exact this
    have hc2 : κ (M.slot2 (Γ.eso e)) < 2 := by
      have := hκ.1 _ hok.2.2.2.1
      rw [show hd fs (c.getD (M.he e) ⟨[], false⟩) (M.slot2 (Γ.eso e)) = 2 from M.hd_c he h4] at this
      exact this
    generalize hp : 2 * κ (M.slot (Γ.eso e)) + κ (M.slot2 (Γ.eso e)) = p
    have hp4 : p < 4 := by omega
    have hk : M.j4 e p (κ (M.slot (Γ.esp e))) = κ := by
      funext b
      by_cases h3 : b = M.slot (Γ.esp e)
      · rw [h3, M.j4_s]
      · by_cases h1 : b = M.slot (Γ.eso e)
        · rw [h1, M.j4_b he h4]; omega
        · by_cases h2 : b = M.slot2 (Γ.eso e)
          · rw [h2, M.j4_c he h4]; omega
          · show k3 _ _ _ _ _ _ b = κ b
            rw [k3_other h1 h2 h3]
            by_cases hb : b < fs.length
            · have := hκ.1 b hb
              rw [show hd fs (c.getD (M.he e) ⟨[], false⟩) b = 1 from
                M.hd_other he hb h1 h3 (fun _ => h2)] at this
              omega
            · exact (hκ.2 b (by omega)).symm
    have hC : mmap (RHom.id GI) so4C = so4C := rfl
    rw [hC, ← mmul_assoc]
    show gi2 * q (M.he e) κ = fsum 4 (fun l => mmul 4 so4V so4C p l * M.R4 q e l (κ (M.slot (Γ.esp e))))
    rw [fsum_single hp4 (fun l hl hne => by
      rw [so4_VC p hp4 l hl]; unfold msmul one; rw [if_neg (Ne.symm hne)]; grind)]
    rw [so4_VC p hp4 p hp4]
    unfold msmul one R4
    rw [if_pos rfl, hk]; grind

/-- **`M` presents the whole content as the quiver `Γ` with its full gauge group** (the analogue of
`QModel.Whole`): every node is one factor, or two `SU(2)` factors at an `SO(4)` node; different
nodes use different factors; every hyper is an edge; the spanning sets detect the moment matrices
(at an `SO(4)` node this is `cvc_span_so4`). -/
def Whole : Prop :=
  (∀ v < M.nV, M.slot v < fs.length) ∧
  (∀ v < M.nV, ∀ v' < M.nV, M.slot v = M.slot v' → v = v') ∧
  (∀ v < M.nV, ∀ v' < M.nV, M.s4 v = true → M.s4 v' = true → M.slot2 v = M.slot2 v' → v = v') ∧
  (∀ v < M.nV, ∀ v' < M.nV, M.s4 v' = true → M.slot v ≠ M.slot2 v') ∧
  (∀ n < c.length, ∃ e < Γ.ne, M.he e = n) ∧
  (∀ v < M.nV, M.s4 v = false → ∀ X : Mat GI,
    (∀ i j, X j i = if Γ.so v then - X i j else X i j) →
    (∀ A < ng (fs.getD (M.slot v) .G2), fro (Γ.dim v) (M.Kn v A) X = 0) →
    ∀ i < Γ.dim v, ∀ j < Γ.dim v, X i j = 0)

/-- **A flat point of the content gives a flat configuration of the quiver.** -/
theorem cvc_flat (hW : M.Whole) {q : Cfg GI} (hq : FFlatC fs c q) :
    FFlat Γ (M.Qx (RHom.id GI) q) := by
  obtain ⟨hreal, hsinj, hinj2, hdis, hcov, hspan⟩ := hW
  have hQ : ∀ a' < fs.length, ∀ A < ng (fs.getD a' .G2),
      M.NF (M.Qx (RHom.id GI) q) a' A = 0 := by
    intro a' ha' A hA
    have h1 := hq a' ha' A hA
    have h2 := mu_smul fs c gi2 q a' A
    have h3 := mu_loc fs c (fun n κ => gi2 * q n κ) _ (M.cvc_agree hcov q) ha' A
    rw [M.mu_qstar _ ha' hA] at h3
    exact cvc_gi2_ne (by rw [← h3, h2, h1]; grind)
  intro v a ha b hb
  by_cases hv : v < M.nV
  · cases h4 : M.s4 v
    · refine hspan v hv h4 (mom Γ (M.Qx (RHom.id GI) q) v)
        (fun i j => cvc_mom_symm M.wf _ v i j) (fun A hA => ?_) a ha b hb
      have h := hQ (M.slot v) (hreal v hv) A hA
      unfold NF at h
      rw [fsum_single hv (fun v' hv' hne => by
        rw [if_neg (fun h => hne (hsinj v' hv' v hv h)),
          if_neg (fun h => hdis v hv v' hv' h.1 h.2.symm)]; grind)] at h
      rw [if_pos rfl, if_neg (fun h => by rw [h4] at h; cases h.1)] at h
      rw [← h]; grind
    · obtain ⟨hso, hdim, hs1, hs2, hne12, hA1, hA2⟩ := M.s4_ok v hv h4
      rw [hdim] at ha hb
      refine cvc_span_so4 (mom Γ (M.Qx (RHom.id GI) q) v) (fun i j => ?_) (fun A hA => ?_)
        (fun A hA => ?_) a ha b hb
      · have := cvc_mom_symm M.wf (M.Qx (RHom.id GI) q) v i j
        rw [hso] at this; simpa using this
      · have h := hQ (M.slot v) hs1 A (by rw [hA1]; exact hA)
        unfold NF at h
        rw [fsum_single hv (fun v' hv' hne => by
          rw [if_neg (fun h => hne (hsinj v' hv' v hv h)),
            if_neg (fun h => hdis v hv v' hv' h.1 h.2.symm)]; grind)] at h
        rw [if_pos rfl, if_neg (fun h => hne12 h.2.symm)] at h
        unfold Kn at h
        rw [h4, hdim] at h
        simp only [if_true] at h
        rw [← h]; grind
      · have h := hQ (M.slot2 v) hs2 A (by rw [hA2]; exact hA)
        unfold NF at h
        rw [fsum_single hv (fun v' hv' hne => by
          rw [if_neg (fun h => hdis v' hv' v hv h4 h),
            if_neg (fun h => hne (hinj2 v' hv' v hv h.1 h4 h.2))]; grind)] at h
        rw [if_neg hne12, if_pos ⟨h4, rfl⟩, hdim] at h
        rw [← h]; grind
  · unfold mom
    refine fsum_eq_zero _ (fun e he => ?_)
    unfold emom
    rw [if_neg (fun h => hv (by rw [← h]; exact (M.bnd e he).1)),
      if_neg (fun h => hv (by rw [← h]; exact (M.bnd e he).2))]
    grind

end QModel4

/-- **The classical input for a quiver with `SO(4)` nodes** (as `CvFFT`). -/
def CvFFT4 {Γ : OSQ} {fs : List Factor} {c : List SHyper} (M : QModel4 Γ fs c) : Prop :=
  ∀ (P : InvFun) (deg : Nat), 0 < deg →
    (∀ (S T : Type) [Lean.Grind.CommRing S] [Lean.Grind.CommRing T] (ιS : RHom GI S)
      (ιT : RHom GI T) (φ : RHom S T), (∀ z, φ.f (ιS.f z) = ιT.f z) →
      ∀ x : Cfg S, P T ιT (fun n κ => φ.f (x n κ)) = φ.f (P S ιS x)) →
    (∀ (S : Type) [Lean.Grind.CommRing S] (ι : RHom GI S) (x y : Cfg S),
      (∀ n < c.length, Modelled fs (c.getD n ⟨[], false⟩) →
        ∀ κ, ValidIdx fs (c.getD n ⟨[], false⟩) κ → x n κ = y n κ) →
      P S ι x = P S ι y) →
    (∀ (S : Type) [Lean.Grind.CommRing S] (ι : RHom GI S) (x : Cfg S) (ε : S), ε * ε = 0 →
      ∀ a < fs.length, ∀ A < ng (fs.getD a .G2),
        P S ι (fun n κ => x n κ + ε * gact fs ι (c.getD n ⟨[], false⟩) a A (x n) κ) = P S ι x) →
    (∀ (S : Type) [Lean.Grind.CommRing S] (ι : RHom GI S) (x : Cfg S) (t : S),
      P S ι (fun n κ => t * x n κ) = t ^ deg * P S ι x) →
    ∀ x : Cfg GI,
      (∀ (v : Nat) (p : List Step), p ≠ [] → cvWalk Γ v p → cvEnd Γ v p = v →
        ∃ k, MEq (Γ.dim v) (Γ.dim v)
          (mpow (Γ.dim v) (cvP Γ (M.Qx (RHom.id GI) x) p) k) zm) →
      P GI (RHom.id GI) x = 0

/-- **The classical input, for all quivers with `SO(4)` nodes** (the same classical theorem as
`CvClassical`: `SO(4) = SU(2) × SU(2)` acts on its node as the full `so(4)`). -/
def CvClassical4 : Prop :=
  ∀ (Γ : OSQ) (fs : List Factor) (c : List SHyper) (M : QModel4 Γ fs c), M.Whole → CvFFT4 M

/-- **A quiver-shaped content with `SO(4)` nodes and vanishing long paths has no Higgs witness**
(assuming `CvFFT4 M`). -/
theorem QModel4.cv_noWitness {Γ : OSQ} {fs : List Factor} {c : List SHyper} (M : QModel4 Γ fs c)
    (hW : M.Whole) (L : Nat)
    (hL : ∀ Q : Config GI, FFlat Γ Q → ∀ (p : List Step) (v : Nat), cvWalk Γ v p →
      L ≤ p.length → MEq (Γ.dim v) (Γ.dim (cvEnd Γ v p)) (cvP Γ Q p) zm)
    (hF : CvFFT4 M) : ¬ HasHiggsWitness fs c := by
  rintro ⟨C⟩
  have hflat := M.cvc_flat hW C.flat
  exact C.ne (hF C.P C.deg C.deg_pos C.nat C.loc C.inv C.hom C.q (fun v p hp hw hc =>
    ⟨L, cv_closed_nilpotent Γ _ L (hL _ hflat) v p hp hw hc⟩))

end N2.HU
