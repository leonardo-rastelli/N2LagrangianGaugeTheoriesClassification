import N2Classification.Higgsless.Upper.Bridge
import N2Classification.Higgsless.Upper.RoleModel

/-!
# Node models of the orthosymplectic roles (`cov_`)

For a role `ρ` of [BT] (`soV N`, `uspF m`, `so7S`) played by the weight `w` of an admissible
factor `f`, the model `irrepOf f w` has the dimension of the role, the form `δ` (`SO`-type) or
`Jm` (`USp`-type), and its spanning set preserves the form (`cov_role_model`). These are exactly
the node fields `ndim`, `nform`, `npres` of a `QModel` (`Upper/Bridge.lean`).

* `cov_pres_one`, `cov_pres_J`: reduction of "the generators preserve `δ`/`J`" to an entrywise
  identity (antisymmetry, resp. `-σ(s) G(p s, r) + σ(r) G(p r, s) = 0`).
* `vecM N` (all `N`) and `spM n` (all `n`): symbolic proofs.
* `spinM 3 2 gam3`, `spinM 5 4 gam5`, `spin7M`, `d4M d4p`, `d4M d4m`: kernel checks of the
  entrywise identities.
-/

namespace N2.HU
open N2.HW Semisimple

abbrev cov_form (so : Bool) : Mat GI := nodeForm so

/-- **Node facts** of a model at a factor: dimension, form, the spanning set preserves it. -/
def cov_NodeOK (M : IrrepModel) (f : Factor) (so : Bool) (d : Nat) : Prop :=
  M.d = d ∧ M.form = cov_form so ∧ (so = false → d % 2 = 0) ∧
  ∀ A < ng f, MEq d d (madd (mmul d (tp (M.gen A)) (cov_form so))
    (mmul d (cov_form so) (M.gen A))) (fun _ _ => 0)

/-! ## Reductions -/

/-- `δ` is preserved iff the generator is antisymmetric. -/
theorem cov_pres_one {d : Nat} {G : Mat GI} (h : ∀ i < d, ∀ j < d, G j i + G i j = 0) :
    MEq d d (madd (mmul d (tp G) one) (mmul d one G)) (fun _ _ => 0) := by
  intro i hi j hj
  unfold madd
  rw [mmul_one d d (tp G) i hi j hj, one_mmul d d G i hi j hj]
  exact h i hi j hj

/-- Partner index and sign of `Jm`. -/
def cov_p (i : Nat) : Nat := if i % 2 = 0 then i + 1 else i - 1
def cov_σ (i : Nat) : GI := if i % 2 = 0 then 1 else -1

theorem cov_Jm_eq (i j : Nat) : (Jm i j : GI) = if j = cov_p i then cov_σ i else 0 := by
  unfold Jm cov_p cov_σ
  by_cases h : i % 2 = 0
  · rw [if_pos h, if_pos h]
    by_cases hj : j = i + 1
    · rw [if_pos ⟨h, hj⟩, if_pos hj]
    · rw [if_neg (fun h' => hj h'.2), if_neg hj, if_neg (by omega)]
  · rw [if_neg h, if_neg h, if_neg (fun h' => h h'.1)]
    by_cases hj : j = i - 1
    · rw [if_pos (by omega), if_pos hj]
    · rw [if_neg (by omega), if_neg hj]

theorem cov_p_lt {d i : Nat} (hd : d % 2 = 0) (hi : i < d) : cov_p i < d := by
  unfold cov_p; split <;> omega

theorem cov_mmul_J_left {d : Nat} (hd : d % 2 = 0) (B : Mat GI) {i : Nat} (hi : i < d) (j : Nat) :
    mmul d Jm B i j = cov_σ i * B (cov_p i) j := by
  unfold mmul
  rw [fsum_single (cov_p_lt hd hi) (fun k _ hk => by rw [cov_Jm_eq, if_neg hk]; grind)]
  rw [cov_Jm_eq, if_pos rfl]

theorem cov_σ_p (s : Nat) : cov_σ (cov_p s) = - cov_σ s := by
  unfold cov_σ cov_p
  by_cases h : s % 2 = 0
  · simp only [h, if_true]
    have : ¬ (s + 1) % 2 = 0 := by omega
    simp only [this, if_false]
  · simp only [h, if_false]
    have : (s - 1) % 2 = 0 := by omega
    simp only [this, if_true]; grind

theorem cov_p_p (s : Nat) : cov_p (cov_p s) = s := by
  unfold cov_p; by_cases h : s % 2 = 0
  · simp only [h, if_true]; have : ¬ (s + 1) % 2 = 0 := by omega
    simp only [this, if_false]; omega
  · simp only [h, if_false]; have : (s - 1) % 2 = 0 := by omega
    simp only [this, if_true]; omega

theorem cov_σ_sq (s : Nat) : cov_σ s * cov_σ s = 1 := by
  unfold cov_σ; split <;> grind

theorem cov_mmul_J_right {d : Nat} (hd : d % 2 = 0) (B : Mat GI) (i : Nat) {j : Nat} (hj : j < d) :
    mmul d B Jm i j = - cov_σ j * B i (cov_p j) := by
  unfold mmul
  rw [fsum_single (cov_p_lt hd hj) (fun k _ hk => by
    rw [cov_Jm_eq]
    have : j ≠ cov_p k := by
      intro e; apply hk; rw [e, cov_p_p]
    rw [if_neg this]; grind)]
  rw [cov_Jm_eq, if_pos (cov_p_p j).symm, cov_σ_p]; grind

/-- `J` is preserved iff `-σ(s) G(p s, r) + σ(r) G(p r, s) = 0`. -/
theorem cov_pres_J {d : Nat} (hd : d % 2 = 0) {G : Mat GI}
    (h : ∀ r < d, ∀ s < d, - cov_σ s * G (cov_p s) r + cov_σ r * G (cov_p r) s = 0) :
    MEq d d (madd (mmul d (tp G) Jm) (mmul d Jm G)) (fun _ _ => 0) := by
  intro r hr s hs
  unfold madd
  rw [cov_mmul_J_right hd _ r hs, cov_mmul_J_left hd _ hr s]
  exact h r hr s hs

/-! ## `vecM N` -/

theorem cov_vec_anti (N A i j : Nat) : vecGen N A j i + vecGen N A i j = 0 := by
  unfold vecGen
  by_cases h : A / N ≠ A % N
  · by_cases h1 : i = A / N ∧ j = A % N
    · have : ¬ (j = A / N ∧ i = A % N) := by omega
      simp [h, h1, this]; grind
    · by_cases h2 : i = A % N ∧ j = A / N
      · simp [h, h1, h2]; grind
      · have a1 : ¬ (j = A / N ∧ i = A % N) := by omega
        have a2 : ¬ (j = A % N ∧ i = A / N) := by omega
        simp [h, h1, h2, a1, a2]; grind
  · simp [h]; grind

theorem cov_vecM_ok (f : Factor) (N : Nat) : cov_NodeOK (vecM N) f true N := by
  refine ⟨rfl, rfl, by simp, fun A _ => ?_⟩
  exact cov_pres_one (fun i _ j _ => cov_vec_anti N A i j)

/-! ## `spM n` -/

theorem cov_spGen (N A r s : Nat) : spGen N A r s =
    cov_σ r * ((if cov_p r = A / N ∧ s = A % N then 1 else 0) +
      (if cov_p r = A % N ∧ s = A / N then 1 else 0)) := by
  unfold spGen
  rw [cov_Jm_eq r (A / N), cov_Jm_eq r (A % N)]
  by_cases h1 : s = A % N <;> by_cases h2 : s = A / N <;>
    by_cases h3 : A / N = cov_p r <;> by_cases h4 : A % N = cov_p r <;>
    simp_all <;> grind

theorem cov_spM_ok (f : Factor) (n : Nat) : cov_NodeOK (spM n) f false (2 * n) := by
  refine ⟨rfl, rfl, fun _ => by omega, fun A _ => ?_⟩
  refine cov_pres_J (by omega) (fun r hr s hs => ?_)
  show -cov_σ s * spGen (2 * n) A (cov_p s) r + cov_σ r * spGen (2 * n) A (cov_p r) s = 0
  rw [cov_spGen, cov_spGen, cov_σ_p, cov_σ_p, cov_p_p, cov_p_p]
  have hS : ((if s = A / (2 * n) ∧ r = A % (2 * n) then 1 else 0) +
      (if s = A % (2 * n) ∧ r = A / (2 * n) then 1 else 0) : GI) =
      (if r = A / (2 * n) ∧ s = A % (2 * n) then 1 else 0) +
      (if r = A % (2 * n) ∧ s = A / (2 * n) then 1 else 0) := by
    have i1 : (r = A / (2 * n) ∧ s = A % (2 * n)) ↔ (s = A % (2 * n) ∧ r = A / (2 * n)) :=
      ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    have i2 : (r = A % (2 * n) ∧ s = A / (2 * n)) ↔ (s = A / (2 * n) ∧ r = A % (2 * n)) :=
      ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    simp only [i1, i2]; grind
  rw [hS]
  have h1 := cov_σ_sq s
  have h2 := cov_σ_sq r
  generalize ((if r = A / (2 * n) ∧ s = A % (2 * n) then 1 else 0) +
      (if r = A % (2 * n) ∧ s = A / (2 * n) then 1 else 0) : GI) = X
  grind

/-! ## Finite models (kernel checks of the entrywise identities) -/

theorem cov_spin3_chk : ∀ A < 9, ∀ r < 2, ∀ s < 2,
    - cov_σ s * (spinM 3 2 gam3 1 Jm true).gen A (cov_p s) r +
      cov_σ r * (spinM 3 2 gam3 1 Jm true).gen A (cov_p r) s = 0 := by decide +kernel

theorem cov_spin5_chk : ∀ A < 25, ∀ r < 4, ∀ s < 4,
    - cov_σ s * (spinM 5 4 gam5 1 Jm true).gen A (cov_p s) r +
      cov_σ r * (spinM 5 4 gam5 1 Jm true).gen A (cov_p r) s = 0 := by decide +kernel

theorem cov_spin7_chk : ∀ A < 49, ∀ i < 8, ∀ j < 8,
    spin7M.gen A j i + spin7M.gen A i j = 0 := by decide +kernel

theorem cov_d4p_chk : ∀ A < 64, ∀ i < 8, ∀ j < 8,
    (d4M d4p).gen A j i + (d4M d4p).gen A i j = 0 := by decide +kernel

theorem cov_d4m_chk : ∀ A < 64, ∀ i < 8, ∀ j < 8,
    (d4M d4m).gen A j i + (d4M d4m).gen A i j = 0 := by decide +kernel

theorem cov_spin3_ok : cov_NodeOK (spinM 3 2 gam3 1 Jm true) (.A 1) false 2 :=
  ⟨rfl, rfl, fun _ => rfl, fun A hA => cov_pres_J (by decide) (cov_spin3_chk A hA)⟩

theorem cov_spin5_ok (f : Factor) (hf : ng f = 25) :
    cov_NodeOK (spinM 5 4 gam5 1 Jm true) f false 4 :=
  ⟨rfl, rfl, fun _ => rfl, fun A hA => cov_pres_J (by decide) (cov_spin5_chk A (hf ▸ hA))⟩

theorem cov_spin7_ok : cov_NodeOK spin7M (.B 3) true 8 :=
  ⟨rfl, rfl, by simp, fun A hA => cov_pres_one (cov_spin7_chk A hA)⟩

theorem cov_d4p_ok : cov_NodeOK (d4M d4p) (.D 4) true 8 :=
  ⟨rfl, rfl, by simp, fun A hA => cov_pres_one (cov_d4p_chk A hA)⟩

theorem cov_d4m_ok : cov_NodeOK (d4M d4m) (.D 4) true 8 :=
  ⟨rfl, rfl, by simp, fun A hA => cov_pres_one (cov_d4m_chk A hA)⟩

theorem cov_rm {f : Factor} {w : List Nat} {M : IrrepModel} {so : Bool} {d : Nat}
    (h : irrepOf f w = some M) (hok : cov_NodeOK M f so d) (ha : M.asym = !so) :
    RoleModel f w so d :=
  ⟨M, h, hok.1, ha, by rw [hok.2.1]; exact MEq.refl _ _ _, hok.2.2.2⟩

theorem cov_omega_ne_zero (n : Nat) (hn : 1 ≤ n) : (ω n 0).all (· == 0) = false := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [ω, single]

theorem cov_g2_chk : ∀ A < 49, ∀ i < 7, ∀ j < 7, g2M.gen A j i + g2M.gen A i j = 0 := by
  decide +kernel

/-! ## The `RoleModel` facts -/

theorem rm_B_vec (n : Nat) (hn : 1 ≤ n) : RoleModel (.B n) (ω n 0) true (2 * n + 1) := by
  refine cov_rm (M := vecM (2 * n + 1)) ?_ (cov_vecM_ok _ _) rfl
  unfold irrepOf; rw [cov_omega_ne_zero n hn]; simp

theorem rm_D_vec (n : Nat) (hn : 1 ≤ n) : RoleModel (.D n) (ω n 0) true (2 * n) := by
  refine cov_rm (M := vecM (2 * n)) ?_ (cov_vecM_ok _ _) rfl
  unfold irrepOf; rw [cov_omega_ne_zero n hn]; simp

theorem rm_C_fund (n : Nat) (hn : 1 ≤ n) (h2 : n ≠ 2) : RoleModel (.C n) (ω n 0) false (2 * n) := by
  refine cov_rm (M := spM n) ?_ (cov_spM_ok _ _) rfl
  unfold irrepOf; rw [cov_omega_ne_zero n hn]; simp [h2]

theorem rm_C2_fund : RoleModel (.C 2) [1, 0] false 4 :=
  cov_rm (M := spinM 5 4 gam5 1 Jm true) rfl (cov_spin5_ok _ rfl) rfl

theorem rm_C2_vec : RoleModel (.C 2) [0, 1] true 5 :=
  cov_rm (M := vecM 5) rfl (cov_vecM_ok _ _) rfl

theorem rm_B2_spin : RoleModel (.B 2) [0, 1] false 4 :=
  cov_rm (M := spinM 5 4 gam5 1 Jm true) rfl (cov_spin5_ok _ rfl) rfl

theorem rm_A1_fund : RoleModel (.A 1) [1] false 2 :=
  cov_rm (M := spinM 3 2 gam3 1 Jm true) rfl cov_spin3_ok rfl

theorem rm_A1_adj : RoleModel (.A 1) [2] true 3 :=
  cov_rm (M := vecM 3) rfl (cov_vecM_ok _ _) rfl

theorem rm_A3_L2 : RoleModel (.A 3) [0, 1, 0] true 6 :=
  cov_rm (M := vecM 6) rfl (cov_vecM_ok _ _) rfl

theorem rm_B3_spin : RoleModel (.B 3) [0, 0, 1] true 8 :=
  cov_rm (M := spin7M) rfl cov_spin7_ok rfl

theorem rm_D4_p : RoleModel (.D 4) [0, 0, 0, 1] true 8 :=
  cov_rm (M := d4M d4p) rfl cov_d4p_ok rfl

theorem rm_D4_m : RoleModel (.D 4) [0, 0, 1, 0] true 8 :=
  cov_rm (M := d4M d4m) rfl cov_d4m_ok rfl

theorem rm_G2 : RoleModel .G2 [1, 0] true 7 :=
  cov_rm (M := g2M) rfl ⟨rfl, rfl, by simp, fun A hA => cov_pres_one (cov_g2_chk A hA)⟩ rfl

end N2.HU
