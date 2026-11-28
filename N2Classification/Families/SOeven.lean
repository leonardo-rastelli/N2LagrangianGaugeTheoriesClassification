import N2Classification.Families.SOodd

/-!
# Classification for `SO(2n)`, `n ≥ 11`

Rank `n = j + 5`, `j ≥ 6`, `N = 2n = 2j+10`.  The minimal forbidden weights are `ωₖ`
(`2 ≤ k ≤ n-3`, `Λᵏ⁺¹`), the two spinors `ωₙ₋₁, ωₙ`, `3ω₁`, `ω₁+ω₂`, `2ω₂`, and `2ω₁` (only
through `wt = 2 ind`).
-/

namespace N2

section
variable (j : Nat)

/-! ## Closed forms -/

theorem ind_D (n : Nat) (w : List Nat) (h : w.length = n) : (D n).ind w = dnD w * (D n).casD w := by
  unfold SimpleData.ind; rw [dimNum_D n w h]

theorem dnD_mid (k : Nat) (hk : k ≤ j + 2) :
    dnD (w1 (j + 5) k 1) = ddD (j + 5) * choose (2 * j + 10) (k + 1) := by
  have h := w1_mid k ((j + 2 - k) + 2)
  rw [show k + 1 + ((j + 2 - k) + 2) = j + 5 by omega] at h
  rw [h, dnD_wedge, show k + 1 + (j + 2 - k + 2) = j + 5 by omega,
    show 2 * (j + 5) = 2 * j + 10 by omega]

theorem casD'' (p x : Nat) (hp : p < j + 3) :
    (D (j + 5)).casD (w1 (j + 5) p x) = x * (4 * (p + 1) * x + 4 * (p + 1) * (2 * j + 8 - p)) := by
  rw [show 2 * j + 8 - p = 2 * (j + 3) + 2 - p by omega]; exact casD_w1' (j + 3) p x hp

theorem casDD_mid (k : Nat) (hk : k ≤ j + 2) :
    (D (j + 5)).casD (w1 (j + 5) k 1) = 4 * (k + 1) * (2 * j + 9 - k) := by
  rw [casD'' j k 1 (by omega), show 2 * j + 9 - k = (2 * j + 8 - k) + 1 by omega]
  generalize 2 * j + 8 - k = d; grind

theorem dnD_om1 : dnD (w1 (j + 5) 0 1) * 1 = ddD (j + 5) * (2 * j + 10) := by
  rw [dnD_mid j 0 (by omega), choose_one, Nat.mul_one]

theorem dnD_om2 : dnD (w1 (j + 5) 1 1) * 2 = ddD (j + 5) * ((2 * j + 10) * (2 * j + 9)) := by
  rw [dnD_mid j 1 (by omega), Nat.mul_assoc, Nat.mul_comm (choose _ _) 2, choose_two,
    show 2 * j + 10 - 1 = 2 * j + 9 by omega]

theorem casD_om1 : (D (j + 5)).casD (w1 (j + 5) 0 1) = 8 * j + 36 := by
  rw [casDD_mid j 0 (by omega)]; omega

theorem casD_om2 : (D (j + 5)).casD (w1 (j + 5) 1 1) = 16 * j + 64 := by
  rw [casDD_mid j 1 (by omega)]; omega

theorem w1_spin1 : w1 (j + 5) (j + 3) 1 = List.replicate (j + 3) 0 ++ [1, 0] := w1_last2 (j + 3) 1

theorem w1_spin2 : w1 (j + 5) (j + 4) 1 = List.replicate (j + 3) 0 ++ [0, 1] := by
  rw [show j + 5 = j + 4 + 1 from rfl, w1_last, List.replicate_succ', List.append_assoc]; rfl

theorem dnD_spinor (p : Nat) (hp : p = j + 3 ∨ p = j + 4) :
    dnD (w1 (j + 5) p 1) * 1 = ddD (j + 5) * 2 ^ (j + 4) := by
  rw [Nat.mul_one]
  rcases hp with rfl | rfl
  · rw [w1_spin1, dnD_spin 1 0 (by omega)]
  · rw [w1_spin2, dnD_spin 0 1 (by omega)]

theorem casD_spinor (p : Nat) (hp : p = j + 3 ∨ p = j + 4) :
    (D (j + 5)).casD (w1 (j + 5) p 1) = (j + 5) * (2 * j + 9) := by
  have := casD_spin (j + 3) p 1 (by omega)
  rw [show j + 3 + 2 = j + 5 from rfl] at this
  rw [this]; grind

theorem dnD_2w1 : dnD (w1 (j + 5) 0 2) * 1 = ddD (j + 5) * ((j + 6) * (2 * j + 9)) := by
  rw [show j + 5 = j + 4 + 1 from rfl, w1_zero, show j + 4 = j + 2 + 2 from rfl, dnD_X 2 (j + 2),
    show j + 2 + 2 + 1 = (j + 2) + 3 from rfl, ddD_succ (j + 2)]
  have e := rf_fact 3 (2 * (j + 2) + 1)
  rw [show fact 3 = 6 from rfl, show 3 + (2 * (j + 2) + 1) = (2 * (j + 2) + 3) + 1 by omega] at e
  have f : fact (2 * (j + 2) + 3 + 1) = (2 * j + 8) * fact (2 * (j + 2) + 3) := by
    simp only [fact]; congr 1
  rw [f] at e
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 6 by omega)
  grind

theorem dnD_3w1 : dnD (w1 (j + 5) 0 3) * 3 = ddD (j + 5) * ((j + 7) * (2 * j + 10) * (2 * j + 9)) := by
  rw [show j + 5 = j + 4 + 1 from rfl, w1_zero, show j + 4 = j + 2 + 2 from rfl, dnD_X 3 (j + 2),
    show j + 2 + 2 + 1 = (j + 2) + 3 from rfl, ddD_succ (j + 2)]
  have e := rf_fact 4 (2 * (j + 2) + 1)
  rw [show fact 4 = 24 from rfl, show 4 + (2 * (j + 2) + 1) = (2 * (j + 2) + 3) + 1 + 1 by omega] at e
  have f : fact (2 * (j + 2) + 3 + 1 + 1) = (2 * j + 9) * ((2 * j + 8) * fact (2 * (j + 2) + 3)) := by
    simp only [fact]; congr 1
  rw [f] at e
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 8 by omega)
  grind

theorem casD_2w1 : (D (j + 5)).casD (w1 (j + 5) 0 2) = 16 * j + 80 := by
  rw [casD'' j 0 2 (by omega)]; omega

theorem casD_3w1 : (D (j + 5)).casD (w1 (j + 5) 0 3) = 24 * j + 132 := by
  rw [casD'' j 0 3 (by omega)]; omega

theorem casD_12 : (D (j + 5)).casD (w2 (j + 5) 0 1 1 1) = 24 * j + 108 := by
  have := casD_w2' (j + 3) 0 1 1 1 (by omega) (by omega) (by omega)
  rw [show j + 3 + 2 = j + 5 from rfl] at this
  rw [this]; simp only [Nat.zero_min]; omega

theorem casD_22 : (D (j + 5)).casD (w1 (j + 5) 1 2) = 32 * j + 144 := by
  rw [casD'' j 1 2 (by omega)]; omega

theorem target_D' : (D (j + 5)).target = 2 * (dnD (w1 (j + 5) 1 1) * (16 * j + 64)) := by
  rw [target_D, casD_om2]

theorem ddD_pos' : 0 < ddD (j + 5) := ddD_pos (j + 3)

theorem dnD_om2_pos : 0 < dnD (w1 (j + 5) 1 1) := by
  rcases Nat.eq_zero_or_pos (dnD (w1 (j + 5) 1 1)) with h | h
  · have e := dnD_om2 j
    rw [h, Nat.zero_mul] at e
    have := Nat.mul_pos (ddD_pos' j)
      (Nat.mul_pos (show 0 < 2 * j + 10 by omega) (show 0 < 2 * j + 9 by omega))
    omega
  · exact h

/-! ## Bounds for the minimal forbidden weights -/

variable (hj : 6 ≤ j)
include hj

theorem boundD_mid (k : Nat) (hk1 : 2 ≤ k) (hk2 : k ≤ j + 2) :
    (D (j + 5)).target < (D (j + 5)).ind (w1 (j + 5) k 1) := by
  rw [target_D', ind_D _ _ (w1_length _ _ _), casDD_mid j k hk2]
  refine lt_scaled (ddD_pos' j) (dnD_om2 j) (show _ * 1 = _ by rw [Nat.mul_one, dnD_mid j k hk2]) ?_
  have hab := choose_absorb (2 * j + 9) k
  have hab2 := choose_absorb2 (2 * j + 8) k
  have hge := choose_ge_two (2 * j + 8) k hk1 (by omega)
  have h2 := choose_two (2 * j + 8)
  rw [show 2 * j + 8 + 1 - k = 2 * j + 9 - k by omega, show 2 * j + 8 + 1 = 2 * j + 9 by omega] at hab2
  rw [show 2 * j + 9 + 1 = 2 * j + 10 by omega] at hab
  rw [show 2 * j + 8 - 1 = 2 * j + 7 by omega] at h2
  have hY : choose (2 * j + 10) (k + 1) * (4 * (k + 1) * (2 * j + 9 - k)) =
      4 * ((2 * j + 10) * (2 * j + 9)) * choose (2 * j + 8) k := by
    generalize 2 * j + 9 - k = d at *
    grind
  have h4 : 4 * (2 * j + 8) < choose (2 * j + 8) k := by
    have : 8 * (2 * j + 8) < (2 * j + 8) * (2 * j + 7) := by
      have := Nat.mul_lt_mul_of_pos_right (show 8 < 2 * j + 7 by omega) (show 0 < 2 * j + 8 by omega)
      rw [Nat.mul_comm (2 * j + 7)] at this; exact this
    omega
  rw [hY]
  have := Nat.mul_lt_mul_of_pos_left h4 (show 0 < 4 * ((2 * j + 10) * (2 * j + 9)) by
    apply Nat.mul_pos (by omega); exact Nat.mul_pos (by omega) (by omega))
  grind

theorem boundD_spinor (p : Nat) (hp : p = j + 3 ∨ p = j + 4) :
    (D (j + 5)).target < (D (j + 5)).ind (w1 (j + 5) p 1) := by
  rw [target_D', ind_D _ _ (w1_length _ _ _), casD_spinor j p hp]
  refine lt_scaled (ddD_pos' j) (dnD_om2 j) (dnD_spinor j p hp) ?_
  have hpw := pow_gt 8 (by omega) 6 (by decide) j hj
  rw [show 2 ^ (j + 4) = 16 * 2 ^ j by rw [Nat.pow_add]; omega]
  have : (2 * j + 10) * (2 * j + 9) * (16 * j + 64) * 1 * 2 =
      (j + 5) * (2 * j + 9) * 2 * (16 * (2 * j + 8)) := by
    grind
  have h3 : 0 < (j + 5) * (2 * j + 9) * 2 := by
    apply Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have := Nat.mul_lt_mul_of_pos_left (show 16 * (2 * j + 8) < 16 * 2 ^ j by omega) h3
  grind

theorem boundD_3w1 : (D (j + 5)).target < (D (j + 5)).ind (w1 (j + 5) 0 3) := by
  rw [target_D', ind_D _ _ (w1_length _ _ _), casD_3w1]
  refine lt_scaled (ddD_pos' j) (dnD_om2 j) (dnD_3w1 j) ?_
  obtain ⟨t, rfl⟩ : ∃ t, j = 6 + t := ⟨j - 6, by omega⟩
  grind

theorem boundD_2w1 : (D (j + 5)).target < (D (j + 5)).wt (w1 (j + 5) 0 2) := by
  rw [wt_np (pseudoreal_D j 0 2 (by omega) (by omega)), target_D', ind_D _ _ (w1_length _ _ _),
    casD_2w1]
  have := lt_scaled (k := 1) (ddD_pos' j) (dnD_om2 j) (dnD_2w1 j)
    (CA := 16 * j + 64) (CB := 16 * j + 80)
    (by obtain ⟨t, rfl⟩ : ∃ t, j = 6 + t := ⟨j - 6, by omega⟩; grind)
  omega

theorem boundD_12 : (D (j + 5)).target < (D (j + 5)).ind (w2 (j + 5) 0 1 1 1) := by
  rw [target_D', ind_eq, casD_12]
  have hf := dimNum_factor (D (j + 5)) (LeP_w1_w2 (j + 5)) (mem_rootsD_first (j + 2))
  rw [dot_succ_w1 _ _ _ (by omega), dot_succ_w1 _ _ _ (by omega)] at hf
  simp only [w1_length, w2_length, show 0 < j + 2 + 3 by omega, if_true,
    getD_w1 _ _ _ _ (show 0 < j + 2 + 3 by omega), getD_w2 _ _ _ _ _ _ (show 0 < j + 2 + 3 by omega)] at hf
  simp only [show (0 : Nat) ≠ 1 by omega, if_false] at hf
  rw [dimNum_D _ _ (w1_length _ _ _)] at hf
  have hp := dnD_om2_pos j
  have := Nat.mul_lt_mul_of_pos_left (show 16 * j + 64 < 24 * j + 108 by omega) hp
  have := Nat.mul_le_mul_right (24 * j + 108) hf
  grind

theorem boundD_22 : (D (j + 5)).target < (D (j + 5)).ind (w1 (j + 5) 1 2) := by
  rw [target_D', ind_eq, casD_22]
  have hf := dimNum_factor (D (j + 5)) (LeP_w1_w1 (j + 5)) (mem_rootsD_second (j + 1))
  rw [dot_succ_w1 _ _ _ (by omega), dot_succ_w1 _ _ _ (by omega)] at hf
  simp only [w1_length, show 1 < j + 1 + 4 by omega, if_true,
    getD_w1 _ _ _ _ (show 1 < j + 1 + 4 by omega)] at hf
  rw [dimNum_D _ _ (w1_length _ _ _)] at hf
  have hp := dnD_om2_pos j
  have := Nat.mul_lt_mul_of_pos_left (show 4 * (16 * j + 64) < 3 * (32 * j + 144) by omega) hp
  have := Nat.mul_le_mul_right (32 * j + 144) hf
  grind

end

/-! ## Reduction, canonical representatives, knapsack, assembly -/

theorem forb_D (j : Nat) (hj : 6 ≤ j) (w : List Nat) (hlen : w.length = j + 5)
    (hne : w ≠ (D (j + 5)).zeroW) (hnot : w ∉ soIrrepsW (j + 5)) :
    (D (j + 5)).target < (D (j + 5)).wt w := by
  obtain ⟨f, rfl⟩ : ∃ f, w = wv (j + 5) f := ⟨_, (eq_wv_getD w).trans (by rw [hlen])⟩
  have mono := fun p (h : LeP p (wv (j + 5) f)) => (D (j + 5)).ind_mono h
  have hw := ind_le_wt (g := D (j + 5)) (wv (j + 5) f)
  have lift : ∀ p, (D (j + 5)).target < (D (j + 5)).ind p → LeP p (wv (j + 5) f) →
      (D (j + 5)).target < (D (j + 5)).wt (wv (j + 5) f) :=
    fun p h1 h2 => Nat.lt_of_lt_of_le h1 (Nat.le_trans (mono p h2) hw)
  by_cases hmid : ∃ k, 2 ≤ k ∧ k ≤ j + 2 ∧ 1 ≤ f k
  · obtain ⟨k, hk1, hk2, hk⟩ := hmid
    exact lift _ (boundD_mid j hj k hk1 hk2) (LeP_w1 _ _ _ _ hk)
  by_cases hsp1 : 1 ≤ f (j + 3)
  · exact lift _ (boundD_spinor j hj _ (.inl rfl)) (LeP_w1 _ _ _ _ hsp1)
  by_cases hsp2 : 1 ≤ f (j + 4)
  · exact lift _ (boundD_spinor j hj _ (.inr rfl)) (LeP_w1 _ _ _ _ hsp2)
  have hz : ∀ k, 2 ≤ k → k < j + 5 → f k = 0 := by
    intro k h1 h2
    by_cases hk : k = j + 3
    · subst hk; omega
    · by_cases hk' : k = j + 4
      · subst hk'; omega
      · exact nz _ (fun h => hmid ⟨k, h1, by omega, h⟩)
  by_cases hb2 : 2 ≤ f 1
  · exact lift _ (boundD_22 j hj) (LeP_w1 _ _ _ _ hb2)
  by_cases hab : 1 ≤ f 0 ∧ 1 ≤ f 1
  · exact lift _ (boundD_12 j hj) (LeP_w2 _ _ _ _ _ _ hab.1 hab.2)
  by_cases ha3 : 3 ≤ f 0
  · exact lift _ (boundD_3w1 j hj) (LeP_w1 _ _ _ _ ha3)
  have key := sh2_eq (j + 5) f hz
  have hzero : (D (j + 5)).zeroW = List.replicate (j + 5) 0 := by rw [SimpleData.zeroW, rank_D]
  rcases or01 _ hb2 with hb | hb
  · rcases or012 _ ha3 with ha | ha | ha
    · exact absurd (by rw [hzero, zero_sh2, key, ha, hb]) hne
    · exact absurd (by rw [key, ha, hb, ← w1_sh2_0]; simp [soIrrepsW]) hnot
    · rw [key, ha, hb, ← w1_sh2_0]; exact boundD_2w1 j hj
  · have ha := nz _ (fun h => hab ⟨h, by omega⟩)
    exact absurd (by rw [key, ha, hb, ← w1_sh2_1]; simp [soIrrepsW]) hnot

theorem hirr_D (j : Nat) : ∀ w ∈ soIrrepsW (j + 5), (D (j + 5)).canon w ∈ soIrrepsW (j + 5) ∧
    (D (j + 5)).ind ((D (j + 5)).canon w) = (D (j + 5)).ind w ∧
    (D (j + 5)).pseudoreal ((D (j + 5)).canon w) = (D (j + 5)).pseudoreal w := by
  intro w hw
  simp only [soIrrepsW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · rw [canon_self _ _ (dualD_first _ (by omega))]; simp [soIrrepsW]
  · rw [canon_self _ _ (dualD_second _ (by omega))]; simp [soIrrepsW]

theorem hknap_D (j : Nat) : ∀ m : List Nat, m.length = (soIrrepsW (j + 5)).length →
    (dot m ((soIrrepsW (j + 5)).map (D (j + 5)).wt) = (D (j + 5)).target ↔
      m ∈ [[2 * (j + 5) - 2, 0], [0, 1]]) := by
  intro m hm
  match m, hm with
  | [m1, m2], _ =>
    have I1 : (D (j + 5)).ind (w1 (j + 5) 0 1) = ddD (j + 5) * ((2 * j + 10) * (8 * j + 36)) := by
      rw [ind_D _ _ (w1_length _ _ _), casD_om1]
      have := dnD_om1 j; rw [Nat.mul_one] at this; rw [this, Nat.mul_assoc]
    have I2 : (D (j + 5)).ind (w1 (j + 5) 1 1) =
        ddD (j + 5) * ((2 * j + 10) * (8 * j + 36)) * (2 * j + 8) := by
      rw [ind_D _ _ (w1_length _ _ _), casD_om2]
      apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by omega)
      have := dnD_om2 j
      grind
    have hW : (soIrrepsW (j + 5)).map (D (j + 5)).wt =
        [2 * (ddD (j + 5) * ((2 * j + 10) * (8 * j + 36))),
         2 * (ddD (j + 5) * ((2 * j + 10) * (8 * j + 36)) * (2 * j + 8))] := by
      simp only [soIrrepsW, List.map_cons, List.map_nil]
      rw [wt_np (pseudoreal_D j 0 1 (by omega) (by omega)),
        wt_np (pseudoreal_D j 1 1 (by omega) (by omega)), I1, I2]
    have hT : (D (j + 5)).target =
        2 * (ddD (j + 5) * ((2 * j + 10) * (8 * j + 36)) * (2 * j + 8)) := by
      unfold SimpleData.target; rw [adjoint_D, I2]
    rw [hW, hT, show 2 * (j + 5) - 2 = 2 * j + 8 by omega, ← knap_SO (2 * j + 8) m1 m2 (by omega)]
    have hZ : 0 < 2 * (ddD (j + 5) * ((2 * j + 10) * (8 * j + 36))) := by
      have := ddD_pos' j
      apply Nat.mul_pos (by omega); apply Nat.mul_pos this
      exact Nat.mul_pos (by omega) (by omega)
    generalize ddD (j + 5) * ((2 * j + 10) * (8 * j + 36)) = I at hZ ⊢
    have e1 : dot [m1, m2] [2 * I, 2 * (I * (2 * j + 8))] = 2 * I * (m1 + m2 * (2 * j + 8)) := by
      simp only [dot]; grind
    rw [e1, show 2 * (I * (2 * j + 8)) = 2 * I * (2 * j + 8) by grind]
    exact ⟨Nat.eq_of_mul_eq_mul_left hZ, fun h => by rw [h]⟩

/-- **SO(2n), n ≥ 11.**  The conformal contents are `(N-2) vect` and `adj`. -/
theorem classification_SOeven_of (n : Nat) (hn : 11 ≤ n) (c : List Hyper)
    (hv : ∀ h ∈ c, (D n).HyperValid h) :
    (D n).Conformal c ↔
      (∀ h ∈ c, h.w ∈ [ω n 0, ω n 1]) ∧
      [ω n 0, ω n 1].map ((D n).mult c) ∈ [[2 * n - 2, 0], [0, 1]] := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
  rw [ω_eq_w1, ω_eq_w1]
  exact classify_of_wt (g := D (j + 5)) (soIrrepsW (j + 5)) (soIrrepsW (j + 5)) _
    (soIrrepsW_nodup _ (by omega))
    (fun w hw hne hnot => forb_D j (by omega) w (by rw [hw, rank_D]) hne hnot)
    (hirr_D j) (hknap_D j) c hv

end N2
