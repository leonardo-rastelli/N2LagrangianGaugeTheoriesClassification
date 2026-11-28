import N2Classification.Families.SOCommon

/-!
# Classification for `SO(2n+1)`, `n ≥ 11`

Rank `n = j + 4`, `j ≥ 7`, `N = 2n+1 = 2j+9`.  Index values (with `dd = ddB n`):
`ind ω₁ = dd·N·8(j+4)`, `ind ω₂ = (N-2)·ind ω₁`.  The minimal forbidden weights are
`ωₖ` (`2 ≤ k ≤ n-2`, `Λᵏ⁺¹`), the spinor `ωₙ`, `3ω₁`, `ω₁+ω₂`, `2ω₂`, and `2ω₁` (for which
only `wt = 2 ind` exceeds the target).
-/

namespace N2

section
variable (j : Nat)

/-! ## Closed forms -/

theorem ind_B (n : Nat) (w : List Nat) (h : w.length = n) : (B n).ind w = dnB w * (B n).casD w := by
  unfold SimpleData.ind; rw [dimNum_B n w h]

theorem dnB_mid (k : Nat) (hk : k ≤ j + 2) :
    dnB (w1 (j + 4) k 1) = ddB (j + 4) * choose (2 * j + 9) (k + 1) := by
  have h := w1_mid k ((j + 2 - k) + 1)
  rw [show k + 1 + ((j + 2 - k) + 1) = j + 4 by omega] at h
  rw [h, dnB_wedge, show k + 1 + (j + 2 - k + 1) = j + 4 by omega,
    show 2 * (j + 4) + 1 = 2 * j + 9 by omega]

theorem casB' (p x : Nat) (hp : p < j + 3) :
    (B (j + 4)).casD (w1 (j + 4) p x) = x * (4 * (p + 1) * x + 4 * (p + 1) * (2 * j + 7 - p)) := by
  rw [show 2 * j + 7 - p = 2 * (j + 3) + 1 - p by omega]; exact casB_w1 (j + 3) p x hp

theorem casB_mid (k : Nat) (hk : k ≤ j + 2) :
    (B (j + 4)).casD (w1 (j + 4) k 1) = 4 * (k + 1) * (2 * j + 8 - k) := by
  rw [casB' j k 1 (by omega), show 2 * j + 8 - k = (2 * j + 7 - k) + 1 by omega]
  generalize 2 * j + 7 - k = d; grind

theorem dnB_om1 : dnB (w1 (j + 4) 0 1) * 1 = ddB (j + 4) * (2 * j + 9) := by
  rw [dnB_mid j 0 (by omega), choose_one, Nat.mul_one]

theorem dnB_om2 : dnB (w1 (j + 4) 1 1) * 2 = ddB (j + 4) * ((2 * j + 9) * (2 * j + 8)) := by
  rw [dnB_mid j 1 (by omega), Nat.mul_assoc, Nat.mul_comm (choose _ _) 2, choose_two,
    show 2 * j + 9 - 1 = 2 * j + 8 by omega]

theorem casB_om1 : (B (j + 4)).casD (w1 (j + 4) 0 1) = 8 * j + 32 := by
  rw [casB_mid j 0 (by omega)]; omega

theorem casB_om2 : (B (j + 4)).casD (w1 (j + 4) 1 1) = 16 * j + 56 := by
  rw [casB_mid j 1 (by omega)]; omega

theorem dnB_spinor : dnB (w1 (j + 4) (j + 3) 1) * 1 = ddB (j + 4) * 2 ^ (j + 4) := by
  rw [show j + 4 = j + 3 + 1 from rfl, w1_last, dnB_spin, Nat.mul_one]

theorem casB_spinor : (B (j + 4)).casD (w1 (j + 4) (j + 3) 1) = (j + 4) * (2 * j + 9) := by
  have := casB_spin (j + 3) 1
  rw [show j + 3 + 1 = j + 4 from rfl] at this
  rw [this]; grind

theorem dnB_2w1 : dnB (w1 (j + 4) 0 2) * 2 = ddB (j + 4) * ((2 * j + 8) * (2 * j + 11)) := by
  rw [show j + 4 = j + 3 + 1 from rfl, w1_zero, dnB_X 2 (j + 2), show j + 2 + 1 = j + 3 from rfl,
    ddB_succ (j + 3)]
  have e := rf_fact 3 (2 * (j + 2) + 1)
  rw [show fact 3 = 6 from rfl, show 3 + (2 * (j + 2) + 1) = (2 * (j + 3) + 1) + 1 by omega] at e
  have f : fact (2 * (j + 3) + 1 + 1) = (2 * j + 8) * fact (2 * (j + 3) + 1) := by
    rw [show 2 * (j + 3) + 1 + 1 = (2 * (j + 3) + 1) + 1 from rfl]; simp only [fact]; congr 1
  rw [f] at e
  grind

theorem dnB_3w1 : dnB (w1 (j + 4) 0 3) * 6 = ddB (j + 4) * ((2 * j + 13) * (2 * j + 9) * (2 * j + 8)) := by
  rw [show j + 4 = j + 3 + 1 from rfl, w1_zero, dnB_X 3 (j + 2), show j + 2 + 1 = j + 3 from rfl,
    ddB_succ (j + 3)]
  have e := rf_fact 4 (2 * (j + 2) + 1)
  rw [show fact 4 = 24 from rfl, show 4 + (2 * (j + 2) + 1) = (2 * (j + 3) + 1) + 1 + 1 by omega] at e
  have f : fact (2 * (j + 3) + 1 + 1 + 1) = (2 * j + 9) * ((2 * j + 8) * fact (2 * (j + 3) + 1)) := by
    simp only [fact]; congr 1
  rw [f] at e
  grind

theorem casB_2w1 : (B (j + 4)).casD (w1 (j + 4) 0 2) = 16 * j + 72 := by
  rw [casB' j 0 2 (by omega)]; omega

theorem casB_3w1 : (B (j + 4)).casD (w1 (j + 4) 0 3) = 24 * j + 120 := by
  rw [casB' j 0 3 (by omega)]; omega

theorem casB_12 : (B (j + 4)).casD (w2 (j + 4) 0 1 1 1) = 24 * j + 96 := by
  have := casB_w2 (j + 3) 0 1 1 1 (by omega) (by omega) (by omega)
  rw [show j + 3 + 1 = j + 4 from rfl] at this
  rw [this]; simp only [Nat.zero_min]; omega

theorem casB_22 : (B (j + 4)).casD (w1 (j + 4) 1 2) = 32 * j + 128 := by
  rw [casB' j 1 2 (by omega)]; omega

theorem target_B' : (B (j + 4)).target = 2 * (dnB (w1 (j + 4) 1 1) * (16 * j + 56)) := by
  rw [target_B, casB_om2]

/-! ## Bounds for the minimal forbidden weights -/

variable (hj : 7 ≤ j)
include hj

theorem boundB_mid (k : Nat) (hk1 : 2 ≤ k) (hk2 : k ≤ j + 2) :
    (B (j + 4)).target < (B (j + 4)).ind (w1 (j + 4) k 1) := by
  rw [target_B', ind_B _ _ (w1_length _ _ _), casB_mid j k hk2]
  refine lt_scaled (ddB_pos _) (dnB_om2 j) (show _ * 1 = _ by rw [Nat.mul_one, dnB_mid j k hk2]) ?_
  have hab := choose_absorb (2 * j + 8) k
  have hab2 := choose_absorb2 (2 * j + 7) k
  have hge := choose_ge_two (2 * j + 7) k hk1 (by omega)
  have h2 := choose_two (2 * j + 7)
  rw [show 2 * j + 7 + 1 - k = 2 * j + 8 - k by omega, show 2 * j + 7 + 1 = 2 * j + 8 by omega] at hab2
  rw [show 2 * j + 8 + 1 = 2 * j + 9 by omega] at hab
  rw [show 2 * j + 7 - 1 = 2 * j + 6 by omega] at h2
  have hY : choose (2 * j + 9) (k + 1) * (4 * (k + 1) * (2 * j + 8 - k)) =
      4 * ((2 * j + 9) * (2 * j + 8)) * choose (2 * j + 7) k := by
    generalize 2 * j + 8 - k = d at *
    grind
  have h4 : 4 * (2 * j + 7) < choose (2 * j + 7) k := by
    have : 8 * (2 * j + 7) < (2 * j + 7) * (2 * j + 6) := by
      have := Nat.mul_lt_mul_of_pos_right (show 8 < 2 * j + 6 by omega) (show 0 < 2 * j + 7 by omega)
      rw [Nat.mul_comm (2 * j + 6)] at this; exact this
    omega
  rw [hY]
  have := Nat.mul_lt_mul_of_pos_left h4 (show 0 < 4 * ((2 * j + 9) * (2 * j + 8)) by
    apply Nat.mul_pos (by omega); exact Nat.mul_pos (by omega) (by omega))
  grind

theorem boundB_spinor : (B (j + 4)).target < (B (j + 4)).ind (w1 (j + 4) (j + 3) 1) := by
  rw [target_B', ind_B _ _ (w1_length _ _ _), casB_spinor]
  refine lt_scaled (ddB_pos _) (dnB_om2 j) (dnB_spinor j) ?_
  have hp := pow_gt 7 (by omega) 7 (by decide) j hj
  rw [show 2 ^ (j + 4) = 16 * 2 ^ j by rw [Nat.pow_add]; omega]
  have : (2 * j + 9) * (2 * j + 8) * (16 * j + 56) * 1 * 2 = (j + 4) * (2 * j + 9) * 2 * (16 * (2 * j + 7)) := by
    grind
  have h3 : 0 < (j + 4) * (2 * j + 9) * 2 := by apply Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have := Nat.mul_lt_mul_of_pos_left (show 16 * (2 * j + 7) < 16 * 2 ^ j by omega) h3
  grind

theorem boundB_3w1 : (B (j + 4)).target < (B (j + 4)).ind (w1 (j + 4) 0 3) := by
  rw [target_B', ind_B _ _ (w1_length _ _ _), casB_3w1]
  refine lt_scaled (ddB_pos _) (dnB_om2 j) (dnB_3w1 j) ?_
  obtain ⟨t, rfl⟩ : ∃ t, j = 7 + t := ⟨j - 7, by omega⟩
  grind

theorem boundB_2w1 : (B (j + 4)).target < (B (j + 4)).wt (w1 (j + 4) 0 2) := by
  rw [wt_np (pseudoreal_B j 0 2 (by omega) (by omega)), target_B', ind_B _ _ (w1_length _ _ _),
    casB_2w1]
  have := lt_scaled (k := 1) (ddB_pos (j + 4)) (dnB_om2 j) (dnB_2w1 j)
    (CA := 16 * j + 56) (CB := 16 * j + 72) (by obtain ⟨t, rfl⟩ : ∃ t, j = 7 + t := ⟨j - 7, by omega⟩; grind)
  omega

theorem dnB_om2_pos : 0 < dnB (w1 (j + 4) 1 1) := by
  rcases Nat.eq_zero_or_pos (dnB (w1 (j + 4) 1 1)) with h | h
  · have e := dnB_om2 j
    rw [h, Nat.zero_mul] at e
    have := Nat.mul_pos (ddB_pos (j + 4))
      (Nat.mul_pos (show 0 < 2 * j + 9 by omega) (show 0 < 2 * j + 8 by omega))
    omega
  · exact h

theorem boundB_12 : (B (j + 4)).target < (B (j + 4)).ind (w2 (j + 4) 0 1 1 1) := by
  rw [target_B', ind_eq, casB_12]
  have hf := dimNum_factor (B (j + 4)) (LeP_w1_w2 (j + 4)) (mem_corootsB_first (j + 2))
  rw [dot_succ_w1 _ _ _ (by omega), dot_succ_w1 _ _ _ (by omega)] at hf
  simp only [w1_length, w2_length, show 0 < j + 2 + 2 by omega, if_true,
    getD_w1 _ _ _ _ (show 0 < j + 2 + 2 by omega), getD_w2 _ _ _ _ _ _ (show 0 < j + 2 + 2 by omega)] at hf
  simp only [show (0 : Nat) ≠ 1 by omega, if_false] at hf
  rw [dimNum_B _ _ (w1_length _ _ _)] at hf
  have hp := dnB_om2_pos j hj
  have := Nat.mul_lt_mul_of_pos_left (show 16 * j + 56 < 24 * j + 96 by omega) hp
  have := Nat.mul_le_mul_right (24 * j + 96) hf
  grind

theorem boundB_22 : (B (j + 4)).target < (B (j + 4)).ind (w1 (j + 4) 1 2) := by
  rw [target_B', ind_eq, casB_22]
  have hf := dimNum_factor (B (j + 4)) (LeP_w1_w1 (j + 4)) (mem_corootsB_second (j + 1))
  rw [dot_succ_w1 _ _ _ (by omega), dot_succ_w1 _ _ _ (by omega)] at hf
  simp only [w1_length, show 1 < j + 1 + 3 by omega, if_true,
    getD_w1 _ _ _ _ (show 1 < j + 1 + 3 by omega)] at hf
  rw [dimNum_B _ _ (w1_length _ _ _)] at hf
  have hp := dnB_om2_pos j hj
  have := Nat.mul_lt_mul_of_pos_left (show 4 * (16 * j + 56) < 3 * (32 * j + 128) by omega) hp
  have := Nat.mul_le_mul_right (32 * j + 128) hf
  grind

end

/-! ## Reduction to the minimal forbidden weights -/

def soIrrepsW (n : Nat) : List (List Nat) := [w1 n 0 1, w1 n 1 1]

theorem forb_B (j : Nat) (hj : 7 ≤ j) (w : List Nat) (hlen : w.length = j + 4)
    (hne : w ≠ (B (j + 4)).zeroW) (hnot : w ∉ soIrrepsW (j + 4)) :
    (B (j + 4)).target < (B (j + 4)).wt w := by
  obtain ⟨f, rfl⟩ : ∃ f, w = wv (j + 4) f := ⟨_, (eq_wv_getD w).trans (by rw [hlen])⟩
  have mono := fun p (h : LeP p (wv (j + 4) f)) => (B (j + 4)).ind_mono h
  have hw := ind_le_wt (g := B (j + 4)) (wv (j + 4) f)
  have lift : ∀ p, (B (j + 4)).target < (B (j + 4)).ind p → LeP p (wv (j + 4) f) →
      (B (j + 4)).target < (B (j + 4)).wt (wv (j + 4) f) :=
    fun p h1 h2 => Nat.lt_of_lt_of_le h1 (Nat.le_trans (mono p h2) hw)
  by_cases hmid : ∃ k, 2 ≤ k ∧ k ≤ j + 2 ∧ 1 ≤ f k
  · obtain ⟨k, hk1, hk2, hk⟩ := hmid
    exact lift _ (boundB_mid j hj k hk1 hk2) (LeP_w1 _ _ _ _ hk)
  by_cases hsp : 1 ≤ f (j + 3)
  · exact lift _ (boundB_spinor j hj) (LeP_w1 _ _ _ _ hsp)
  have hz : ∀ k, 2 ≤ k → k < j + 4 → f k = 0 := by
    intro k h1 h2
    by_cases hk : k = j + 3
    · subst hk; omega
    · exact nz _ (fun h => hmid ⟨k, h1, by omega, h⟩)
  by_cases hb2 : 2 ≤ f 1
  · exact lift _ (boundB_22 j hj) (LeP_w1 _ _ _ _ hb2)
  by_cases hab : 1 ≤ f 0 ∧ 1 ≤ f 1
  · exact lift _ (boundB_12 j hj) (LeP_w2 _ _ _ _ _ _ hab.1 hab.2)
  by_cases ha3 : 3 ≤ f 0
  · exact lift _ (boundB_3w1 j hj) (LeP_w1 _ _ _ _ ha3)
  have key := sh2_eq (j + 4) f hz
  have hzero : (B (j + 4)).zeroW = List.replicate (j + 4) 0 := by rw [SimpleData.zeroW, rank_B]
  rcases or01 _ hb2 with hb | hb
  · rcases or012 _ ha3 with ha | ha | ha
    · exact absurd (by rw [hzero, zero_sh2, key, ha, hb]) hne
    · exact absurd (by rw [key, ha, hb, ← w1_sh2_0]; simp [soIrrepsW]) hnot
    · rw [key, ha, hb, ← w1_sh2_0]; exact boundB_2w1 j hj
  · have ha := nz _ (fun h => hab ⟨h, by omega⟩)
    exact absurd (by rw [key, ha, hb, ← w1_sh2_1]; simp [soIrrepsW]) hnot

/-! ## Canonical representatives, knapsack, assembly -/

theorem hirr_B (j : Nat) : ∀ w ∈ soIrrepsW (j + 4), (B (j + 4)).canon w ∈ soIrrepsW (j + 4) ∧
    (B (j + 4)).ind ((B (j + 4)).canon w) = (B (j + 4)).ind w ∧
    (B (j + 4)).pseudoreal ((B (j + 4)).canon w) = (B (j + 4)).pseudoreal w := by
  intro w hw
  simp only [soIrrepsW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · rw [canon_self _ _ (dualB_first _ (by omega))]; simp [soIrrepsW]
  · rw [canon_self _ _ (dualB_second _ (by omega))]; simp [soIrrepsW]

theorem soIrrepsW_nodup (n : Nat) (hn : 2 ≤ n) : (soIrrepsW n).Nodup := by
  simp only [soIrrepsW, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, and_true, not_false_eq_true]
  apply ne_of_getD 0
  rw [getD_w1 _ _ _ _ (by omega), getD_w1 _ _ _ _ (by omega)]; simp

theorem knap_SO (K m1 m2 : Nat) (hK : 2 ≤ K) :
    m1 + m2 * K = K ↔ [m1, m2] ∈ [[K, 0], [0, 1]] := by
  constructor
  · intro E
    have h2 : m2 ≤ 1 := by
      rcases Nat.lt_or_ge m2 2 with h | h
      · omega
      · have := Nat.mul_le_mul_right K h; omega
    rcases (show m2 = 0 ∨ m2 = 1 by omega) with rfl | rfl <;> simp at E ⊢ <;> omega
  · intro h
    simp only [List.mem_cons, List.cons.injEq, List.not_mem_nil, or_false, and_true] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem hknap_B (j : Nat) : ∀ m : List Nat, m.length = (soIrrepsW (j + 4)).length →
    (dot m ((soIrrepsW (j + 4)).map (B (j + 4)).wt) = (B (j + 4)).target ↔
      m ∈ [[2 * (j + 4) - 1, 0], [0, 1]]) := by
  intro m hm
  match m, hm with
  | [m1, m2], _ =>
    have I1 : (B (j + 4)).ind (w1 (j + 4) 0 1) = ddB (j + 4) * ((2 * j + 9) * (8 * j + 32)) := by
      rw [ind_B _ _ (w1_length _ _ _), casB_om1]
      have := dnB_om1 j; rw [Nat.mul_one] at this; rw [this, Nat.mul_assoc]
    have I2 : (B (j + 4)).ind (w1 (j + 4) 1 1) =
        ddB (j + 4) * ((2 * j + 9) * (8 * j + 32)) * (2 * j + 7) := by
      rw [ind_B _ _ (w1_length _ _ _), casB_om2]
      apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by omega)
      have := dnB_om2 j
      grind
    have hW : (soIrrepsW (j + 4)).map (B (j + 4)).wt =
        [2 * (ddB (j + 4) * ((2 * j + 9) * (8 * j + 32))),
         2 * (ddB (j + 4) * ((2 * j + 9) * (8 * j + 32)) * (2 * j + 7))] := by
      simp only [soIrrepsW, List.map_cons, List.map_nil]
      rw [wt_np (pseudoreal_B j 0 1 (by omega) (by omega)),
        wt_np (pseudoreal_B j 1 1 (by omega) (by omega)), I1, I2]
    have hT : (B (j + 4)).target = 2 * (ddB (j + 4) * ((2 * j + 9) * (8 * j + 32)) * (2 * j + 7)) := by
      unfold SimpleData.target; rw [adjoint_B, I2]
    rw [hW, hT, show 2 * (j + 4) - 1 = 2 * j + 7 by omega, ← knap_SO (2 * j + 7) m1 m2 (by omega)]
    have hZ : 0 < 2 * (ddB (j + 4) * ((2 * j + 9) * (8 * j + 32))) := by
      have := ddB_pos (j + 4)
      apply Nat.mul_pos (by omega); apply Nat.mul_pos this
      exact Nat.mul_pos (by omega) (by omega)
    generalize ddB (j + 4) * ((2 * j + 9) * (8 * j + 32)) = I at hZ ⊢
    have e1 : dot [m1, m2] [2 * I, 2 * (I * (2 * j + 7))] = 2 * I * (m1 + m2 * (2 * j + 7)) := by
      simp only [dot]; grind
    rw [e1, show 2 * (I * (2 * j + 7)) = 2 * I * (2 * j + 7) by grind]
    exact ⟨Nat.eq_of_mul_eq_mul_left hZ, fun h => by rw [h]⟩

/-- **SO(2n+1), n ≥ 11.**  The conformal contents are `(N-2) vect` and `adj`. -/
theorem classification_SOodd_of (n : Nat) (hn : 11 ≤ n) (c : List Hyper)
    (hv : ∀ h ∈ c, (B n).HyperValid h) :
    (B n).Conformal c ↔
      (∀ h ∈ c, h.w ∈ [ω n 0, ω n 1]) ∧
      [ω n 0, ω n 1].map ((B n).mult c) ∈ [[2 * n - 1, 0], [0, 1]] := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
  rw [ω_eq_w1, ω_eq_w1]
  exact classify_of_wt (g := B (j + 4)) (soIrrepsW (j + 4)) (soIrrepsW (j + 4)) _
    (soIrrepsW_nodup _ (by omega))
    (fun w hw hne hnot => forb_B j (by omega) w (by rw [hw, rank_B]) hne hnot)
    (hirr_B j) (hknap_B j) c hv

end N2
