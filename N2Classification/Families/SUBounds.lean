import N2Classification.Families.SUAdj

/-!
# `A n`, `n ≥ 13`: the minimal forbidden weights exceed the target

For each minimal non-admissible weight `p`, `target < ind p`.
-/

namespace N2

/-- Evaluate `min`, `max` and the subtractions in a closed-form index comparison. -/
macro "eval_mm" : tactic => `(tactic| simp (disch := omega) only [Nat.min_eq_left, Nat.min_eq_right,
  Nat.max_eq_left, Nat.max_eq_right, Nat.add_sub_add_left, Nat.add_sub_cancel_left, Nat.sub_zero])

section
variable (j : Nat) (hj : 9 ≤ j)
include hj

/-- `S³` -/
theorem bound_P1 : (A (j + 4)).target < (A (j + 4)).ind (w1 (j + 4) 0 3) := by
  rw [target_A _ (by omega), ind_A _ _ (w1_length _ _ _)]
  have hp := dn_D1 3 (j + 3)
  rw [← w1_zero] at hp
  refine gt_adj _ _ _ _ _ _ hp (casD_w1 (j + 4) 0 3 (by omega)) (dn_adj j)
    (casD_adj (j + 4) (by omega)) ?_
  simp only [rf, fact, G]
  clear hp
  obtain ⟨t, rfl⟩ : ∃ t, j = 9 + t := ⟨j - 9, by omega⟩
  eval_mm
  grind

/-- `S³̄` -/
theorem bound_P2 : (A (j + 4)).target < (A (j + 4)).ind (w1 (j + 4) (j + 3) 3) := by
  rw [target_A _ (by omega), ind_A _ _ (w1_length _ _ _)]
  have hp := dn_D1 3 (j + 3)
  rw [← w1_zero, ← dn_w1_rev (j + 3 + 1) 0 3 (by omega),
    show j + 3 + 1 - 1 - 0 = j + 3 by omega] at hp
  refine gt_adj _ _ _ _ _ _ hp (casD_w1 (j + 4) (j + 3) 3 (by omega)) (dn_adj j)
    (casD_adj (j + 4) (by omega)) ?_
  simp only [rf, fact, G]
  clear hp
  obtain ⟨t, rfl⟩ : ∃ t, j = 9 + t := ⟨j - 9, by omega⟩
  eval_mm
  grind

theorem bound_P3 : (A (j + 4)).target < (A (j + 4)).ind (w2 (j + 4) 0 2 (j + 3) 1) := by
  rw [target_A _ (by omega), ind_A _ _ (w2_length _ _ _ _ _)]
  have hp := dn_M1 2 1 (j + 2)
  rw [← w1_last, ← w2_zero] at hp
  refine gt_adj _ _ _ _ _ _ hp (casD_w2 (j + 4) 0 2 (j + 3) 1 (by omega) (by omega) (by omega))
    (dn_adj j) (casD_adj (j + 4) (by omega)) ?_
  simp only [rf, fact, G]
  clear hp
  obtain ⟨t, rfl⟩ : ∃ t, j = 9 + t := ⟨j - 9, by omega⟩
  eval_mm
  grind

theorem bound_P4 : (A (j + 4)).target < (A (j + 4)).ind (w2 (j + 4) 0 1 (j + 3) 2) := by
  rw [target_A _ (by omega), ind_A _ _ (w2_length _ _ _ _ _)]
  have hp := dn_M1 1 2 (j + 2)
  rw [← w1_last, ← w2_zero] at hp
  refine gt_adj _ _ _ _ _ _ hp (casD_w2 (j + 4) 0 1 (j + 3) 2 (by omega) (by omega) (by omega))
    (dn_adj j) (casD_adj (j + 4) (by omega)) ?_
  simp only [rf, fact, G]
  clear hp
  obtain ⟨t, rfl⟩ : ∃ t, j = 9 + t := ⟨j - 9, by omega⟩
  eval_mm
  grind

theorem bound_P5 : (A (j + 4)).target < (A (j + 4)).ind (w2 (j + 4) 0 1 1 1) := by
  rw [target_A _ (by omega), ind_A _ _ (w2_length _ _ _ _ _)]
  have hp := dn_D2 1 1 (j + 2)
  rw [← w1_zero, ← w2_zero] at hp
  refine gt_adj _ _ _ _ _ _ hp (casD_w2 (j + 4) 0 1 1 1 (by omega) (by omega) (by omega))
    (dn_adj j) (casD_adj (j + 4) (by omega)) ?_
  simp only [rf, fact, G]
  clear hp
  obtain ⟨t, rfl⟩ : ∃ t, j = 9 + t := ⟨j - 9, by omega⟩
  eval_mm
  grind

theorem bound_P6 : (A (j + 4)).target < (A (j + 4)).ind (w1 (j + 4) 1 2) := by
  rw [target_A _ (by omega), ind_A _ _ (w1_length _ _ _)]
  have hp := dn_D2 0 2 (j + 2)
  rw [← w1_zero, ← w1_succ] at hp
  refine gt_adj _ _ _ _ _ _ hp (casD_w1 (j + 4) 1 2 (by omega)) (dn_adj j)
    (casD_adj (j + 4) (by omega)) ?_
  simp only [rf, fact, G]
  clear hp
  obtain ⟨t, rfl⟩ : ∃ t, j = 9 + t := ⟨j - 9, by omega⟩
  eval_mm
  grind

theorem bound_P7 : (A (j + 4)).target < (A (j + 4)).ind (w2 (j + 4) 1 1 (j + 2) 1) := by
  rw [target_A _ (by omega), ind_A _ _ (w2_length _ _ _ _ _)]
  have hp := dn_M3 j
  rw [← w1_last2, ← w2_zero, ← w2_succ] at hp
  refine gt_adj _ _ _ _ _ _ hp (casD_w2 (j + 4) 1 1 (j + 2) 1 (by omega) (by omega) (by omega))
    (dn_adj j) (casD_adj (j + 4) (by omega)) ?_
  simp only [rf, fact, G]
  clear hp
  obtain ⟨t, rfl⟩ : ∃ t, j = 9 + t := ⟨j - 9, by omega⟩
  eval_mm
  grind

theorem bound_P9 : (A (j + 4)).target < (A (j + 4)).ind (w2 (j + 4) 0 1 (j + 2) 1) := by
  rw [target_A _ (by omega), ind_A _ _ (w2_length _ _ _ _ _)]
  have hp := dn_M2' (j + 1)
  rw [← w1_last2, ← w2_zero] at hp
  refine gt_adj _ _ _ _ _ _ hp (casD_w2 (j + 4) 0 1 (j + 2) 1 (by omega) (by omega) (by omega))
    (dn_adj j) (casD_adj (j + 4) (by omega)) ?_
  simp only [rf, fact, G]
  clear hp
  obtain ⟨t, rfl⟩ : ∃ t, j = 9 + t := ⟨j - 9, by omega⟩
  eval_mm
  grind

theorem bound_P8 : (A (j + 4)).target < (A (j + 4)).ind (w2 (j + 4) 1 1 (j + 3) 1) := by
  rw [target_A _ (by omega), ind_A _ _ (w2_length _ _ _ _ _)]
  have hp : dn (w2 (j + 4) 1 1 (j + 3) 1) * 2 = dd (j + 4) * ((j + 3) * (j + 5) * (j + 6)) := by
    have h0 := dn_M2' (j + 1)
    rw [← w1_last2, ← w2_zero, w2_swap _ 0 1 _ 1 (by omega)] at h0
    have hr := dn_w2_rev (j + 4) 1 1 (j + 3) 1 (by omega) (by omega)
    rw [show j + 4 - 1 - 1 = j + 2 by omega, show j + 4 - 1 - (j + 3) = 0 by omega] at hr
    rw [← hr]; exact h0
  refine gt_adj _ _ _ _ _ _ hp (casD_w2 (j + 4) 1 1 (j + 3) 1 (by omega) (by omega) (by omega))
    (dn_adj j) (casD_adj (j + 4) (by omega)) ?_
  simp only [rf, fact, G]
  clear hp
  obtain ⟨t, rfl⟩ : ∃ t, j = 9 + t := ⟨j - 9, by omega⟩
  eval_mm
  grind

theorem bound_P10 : (A (j + 4)).target < (A (j + 4)).ind (w1 (j + 4) (j + 2) 2) := by
  rw [target_A _ (by omega), ind_A _ _ (w1_length _ _ _)]
  have hp := dn_D2 0 2 (j + 2)
  rw [← w1_zero, ← w1_succ, ← dn_w1_rev (j + 2 + 1 + 1) 1 2 (by omega),
    show j + 2 + 1 + 1 - 1 - 1 = j + 2 by omega] at hp
  refine gt_adj _ _ _ _ _ _ hp (casD_w1 (j + 4) (j + 2) 2 (by omega)) (dn_adj j)
    (casD_adj (j + 4) (by omega)) ?_
  simp only [rf, fact, G]
  clear hp
  obtain ⟨t, rfl⟩ : ∃ t, j = 9 + t := ⟨j - 9, by omega⟩
  eval_mm
  grind

theorem bound_P11 : (A (j + 4)).target < (A (j + 4)).ind (w2 (j + 4) (j + 2) 1 (j + 3) 1) := by
  rw [target_A _ (by omega), ind_A _ _ (w2_length _ _ _ _ _)]
  have hp : dn (w2 (j + 4) (j + 2) 1 (j + 3) 1) * (fact 1 * fact (1 + 1 + 1)) =
      dd (j + 4) * ((1 + 1) * rf (j + 2 + 1) 1 * rf (j + 2 + 2) (1 + 1)) := by
    have h0 := dn_D2 1 1 (j + 2)
    rw [← w1_zero, ← w2_zero, w2_swap _ 0 1 1 1 (by omega)] at h0
    have hr := dn_w2_rev (j + 4) (j + 2) 1 (j + 3) 1 (by omega) (by omega)
    rw [show j + 4 - 1 - (j + 2) = 1 by omega, show j + 4 - 1 - (j + 3) = 0 by omega] at hr
    rw [← hr]; exact h0
  refine gt_adj _ _ _ _ _ _ hp
    (casD_w2 (j + 4) (j + 2) 1 (j + 3) 1 (by omega) (by omega) (by omega))
    (dn_adj j) (casD_adj (j + 4) (by omega)) ?_
  simp only [rf, fact, G]
  clear hp
  obtain ⟨t, rfl⟩ : ∃ t, j = 9 + t := ⟨j - 9, by omega⟩
  eval_mm
  grind

end

theorem dn_adj' (j : Nat) : dn (adjW (j + 4)) * 1 = dd (j + 4) * ((j + 4) * (j + 6)) := by
  have h := dn_adj j
  simp only [rf, fact] at h
  rw [Nat.mul_one]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 * ((j + 3) * (j + 4)) by
    apply Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
  grind

theorem casD_adj' (j : Nat) : 2 * (A (j + 4)).casD (adjW (j + 4)) = 4 * (j + 5) * (j + 5) := by
  rw [casD_adj (j + 4) (by omega)]
  simp only [G]
  eval_mm
  grind

theorem casD_mid (j k : Nat) (hk : k < j + 4) :
    2 * (A (j + 4)).casD (w1 (j + 4) k 1) = 2 * (k + 1) * (j + 4 - k) * (j + 6) := by
  rw [casD_w1 (j + 4) k 1 hk, G_of_le (Nat.le_refl k)]
  generalize j + 4 - k = d
  grind

/-- `Λᵏ⁺¹`, `2 ≤ k ≤ n-3`. -/
theorem bound_mid (j k : Nat) (hj : 9 ≤ j) (hk1 : 2 ≤ k) (hk2 : k + 3 ≤ j + 4) :
    (A (j + 4)).target < (A (j + 4)).ind (w1 (j + 4) k 1) := by
  rw [target_A _ (by omega), ind_A _ _ (w1_length _ _ _)]
  obtain ⟨m, hm⟩ : ∃ m, j + 4 = k + 1 + m := ⟨j + 3 - k, by omega⟩
  have hp : dn (w1 (j + 4) k 1) * 1 = dd (j + 4) * choose (j + 5) (k + 1) := by
    rw [hm, w1_mid, dn_Dk, Nat.mul_one, show k + m + 2 = k + 1 + m + 1 by omega,
      show j + 5 = k + 1 + m + 1 by omega]
  refine gt_adj _ _ _ _ _ _ hp (casD_mid j k (by omega)) (dn_adj' j) (casD_adj' j) ?_
  clear hp
  have hab := choose_absorb (j + 4) k
  have hab2 := choose_absorb2 (j + 3) k
  have hge := choose_ge_two (j + 3) k hk1 (by omega)
  have h2 := choose_two (j + 3)
  rw [show j + 3 + 1 - k = j + 4 - k by omega] at hab2
  have hY : choose (j + 5) (k + 1) * (2 * (k + 1) * (j + 4 - k) * (j + 6)) =
      2 * ((j + 4) * (j + 5) * (j + 6)) * choose (j + 3) k := by
    generalize j + 4 - k = d at *
    grind
  have hpoly : 8 * (j + 5) < (j + 3) * (j + 3 - 1) := by
    obtain ⟨t, rfl⟩ : ∃ t, j = 9 + t := ⟨j - 9, by omega⟩
    rw [show 9 + t + 3 - 1 = t + 11 by omega]; grind
  have h4 : 4 * (j + 5) < choose (j + 3) k := by omega
  rw [Nat.mul_one, hY]
  have := Nat.mul_lt_mul_of_pos_left h4 (show 0 < 2 * ((j + 4) * (j + 5) * (j + 6)) by
    apply Nat.mul_pos (by omega); apply Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  grind

end N2
