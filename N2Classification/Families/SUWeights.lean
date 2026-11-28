import N2Classification.Families.SUValues
import N2Classification.Families.SUCas

/-!
# `A n`: the index of the admissible and of the minimal forbidden weights

Rank `n = j + 4`.  Every weight below is a one- or two-point weight `w1`, `w2`.
-/

namespace N2

/-! ## List shapes -/

theorem w1_zero (m x : Nat) : w1 (m + 1) 0 x = x :: List.replicate m 0 := by
  rw [w1, wv_succ, wv_eq_of_zero]; · simp
  intro k _; simp

theorem w1_succ (m p x : Nat) : w1 (m + 1) (p + 1) x = 0 :: w1 m p x := by
  rw [w1, wv_succ, w1]; simp

theorem w2_succ (m p x q y : Nat) : w2 (m + 1) (p + 1) x (q + 1) y = 0 :: w2 m p x q y := by
  rw [w2, wv_succ, w2]; simp

theorem w2_zero (m x q y : Nat) : w2 (m + 1) 0 x (q + 1) y = x :: w1 m q y := by
  rw [w2, wv_succ, w1]; simp

theorem w1_last (j y : Nat) : w1 (j + 1) j y = List.replicate j 0 ++ [y] := by
  rw [w1, wv_succ_right, wv_eq_of_zero]; · simp
  intro k hk; simp; omega

theorem w1_last2 (j y : Nat) : w1 (j + 2) j y = List.replicate j 0 ++ [y, 0] := by
  rw [w1, show j + 2 = j + 1 + 1 from rfl, wv_succ_right, wv_succ_right, wv_eq_of_zero]; · simp
  intro k hk; simp; omega

theorem w1_mid : ∀ (k m : Nat), w1 (k + 1 + m) k 1 = List.replicate k 0 ++ 1 :: List.replicate m 0
  | 0, m => by rw [show 0 + 1 + m = m + 1 by omega, w1_zero]; rfl
  | k + 1, m => by
      rw [show k + 1 + 1 + m = (k + 1 + m) + 1 by omega, w1_succ, w1_mid k m]; rfl

theorem w1_length (n p x : Nat) : (w1 n p x).length = n := by simp [w1]
theorem w2_length (n p x q y : Nat) : (w2 n p x q y).length = n := by simp [w2]

theorem w1_rev (n p x : Nat) (hp : p < n) : (w1 n p x).reverse = w1 n (n - 1 - p) x := by
  rw [w1, wv_reverse, w1]; apply wv_congr; intro k hk
  have : (n - 1 - k = p) ↔ (k = n - 1 - p) := by omega
  simp only [this]

theorem w2_rev (n p x q y : Nat) (hp : p < n) (hq : q < n) :
    (w2 n p x q y).reverse = w2 n (n - 1 - p) x (n - 1 - q) y := by
  rw [w2, wv_reverse, w2]; apply wv_congr; intro k hk
  have h1 : (n - 1 - k = p) ↔ (k = n - 1 - p) := by omega
  have h2 : (n - 1 - k = q) ↔ (k = n - 1 - q) := by omega
  simp only [h1, h2]

theorem w2_swap (n p x q y : Nat) (h : p ≠ q) : w2 n p x q y = w2 n q y p x := by
  rw [w2, w2]; apply wv_congr; intro k _
  by_cases h1 : k = p
  · subst h1; simp [h]
  · simp [h1]

/-- `dn` of a reversed one-point weight. -/
theorem dn_w1_rev (n p x : Nat) (hp : p < n) : dn (w1 n (n - 1 - p) x) = dn (w1 n p x) := by
  rw [← w1_rev n p x hp, dn_reverse]

theorem dn_w2_rev (n p x q y : Nat) (hp : p < n) (hq : q < n) :
    dn (w2 n (n - 1 - p) x (n - 1 - q) y) = dn (w2 n p x q y) := by
  rw [← w2_rev n p x q y hp hq, dn_reverse]

/-! ## The index -/

theorem ind_A (n : Nat) (w : List Nat) (h : w.length = n) :
    (A n).ind w = dn w * (A n).casD w := by
  unfold SimpleData.ind; rw [dimNum_A n w h]

/-- The adjoint weight `ω₁ + ωₙ`. -/
def adjW (n : Nat) : List Nat := w2 n 0 1 (n - 1) 1

theorem dn_adj (j : Nat) :
    dn (adjW (j + 4)) * (fact 1 * fact (1 + 1) * ((j + 2 + 1) * (j + 2 + 2))) =
      dd (j + 4) * (rf (j + 2 + 1) 1 * (1 + 1) * rf (j + 2) (1 + 1) * (1 + 1 + (j + 2) + 2)) := by
  rw [adjW, show j + 4 - 1 = (j + 2) + 1 by omega, show j + 4 = (j + 2 + 1) + 1 by omega,
    w2_zero, w1_last]
  exact dn_M1 1 1 (j + 2)

theorem casD_adj (n : Nat) (hn : 2 ≤ n) :
    2 * (A n).casD (adjW n) =
      1 * (2 * G n 0 0 * 1 + 2 * G n (n - 1) 0 * 1 + (0 + 1) * (n - 0) * (n + 1) * 2) +
      1 * (2 * G n 0 (n - 1) * 1 + 2 * G n (n - 1) (n - 1) * 1 +
        (n - 1 + 1) * (n - (n - 1)) * (n + 1) * 2) :=
  casD_w2 n 0 1 (n - 1) 1 (by omega) (by omega) (by omega)

/-- Comparison with the target `2 ind(adj)` through closed forms. -/
theorem gt_adj {n : Nat} {p : List Nat} (cp Pp Cp ca Pa Ca : Nat)
    (hp : dn p * cp = dd n * Pp) (hC : 2 * (A n).casD p = Cp)
    (ha : dn (adjW n) * ca = dd n * Pa) (hCa : 2 * (A n).casD (adjW n) = Ca)
    (key : 2 * Pa * Ca * cp < Pp * Cp * ca) :
    2 * (dn (adjW n) * (A n).casD (adjW n)) < dn p * (A n).casD p := by
  have hD := dd_pos n
  have e1 : (2 * (dn (adjW n) * (A n).casD (adjW n))) * (cp * ca * 2) =
      dd n * (2 * Pa * Ca * cp) := by grind
  have e2 : (dn p * (A n).casD p) * (cp * ca * 2) = dd n * (Pp * Cp * ca) := by grind
  apply Nat.lt_of_mul_lt_mul_right (a := cp * ca * 2)
  rw [e1, e2]
  exact Nat.mul_lt_mul_of_pos_left key hD

end N2
