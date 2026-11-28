import N2Classification.Families.USpCas
import N2Classification.Families.SODim

/-!
# `B n`, `D n`: the Casimir `casD` on sparse weights

Generic one- and two-point formulas for a Gram matrix given by a function `G`, and the row
sums of `(B n).GD` and `(D n).GD`.
-/

namespace N2

theorem inner_gen (n : Nat) (G : Nat → Nat → Nat) (i : Nat) (f : Nat → Nat) :
    lsum ((List.range n).map fun j => G i j * (f j + 2)) =
      lsum ((List.range n).map fun j => f j * G i j) + 2 * lsum ((List.range n).map (G i)) := by
  rw [← lsum_map_mul, ← lsum_map_add]; apply lsum_map_congr; intro j _
  rw [Nat.mul_add, Nat.mul_comm (G i j) (f j)]; omega

section
variable (g : SimpleData) (n : Nat) (G : Nat → Nat → Nat)
  (hG : g.GD = (List.range n).map fun i => (List.range n).map fun j => G i j)
include hG

theorem casD_gen (f : Nat → Nat) :
    g.casD (wv n f) = lsum ((List.range n).map fun i =>
      f i * lsum ((List.range n).map fun j => G i j * (f j + 2))) := by
  simp only [SimpleData.casD, hG, wv, List.map_map]
  rw [dot_map_map]
  apply lsum_map_congr; intro i _
  simp only [Function.comp_apply]
  congr 1
  rw [dot_map_map]; rfl


theorem casD_gen_w1 (p x : Nat) (hp : p < n) :
    g.casD (w1 n p x) = x * (G p p * x + 2 * lsum ((List.range n).map (G p))) := by
  rw [w1, casD_gen g n G hG, lsum_range_one n p x hp, inner_gen, lsum_range_one n p x hp,
    Nat.mul_comm x (G p p)]

theorem casD_gen_w2 (p x q y : Nat) (hp : p < n) (hq : q < n) (hpq : p ≠ q) :
    g.casD (w2 n p x q y) =
      x * (x * G p p + y * G p q + 2 * lsum ((List.range n).map (G p))) +
      y * (x * G q p + y * G q q + 2 * lsum ((List.range n).map (G q))) := by
  rw [w2, casD_gen g n G hG, lsum_range_two n p x q y hp hq hpq, inner_gen, inner_gen,
    lsum_range_two n p x q y hp hq hpq, lsum_range_two n p x q y hp hq hpq]

end

theorem lsum_range_succ_lin : ∀ m, lsum ((List.range m).map fun j => 2 * (j + 1)) = m * (m + 1)
  | 0 => rfl
  | m + 1 => by
      rw [List.range_succ, List.map_append, lsum_append, lsum_range_succ_lin m]
      simp only [List.map, lsum]; grind

/-! ## `B n` -/

/-- The entries of `(B n).GD`. -/
def GB (n i j : Nat) : Nat :=
  if i = n - 1 ∧ j = n - 1 then n
  else if i = n - 1 then 2 * (j + 1)
  else if j = n - 1 then 2 * (i + 1)
  else 4 * (min i j + 1)

theorem GD_B (n : Nat) : (B n).GD = (List.range n).map fun i => (List.range n).map fun j => GB n i j :=
  rfl

theorem rowB_low (m p : Nat) (hp : p < m) :
    lsum ((List.range (m + 1)).map (GB (m + 1) p)) = 2 * (p + 1) * (2 * m + 1 - p) := by
  rw [List.range_succ, List.map_append, lsum_append]
  have h1 : lsum ((List.range m).map (GB (m + 1) p)) = 2 * (2 * lsum ((List.range m).map (GC p))) := by
    rw [← lsum_map_mul, ← lsum_map_mul]; apply lsum_map_congr; intro j hj
    have hj := List.mem_range.mp hj
    simp only [GB, GC, show m + 1 - 1 = m by omega, show p ≠ m by omega, show j ≠ m by omega,
      false_and, if_false]
    omega
  rw [h1, rowsumC m p hp]
  simp only [List.map, lsum, GB, show m + 1 - 1 = m by omega, show p ≠ m by omega, false_and,
    if_false, if_true]
  obtain ⟨u, rfl⟩ : ∃ u, m = p + 1 + u := ⟨m - p - 1, by omega⟩
  rw [show 2 * (p + 1 + u) - p = p + 2 + 2 * u by omega,
    show 2 * (p + 1 + u) + 1 - p = p + 3 + 2 * u by omega]
  grind

theorem rowB_top (m : Nat) :
    lsum ((List.range (m + 1)).map (GB (m + 1) m)) = (m + 1) * (m + 1) := by
  rw [List.range_succ, List.map_append, lsum_append]
  have h1 : lsum ((List.range m).map (GB (m + 1) m)) = lsum ((List.range m).map fun j => 2 * (j + 1)) := by
    apply lsum_map_congr; intro j hj
    have hj := List.mem_range.mp hj
    simp [GB, show j ≠ m by omega]
  rw [h1, lsum_range_succ_lin]
  simp only [List.map, lsum, GB, show m + 1 - 1 = m by omega, and_self, if_true]
  grind

theorem casB_w1 (m p x : Nat) (hp : p < m) :
    (B (m + 1)).casD (w1 (m + 1) p x) = x * (4 * (p + 1) * x + 4 * (p + 1) * (2 * m + 1 - p)) := by
  rw [casD_gen_w1 _ _ _ (GD_B _) p x (by omega), rowB_low m p hp]
  simp only [GB, show m + 1 - 1 = m by omega, show p ≠ m by omega, false_and, if_false,
    Nat.min_self]
  grind

theorem casB_spin (m x : Nat) :
    (B (m + 1)).casD (w1 (m + 1) m x) = x * ((m + 1) * x + 2 * ((m + 1) * (m + 1))) := by
  rw [casD_gen_w1 _ _ _ (GD_B _) m x (by omega), rowB_top m]
  simp only [GB, show m + 1 - 1 = m by omega, and_self, if_true]

theorem casB_w2 (m p x q y : Nat) (hp : p < m) (hq : q < m) (hpq : p ≠ q) :
    (B (m + 1)).casD (w2 (m + 1) p x q y) =
      x * (x * (4 * (p + 1)) + y * (4 * (min p q + 1)) + 4 * (p + 1) * (2 * m + 1 - p)) +
      y * (x * (4 * (min p q + 1)) + y * (4 * (q + 1)) + 4 * (q + 1) * (2 * m + 1 - q)) := by
  rw [casD_gen_w2 _ _ _ (GD_B _) p x q y (by omega) (by omega) hpq, rowB_low m p hp, rowB_low m q hq]
  simp only [GB, show m + 1 - 1 = m by omega, show p ≠ m by omega, show q ≠ m by omega, false_and,
    if_false, Nat.min_self, Nat.min_comm q p]
  grind

/-! ## `D n` -/

/-- The entries of `(D n).GD`. -/
def GDD (n i j : Nat) : Nat :=
  let si := decide (i + 2 ≥ n)
  let sj := decide (j + 2 ≥ n)
  if si && sj then (if i = j then n else n - 2)
  else if si then 2 * (j + 1)
  else if sj then 2 * (i + 1)
  else 4 * (min i j + 1)

theorem GD_D (n : Nat) : (D n).GD = (List.range n).map fun i => (List.range n).map fun j => GDD n i j :=
  rfl

theorem range_add_two (m : Nat) : List.range (m + 2) = List.range m ++ [m, m + 1] := by
  rw [List.range_succ, List.range_succ, List.append_assoc]; rfl

theorem rowD_low (m p : Nat) (hp : p < m) :
    lsum ((List.range (m + 2)).map (GDD (m + 2) p)) = 2 * (p + 1) * (2 * m + 2 - p) := by
  rw [range_add_two, List.map_append, lsum_append]
  have h1 : lsum ((List.range m).map (GDD (m + 2) p)) = 2 * (2 * lsum ((List.range m).map (GC p))) := by
    rw [← lsum_map_mul, ← lsum_map_mul]; apply lsum_map_congr; intro j hj
    have hj := List.mem_range.mp hj
    simp only [GDD, GC, show ¬ (p + 2 ≥ m + 2) by omega, show ¬ (j + 2 ≥ m + 2) by omega,
      decide_false, Bool.false_and, Bool.false_eq_true, if_false]
    omega
  rw [h1, rowsumC m p hp]
  simp only [List.map, lsum, GDD, show ¬ (p + 2 ≥ m + 2) by omega, show m + 2 ≥ m + 2 by omega,
    show m + 1 + 2 ≥ m + 2 by omega, decide_false, decide_true, Bool.false_and, Bool.false_eq_true,
    if_false, if_true]
  obtain ⟨u, rfl⟩ : ∃ u, m = p + 1 + u := ⟨m - p - 1, by omega⟩
  rw [show 2 * (p + 1 + u) - p = p + 2 + 2 * u by omega,
    show 2 * (p + 1 + u) + 2 - p = p + 4 + 2 * u by omega]
  grind

theorem rowD_top (m p : Nat) (hp : p = m ∨ p = m + 1) :
    lsum ((List.range (m + 2)).map (GDD (m + 2) p)) = (m + 1) * (m + 2) := by
  rw [range_add_two, List.map_append, lsum_append]
  have h1 : lsum ((List.range m).map (GDD (m + 2) p)) = lsum ((List.range m).map fun j => 2 * (j + 1)) := by
    apply lsum_map_congr; intro j hj
    have hj := List.mem_range.mp hj
    simp only [GDD, show p + 2 ≥ m + 2 by omega, show ¬ (j + 2 ≥ m + 2) by omega,
      decide_false, decide_true, Bool.true_and, Bool.false_eq_true, if_false, if_true]
  rw [h1, lsum_range_succ_lin]
  simp only [List.map, lsum, GDD, show p + 2 ≥ m + 2 by omega, show m + 2 ≥ m + 2 by omega,
    show m + 1 + 2 ≥ m + 2 by omega, decide_true, Bool.and_self, if_true]
  rcases hp with h | h
  · simp only [h, show m ≠ m + 1 by omega, if_true, if_false]; grind
  · simp only [h, show m + 1 ≠ m by omega, if_true, if_false]; grind

theorem casD_w1' (m p x : Nat) (hp : p < m) :
    (D (m + 2)).casD (w1 (m + 2) p x) = x * (4 * (p + 1) * x + 4 * (p + 1) * (2 * m + 2 - p)) := by
  rw [casD_gen_w1 _ _ _ (GD_D _) p x (by omega), rowD_low m p hp]
  simp only [GDD, show ¬ (p + 2 ≥ m + 2) by omega, decide_false, Bool.false_and, Bool.false_eq_true,
    if_false, Nat.min_self]
  grind

theorem casD_spin (m p x : Nat) (hp : p = m ∨ p = m + 1) :
    (D (m + 2)).casD (w1 (m + 2) p x) = x * ((m + 2) * x + 2 * ((m + 1) * (m + 2))) := by
  rw [casD_gen_w1 _ _ _ (GD_D _) p x (by omega), rowD_top m p hp]
  simp only [GDD, show p + 2 ≥ m + 2 by omega, decide_true, Bool.and_self, if_true]

theorem casD_w2' (m p x q y : Nat) (hp : p < m) (hq : q < m) (hpq : p ≠ q) :
    (D (m + 2)).casD (w2 (m + 2) p x q y) =
      x * (x * (4 * (p + 1)) + y * (4 * (min p q + 1)) + 4 * (p + 1) * (2 * m + 2 - p)) +
      y * (x * (4 * (min p q + 1)) + y * (4 * (q + 1)) + 4 * (q + 1) * (2 * m + 2 - q)) := by
  rw [casD_gen_w2 _ _ _ (GD_D _) p x q y (by omega) (by omega) hpq, rowD_low m p hp, rowD_low m q hq]
  simp only [GDD, show ¬ (p + 2 ≥ m + 2) by omega, show ¬ (q + 2 ≥ m + 2) by omega, decide_false,
    Bool.false_and, Bool.false_eq_true, if_false, Nat.min_self, Nat.min_comm q p]
  grind

end N2
