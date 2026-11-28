import N2Classification.ClassicalData
import N2Classification.Families.Prelim

/-!
# `A n`: the Casimir `casD` on sparse weights

`GDᵢⱼ = (min i j + 1)(n - max i j)`; its row sums are `2 ∑ⱼ GDᵢⱼ = (i+1)(n-i)(n+1)`.
-/

namespace N2

/-- The entries of `(A n).GD`. -/
def G (n i j : Nat) : Nat := (min i j + 1) * (n - max i j)

theorem G_of_le {n i j : Nat} (h : j ≤ i) : G n i j = (j + 1) * (n - i) := by
  simp [G, Nat.min_eq_right h, Nat.max_eq_left h]

theorem G_of_ge {n i j : Nat} (h : i ≤ j) : G n i j = (i + 1) * (n - j) := by
  simp [G, Nat.min_eq_left h, Nat.max_eq_right h]

theorem casD_A (n : Nat) (f : Nat → Nat) :
    (A n).casD (wv n f) = lsum ((List.range n).map fun i =>
      f i * lsum ((List.range n).map fun j => G n i j * (f j + 2))) := by
  simp only [SimpleData.casD, A, wv, List.map_map]
  rw [dot_map_map]
  apply lsum_map_congr; intro i _
  simp only [Function.comp_apply]
  congr 1
  rw [dot_map_map]
  apply lsum_map_congr; intro j _
  simp only [G, Function.comp_apply, Nat.add_sub_add_right]

/-! ## Row sums -/

theorem rowsum_low (n i : Nat) : ∀ m, m ≤ i + 1 →
    2 * lsum ((List.range m).map (G n i)) = (n - i) * (m * (m + 1))
  | 0, _ => rfl
  | m + 1, h => by
      rw [List.range_succ, List.map_append, lsum_append, Nat.mul_add, rowsum_low n i m (by omega)]
      simp only [List.map, lsum, Nat.add_zero]
      rw [G_of_le (by omega)]
      generalize n - i = d
      grind

theorem rowsum_high (i : Nat) : ∀ u v,
    2 * lsum ((List.range (i + 1 + u)).map (G (i + 1 + u + v) i)) =
      (u + v + 1) * (i + 1) * (i + 2) + (i + 1) * u * (u + 1 + 2 * v)
  | 0, v => by
      rw [rowsum_low _ i (i + 1 + 0) (by omega)]
      rw [show i + 1 + 0 + v - i = v + 1 by omega]
      grind
  | u + 1, v => by
      rw [show i + 1 + (u + 1) = i + 1 + u + 1 by omega, List.range_succ, List.map_append,
        lsum_append, Nat.mul_add, show i + 1 + u + 1 + v = i + 1 + u + (v + 1) by omega,
        rowsum_high i u (v + 1)]
      simp only [List.map, lsum, Nat.add_zero]
      rw [G_of_ge (by omega), show i + 1 + u + (v + 1) - (i + 1 + u) = v + 1 by omega]
      grind

/-- `2 ∑ⱼ GDᵢⱼ = (i+1)(n-i)(n+1)`. -/
theorem rowsum (n i : Nat) (hi : i < n) :
    2 * lsum ((List.range n).map (G n i)) = (i + 1) * (n - i) * (n + 1) := by
  obtain ⟨u, rfl⟩ : ∃ u, n = i + 1 + u := ⟨n - i - 1, by omega⟩
  have := rowsum_high i u 0
  simp only [Nat.add_zero] at this
  rw [this, show i + 1 + u - i = u + 1 by omega]
  grind

/-! ## One- and two-point weights -/

/-- A one-point weight `x ωₚ`. -/
def w1 (n p x : Nat) : List Nat := wv n (fun k => if k = p then x else 0)

/-- A two-point weight `x ωₚ + y ω_q`. -/
def w2 (n p x q y : Nat) : List Nat := wv n (fun k => if k = p then x else if k = q then y else 0)

theorem lsum_range_one (n p x : Nat) (hp : p < n) (h : Nat → Nat) :
    lsum ((List.range n).map fun k => (if k = p then x else 0) * h k) = x * h p := by
  rw [← lsum_range_ite n p (x * h p) hp]
  apply lsum_map_congr; intro k _
  by_cases hk : k = p
  · subst hk; simp
  · simp [hk]

theorem lsum_range_two (n p x q y : Nat) (hp : p < n) (hq : q < n) (hpq : p ≠ q)
    (h : Nat → Nat) :
    lsum ((List.range n).map fun k => (if k = p then x else if k = q then y else 0) * h k) =
      x * h p + y * h q := by
  rw [← lsum_range_ite n p (x * h p) hp, ← lsum_range_ite n q (y * h q) hq, ← lsum_map_add]
  apply lsum_map_congr; intro k _
  by_cases hk : k = p
  · subst hk; simp [hpq]
  · by_cases hk' : k = q
    · subst hk'; simp [hk]
    · simp [hk, hk']

theorem inner_split (n i : Nat) (f : Nat → Nat) :
    2 * lsum ((List.range n).map fun j => G n i j * (f j + 2)) =
      2 * lsum ((List.range n).map fun j => f j * G n i j) +
        2 * (2 * lsum ((List.range n).map (G n i))) := by
  have : lsum ((List.range n).map fun j => G n i j * (f j + 2)) =
      lsum ((List.range n).map fun j => f j * G n i j) +
        lsum ((List.range n).map fun j => 2 * G n i j) := by
    rw [← lsum_map_add]; apply lsum_map_congr; intro j _; rw [Nat.mul_add, Nat.mul_comm]; omega
  rw [this, lsum_map_mul]; omega

theorem casD_w1 (n p x : Nat) (hp : p < n) :
    2 * (A n).casD (w1 n p x) = x * (2 * G n p p * x + (p + 1) * (n - p) * (n + 1) * 2) := by
  rw [w1, casD_A, lsum_range_one n p x hp]
  have h1 := inner_split n p (fun k => if k = p then x else 0)
  rw [lsum_range_one n p x hp, rowsum n p hp] at h1
  rw [Nat.mul_left_comm, h1]
  grind

theorem casD_w2 (n p x q y : Nat) (hp : p < n) (hq : q < n) (hpq : p ≠ q) :
    2 * (A n).casD (w2 n p x q y) =
      x * (2 * G n p p * x + 2 * G n q p * y + (p + 1) * (n - p) * (n + 1) * 2) +
      y * (2 * G n p q * x + 2 * G n q q * y + (q + 1) * (n - q) * (n + 1) * 2) := by
  rw [w2, casD_A, lsum_range_two n p x q y hp hq hpq]
  have h1 := inner_split n p (fun k => if k = p then x else if k = q then y else 0)
  have h2 := inner_split n q (fun k => if k = p then x else if k = q then y else 0)
  rw [lsum_range_two n p x q y hp hq hpq, rowsum n p hp] at h1
  rw [lsum_range_two n p x q y hp hq hpq, rowsum n q hq] at h2
  grind

end N2
