import N2Classification.Families.SUCas

/-!
# `C n`: the Casimir `casD` on sparse weights

`GDᵢⱼ = min i j + 1` (with `D = 2`); row sums `2 ∑ⱼ GDᵢⱼ = (i+1)(2n-i)`.
-/

namespace N2

def GC (i j : Nat) : Nat := min i j + 1

theorem casD_C (n : Nat) (f : Nat → Nat) :
    (C n).casD (wv n f) = lsum ((List.range n).map fun i =>
      f i * lsum ((List.range n).map fun j => GC i j * (f j + 2))) := by
  simp only [SimpleData.casD, C, wv, List.map_map]
  rw [dot_map_map]
  apply lsum_map_congr; intro i _
  simp only [Function.comp_apply]
  congr 1
  rw [dot_map_map]; rfl

theorem rowsumC_low (i : Nat) : ∀ m, m ≤ i + 1 →
    2 * lsum ((List.range m).map (GC i)) = m * (m + 1)
  | 0, _ => rfl
  | m + 1, h => by
      rw [List.range_succ, List.map_append, lsum_append, Nat.mul_add, rowsumC_low i m (by omega)]
      simp only [List.map, lsum, Nat.add_zero, GC, Nat.min_eq_right (show m ≤ i by omega)]
      grind

theorem rowsumC_high (i : Nat) : ∀ u,
    2 * lsum ((List.range (i + 1 + u)).map (GC i)) = (i + 1) * (i + 2) + 2 * (i + 1) * u
  | 0 => by rw [rowsumC_low i (i + 1 + 0) (by omega)]; grind
  | u + 1 => by
      rw [show i + 1 + (u + 1) = i + 1 + u + 1 by omega, List.range_succ, List.map_append,
        lsum_append, Nat.mul_add, rowsumC_high i u]
      simp only [List.map, lsum, Nat.add_zero, GC, Nat.min_eq_left (show i ≤ i + 1 + u by omega)]
      grind

theorem rowsumC (n i : Nat) (hi : i < n) :
    2 * lsum ((List.range n).map (GC i)) = (i + 1) * (2 * n - i) := by
  obtain ⟨u, rfl⟩ : ∃ u, n = i + 1 + u := ⟨n - i - 1, by omega⟩
  rw [rowsumC_high, show 2 * (i + 1 + u) - i = i + 2 + 2 * u by omega]
  grind

theorem innerC_split (n i : Nat) (f : Nat → Nat) :
    2 * lsum ((List.range n).map fun j => GC i j * (f j + 2)) =
      2 * lsum ((List.range n).map fun j => f j * GC i j) +
        2 * (2 * lsum ((List.range n).map (GC i))) := by
  have : lsum ((List.range n).map fun j => GC i j * (f j + 2)) =
      lsum ((List.range n).map fun j => f j * GC i j) +
        lsum ((List.range n).map fun j => 2 * GC i j) := by
    rw [← lsum_map_add]; apply lsum_map_congr; intro j _; rw [Nat.mul_add, Nat.mul_comm]; omega
  rw [this, lsum_map_mul]; omega

theorem casDC_w1 (n p x : Nat) (hp : p < n) :
    2 * (C n).casD (w1 n p x) = x * (2 * GC p p * x + (p + 1) * (2 * n - p) * 2) := by
  rw [w1, casD_C, lsum_range_one n p x hp]
  have h1 := innerC_split n p (fun k => if k = p then x else 0)
  rw [lsum_range_one n p x hp, rowsumC n p hp] at h1
  rw [Nat.mul_left_comm, h1]
  grind

theorem casDC_w2 (n p x q y : Nat) (hp : p < n) (hq : q < n) (hpq : p ≠ q) :
    2 * (C n).casD (w2 n p x q y) =
      x * (2 * GC p p * x + 2 * GC q p * y + (p + 1) * (2 * n - p) * 2) +
      y * (2 * GC p q * x + 2 * GC q q * y + (q + 1) * (2 * n - q) * 2) := by
  rw [w2, casD_C, lsum_range_two n p x q y hp hq hpq]
  have h1 := innerC_split n p (fun k => if k = p then x else if k = q then y else 0)
  have h2 := innerC_split n q (fun k => if k = p then x else if k = q then y else 0)
  rw [lsum_range_two n p x q y hp hq hpq, rowsumC n p hp] at h1
  rw [lsum_range_two n p x q y hp hq hpq, rowsumC n q hq] at h2
  grind

end N2
