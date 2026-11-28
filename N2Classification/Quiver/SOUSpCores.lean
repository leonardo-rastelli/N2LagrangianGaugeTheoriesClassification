import N2Classification.Quiver.SOUSpBound

/-!
# Q5 (b): exit lemma and core bound for `Ẽ₇`, `Ẽ₈` (local model)
-/

namespace N2.Quiver
namespace SOUSpBound

open Shifted SOUSp

theorem bnot_of_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

section e7
variable {τ : Nat → Bool} {Y X Z : Nat → Nat}

/-- Neighbour lists of `e7t`. -/
def nb7 : Nat → List Nat
  | 0 => [1, 2, 5] | 1 => [0] | 2 => [0, 3] | 3 => [2, 4] | 4 => [3] | 5 => [0, 6] | 6 => [5, 7] | 7 => [6] | _ => []

theorem nb7_ok : NbOK e7t nb7 := by unfold NbOK; decide

theorem e7_exit (hL : Loc 8 nb7 τ Y X Z) {a z : Nat} (ha : a < 8) (hz : z ≤ X a)
    (hZ : 1 ≤ Z a) : z ≤ Y a := by
  have b0 := hL.bal 0 (by decide)
  have b1 := hL.bal 1 (by decide)
  have b2 := hL.bal 2 (by decide)
  have b3 := hL.bal 3 (by decide)
  have b4 := hL.bal 4 (by decide)
  have b5 := hL.bal 5 (by decide)
  have b6 := hL.bal 6 (by decide)
  have b7 := hL.bal 7 (by decide)
  have l0 := hL.lo 0 (by decide)
  have l1 := hL.lo 1 (by decide)
  have l2 := hL.lo 2 (by decide)
  have l3 := hL.lo 3 (by decide)
  have l4 := hL.lo 4 (by decide)
  have l5 := hL.lo 5 (by decide)
  have l6 := hL.lo 6 (by decide)
  have l7 := hL.lo 7 (by decide)
  have m0 := hL.lo2 0 (by decide)
  have m1 := hL.lo2 1 (by decide)
  have m2 := hL.lo2 2 (by decide)
  have m3 := hL.lo2 3 (by decide)
  have m4 := hL.lo2 4 (by decide)
  have m5 := hL.lo2 5 (by decide)
  have m6 := hL.lo2 6 (by decide)
  have m7 := hL.lo2 7 (by decide)
  have t1 := bnot_of_ne (hL.bip 0 (by decide) 1 (by decide))
  have t2 := bnot_of_ne (hL.bip 0 (by decide) 2 (by decide))
  have t5 := bnot_of_ne (hL.bip 0 (by decide) 5 (by decide))
  have t3 := bnot_of_ne (hL.bip 2 (by decide) 3 (by decide))
  have t6 := bnot_of_ne (hL.bip 5 (by decide) 6 (by decide))
  have t4 := bnot_of_ne (hL.bip 3 (by decide) 4 (by decide))
  have t7 := bnot_of_ne (hL.bip 6 (by decide) 7 (by decide))
  simp only [nb7, List.map, lsum, List.length] at b0 b1 b2 b3 b4 b5 b6 b7
  rw [t1] at b1 m1
  rw [t2] at b2 m2 t3
  rw [t5] at b5 m5 t6
  rw [t3] at b3 m3 t4
  rw [t6] at b6 m6 t7
  rw [t4] at b4 m4
  rw [t7] at b7 m7
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  all_goals
    generalize τ 0 = c at b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7
    cases c <;> simp at b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 <;> omega

theorem e7_core (hL : Loc 8 nb7 τ Y X Z) {a : Nat} (ha : a < 8) (h1 : 1 ≤ X a)
    (hZ : 1 ≤ Z a) (hso : τ a = true → 2 ≤ X a ∧ Y a ≤ 2 * X a + 2)
    (husp : τ a = false → Y a ≤ 2 * X a) : ∀ b < 8, Y b ≤ 42 := by
  have b0 := hL.bal 0 (by decide)
  have b1 := hL.bal 1 (by decide)
  have b2 := hL.bal 2 (by decide)
  have b3 := hL.bal 3 (by decide)
  have b4 := hL.bal 4 (by decide)
  have b5 := hL.bal 5 (by decide)
  have b6 := hL.bal 6 (by decide)
  have b7 := hL.bal 7 (by decide)
  have l0 := hL.lo 0 (by decide)
  have l1 := hL.lo 1 (by decide)
  have l2 := hL.lo 2 (by decide)
  have l3 := hL.lo 3 (by decide)
  have l4 := hL.lo 4 (by decide)
  have l5 := hL.lo 5 (by decide)
  have l6 := hL.lo 6 (by decide)
  have l7 := hL.lo 7 (by decide)
  have m0 := hL.lo2 0 (by decide)
  have m1 := hL.lo2 1 (by decide)
  have m2 := hL.lo2 2 (by decide)
  have m3 := hL.lo2 3 (by decide)
  have m4 := hL.lo2 4 (by decide)
  have m5 := hL.lo2 5 (by decide)
  have m6 := hL.lo2 6 (by decide)
  have m7 := hL.lo2 7 (by decide)
  have t1 := bnot_of_ne (hL.bip 0 (by decide) 1 (by decide))
  have t2 := bnot_of_ne (hL.bip 0 (by decide) 2 (by decide))
  have t5 := bnot_of_ne (hL.bip 0 (by decide) 5 (by decide))
  have t3 := bnot_of_ne (hL.bip 2 (by decide) 3 (by decide))
  have t6 := bnot_of_ne (hL.bip 5 (by decide) 6 (by decide))
  have t4 := bnot_of_ne (hL.bip 3 (by decide) 4 (by decide))
  have t7 := bnot_of_ne (hL.bip 6 (by decide) 7 (by decide))
  simp only [nb7, List.map, lsum, List.length] at b0 b1 b2 b3 b4 b5 b6 b7
  rw [t1] at b1 m1
  rw [t2] at b2 m2 t3
  rw [t5] at b5 m5 t6
  rw [t3] at b3 m3 t4
  rw [t6] at b6 m6 t7
  rw [t4] at b4 m4
  rw [t7] at b7 m7
  suffices Y 0 ≤ 42 ∧ Y 1 ≤ 42 ∧ Y 2 ≤ 42 ∧ Y 3 ≤ 42 ∧ Y 4 ≤ 42 ∧ Y 5 ≤ 42 ∧ Y 6 ≤ 42 ∧ Y 7 ≤ 42 by
    intro b hb
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by omega
    all_goals omega
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  all_goals
    try rw [t1] at hso husp
    try rw [t2] at hso husp
    try rw [t5] at hso husp
    try rw [t3] at hso husp
    try rw [t6] at hso husp
    try rw [t4] at hso husp
    try rw [t7] at hso husp
    generalize τ 0 = c at b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 hso husp
    cases c <;> simp at b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 hso husp <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end e7

section e8
variable {τ : Nat → Bool} {Y X Z : Nat → Nat}

/-- Neighbour lists of `e8t`. -/
def nb8 : Nat → List Nat
  | 0 => [1, 2, 4] | 1 => [0] | 2 => [0, 3] | 3 => [2] | 4 => [0, 5] | 5 => [4, 6] | 6 => [5, 7] | 7 => [6, 8] | 8 => [7] | _ => []

theorem nb8_ok : NbOK e8t nb8 := by unfold NbOK; decide

theorem e8_exit (hL : Loc 9 nb8 τ Y X Z) {a z : Nat} (ha : a < 9) (hz : z ≤ X a)
    (hZ : 1 ≤ Z a) : z ≤ Y a := by
  have b0 := hL.bal 0 (by decide)
  have b1 := hL.bal 1 (by decide)
  have b2 := hL.bal 2 (by decide)
  have b3 := hL.bal 3 (by decide)
  have b4 := hL.bal 4 (by decide)
  have b5 := hL.bal 5 (by decide)
  have b6 := hL.bal 6 (by decide)
  have b7 := hL.bal 7 (by decide)
  have b8 := hL.bal 8 (by decide)
  have l0 := hL.lo 0 (by decide)
  have l1 := hL.lo 1 (by decide)
  have l2 := hL.lo 2 (by decide)
  have l3 := hL.lo 3 (by decide)
  have l4 := hL.lo 4 (by decide)
  have l5 := hL.lo 5 (by decide)
  have l6 := hL.lo 6 (by decide)
  have l7 := hL.lo 7 (by decide)
  have l8 := hL.lo 8 (by decide)
  have m0 := hL.lo2 0 (by decide)
  have m1 := hL.lo2 1 (by decide)
  have m2 := hL.lo2 2 (by decide)
  have m3 := hL.lo2 3 (by decide)
  have m4 := hL.lo2 4 (by decide)
  have m5 := hL.lo2 5 (by decide)
  have m6 := hL.lo2 6 (by decide)
  have m7 := hL.lo2 7 (by decide)
  have m8 := hL.lo2 8 (by decide)
  have t1 := bnot_of_ne (hL.bip 0 (by decide) 1 (by decide))
  have t2 := bnot_of_ne (hL.bip 0 (by decide) 2 (by decide))
  have t4 := bnot_of_ne (hL.bip 0 (by decide) 4 (by decide))
  have t3 := bnot_of_ne (hL.bip 2 (by decide) 3 (by decide))
  have t5 := bnot_of_ne (hL.bip 4 (by decide) 5 (by decide))
  have t6 := bnot_of_ne (hL.bip 5 (by decide) 6 (by decide))
  have t7 := bnot_of_ne (hL.bip 6 (by decide) 7 (by decide))
  have t8 := bnot_of_ne (hL.bip 7 (by decide) 8 (by decide))
  simp only [nb8, List.map, lsum, List.length] at b0 b1 b2 b3 b4 b5 b6 b7 b8
  rw [t1] at b1 m1
  rw [t2] at b2 m2 t3
  rw [t4] at b4 m4 t5
  rw [t3] at b3 m3
  rw [t5] at b5 m5 t6
  rw [t6] at b6 m6 t7
  rw [t7] at b7 m7 t8
  rw [t8] at b8 m8
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by omega
  all_goals
    generalize τ 0 = c at b0 b1 b2 b3 b4 b5 b6 b7 b8 m0 m1 m2 m3 m4 m5 m6 m7 m8
    cases c <;> simp at b0 b1 b2 b3 b4 b5 b6 b7 b8 m0 m1 m2 m3 m4 m5 m6 m7 m8 <;> omega

theorem e8_core (hL : Loc 9 nb8 τ Y X Z) {a : Nat} (ha : a < 9) (h1 : 1 ≤ X a)
    (hZ : 1 ≤ Z a) (hso : τ a = true → 2 ≤ X a ∧ Y a ≤ 2 * X a + 2)
    (husp : τ a = false → Y a ≤ 2 * X a) : ∀ b < 9, Y b ≤ 42 := by
  have b0 := hL.bal 0 (by decide)
  have b1 := hL.bal 1 (by decide)
  have b2 := hL.bal 2 (by decide)
  have b3 := hL.bal 3 (by decide)
  have b4 := hL.bal 4 (by decide)
  have b5 := hL.bal 5 (by decide)
  have b6 := hL.bal 6 (by decide)
  have b7 := hL.bal 7 (by decide)
  have b8 := hL.bal 8 (by decide)
  have l0 := hL.lo 0 (by decide)
  have l1 := hL.lo 1 (by decide)
  have l2 := hL.lo 2 (by decide)
  have l3 := hL.lo 3 (by decide)
  have l4 := hL.lo 4 (by decide)
  have l5 := hL.lo 5 (by decide)
  have l6 := hL.lo 6 (by decide)
  have l7 := hL.lo 7 (by decide)
  have l8 := hL.lo 8 (by decide)
  have m0 := hL.lo2 0 (by decide)
  have m1 := hL.lo2 1 (by decide)
  have m2 := hL.lo2 2 (by decide)
  have m3 := hL.lo2 3 (by decide)
  have m4 := hL.lo2 4 (by decide)
  have m5 := hL.lo2 5 (by decide)
  have m6 := hL.lo2 6 (by decide)
  have m7 := hL.lo2 7 (by decide)
  have m8 := hL.lo2 8 (by decide)
  have t1 := bnot_of_ne (hL.bip 0 (by decide) 1 (by decide))
  have t2 := bnot_of_ne (hL.bip 0 (by decide) 2 (by decide))
  have t4 := bnot_of_ne (hL.bip 0 (by decide) 4 (by decide))
  have t3 := bnot_of_ne (hL.bip 2 (by decide) 3 (by decide))
  have t5 := bnot_of_ne (hL.bip 4 (by decide) 5 (by decide))
  have t6 := bnot_of_ne (hL.bip 5 (by decide) 6 (by decide))
  have t7 := bnot_of_ne (hL.bip 6 (by decide) 7 (by decide))
  have t8 := bnot_of_ne (hL.bip 7 (by decide) 8 (by decide))
  simp only [nb8, List.map, lsum, List.length] at b0 b1 b2 b3 b4 b5 b6 b7 b8
  rw [t1] at b1 m1
  rw [t2] at b2 m2 t3
  rw [t4] at b4 m4 t5
  rw [t3] at b3 m3
  rw [t5] at b5 m5 t6
  rw [t6] at b6 m6 t7
  rw [t7] at b7 m7 t8
  rw [t8] at b8 m8
  suffices Y 0 ≤ 42 ∧ Y 1 ≤ 42 ∧ Y 2 ≤ 42 ∧ Y 3 ≤ 42 ∧ Y 4 ≤ 42 ∧ Y 5 ≤ 42 ∧ Y 6 ≤ 42 ∧ Y 7 ≤ 42 ∧ Y 8 ≤ 42 by
    intro b hb
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 := by omega
    all_goals omega
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by omega
  all_goals
    try rw [t1] at hso husp
    try rw [t2] at hso husp
    try rw [t4] at hso husp
    try rw [t3] at hso husp
    try rw [t5] at hso husp
    try rw [t6] at hso husp
    try rw [t7] at hso husp
    try rw [t8] at hso husp
    generalize τ 0 = c at b0 b1 b2 b3 b4 b5 b6 b7 b8 m0 m1 m2 m3 m4 m5 m6 m7 m8 hso husp
    cases c <;> simp at b0 b1 b2 b3 b4 b5 b6 b7 b8 m0 m1 m2 m3 m4 m5 m6 m7 m8 hso husp <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end e8

section d4
variable {τ : Nat → Bool} {Y X Z : Nat → Nat}

/-- Neighbour lists of `(dtilde 0)`. -/
def nbd4 : Nat → List Nat
  | 0 => [1, 2, 3, 4] | 1 => [0] | 2 => [0] | 3 => [0] | 4 => [0] | _ => []

theorem nbd4_ok : NbOK (dtilde 0) nbd4 := by unfold NbOK; decide

theorem d4_exit (hL : Loc 5 nbd4 τ Y X Z) {a z : Nat} (ha : a < 5) (hz : z ≤ X a)
    (hZ : 1 ≤ Z a) : z ≤ Y a := by
  have b0 := hL.bal 0 (by decide)
  have b1 := hL.bal 1 (by decide)
  have b2 := hL.bal 2 (by decide)
  have b3 := hL.bal 3 (by decide)
  have b4 := hL.bal 4 (by decide)
  have l0 := hL.lo 0 (by decide)
  have l1 := hL.lo 1 (by decide)
  have l2 := hL.lo 2 (by decide)
  have l3 := hL.lo 3 (by decide)
  have l4 := hL.lo 4 (by decide)
  have m0 := hL.lo2 0 (by decide)
  have m1 := hL.lo2 1 (by decide)
  have m2 := hL.lo2 2 (by decide)
  have m3 := hL.lo2 3 (by decide)
  have m4 := hL.lo2 4 (by decide)
  have t1 := bnot_of_ne (hL.bip 0 (by decide) 1 (by decide))
  have t2 := bnot_of_ne (hL.bip 0 (by decide) 2 (by decide))
  have t3 := bnot_of_ne (hL.bip 0 (by decide) 3 (by decide))
  have t4 := bnot_of_ne (hL.bip 0 (by decide) 4 (by decide))
  simp only [nbd4, List.map, lsum, List.length] at b0 b1 b2 b3 b4
  rw [t1] at b1 m1
  rw [t2] at b2 m2
  rw [t3] at b3 m3
  rw [t4] at b4 m4
  obtain rfl | rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  all_goals
    generalize τ 0 = c at b0 b1 b2 b3 b4 m0 m1 m2 m3 m4
    cases c <;> simp at b0 b1 b2 b3 b4 m0 m1 m2 m3 m4 <;> omega

theorem d4_core (hL : Loc 5 nbd4 τ Y X Z) {a : Nat} (ha : a < 5) (h1 : 1 ≤ X a)
    (hZ : 1 ≤ Z a) (hso : τ a = true → 2 ≤ X a ∧ Y a ≤ 2 * X a + 2)
    (husp : τ a = false → Y a ≤ 2 * X a) : ∀ b < 5, Y b ≤ 42 := by
  have b0 := hL.bal 0 (by decide)
  have b1 := hL.bal 1 (by decide)
  have b2 := hL.bal 2 (by decide)
  have b3 := hL.bal 3 (by decide)
  have b4 := hL.bal 4 (by decide)
  have l0 := hL.lo 0 (by decide)
  have l1 := hL.lo 1 (by decide)
  have l2 := hL.lo 2 (by decide)
  have l3 := hL.lo 3 (by decide)
  have l4 := hL.lo 4 (by decide)
  have m0 := hL.lo2 0 (by decide)
  have m1 := hL.lo2 1 (by decide)
  have m2 := hL.lo2 2 (by decide)
  have m3 := hL.lo2 3 (by decide)
  have m4 := hL.lo2 4 (by decide)
  have t1 := bnot_of_ne (hL.bip 0 (by decide) 1 (by decide))
  have t2 := bnot_of_ne (hL.bip 0 (by decide) 2 (by decide))
  have t3 := bnot_of_ne (hL.bip 0 (by decide) 3 (by decide))
  have t4 := bnot_of_ne (hL.bip 0 (by decide) 4 (by decide))
  simp only [nbd4, List.map, lsum, List.length] at b0 b1 b2 b3 b4
  rw [t1] at b1 m1
  rw [t2] at b2 m2
  rw [t3] at b3 m3
  rw [t4] at b4 m4
  suffices Y 0 ≤ 42 ∧ Y 1 ≤ 42 ∧ Y 2 ≤ 42 ∧ Y 3 ≤ 42 ∧ Y 4 ≤ 42 by
    intro b hb
    obtain rfl | rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    all_goals omega
  obtain rfl | rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  all_goals
    try rw [t1] at hso husp
    try rw [t2] at hso husp
    try rw [t3] at hso husp
    try rw [t4] at hso husp
    generalize τ 0 = c at b0 b1 b2 b3 b4 m0 m1 m2 m3 m4 hso husp
    cases c <;> simp at b0 b1 b2 b3 b4 m0 m1 m2 m3 m4 hso husp <;>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

end d4

end SOUSpBound
end N2.Quiver
