import N2Classification.Catalogue.Search.Bound.Defs

/-!
# The invariant at a generic node: arithmetic

`bnd_node`: at a generic node of label `y ≥ 11` (parent kind `kp`, parent label `yp ≥ y`), if every
child summary satisfies the invariant (with respect to the node) and the clean balance holds
(`BalOK`, from the budget equation), the node's summary satisfies the invariant with respect to
the parent. Three or more children, or two children not both leaves, contradict the balance.
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

/-- The invariant, `Prop` form. -/
def bnd_invP (kp : Kind) (yp : Nat) (s : Sm) : Prop :=
  s.ok = true ∧ ((∃ n : Nat, (1 ≤ n ∧ n ≤ yp + 2) ∧ s.D = n + 1 ∧ s.P = n ∧
      (n : Int) * yp - (n + 1) * s.y ≤ bnd_eps kp n) ∨
    (s.D = 4 ∧ s.P = 4 ∧ 4 * (yp : Int) - 4 * s.y ≤ 8))

theorem bnd_inv_iff (kp : Kind) (yp : Nat) (s : Sm) : bnd_inv kp yp s = true ↔ bnd_invP kp yp s := by
  obtain ⟨y, ok, D, P⟩ := s
  unfold bnd_inv bnd_invP
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hok, ⟨⟨⟨hD, hP⟩, hP2⟩, hE⟩ | ⟨⟨hD, hP⟩, hE⟩⟩
    · refine ⟨hok, .inl ⟨P.toNat, by omega, by omega, by omega, ?_⟩⟩
      have e : ((P.toNat : Nat) : Int) = P := by omega
      rw [e, ← hD]; exact hE
    · exact ⟨hok, .inr ⟨hD, hP, hE⟩⟩
  · rintro ⟨hok, ⟨n, hn, hD, hP, hE⟩ | ⟨hD, hP, hE⟩⟩
    · refine ⟨hok, .inl ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩⟩
      have e : P.toNat = n := by omega
      rw [e, hP, hD]; exact hE
    · exact ⟨hok, .inr ⟨⟨hD, hP⟩, hE⟩⟩

/-- Lower bounds on a child label from the invariant. -/
theorem bnd_lb {kp : Kind} {yp : Nat} {s : Sm} (h : bnd_invP kp yp s) (hy : s.y ≤ yp) :
    yp ≤ 2 * s.y + 2 ∧ (¬ (s.D = 2 ∧ s.P = 1) → 4 ≤ yp → 2 * yp ≤ 3 * s.y + 2) := by
  obtain ⟨-, ⟨n, hn, hD, hP, hE⟩ | ⟨hD, hP, hE⟩⟩ := h
  · have he := bnd_eps_le kp n
    -- `(n+1)·a ≤ yp + 2` with `a = yp − y`
    have key : ((n : Int) + 1) * ((yp : Int) - s.y) ≤ yp + 2 := by
      have : ((n : Int) + 1) * ((yp : Int) - s.y) = (n : Int) * yp - (n + 1) * s.y + yp := by
        simp only [Int.add_mul, Int.mul_sub, Int.one_mul]; omega
      omega
    have ha : (0 : Int) ≤ (yp : Int) - s.y := by omega
    refine ⟨?_, fun hne _ => ?_⟩
    · have : (2 : Int) * ((yp : Int) - s.y) ≤ ((n : Int) + 1) * ((yp : Int) - s.y) :=
        Int.mul_le_mul_of_nonneg_right (by omega) ha
      omega
    · have hn2 : 2 ≤ n := by
        rcases Nat.lt_or_ge n 2 with h | h
        · exact absurd ⟨by rw [hD]; omega, by rw [hP]; omega⟩ hne
        · exact h
      have : (3 : Int) * ((yp : Int) - s.y) ≤ ((n : Int) + 1) * ((yp : Int) - s.y) :=
        Int.mul_le_mul_of_nonneg_right (by omega) ha
      omega
  · refine ⟨by omega, fun _ h4 => by omega⟩

/-- The clean balance at a generic node of kind `kc` (parent kind `kp`, parent label `yp`,
children labels summing to `L`, `len` children). -/
def BalOK (kp kc : Kind) (yp y L len : Nat) : Prop :=
  bnd_ty kp < 3 ∧ bnd_ty kc < 3 ∧ ¬ (bnd_ty kc = 1 ∧ bnd_ty kp = 1) ∧
  (bnd_ty kc ≠ 2 → yp + L + (if bnd_ty kc = 1 ∧ bnd_ty kp = 0 then yp else 0) ≤ 2 * y) ∧
  (bnd_ty kc = 2 → yp + 2 * len + L + (if bnd_ty kp ≠ 1 then yp - 2 else 0) ≤ 2 * y + 2)

theorem ddOf_nil : ddOf [] = (2, 1) := rfl
theorem ddOf_one (a b : Int) : ddOf [(a, b)] = (2 * a - b, a) := by
  simp [ddOf, ddStep]
theorem ddOf_two (a b c d : Int) : ddOf [(a, b), (c, d)] = (2 * (a * c) - (b * c + d * a), a * c) := by
  simp [ddOf, ddStep]

theorem bnd_eps_step (kp kc : Kind) (n : Nat) (h1 : bnd_ty kc = 1 → bnd_ty kp = 2)
    (h2 : bnd_ty kc = 2 → bnd_ty kp = 1) :
    bnd_eps kc n ≤ bnd_eps kp (n + 1) := by
  unfold bnd_eps
  by_cases a1 : bnd_ty kc = 1
  · have := h1 a1; simp only [a1, this]; simp; split <;> split <;> omega
  · by_cases a2 : bnd_ty kc = 2
    · have := h2 a2; simp only [a2, this]; simp; split <;> split <;> omega
    · simp only [a1, a2, if_false]
      split <;> (try split) <;> (try split) <;> omega

/-- **The invariant at a generic node.** -/
theorem bnd_node {kp kc : Kind} {yp y : Nat} {cs : List Sm} (hy : 11 ≤ y) (hyp : y ≤ yp)
    (hinv : ∀ s ∈ cs, bnd_invP kc y s ∧ s.y ≤ y)
    (hbal : BalOK kp kc yp y (lsum (cs.map (·.y))) cs.length) (hst : y = yp → ∀ s ∈ cs, s.y < y) :
    bnd_invP kp yp (smAt false y cs) := by
  obtain ⟨tp, tc, nSS, bA, bC⟩ := hbal
  match cs, hinv, bA, bC with
  | [], _, bA, bC =>
    simp only [lsum, List.map_nil, List.length_nil] at bA bC
    have : smAt false y [] = ⟨y, true, 2, 1⟩ := by simp [smAt, ddOf_nil]
    rw [this]
    refine ⟨rfl, .inl ⟨1, ⟨Nat.le_refl _, by omega⟩, rfl, rfl, ?_⟩⟩
    dsimp only
    have e0 := bnd_eps_nonneg kp 1
    by_cases c2 : bnd_ty kc = 2
    · have := bC c2
      by_cases p1 : bnd_ty kp = 1
      · have : bnd_eps kp 1 = 2 := by simp [bnd_eps, p1]
        simp only [p1, if_false, ne_eq, not_true_eq_false] at *; omega
      · simp only [p1, if_true, ne_eq, not_false_eq_true] at *; omega
    · have := bA c2; split at this <;> omega
  | [s], hinv, bA, bC =>
    simp only [lsum, List.map_cons, List.map_nil, List.length_cons, List.length_nil] at bA bC
    obtain ⟨⟨hok, ⟨n, hn, hD, hP, hE⟩ | ⟨hD, hP, hE⟩⟩, hsy⟩ := hinv s (by simp)
    · have hsm : smAt false y [s] = ⟨y, true, (n : Int) + 2, (n : Int) + 1⟩ := by
        simp only [smAt, List.all_cons, List.all_nil, hok, Bool.and_true, if_true, List.map_cons,
          List.map_nil, ddOf_one, hD, hP]
        rw [if_pos (by simp; omega)]
        congr 1 <;> omega
      have hnb : n + 1 ≤ yp + 2 := by
        by_cases hq : y = yp
        · have := hst hq s (by simp)
          have : (n : Int) * 1 ≤ (n : Int) * ((y : Int) - s.y) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          have := bnd_eps_le kc n
          have e : (n : Int) * ((y : Int) - s.y) = (n : Int) * y - (n + 1) * s.y + s.y := by
            simp only [Int.add_mul, Int.mul_sub, Int.one_mul]; omega
          omega
        · have hc : 1 ≤ yp - y := by omega
          have := hn.2
          omega
      rw [hsm]
      refine ⟨rfl, .inl ⟨n + 1, ⟨by omega, hnb⟩, by simp; omega, by simp, ?_⟩⟩
      simp only
      -- slack `σ = 2y − yp − y_s ≥ 0`, `≥ 1` when the types do not alternate `SO`/`USp`
      have hσ : ∃ σ : Nat, (yp : Int) + s.y + σ = 2 * y ∧
          ((bnd_ty kc = 1 ∧ bnd_ty kp = 0) ∨ (bnd_ty kc = 2 ∧ bnd_ty kp ≠ 1) → 1 ≤ σ) := by
        by_cases c2 : bnd_ty kc = 2
        · have := bC c2
          refine ⟨2 * y - yp - s.y, by split at this <;> omega, fun _ => ?_⟩
          split at this <;> omega
        · have := bA c2
          refine ⟨2 * y - yp - s.y, by split at this <;> omega, fun h => ?_⟩
          rcases h with h | h
          · rw [if_pos h] at this; omega
          · exact absurd h.1 c2
      obtain ⟨σ, hσe, hσ1⟩ := hσ
      have hm : (n : Int) * (yp + s.y + σ) = n * (2 * y) := by rw [hσe]
      simp only [Int.mul_add] at hm
      have hns : (n : Int) * σ ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [hcast]
      simp only [Int.add_mul, Int.one_mul] at hE ⊢
      -- `E_v ≤ ε_c − (n+1)σ`
      by_cases hs : (bnd_ty kc = 1 ∧ bnd_ty kp = 0) ∨ (bnd_ty kc = 2 ∧ bnd_ty kp ≠ 1)
      · have h1 := hσ1 hs
        have : (n : Int) * σ ≥ n := by
          have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ σ by omega) (show (0 : Int) ≤ n by omega)
          omega
        have := bnd_eps_le kc n
        have := bnd_eps_nonneg kp (n + 1)
        have e2 : (n : Int) * (2 * y) = 2 * (n * y) := by
          rw [Int.mul_left_comm]
        omega
      · have := bnd_eps_step kp kc n
          (fun a => by
            have : bnd_ty kp ≠ 1 := fun b => nSS ⟨a, b⟩
            have : bnd_ty kp ≠ 0 := fun b => hs (.inl ⟨a, b⟩)
            omega)
          (fun a => by
            by_cases b : bnd_ty kp = 1
            · exact b
            · exact absurd (.inr ⟨a, b⟩) hs)
        have e2 : (n : Int) * (2 * y) = 2 * (n * y) := by
          rw [Int.mul_left_comm]
        omega
    · have hsm : smAt false y [s] = ⟨y, true, 4, 4⟩ := by
        simp only [smAt, List.all_cons, List.all_nil, hok, Bool.and_true, if_true, List.map_cons,
          List.map_nil, ddOf_one, hD, hP]
        rfl
      rw [hsm]
      refine ⟨rfl, .inr ⟨rfl, rfl, ?_⟩⟩
      simp only
      by_cases c2 : bnd_ty kc = 2
      · have := bC c2; split at this <;> omega
      · have := bA c2; split at this <;> omega
  | [s₁, s₂], hinv, bA, bC =>
    simp only [lsum, List.map_cons, List.map_nil, List.length_cons, List.length_nil] at bA bC
    obtain ⟨h1, hy1⟩ := hinv s₁ (by simp)
    obtain ⟨h2, hy2⟩ := hinv s₂ (by simp)
    have l1 := bnd_lb h1 hy1
    have l2 := bnd_lb h2 hy2
    have hL : yp + (s₁.y + s₂.y) ≤ 2 * y := by
      by_cases c2 : bnd_ty kc = 2
      · have := bC c2; split at this <;> omega
      · have := bA c2; split at this <;> omega
    -- both children are leaves
    have a1 : s₁.D = 2 ∧ s₁.P = 1 := by
      by_cases e : s₁.D = 2 ∧ s₁.P = 1
      · exact e
      · have := l1.2 e (by omega); omega
    have a2 : s₂.D = 2 ∧ s₂.P = 1 := by
      by_cases e : s₂.D = 2 ∧ s₂.P = 1
      · exact e
      · have := l2.2 e (by omega); omega
    have hsm : smAt false y [s₁, s₂] = ⟨y, true, 4, 4⟩ := by
      simp only [smAt, List.all_cons, List.all_nil, h1.1, h2.1, Bool.and_true, if_true,
        List.map_cons, List.map_nil, ddOf_two, a1.1, a1.2, a2.1, a2.2]
      rfl
    rw [hsm]
    refine ⟨rfl, .inr ⟨rfl, rfl, ?_⟩⟩
    simp only
    omega
  | s₁ :: s₂ :: s₃ :: rest, hinv, bA, bC =>
    exfalso
    obtain ⟨h1, hy1⟩ := hinv s₁ (by simp)
    obtain ⟨h2, hy2⟩ := hinv s₂ (by simp)
    obtain ⟨h3, hy3⟩ := hinv s₃ (by simp)
    have l1 := (bnd_lb h1 hy1).1
    have l2 := (bnd_lb h2 hy2).1
    have l3 := (bnd_lb h3 hy3).1
    simp only [lsum, List.map_cons] at bA bC
    by_cases c2 : bnd_ty kc = 2
    · have := bC c2; split at this <;> omega
    · have := bA c2; split at this <;> omega

end Search
end Catalogue
end N2
