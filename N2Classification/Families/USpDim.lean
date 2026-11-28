import N2Classification.Families.SUValues

/-!
# `C n` (`USp(2n)`): the Weyl numerator through the explicit coroots

The coroots of `C n` with first index `1` are `e₁ - eⱼ` (prefix vectors), `e₁` and
`e₁ + eⱼ` (`mixedC`).  Pairing with `b = a + 1` gives the prefix sums `p_j` and the
factors `2 p_L - p_j`, so
`dnC (x :: b) = dnC b · pf 0 ((x::b)+1) · mC 0 ((x::b)+1)` (`dnC_cons`).
-/

namespace N2

theorem rank_C (n : Nat) : (C n).rank = n := by
  simp [SimpleData.rank, C, cartanC, chainCartan]

/-- `mC s [b₁, b₂, …] = ∏_{j ≥ 2} (s + b₁ + ⋯ + b_{j-1} + 2 (b_j + ⋯))`: the factors
`⟨λ+ρ, e₁ + eⱼ⟩`. -/
def mC : Nat → List Nat → Nat
  | _, [] => 1
  | _, [_] => 1
  | s, x :: y :: r => (s + x + 2 * lsum (y :: r)) * mC (s + x) (y :: r)

theorem dot_rep_two : ∀ (b : List Nat), dot b (List.replicate b.length 2) = 2 * lsum b
  | [] => rfl
  | x :: b => by
      simp only [List.length_cons, List.replicate_succ, dot, lsum, dot_rep_two b]
      rw [Nat.mul_add, Nat.mul_comm x 2]

theorem lprod_mixedC : ∀ (L s : Nat) (b : List Nat), b.length = L →
    lprod ((mixedC L).map fun c => s + dot b c) = mC s b
  | 0, _, [], _ => rfl
  | 0, _, _ :: _, h => by simp at h
  | 1, _, [_], _ => rfl
  | 1, _, [], h => by simp at h
  | 1, _, _ :: _ :: _, h => by simp at h
  | _ + 2, _, [], h => by simp at h
  | _ + 2, _, [_], h => by simp at h
  | L + 2, s, x :: y :: r, h => by
      have hl : (y :: r).length = L + 1 := by simpa using h
      simp only [mixedC, List.map_cons, List.map_map, lprod, mC]
      have h1 : dot (x :: y :: r) (1 :: List.replicate (L + 1) 2) = x + 2 * lsum (y :: r) := by
        rw [← hl]; simp only [dot]; rw [dot_rep_two]; omega
      rw [h1, ← lprod_mixedC (L + 1) (s + x) (y :: r) hl]
      congr 1
      · omega
      · congr 1; apply List.map_congr_left; intro c _; simp [dot]; omega

/-- `∏_{α>0} ⟨a+ρ, α^∨⟩` for `C (a.length)`. -/
def dnC (a : List Nat) : Nat := lprod ((corootsC a.length).map fun c => dot (a.map (· + 1)) c)

theorem dimNum_C (n : Nat) (a : List Nat) (h : a.length = n) : (C n).dimNum a = dnC a := by
  subst h; rfl

theorem dnC_cons (x : Nat) (b : List Nat) :
    dnC (x :: b) = dnC b * (pf 0 ((x :: b).map (· + 1)) * mC 0 ((x :: b).map (· + 1))) := by
  unfold dnC
  simp only [List.length_cons, corootsC, List.map_append, List.map_map, lprod_append]
  congr 1
  · congr 1; apply List.map_congr_left; intro c _; simp [dot]
  · rw [← lprod_prefixes (b.length + 1) 0 _ (by simp), ← lprod_mixedC (b.length + 1) 0 _ (by simp)]
    congr 1
    · congr 1; apply List.map_congr_left; intro c _; simp
    · congr 1; apply List.map_congr_left; intro c _; simp

/-! ## Closed forms -/

/-- `mC` on a block of ones: `rf (s+k+1) k`. -/
theorem mC_rep (s k : Nat) : mC s (List.replicate (k + 1) 1) = rf (s + k + 1) k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, List.replicate_succ, mC, ← List.replicate_succ, ih (s + 1)]
      have hs : lsum (List.replicate (k + 1) 1) = k + 1 := by
        clear ih; induction k with
        | zero => rfl
        | succ k ih => rw [List.replicate_succ, lsum, ih]; omega
      rw [hs, rf_succ_right, show s + 1 + k + 1 = s + (k + 1) + 1 by omega]
      rw [Nat.mul_comm]; congr 1; omega

/-- The Weyl denominator of `C m`. -/
def ddC (m : Nat) : Nat := dnC (List.replicate m 0)

theorem ddC_succ (k : Nat) : ddC (k + 1) = ddC k * (fact (k + 1) * rf (k + 1) k) := by
  unfold ddC
  rw [List.replicate_succ, dnC_cons, List.map_cons, map_succ_replicate]
  simp only [Nat.zero_add]
  rw [← List.replicate_succ, pf_rep, rf_zero_eq_fact, mC_rep, Nat.zero_add]

theorem ddC_pos : ∀ m, 0 < ddC m
  | 0 => by decide
  | m + 1 => by
      rw [ddC_succ]
      exact Nat.mul_pos (ddC_pos m) (Nat.mul_pos (fact_pos _) (rf_pos _ _))

/-- One block: `rf` form of `ddC (k+2) / ddC (k+1) = (2k+3)!`. -/
theorem ddC_succ' (k : Nat) : ddC (k + 2) = ddC (k + 1) * fact (2 * k + 3) := by
  rw [ddC_succ]
  have := rf_fact (k + 2) (k + 1)
  rw [show k + 2 + (k + 1) = 2 * k + 3 by omega] at this
  rw [← this, show k + 1 + 1 = k + 2 from rfl, Nat.mul_comm (fact (k + 2))]

theorem lsum_rep_one (k : Nat) : lsum (List.replicate k 1) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, lsum, ih]; omega

theorem mC_cons_rep (s x k : Nat) :
    mC s (x :: List.replicate (k + 1) 1) = (s + x + 2 * (k + 1)) * rf (s + x + k + 1) k := by
  rw [List.replicate_succ]; simp only [mC]
  rw [← List.replicate_succ, mC_rep, lsum_rep_one]

/-- `x ω₁` in rank `k+2`. -/
theorem dnC_C1 (x k : Nat) :
    dnC (x :: List.replicate (k + 1) 0) * fact (x + 1) =
      ddC (k + 1) * ((x + 1) * (x + 2 * k + 3) * fact (2 * k + 2) * rf (2 * k + 2) x) := by
  rw [dnC_cons, List.map_cons, map_succ_replicate]
  simp only [pf, Nat.zero_add, pf_rep]
  rw [mC_cons_rep]
  have e1 := rf_fact (x + 1) (k + 1)
  have e2 := rf_fact (0 + (x + 1) + k + 1) k
  have e3 := rf_fact (2 * k + 2) x
  rw [show x + 1 + (k + 1) = x + k + 2 by omega] at e1
  rw [show 0 + (x + 1) + k + 1 + k = 2 * k + 2 + x by omega,
    show 0 + (x + 1) + k + 1 = x + k + 2 by omega] at e2
  rw [show 0 + (x + 1) + k + 1 = x + k + 2 by omega, show 0 + (x + 1) = x + 1 by omega]
  unfold ddC
  grind

/-- `x ω₁ + y ω₂` in rank `k+3`. -/
theorem dnC_C2 (x y k : Nat) :
    dnC (x :: y :: List.replicate (k + 1) 0) * (fact (y + 1) * fact (x + y + 2)) =
      ddC (k + 1) * ((y + 1) * (y + 2 * k + 3) * fact (2 * k + 2) * rf (2 * k + 2) y *
        ((x + 1) * (x + y + 2) * (x + 2 * y + 2 * k + 5) * (x + y + 2 * k + 4) *
          fact (2 * k + 3) * rf (2 * k + 3) (x + y))) := by
  rw [dnC_cons]
  have h1 := dnC_C1 y k
  simp only [List.map_cons, map_succ_replicate, pf, Nat.zero_add, pf_rep, mC]
  rw [mC_cons_rep, lsum, lsum_rep_one]
  have e1 := rf_fact (x + 1 + (y + 1)) (k + 1)
  have e2 := rf_fact (x + 1 + (y + 1) + k + 1) k
  have e3 := rf_fact (2 * k + 3) (x + y)
  rw [show x + 1 + (y + 1) + (k + 1) = x + y + k + 3 by omega] at e1
  rw [show x + 1 + (y + 1) + k + 1 + k = 2 * k + 3 + (x + y) by omega,
    show x + 1 + (y + 1) + k + 1 = x + y + k + 3 by omega] at e2
  have e4 : fact (x + y + 2) = (x + y + 2) * fact (x + y + 1) := rfl
  rw [show x + 1 + (y + 1) = x + y + 2 by omega] at e1 ⊢
  rw [show x + y + 2 + k + 1 = x + y + k + 3 by omega]
  grind

end N2