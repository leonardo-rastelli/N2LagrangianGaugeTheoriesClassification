import N2Classification.Families.SUValues

/-!
# `B n`, `D n` (`SO(N)`): the Weyl numerator through the explicit coroots

The coroots with first index `1` (`blockB`, `blockD`) are `e₁ - e₂` followed by `e₁ - e₂` plus
the block of the next rank, and a last coroot (`2e₁` for `B`, `e₁ + e₂` for `D`).  Pairing
with `c = a + 1` gives the recursions `bB_cons`, `bD_cons`, hence
`dnB (x :: b) = dnB b · bB 0 ((x::b)+1)` (`dnB_cons`), and similarly for `D`.

Closed forms (in units of the Weyl denominators `ddB`, `ddD`):
* `B n`: `dim (zeros k ++ 1 :: zeros m) = C(2n+1, k+1)` (`m ≥ 1`), `dim (x ω₁)`, spinor `2ⁿ`;
* `D n`: `dim (zeros k ++ 1 :: zeros m) = C(2n, k+1)` (`m ≥ 2`), `dim (x ω₁)`, spinors `2ⁿ⁻¹`.
-/

namespace N2

theorem rank_B (n : Nat) : (B n).rank = n := by
  simp [SimpleData.rank, B, cartanB, chainCartan]

theorem rank_D (n : Nat) : (D n).rank = n := by
  simp [SimpleData.rank, D, cartanD, chainCartan]

theorem rf_add (a m k : Nat) : rf a (m + k) = rf a m * rf (a + m) k := by
  induction m generalizing a with
  | zero => simp [rf]
  | succ m ih =>
      rw [show m + 1 + k = (m + k) + 1 by omega, rf, ih (a + 1), rf,
        show a + 1 + m = a + (m + 1) by omega, Nat.mul_assoc]

theorem replicate_one_append_ne (p : Nat) {r : List Nat} (hr : r ≠ []) :
    ∃ y r', List.replicate p 1 ++ r = y :: r' := by
  cases p with
  | zero =>
      cases r with
      | nil => exact absurd rfl hr
      | cons y r' => exact ⟨y, r', rfl⟩
  | succ p => exact ⟨1, List.replicate p 1 ++ r, rfl⟩

/-! ## `B n` -/

/-- `zB [c₁, …, c_L] = 2(c₁ + ⋯ + c_{L-1}) + c_L = ⟨c, 2e₁⟩`. -/
def zB : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: r => 2 * x + zB (y :: r)

theorem dot_twoE : ∀ (c : List Nat), dot c (twoE c.length) = zB c
  | [] => rfl
  | [x] => by simp [twoE, dot, zB]
  | x :: y :: r => by
      have ih := dot_twoE (y :: r)
      simp only [List.length_cons, twoE] at ih ⊢
      rw [List.replicate_succ, List.cons_append, dot, ih, zB]; omega

/-- The product over the block of first-index coroots, shifted by `s`. -/
def bB (s : Nat) (c : List Nat) : Nat := lprod ((blockB c.length).map fun β => s + dot c β)

theorem bB_one (s x : Nat) : bB s [x] = s + x := by
  simp [bB, blockB, lprod, dot]

theorem dot_cons_zeros (x : Nat) (b : List Nat) : dot (x :: b) (1 :: List.replicate b.length 0) = x := by
  simp [dot, dot_replicate_zero]

theorem bB_cons (s x y : Nat) (r : List Nat) :
    bB s (x :: y :: r) = (s + x) * (bB (s + x) (y :: r) * (s + 2 * x + zB (y :: r))) := by
  unfold bB
  have hl : (y :: r).length = r.length + 1 := rfl
  simp only [List.length_cons, blockB, List.map_cons, List.map_append, List.map_map, lprod,
    lprod_append]
  have h1 : dot (x :: y :: r) (1 :: List.replicate (r.length + 1) 0) = x := by
    rw [← hl]; exact dot_cons_zeros x (y :: r)
  have h2 : dot (x :: y :: r) (2 :: twoE (r.length + 1)) = 2 * x + zB (y :: r) := by
    rw [← hl, dot, dot_twoE]; omega
  rw [h1, h2]
  congr 1
  congr 1
  · congr 1; apply List.map_congr_left; intro c _; simp [dot]; omega
  · simp [lprod]; omega

/-- `∏_{α>0} ⟨a+ρ, α^∨⟩` for `B (a.length)`. -/
def dnB (a : List Nat) : Nat := lprod ((corootsB a.length).map fun c => dot (a.map (· + 1)) c)

theorem dimNum_B (n : Nat) (a : List Nat) (h : a.length = n) : (B n).dimNum a = dnB a := by
  subst h; rfl

theorem dnB_cons (x : Nat) (b : List Nat) : dnB (x :: b) = dnB b * bB 0 ((x :: b).map (· + 1)) := by
  unfold dnB bB
  simp only [List.length_cons, corootsB, List.map_append, List.map_map, lprod_append, List.length_map]
  congr 1
  · congr 1; apply List.map_congr_left; intro c _; simp [dot]
  · congr 1; apply List.map_congr_left; intro c _; simp

theorem zB_ones (p : Nat) {r : List Nat} (hr : r ≠ []) :
    zB (List.replicate p 1 ++ r) = 2 * p + zB r := by
  induction p with
  | zero => simp
  | succ p ih =>
      obtain ⟨y, r', h⟩ := replicate_one_append_ne p hr
      rw [List.replicate_succ, List.cons_append, h, zB, ← h, ih]; omega

/-- Peeling a block of ones. -/
theorem bB_ones (p : Nat) {r : List Nat} (hr : r ≠ []) : ∀ s,
    bB s (List.replicate p 1 ++ r) = rf s p * rf (s + p + zB r) p * bB (s + p) r := by
  induction p with
  | zero => intro s; simp [rf]
  | succ p ih =>
      intro s
      obtain ⟨y, r', h⟩ := replicate_one_append_ne p hr
      rw [List.replicate_succ, List.cons_append, h, bB_cons, ← h, ih (s + 1), zB_ones p hr]
      rw [rf, rf_succ_right (s + (p + 1) + zB r) p]
      rw [show s + 1 + p = s + (p + 1) by omega]
      grind

theorem zB_rep_one (M : Nat) : zB (List.replicate (M + 1) 1) = 2 * M + 1 := by
  have := zB_ones M (r := [1]) (by simp)
  rw [← List.replicate_succ'] at this
  rw [this]; rfl

theorem bB_rep_one (M s : Nat) : bB s (List.replicate (M + 1) 1) = rf s (2 * M + 1) := by
  have := bB_ones M (r := [1]) (by simp) s
  rw [← List.replicate_succ'] at this
  rw [this, bB_one, show zB [1] = 1 from rfl, show 2 * M + 1 = M + (M + 1) by omega, rf_add s M, rf]
  grind

/-- The Weyl denominator of `B m`. -/
def ddB (m : Nat) : Nat := dnB (List.replicate m 0)

theorem ddB_succ (M : Nat) : ddB (M + 1) = ddB M * fact (2 * M + 1) := by
  unfold ddB
  rw [List.replicate_succ, dnB_cons, List.map_cons, map_succ_replicate, ← List.replicate_succ,
    bB_rep_one, rf_zero_eq_fact]

theorem ddB_pos : ∀ m, 0 < ddB m
  | 0 => by decide
  | m + 1 => by rw [ddB_succ]; exact Nat.mul_pos (ddB_pos m) (fact_pos _)

/-- `x ω₁` in rank `M+2`. -/
theorem dnB_X (x M : Nat) :
    dnB (x :: List.replicate (M + 1) 0) =
      ddB (M + 1) * ((x + 1) * rf (x + 1) (2 * M + 1) * (2 * x + 2 * M + 3)) := by
  rw [dnB_cons, List.map_cons, map_succ_replicate, Nat.zero_add,
    show List.replicate (M + 1) 1 = 1 :: List.replicate M 1 from rfl, bB_cons,
    ← List.replicate_succ, bB_rep_one, zB_rep_one]
  unfold ddB
  rw [Nat.zero_add, show 0 + 2 * (x + 1) + (2 * M + 1) = 2 * x + 2 * M + 3 by omega]
  grind

theorem bB_wedge_step (p M : Nat) :
    bB 0 (List.replicate p 1 ++ 2 :: List.replicate (M + 1) 1) * ((p + 1) * (p + 2 * M + 4)) =
      fact (2 * p + 2 * M + 5) := by
  rw [bB_ones p (by simp), List.replicate_succ, bB_cons, ← List.replicate_succ, bB_rep_one,
    zB_rep_one, rf_zero_eq_fact]
  have hz : zB (2 :: List.replicate (M + 1) 1) = 2 * M + 5 := by
    rw [List.replicate_succ, zB, ← List.replicate_succ, zB_rep_one]; omega
  rw [hz, show 0 + p + (2 * M + 5) = p + 2 * M + 5 by omega, show 0 + p = p by omega,
    show p + 2 * 2 + (2 * M + 1) = p + 2 * M + 5 by omega]
  have e1 := rf_fact (p + 2 * M + 5) p
  have e2 := rf_fact (p + 2) (2 * M + 1)
  rw [show p + 2 * M + 5 + p = 2 * p + 2 * M + 5 by omega] at e1
  rw [show p + 2 + (2 * M + 1) = p + 2 * M + 3 by omega] at e2
  have f1 : fact (p + 2) = (p + 2) * ((p + 1) * fact p) := rfl
  have f2 : fact (p + 2 * M + 5) = (p + 2 * M + 5) * ((p + 2 * M + 4) * fact (p + 2 * M + 3)) := by
    rw [show p + 2 * M + 5 = (p + 2 * M + 3) + 1 + 1 by omega]; rfl
  rw [f2] at e1; rw [f1] at e2
  apply Nat.eq_of_mul_eq_mul_right (show 0 < fact p * fact (p + 2 * M + 3) by
    exact Nat.mul_pos (fact_pos _) (fact_pos _))
  grind

/-- `ωₖ₊₁ = Λᵏ⁺¹` in rank `k+1+m` (`m ≥ 1`): `dim = C(2(k+1+m)+1, k+1)`. -/
theorem dnB_wedge : ∀ (k M : Nat),
    dnB (List.replicate k 0 ++ 1 :: List.replicate (M + 1) 0) =
      ddB (k + 1 + (M + 1)) * choose (2 * (k + 1 + (M + 1)) + 1) (k + 1)
  | 0, M => by
      rw [List.replicate_zero, List.nil_append, dnB_X, show 0 + 1 + (M + 1) = M + 1 + 1 by omega,
        ddB_succ (M + 1), choose_one]
      have e := rf_fact 2 (2 * M + 1)
      rw [show fact 2 = 2 from rfl, show 2 + (2 * M + 1) = 2 * M + 3 by omega] at e
      rw [show 2 * (M + 1) + 1 = 2 * M + 3 by omega, ← e]
      grind
  | k + 1, M => by
      rw [List.replicate_succ, List.cons_append, dnB_cons, dnB_wedge k M]
      simp only [List.map_cons, List.map_append, map_succ_replicate, Nat.zero_add]
      rw [← List.cons_append, ← List.replicate_succ,
        show k + 1 + 1 + (M + 1) = (k + 1 + (M + 1)) + 1 by omega, ddB_succ (k + 1 + (M + 1))]
      have hX := bB_wedge_step (k + 1) M
      generalize bB 0 (List.replicate (k + 1) 1 ++ 2 :: List.replicate (M + 1) 1) = X at hX ⊢
      generalize hp : k + 1 = p at hX ⊢
      rw [show 2 * (p + (M + 1)) + 1 = 2 * p + 2 * M + 3 by omega,
        show 2 * (p + (M + 1) + 1) + 1 = 2 * p + 2 * M + 5 by omega]
      have a1 := choose_absorb (2 * p + 2 * M + 4) p
      have a2 := choose_absorb2 (2 * p + 2 * M + 3) p
      rw [show 2 * p + 2 * M + 3 + 1 - p = p + 2 * M + 4 by omega,
        show 2 * p + 2 * M + 3 + 1 = 2 * p + 2 * M + 4 by omega] at a2
      rw [show 2 * p + 2 * M + 4 + 1 = 2 * p + 2 * M + 5 by omega] at a1
      have f3 : fact (2 * p + 2 * M + 5) =
          (2 * p + 2 * M + 5) * ((2 * p + 2 * M + 4) * fact (2 * p + 2 * M + 3)) := by
        rw [show 2 * p + 2 * M + 5 = (2 * p + 2 * M + 3) + 1 + 1 by omega]; rfl
      rw [f3] at hX
      apply Nat.eq_of_mul_eq_mul_right (show 0 < (p + 1) * (p + 2 * M + 4) by
        exact Nat.mul_pos (by omega) (by omega))
      grind

theorem pow_two_succ (k : Nat) : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega

/-- The spinor `ωₙ` of `B (k+1)`: `dim = 2^(k+1)`. -/
theorem dnB_spin : ∀ k, dnB (List.replicate k 0 ++ [1]) = ddB (k + 1) * 2 ^ (k + 1)
  | 0 => by decide
  | k + 1 => by
      rw [List.replicate_succ, List.cons_append, dnB_cons, dnB_spin k]
      simp only [List.map_cons, List.map_append, map_succ_replicate, Nat.zero_add, List.map_nil]
      rw [← List.cons_append, ← List.replicate_succ, bB_ones (k + 1) (by simp), bB_one,
        rf_zero_eq_fact, ddB_succ (k + 1), show zB [2] = 2 from rfl]
      generalize hp : k + 1 = p
      have e1 := rf_fact (p + 2) p
      rw [show p + 2 + p = 2 * p + 1 + 1 by omega] at e1
      have f1 : fact (p + 2) = (p + 2) * ((p + 1) * fact p) := rfl
      have f2 : fact (2 * p + 1 + 1) = (2 * p + 2) * fact (2 * p + 1) := rfl
      rw [f1, f2] at e1
      have h : fact p * rf (p + 2) p * (p + 2) = 2 * fact (2 * p + 1) := by
        apply Nat.eq_of_mul_eq_mul_right (show 0 < p + 1 by omega)
        grind
      simp only [Nat.zero_add, show (1:Nat) + 1 = 2 from rfl]
      rw [pow_two_succ p]
      grind

/-! ## `D n` -/

/-- `zD [c₁, …, c_L] = 2(c₁ + ⋯ + c_{L-2}) + c_{L-1} + c_L = ⟨c, spD L⟩` (`L ≥ 2`). -/
def zD : List Nat → Nat
  | [] => 0
  | [_] => 0
  | [x, y] => x + y
  | x :: y :: z :: r => 2 * x + zD (y :: z :: r)

theorem dot_spD : ∀ (c : List Nat), dot c (spD c.length) = zD c
  | [] => rfl
  | [_] => rfl
  | [x, y] => by simp [spD, dot, zD]
  | x :: y :: z :: r => by
      have ih := dot_spD (y :: z :: r)
      simp only [List.length_cons, spD] at ih ⊢
      rw [List.replicate_succ, List.cons_append, dot, ih, zD]; omega

def bD (s : Nat) (c : List Nat) : Nat := lprod ((blockD c.length).map fun β => s + dot c β)

theorem bD_two (s x y : Nat) : bD s [x, y] = (s + x) * (s + y) := by
  simp [bD, blockD, lprod, dot]

theorem bD_cons (s x y z : Nat) (r : List Nat) :
    bD s (x :: y :: z :: r) = (s + x) * (bD (s + x) (y :: z :: r) * (s + x + zD (y :: z :: r))) := by
  unfold bD
  have hl : (y :: z :: r).length = r.length + 2 := rfl
  simp only [List.length_cons, blockD, List.map_cons, List.map_append, List.map_map, lprod,
    lprod_append]
  have h1 : dot (x :: y :: z :: r) (1 :: List.replicate (r.length + 2) 0) = x := by
    rw [← hl]; exact dot_cons_zeros x (y :: z :: r)
  have h2 : dot (x :: y :: z :: r) (1 :: spD (r.length + 2)) = x + zD (y :: z :: r) := by
    rw [← hl, dot, dot_spD]; omega
  rw [h1, h2]
  congr 1
  congr 1
  · congr 1; apply List.map_congr_left; intro c _; simp [dot]; omega
  · simp [lprod]; omega

/-- `∏_{α>0} ⟨a+ρ, α^∨⟩` for `D (a.length)`. -/
def dnD (a : List Nat) : Nat := lprod ((rootsD a.length).map fun c => dot (a.map (· + 1)) c)

theorem dimNum_D (n : Nat) (a : List Nat) (h : a.length = n) : (D n).dimNum a = dnD a := by
  subst h; rfl

theorem dnD_cons (x : Nat) (b : List Nat) : dnD (x :: b) = dnD b * bD 0 ((x :: b).map (· + 1)) := by
  unfold dnD bD
  simp only [List.length_cons, rootsD, List.map_append, List.map_map, lprod_append, List.length_map]
  congr 1
  · congr 1; apply List.map_congr_left; intro c _; simp [dot]
  · congr 1; apply List.map_congr_left; intro c _; simp

theorem replicate_one_append_two (p : Nat) {r : List Nat} (hr : 2 ≤ r.length) :
    ∃ y z r', List.replicate p 1 ++ r = y :: z :: r' := by
  cases p with
  | zero =>
      match r, hr with
      | y :: z :: r', _ => exact ⟨y, z, r', rfl⟩
  | succ p =>
      cases p with
      | zero =>
          match r, hr with
          | y :: r', _ => exact ⟨1, y, r', rfl⟩
      | succ p => exact ⟨1, 1, List.replicate p 1 ++ r, rfl⟩

theorem zD_ones (p : Nat) {r : List Nat} (hr : 2 ≤ r.length) :
    zD (List.replicate p 1 ++ r) = 2 * p + zD r := by
  induction p with
  | zero => simp
  | succ p ih =>
      obtain ⟨y, z, r', h⟩ := replicate_one_append_two p hr
      rw [List.replicate_succ, List.cons_append, h, zD, ← h, ih]; omega

/-- Peeling a block of ones (`zD r = z + 1`). -/
theorem bD_ones (p : Nat) {r : List Nat} (hr : 2 ≤ r.length) (z : Nat) (hz : zD r = z + 1) : ∀ s,
    bD s (List.replicate p 1 ++ r) = rf s p * rf (s + p + z) p * bD (s + p) r := by
  induction p with
  | zero => intro s; simp [rf]
  | succ p ih =>
      intro s
      obtain ⟨y, w, r', h⟩ := replicate_one_append_two p hr
      rw [List.replicate_succ, List.cons_append, h, bD_cons, ← h, ih (s + 1), zD_ones p hr, hz]
      rw [rf, rf_succ_right (s + (p + 1) + z) p]
      rw [show s + 1 + p = s + (p + 1) by omega]
      grind

theorem bD_rep_one (L s : Nat) :
    bD s (List.replicate (L + 2) 1) = rf s (2 * L + 1) * (s + L + 1) := by
  have := bD_ones L (r := [1, 1]) (by simp) 1 rfl s
  rw [show List.replicate L 1 ++ [1, 1] = List.replicate (L + 2) 1 by
    rw [show L + 2 = L + 1 + 1 from rfl, List.replicate_succ', List.replicate_succ',
      List.append_assoc]; rfl] at this
  rw [this, bD_two, show 2 * L + 1 = L + (L + 1) by omega, rf_add s L, rf]
  grind

theorem zD_rep_one (L : Nat) : zD (List.replicate (L + 2) 1) = 2 * L + 2 := by
  have := zD_ones L (r := [1, 1]) (by simp)
  rw [show List.replicate L 1 ++ [1, 1] = List.replicate (L + 2) 1 by
    rw [show L + 2 = L + 1 + 1 from rfl, List.replicate_succ', List.replicate_succ',
      List.append_assoc]; rfl] at this
  rw [this]; rfl

/-- The Weyl denominator of `D m`. -/
def ddD (m : Nat) : Nat := dnD (List.replicate m 0)

theorem ddD_two : ddD 2 = 1 := by decide

theorem ddD_succ (L : Nat) : ddD (L + 3) = ddD (L + 2) * (fact (2 * L + 3) * (L + 2)) := by
  unfold ddD
  rw [List.replicate_succ, dnD_cons, List.map_cons, map_succ_replicate, ← List.replicate_succ,
    bD_rep_one, rf_zero_eq_fact]
  rw [show 2 * (L + 1) + 1 = 2 * L + 3 by omega, show 0 + (L + 1) + 1 = L + 2 by omega]

theorem ddD_pos : ∀ m, 0 < ddD (m + 2)
  | 0 => by decide
  | m + 1 => by
      rw [show m + 1 + 2 = m + 3 from rfl, ddD_succ]
      exact Nat.mul_pos (ddD_pos m) (Nat.mul_pos (fact_pos _) (by omega))

/-- `x ω₁` in rank `L+3`. -/
theorem dnD_X (x L : Nat) :
    dnD (x :: List.replicate (L + 2) 0) =
      ddD (L + 2) * ((x + 1) * (rf (x + 1) (2 * L + 1) * (x + L + 2)) * (x + 2 * L + 3)) := by
  rw [dnD_cons, List.map_cons, map_succ_replicate, Nat.zero_add,
    show List.replicate (L + 2) 1 = 1 :: 1 :: List.replicate L 1 from rfl, bD_cons,
    show 1 :: 1 :: List.replicate L 1 = List.replicate (L + 2) 1 from rfl, bD_rep_one, zD_rep_one]
  unfold ddD
  rw [Nat.zero_add, show x + 1 + L + 1 = x + L + 2 by omega,
    show x + 1 + (2 * L + 2) = x + 2 * L + 3 by omega]
  simp only [Nat.mul_assoc]

theorem bD_wedge_step (p M : Nat) :
    bD 0 (List.replicate p 1 ++ 2 :: List.replicate (M + 2) 1) * ((p + 1) * (p + 2 * M + 5)) =
      fact (2 * p + 2 * M + 5) * (p + M + 3) := by
  have hz : zD (2 :: List.replicate (M + 2) 1) = (2 * M + 5) + 1 := by
    rw [show List.replicate (M + 2) 1 = 1 :: 1 :: List.replicate M 1 from rfl, zD,
      show 1 :: 1 :: List.replicate M 1 = List.replicate (M + 2) 1 from rfl, zD_rep_one]; omega
  rw [bD_ones p (by simp) _ hz, show List.replicate (M + 2) 1 = 1 :: 1 :: List.replicate M 1 from rfl,
    bD_cons, show 1 :: 1 :: List.replicate M 1 = List.replicate (M + 2) 1 from rfl, bD_rep_one,
    zD_rep_one, rf_zero_eq_fact]
  simp only [Nat.zero_add]
  have e1 := rf_fact (p + (2 * M + 5)) p
  have e2 := rf_fact (p + 2) (2 * M + 1)
  rw [show p + (2 * M + 5) + p = 2 * p + 2 * M + 5 by omega] at e1
  rw [show p + 2 + (2 * M + 1) = p + 2 * M + 3 by omega] at e2
  have f1 : fact (p + 2) = (p + 2) * ((p + 1) * fact p) := rfl
  have f2 : fact (p + (2 * M + 5)) = (p + 2 * M + 5) * ((p + 2 * M + 4) * fact (p + 2 * M + 3)) := by
    rw [show p + (2 * M + 5) = (p + 2 * M + 3) + 1 + 1 by omega]; rfl
  rw [f2] at e1; rw [f1] at e2
  rw [show p + 2 + M + 1 = p + M + 3 by omega, show p + 2 + (2 * M + 2) = p + 2 * M + 4 by omega]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < fact p * fact (p + 2 * M + 3) by
    exact Nat.mul_pos (fact_pos _) (fact_pos _))
  grind

/-- `ωₖ₊₁ = Λᵏ⁺¹` in rank `k+1+m` (`m ≥ 2`): `dim = C(2(k+1+m), k+1)`. -/
theorem dnD_wedge : ∀ (k M : Nat),
    dnD (List.replicate k 0 ++ 1 :: List.replicate (M + 2) 0) =
      ddD (k + 1 + (M + 2)) * choose (2 * (k + 1 + (M + 2))) (k + 1)
  | 0, M => by
      rw [List.replicate_zero, List.nil_append, dnD_X, show 0 + 1 + (M + 2) = M + 3 by omega,
        ddD_succ M, choose_one]
      have e := rf_fact 2 (2 * M + 1)
      rw [show fact 2 = 2 from rfl, show 2 + (2 * M + 1) = 2 * M + 3 by omega] at e
      grind
  | k + 1, M => by
      rw [List.replicate_succ, List.cons_append, dnD_cons, dnD_wedge k M]
      simp only [List.map_cons, List.map_append, map_succ_replicate, Nat.zero_add]
      rw [← List.cons_append, ← List.replicate_succ,
        show k + 1 + 1 + (M + 2) = (k + M + 1) + 3 by omega,
        show k + 1 + (M + 2) = (k + M + 1) + 2 by omega, ddD_succ (k + M + 1)]
      have hX := bD_wedge_step (k + 1) M
      generalize bD 0 (List.replicate (k + 1) 1 ++ 2 :: List.replicate (M + 2) 1) = X at hX ⊢
      generalize hp : k + 1 = p at hX ⊢
      rw [show 2 * (k + M + 1 + 2) = 2 * p + 2 * M + 4 by omega,
        show 2 * (k + M + 1 + 3) = 2 * p + 2 * M + 6 by omega,
        show 2 * (k + M + 1) + 3 = 2 * p + 2 * M + 3 by omega,
        show k + M + 1 + 2 = p + M + 2 by omega]
      have a1 := choose_absorb (2 * p + 2 * M + 5) p
      have a2 := choose_absorb2 (2 * p + 2 * M + 4) p
      rw [show 2 * p + 2 * M + 4 + 1 - p = p + 2 * M + 5 by omega,
        show 2 * p + 2 * M + 4 + 1 = 2 * p + 2 * M + 5 by omega] at a2
      rw [show 2 * p + 2 * M + 5 + 1 = 2 * p + 2 * M + 6 by omega] at a1
      have f3 : fact (2 * p + 2 * M + 5) =
          (2 * p + 2 * M + 5) * ((2 * p + 2 * M + 4) * fact (2 * p + 2 * M + 3)) := by
        rw [show 2 * p + 2 * M + 5 = (2 * p + 2 * M + 3) + 1 + 1 by omega]; rfl
      rw [f3] at hX
      apply Nat.eq_of_mul_eq_mul_right (show 0 < (p + 1) * (p + 2 * M + 5) by
        exact Nat.mul_pos (by omega) (by omega))
      grind

theorem bD_spin_step (p : Nat) (u v : Nat) (huv : (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 2)) :
    bD 0 (List.replicate p 1 ++ [u, v]) = 2 * fact (2 * p + 1) * (p + 1) := by
  have hz : zD [u, v] = 2 + 1 := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hb : bD p [u, v] = (p + 2) * (p + 1) := by
    rw [bD_two]; rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind
  rw [bD_ones p (by simp) _ hz]
  simp only [Nat.zero_add]
  rw [hb, rf_zero_eq_fact]
  have e1 := rf_fact (p + 2) p
  rw [show p + 2 + p = 2 * p + 1 + 1 by omega] at e1
  have f1 : fact (p + 2) = (p + 2) * ((p + 1) * fact p) := rfl
  have f2 : fact (2 * p + 1 + 1) = (2 * p + 2) * fact (2 * p + 1) := rfl
  rw [f1, f2] at e1
  grind

/-- The spinors of `D (k+2)`: `dim = 2^(k+1)`. -/
theorem dnD_spin (u v : Nat) (huv : (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1)) :
    ∀ k, dnD (List.replicate k 0 ++ [u, v]) = ddD (k + 2) * 2 ^ (k + 1)
  | 0 => by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  | k + 1 => by
      rw [List.replicate_succ, List.cons_append, dnD_cons, dnD_spin u v huv k]
      simp only [List.map_cons, List.map_append, map_succ_replicate, Nat.zero_add, List.map_nil]
      rw [← List.cons_append, ← List.replicate_succ,
        bD_spin_step (k + 1) (u + 1) (v + 1) (by omega),
        show k + 1 + 2 = k + 3 from rfl, ddD_succ k, pow_two_succ (k + 1)]
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
      grind

end N2
