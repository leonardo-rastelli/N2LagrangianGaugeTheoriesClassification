import N2Classification.Families.SUDim

/-!
# `A n`: closed forms of the Weyl numerator on the weights we need

All statements have the form `dn w · c = dd n · P`, with `dd n = dn 0` the Weyl
denominator, `c` a positive constant and `P` a polynomial (in disguise).
-/

namespace N2

/-- The Weyl denominator `∏_{α>0} ⟨ρ, α^∨⟩` of `A m`. -/
def dd (m : Nat) : Nat := dn (List.replicate m 0)

theorem map_succ_replicate (m c : Nat) :
    (List.replicate m c).map (· + 1) = List.replicate m (c + 1) := by
  simp [List.map_replicate]

theorem rf_zero_eq_fact (m : Nat) : rf 0 m = fact m := by
  have := rf_fact 0 m; simp [fact] at this; simpa using this

theorem dd_succ (m : Nat) : dd (m + 1) = dd m * fact (m + 1) := by
  unfold dd
  rw [List.replicate_succ, dn_cons, List.map_cons, map_succ_replicate]
  simp only [Nat.zero_add]
  rw [← List.replicate_succ, pf_rep, rf_zero_eq_fact]

theorem dd_pos : ∀ m, 0 < dd m
  | 0 => by decide
  | m + 1 => by rw [dd_succ]; exact Nat.mul_pos (dd_pos m) (fact_pos _)

/-- `x ω₁` in rank `m+1`: `dim = C(m+1+x, x)`. -/
theorem dn_D1 (x m : Nat) : dn (x :: List.replicate m 0) * fact x = dd (m + 1) * rf (m + 1) x := by
  rw [dn_cons, List.map_cons, map_succ_replicate, dd_succ]
  simp only [pf, Nat.zero_add, pf_rep]
  have e1 := rf_fact x (m + 1)
  have e2 := rf_fact (m + 1) x
  have e3 : rf x (m + 1) = (x + 1) * rf (x + 1) m := rfl
  rw [show m + 1 + x = x + (m + 1) by omega] at e2
  unfold dd at *
  grind

/-- `x ω₁ + y ω₂` in rank `m+2`. -/
theorem dn_D2 (x y m : Nat) :
    dn (x :: y :: List.replicate m 0) * (fact y * fact (x + y + 1)) =
      dd (m + 2) * ((x + 1) * rf (m + 1) y * rf (m + 2) (x + y)) := by
  rw [dn_cons, dn_cons, show m + 2 = m + 1 + 1 from rfl, dd_succ, dd_succ]
  simp only [List.map_cons, map_succ_replicate, pf, Nat.zero_add, pf_rep]
  have e1 := rf_fact y (m + 1)
  have e2 := rf_fact (m + 1) y
  have e3 : rf y (m + 1) = (y + 1) * rf (y + 1) m := rfl
  have e4 := rf_fact (x + y + 1) (m + 1)
  have e5 := rf_fact (m + 2) (x + y)
  have e6 : rf (x + y + 1) (m + 1) = (x + 1 + (y + 1)) * rf (x + 1 + (y + 1)) m := by
    rw [show x + 1 + (y + 1) = x + y + 1 + 1 by omega]; rfl
  rw [show m + 1 + y = y + (m + 1) by omega] at e2
  rw [show m + 2 + (x + y) = x + y + 1 + (m + 1) by omega] at e5
  unfold dd at *
  grind

theorem reverse_rep_append (j : Nat) (l : List Nat) :
    (List.replicate j 0 ++ l).reverse = l.reverse ++ List.replicate j 0 := by
  simp [List.reverse_append, List.reverse_replicate]

/-- `x ω₁ + y ωₙ` in rank `j+2`. -/
theorem dn_M1 (x y j : Nat) :
    dn (x :: (List.replicate j 0 ++ [y])) * (fact y * fact (x + 1) * ((j + 1) * (j + 2))) =
      dd (j + 2) * (rf (j + 1) y * (x + 1) * rf j (x + 1) * (x + y + j + 2)) := by
  rw [dn_cons]
  have hb : dn (List.replicate j 0 ++ [y]) = dn (y :: List.replicate j 0) := by
    rw [← dn_reverse, reverse_rep_append]; rfl
  rw [hb]
  have hD := dn_D1 y j
  simp only [List.map_cons, List.map_append, map_succ_replicate, List.map_nil, pf, Nat.zero_add,
    pf_rep_append, Nat.mul_one]
  rw [show j + 2 = j + 1 + 1 from rfl, dd_succ, show j + 1 + 1 = j + 2 from rfl]
  have e1 := rf_fact (x + 1) j
  have e2 := rf_fact j (x + 1)
  rw [show j + (x + 1) = x + 1 + j by omega] at e2
  have e3 : fact (j + 2) = (j + 2) * ((j + 1) * fact j) := rfl
  grind

/-- `x ω₁ + y ωₙ₋₁` in rank `j+3`. -/
theorem dn_M2 (x y j : Nat) :
    dn (x :: (List.replicate j 0 ++ [y, 0])) *
        (fact y * fact (y + 1) * fact (x + 1) * ((j + 1) * (j + 2) * (j + 3))) =
      dd (j + 3) * (rf (j + 1) y * rf (j + 2) y * (x + 1) * rf j (x + 1) *
        (x + j + y + 2) * (x + j + y + 3)) := by
  rw [dn_cons]
  have hb : dn (List.replicate j 0 ++ [y, 0]) = dn (0 :: y :: List.replicate j 0) := by
    rw [← dn_reverse, reverse_rep_append]; rfl
  rw [hb]
  have hD := dn_D2 0 y j
  simp only [Nat.zero_add] at hD
  simp only [List.map_cons, List.map_append, map_succ_replicate, List.map_nil, pf, Nat.zero_add,
    pf_rep_append, Nat.mul_one]
  rw [show j + 3 = j + 2 + 1 from rfl, dd_succ, show j + 2 + 1 = j + 3 from rfl]
  have e1 := rf_fact (x + 1) j
  have e2 := rf_fact j (x + 1)
  rw [show j + (x + 1) = x + 1 + j by omega] at e2
  have e3 : fact (j + 3) = (j + 3) * ((j + 2) * ((j + 1) * fact j)) := rfl
  grind

/-- `ω₁ + ωₙ₋₁` in rank `j+3`. -/
theorem dn_M2' (j : Nat) :
    dn (1 :: (List.replicate j 0 ++ [1, 0])) * 2 = dd (j + 3) * ((j + 2) * (j + 4) * (j + 5)) := by
  have hM := dn_M2 1 1 j
  simp only [rf, fact, Nat.mul_one] at hM
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 * ((j + 1) * (j + 2) * (j + 3)) by
    apply Nat.mul_pos (by omega); apply Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  grind

/-- `ω₂ + ωₙ₋₁` in rank `j+4`. -/
theorem dn_M3 (j : Nat) :
    dn (0 :: 1 :: (List.replicate j 0 ++ [1, 0])) * 4 =
      dd (j + 4) * ((j + 2) * (j + 5) * (j + 5) * (j + 6)) := by
  rw [dn_cons]
  have hM := dn_M2' j
  simp only [List.map_cons, List.map_append, map_succ_replicate, List.map_nil, pf, Nat.zero_add,
    pf_rep_append, Nat.mul_one]
  rw [show j + 4 = j + 3 + 1 from rfl, dd_succ]
  have e1 := rf_fact 3 j
  rw [show 3 + j = j + 3 by omega, show fact 3 = 6 from rfl] at e1
  have e3 : fact (j + 3 + 1) = (j + 4) * fact (j + 3) := rfl
  rw [e3]
  grind

/-- `ωₖ₊₁` in rank `k+1+m`: `dim = C(k+m+2, k+1)`. -/
theorem dn_Dk : ∀ (k m : Nat),
    dn (List.replicate k 0 ++ 1 :: List.replicate m 0) = dd (k + 1 + m) * choose (k + m + 2) (k + 1)
  | 0, m => by
      have := dn_D1 1 m
      simp only [rf, fact, Nat.mul_one] at this
      simp only [List.replicate, List.nil_append, Nat.zero_add]
      rw [choose_one, show 1 + m = m + 1 by omega]
      simpa using this
  | k + 1, m => by
      rw [List.replicate_succ, List.cons_append, dn_cons, dn_Dk k m]
      simp only [List.map_cons, List.map_append, map_succ_replicate, pf, Nat.zero_add,
        pf_rep_append, pf_rep]
      rw [show k + 1 + 1 + m = (k + 1 + m) + 1 by omega, dd_succ]
      have hR : (1 + k + (1 + 1)) * rf (1 + k + (1 + 1)) m = rf (k + 2) (m + 1) := by
        rw [show 1 + k + (1 + 1) = k + 2 + 1 by omega]; rfl
      have hR2 := rf_fact (k + 2) (m + 1)
      have hr1 : rf 1 k = fact (k + 1) := by
        have := rf_fact 1 k
        rw [show fact 1 = 1 from rfl, Nat.mul_one, Nat.add_comm] at this; exact this
      have hf2 : fact (k + 2) = (k + 2) * fact (k + 1) := rfl
      have hF : fact (k + 2 + (m + 1)) = (k + m + 3) * fact (k + m + 2) := by
        rw [show k + 2 + (m + 1) = (k + m + 2) + 1 by omega]; rfl
      have hab := choose_absorb (k + m + 2) (k + 1)
      rw [hR, hr1, show k + 1 + m + 1 = k + m + 2 by omega,
        show k + 1 + m + 2 = k + m + 2 + 1 by omega]
      apply Nat.eq_of_mul_eq_mul_left (show 0 < k + 2 by omega)
      grind

end N2
