import N2Classification.Families.USpAdj
import N2Classification.Families.USpCas

/-!
# `C n`: closed forms of the Weyl numerator relative to `ddC n`

* `x ω₁` and `x ω₁ + y ω₂` in rank `k+3` (from `dnC_C1`, `dnC_C2`);
* the fundamental weights `ω_{p+1}` (0-based `p`) in rank `p+1+r`:
  `dnC ω_{p+1} · (p+2r+3) = ddC · (2r+2) · C(2p+2r+3, p+1)`, i.e.
  `dim Λ^k_0 = (2n-2k+2) C(2n+1,k) / (2n-k+2)`, proved by peeling the leading zero
  (block ratio `2n(2n+1) / (k(2n-k+2))`).
-/

namespace N2

/-! ## `x ω₁`, `x ω₁ + y ω₂` -/

theorem dnC_V1 (x k : Nat) :
    dnC (x :: List.replicate (k + 2) 0) * (fact (x + 1) * (2 * k + 5)) =
      ddC (k + 3) * ((x + 1) * (x + 2 * k + 5) * rf (2 * k + 4) x) := by
  have h := dnC_C1 x (k + 1)
  have hd := ddC_succ' (k + 1)
  rw [show k + 1 + 1 = k + 2 by omega, show 2 * (k + 1) + 2 = 2 * k + 4 by omega] at h
  rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega,
    show 2 * (k + 1) + 3 = 2 * k + 4 + 1 by omega] at hd
  have hf : fact (2 * k + 4 + 1) = (2 * k + 5) * fact (2 * k + 4) := rfl
  rw [hd, hf, ← Nat.mul_assoc, h]
  grind

theorem dnC_V2 (x y k : Nat) :
    dnC (x :: y :: List.replicate (k + 1) 0) *
        (fact (y + 1) * fact (x + y + 2) * ((2 * k + 3) * (2 * k + 4) * (2 * k + 5))) =
      ddC (k + 3) * ((y + 1) * (y + 2 * k + 3) * rf (2 * k + 2) y *
        ((x + 1) * (x + y + 2) * (x + 2 * y + 2 * k + 5) * (x + y + 2 * k + 4) *
          rf (2 * k + 3) (x + y))) := by
  have h := dnC_C2 x y k
  have hd1 := ddC_succ' k
  have hd2 := ddC_succ' (k + 1)
  rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega,
    show 2 * (k + 1) + 3 = 2 * k + 2 + 3 by omega] at hd2
  rw [show k + 2 = k + 2 from rfl] at hd1
  have hf5 : fact (2 * k + 2 + 3) = (2 * k + 5) * ((2 * k + 4) * ((2 * k + 3) * fact (2 * k + 2))) :=
    rfl
  have hf3 : fact (2 * k + 3) = (2 * k + 3) * fact (2 * k + 2) := rfl
  rw [hd2, hd1, hf5, ← Nat.mul_assoc, h, hf3]
  grind

/-! ## Helpers for `mC` and `pf` on blocks of ones -/

theorem mC_rep_append (M : List Nat) (hM : M ≠ []) (hT : 1 ≤ lsum M) :
    ∀ q s, mC s (List.replicate q 1 ++ M) = rf (s + q + 2 * lsum M - 1) q * mC (s + q) M
  | 0, s => by simp [rf]
  | q + 1, s => by
      have ih := mC_rep_append M hM hT q (s + 1)
      have hl : lsum (List.replicate q 1 ++ M) = q + lsum M := by
        rw [lsum_append, lsum_rep_one]
      obtain ⟨y, R, hyR⟩ : ∃ y R, List.replicate q 1 ++ M = y :: R := by
        cases q with
        | zero => cases M with
          | nil => exact absurd rfl hM
          | cons y R => exact ⟨y, R, rfl⟩
        | succ q => exact ⟨1, _, rfl⟩
      rw [List.replicate_succ, List.cons_append, hyR, mC, ← hyR, ih, hl, rf_succ_right,
        show s + 1 + q = s + (q + 1) by omega,
        show s + (q + 1) + 2 * lsum M - 1 + q + 1 = s + 1 + 2 * (q + lsum M) by omega]
      grind

theorem lsum_two_rep (r : Nat) : lsum (2 :: List.replicate r 1) = r + 2 := by
  simp only [lsum, lsum_rep_one]; omega

/-- (a) prefix part of the block. -/
theorem pf_block (p r : Nat) :
    pf 0 (List.replicate (p + 1) 1 ++ 2 :: List.replicate r 1) * (p + 2) = fact (p + r + 3) := by
  rw [pf_rep_append, rf_zero_eq_fact, Nat.zero_add,
    show pf (p + 1) (2 :: List.replicate r 1) = (p + 1 + 2) * pf (p + 1 + 2) (List.replicate r 1)
      from rfl, pf_rep, show p + 1 + 2 = p + 3 by omega]
  have h := rf_fact (p + 3) r
  rw [show p + 3 + r = p + r + 3 by omega] at h
  have hf : fact (p + 3) = (p + 3) * ((p + 2) * fact (p + 1)) := rfl
  rw [← h, hf]
  grind

/-- (b) mixed part of the block. -/
theorem mC_block (p r : Nat) :
    mC 0 (List.replicate (p + 1) 1 ++ 2 :: List.replicate r 1) * (p + 2 * r + 4) *
      fact (p + r + 3) = fact (2 * p + 2 * r + 5) := by
  rw [mC_rep_append _ (by simp) (by rw [lsum_two_rep]; omega), lsum_two_rep,
    show 0 + (p + 1) + 2 * (r + 2) - 1 = p + 2 * r + 4 by omega, Nat.zero_add]
  have h1 := rf_fact (p + 2 * r + 4) (p + 1)
  rw [show p + 2 * r + 4 + (p + 1) = 2 * p + 2 * r + 5 by omega] at h1
  rw [← h1]
  cases r with
  | zero =>
      rw [show mC (p + 1) (2 :: List.replicate 0 1) = 1 from rfl]
      have hf : fact (p + 2 * 0 + 4) = (p + 4) * fact (p + 0 + 3) := rfl
      rw [hf]; grind
  | succ j =>
      rw [mC_cons_rep]
      have h2 := rf_fact (p + 1 + 2 + j + 1) j
      rw [show p + 1 + 2 + j + 1 = p + (j + 1) + 3 by omega,
        show p + (j + 1) + 3 + j = p + 2 * (j + 1) + 2 by omega] at h2
      have hf : fact (p + 2 * (j + 1) + 4) =
          (p + 2 * (j + 1) + 4) * ((p + 2 * (j + 1) + 3) * fact (p + 2 * (j + 1) + 2)) := rfl
      rw [show p + 1 + 2 + j + 1 = p + (j + 1) + 3 by omega, hf, ← h2,
        show p + 1 + 2 + 2 * (j + 1) = p + 2 * (j + 1) + 3 by omega]
      grind

/-- (c) the block of the zero weight. -/
theorem zero_block (n : Nat) :
    fact (n + 1) * rf (n + 1) n * ((2 * n + 2) * (2 * n + 3)) = fact (2 * n + 3) := by
  have h := rf_fact (n + 1) n
  rw [show n + 1 + n = 2 * n + 1 by omega] at h
  have hf : fact (2 * n + 3) = (2 * n + 3) * ((2 * n + 2) * fact (2 * n + 1)) := rfl
  rw [hf, ← h]; grind

/-! ## The fundamental weights -/

theorem dnC_one (r : Nat) : dnC (1 :: List.replicate r 0) = ddC (r + 1) * (2 * r + 2) := by
  cases r with
  | zero => decide
  | succ k =>
      have h := dnC_C1 1 k
      have hd := ddC_succ' k
      have hf : fact (2 * k + 3) = (2 * k + 3) * fact (2 * k + 2) := rfl
      rw [show rf (2 * k + 2) 1 = 2 * k + 3 by simp [rf], show fact (1 + 1) = 2 from rfl] at h
      rw [show k + 1 + 1 = k + 2 from rfl, hd, hf]
      apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by omega)
      rw [h]; grind

theorem dnC_mid : ∀ (p r : Nat),
    dnC (List.replicate p 0 ++ 1 :: List.replicate r 0) * (p + 2 * r + 3) =
      ddC (p + 1 + r) * (2 * r + 2) * choose (2 * p + 2 * r + 3) (p + 1)
  | 0, r => by
      simp only [List.replicate, List.nil_append]
      rw [dnC_one, choose_one]; grind
  | p + 1, r => by
      have ih := dnC_mid p r
      rw [List.replicate_succ, List.cons_append, dnC_cons]
      have hL : (0 :: (List.replicate p 0 ++ 1 :: List.replicate r 0)).map (· + 1) =
          List.replicate (p + 1) 1 ++ 2 :: List.replicate r 1 := by
        simp [List.map_replicate, List.replicate_succ]
      rw [hL]
      have ha := pf_block p r
      have hb := mC_block p r
      have hd := ddC_succ (p + 1 + r)
      have hc := zero_block (p + 1 + r)
      rw [show p + 1 + 1 + r = p + 1 + r + 1 by omega, hd]
      generalize pf 0 (List.replicate (p + 1) 1 ++ 2 :: List.replicate r 1) = PF at ha ⊢
      generalize mC 0 (List.replicate (p + 1) 1 ++ 2 :: List.replicate r 1) = MC at hb ⊢
      generalize dnC (List.replicate p 0 ++ 1 :: List.replicate r 0) = B at ih ⊢
      generalize hY : fact (p + 1 + r + 1) * rf (p + 1 + r + 1) (p + 1 + r) = Y at hc ⊢
      rw [show 2 * (p + 1 + r) + 3 = 2 * p + 2 * r + 5 by omega] at hc
      -- the block ratio
      have hF3 := fact_pos (p + r + 3)
      have hblk : PF * MC * ((p + 2) * (p + 2 * r + 4)) =
          Y * ((2 * p + 2 * r + 4) * (2 * p + 2 * r + 5)) := by
        apply Nat.eq_of_mul_eq_mul_right hF3
        rw [show 2 * (p + 1 + r) + 2 = 2 * p + 2 * r + 4 by omega] at hc
        have : PF * MC * ((p + 2) * (p + 2 * r + 4)) * fact (p + r + 3) =
            (PF * (p + 2)) * (MC * (p + 2 * r + 4) * fact (p + r + 3)) := by grind
        rw [this, ha, hb, ← hc]; grind
      -- binomials
      have hab := choose_absorb (2 * p + 2 * r + 4) (p + 1)
      have hab2 := choose_absorb2 (2 * p + 2 * r + 3) (p + 1)
      rw [show 2 * p + 2 * r + 3 + 1 - (p + 1) = p + 2 * r + 3 by omega] at hab2
      rw [show 2 * (p + 1) + 2 * r + 3 = 2 * p + 2 * r + 4 + 1 by omega,
        show p + 1 + 1 = p + 2 by omega]
      apply Nat.eq_of_mul_eq_mul_right (show 0 < (p + 2) * (p + 2 * r + 3) by
        apply Nat.mul_pos <;> omega)
      generalize choose (2 * p + 2 * r + 4 + 1) (p + 1 + 1) = C2 at hab ⊢
      generalize choose (2 * p + 2 * r + 4) (p + 1) = C1 at hab hab2 ⊢
      generalize choose (2 * p + 2 * r + 3) (p + 1) = C0 at hab2 ih ⊢
      generalize ddC (p + 1 + r) = D at ih ⊢
      rw [show p + 1 + 1 = p + 2 by omega] at hab
      have e1 : B * (PF * MC) * (p + 1 + 2 * r + 3) * ((p + 2) * (p + 2 * r + 3)) =
          (B * (p + 2 * r + 3)) * (PF * MC * ((p + 2) * (p + 2 * r + 4))) := by grind
      have e2 : D * Y * (2 * r + 2) * C2 * ((p + 2) * (p + 2 * r + 3)) =
          D * Y * (2 * r + 2) * (p + 2 * r + 3) * ((p + 2) * C2) := by grind
      rw [e1, e2, ih, hblk, hab]
      have e3 : D * Y * (2 * r + 2) * (p + 2 * r + 3) * ((2 * p + 2 * r + 4 + 1) * C1) =
          D * Y * (2 * r + 2) * (2 * p + 2 * r + 4 + 1) * ((p + 2 * r + 3) * C1) := by grind
      rw [e3, hab2]; grind

end N2
