import N2Classification.Families.USpVals
import N2Classification.Families.SU

/-!
# Classification for `USp(2n)`, `n ≥ 11`

Rank `n = k + 3`, `k ≥ 8`.  With `U = ddC n` (the Weyl denominator) and `u = U · 2n(2n+1)`:

* `ind ω₁ = u`, `ind ω₂ = (2n-2) u`, `ind 2ω₁ = (2n+2) u`, `target = 2 ind 2ω₁`;
* `target < ind p` for the minimal forbidden weights `3ω₁`, `ω₁+ω₂`, `2ω₂` and `ωₖ`
  (`3 ≤ k ≤ n`, 1-based), where `ind ωₖ = U · 2(n-k+1) · k · C(2n+1,k)`;
* every non-admissible weight dominates one of them;
* `ω₁` is pseudoreal (counted in half-hypers), `ω₂` and `2ω₁` are real, all three are
  self-dual; the knapsack is `m₁ + 2(2n-2) m₂ + 2(2n+2) m₃ = 2(2n+2)`.
-/

namespace N2

theorem ind_C (n : Nat) (w : List Nat) (h : w.length = n) :
    (C n).ind w = dnC w * (C n).casD w := by
  unfold SimpleData.ind; rw [dimNum_C n w h]

theorem ind_C_of {n : Nat} {w : List Nat} (hlen : w.length = n) (c P Cc : Nat)
    (hp : dnC w * c = ddC n * P) (hC : 2 * (C n).casD w = Cc) :
    (C n).ind w * (2 * c) = ddC n * (P * Cc) := by
  rw [ind_C n w hlen]; grind

/-- Exact value from a scaled one. -/
theorem ind_C_eq {n : Nat} {w : List Nat} (hlen : w.length = n) (c P Cc V : Nat)
    (hp : dnC w * c = ddC n * P) (hC : 2 * (C n).casD w = Cc) (hV : P * Cc = 2 * c * V)
    (hc : 0 < c) :
    (C n).ind w = ddC n * V := by
  have h := ind_C_of hlen c P Cc hp hC
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 * c by omega)
  rw [h, hV]; grind

theorem lt_of_vals {g : SimpleData} {w : List Nat} (U Pt Pp : Nat) (hU : 0 < U)
    (ht : g.target = U * Pt) (hp : g.ind w = U * Pp) (key : Pt < Pp) : g.target < g.ind w := by
  rw [ht, hp]; exact Nat.mul_lt_mul_of_pos_left key hU

/-- Evaluate `GC` and the subtractions in a closed-form index computation. -/
macro "eval_gc" : tactic => `(tactic| (simp only [GC]; simp (disch := omega) only
  [Nat.min_eq_left, Nat.min_eq_right, Nat.min_self, Nat.add_sub_cancel, Nat.sub_zero,
   Nat.zero_add, Nat.add_zero]))

/-! ## Weights as lists -/

section
variable (k : Nat)

theorem w1C_first (x : Nat) : w1 (k + 3) 0 x = x :: List.replicate (k + 2) 0 := w1_zero _ _

theorem w1C_second (y : Nat) : w1 (k + 3) 1 y = 0 :: y :: List.replicate (k + 1) 0 := by
  rw [show k + 3 = (k + 2) + 1 from rfl, w1_succ, w1_zero]

theorem w2C_12 : w2 (k + 3) 0 1 1 1 = 1 :: 1 :: List.replicate (k + 1) 0 := by
  rw [show k + 3 = (k + 2) + 1 from rfl, show (1 : Nat) = 0 + 1 from rfl, w2_zero, w1_zero]

/-! ## Index values -/

theorem ind_fundC : (C (k + 3)).ind (w1 (k + 3) 0 1) = ddC (k + 3) * ((2 * k + 6) * (2 * k + 7)) := by
  have hp := dnC_V1 1 k
  rw [← w1C_first] at hp
  refine ind_C_eq (w1_length _ _ _) _ _ _ _ hp (casDC_w1 (k + 3) 0 1 (by omega)) ?_ (by simp only [fact]; omega)
  simp only [rf, fact]; eval_gc; grind

theorem ind_adjC : (C (k + 3)).ind (w1 (k + 3) 0 2) =
    ddC (k + 3) * ((2 * k + 6) * (2 * k + 7) * (2 * k + 8)) := by
  have hp := dnC_V1 2 k
  rw [← w1C_first] at hp
  refine ind_C_eq (w1_length _ _ _) _ _ _ _ hp (casDC_w1 (k + 3) 0 2 (by omega)) ?_ (by simp only [fact]; omega)
  simp only [rf, fact]; eval_gc; grind

theorem ind_asymC : (C (k + 3)).ind (w1 (k + 3) 1 1) =
    ddC (k + 3) * ((2 * k + 6) * (2 * k + 7) * (2 * k + 4)) := by
  have hp := dnC_V2 0 1 k
  rw [← w1C_second] at hp
  refine ind_C_eq (w1_length _ _ _) _ _ _ _ hp
    (casDC_w1 (k + 3) 1 1 (by omega)) ?_
    (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)))
  simp only [rf, fact]; eval_gc; grind

theorem target_USp : (C (k + 3)).target =
    ddC (k + 3) * (2 * ((2 * k + 6) * (2 * k + 7) * (2 * k + 8))) := by
  rw [target_C _ (by omega), ind_adjC]; grind

end

theorem target_USp' (n : Nat) (hn : 3 ≤ n) :
    (C n).target = ddC n * (2 * ((2 * n) * (2 * n + 1) * (2 * n + 2))) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [target_USp]; congr 2

theorem lt_of_scaled {g : SimpleData} {w : List Nat} (U Pt c Q : Nat) (hU : 0 < U)
    (ht : g.target = U * Pt) (hp : g.ind w * c = U * Q) (key : Pt * c < Q) :
    g.target < g.ind w := by
  apply Nat.lt_of_mul_lt_mul_right (a := c)
  rw [hp, ht, Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left key hU

/-! ## The minimal forbidden weights -/

section
variable (k : Nat) (hk : 8 ≤ k)
include hk

/-- `S³ □` -/
theorem boundC_S3 : (C (k + 3)).target < (C (k + 3)).ind (w1 (k + 3) 0 3) := by
  have hp := dnC_V1 3 k
  rw [← w1C_first] at hp
  refine lt_of_scaled _ _ _ _ (ddC_pos _) (target_USp k)
    (ind_C_of (w1_length _ _ _) _ _ _ hp (casDC_w1 (k + 3) 0 3 (by omega))) ?_
  simp only [rf, fact]; eval_gc
  obtain ⟨t, rfl⟩ : ∃ t, k = 8 + t := ⟨k - 8, by omega⟩
  grind

/-- `ω₁ + ω₂` -/
theorem boundC_12 : (C (k + 3)).target < (C (k + 3)).ind (w2 (k + 3) 0 1 1 1) := by
  have hp := dnC_V2 1 1 k
  rw [← w2C_12] at hp
  refine lt_of_scaled _ _ _ _ (ddC_pos _) (target_USp k)
    (ind_C_of (w2_length _ _ _ _ _) _ _ _ hp
      (casDC_w2 (k + 3) 0 1 1 1 (by omega) (by omega) (by omega))) ?_
  simp only [rf, fact]; eval_gc
  obtain ⟨t, rfl⟩ : ∃ t, k = 8 + t := ⟨k - 8, by omega⟩
  grind

/-- `2ω₂` -/
theorem boundC_22 : (C (k + 3)).target < (C (k + 3)).ind (w1 (k + 3) 1 2) := by
  have hp := dnC_V2 0 2 k
  rw [← w1C_second] at hp
  refine lt_of_scaled _ _ _ _ (ddC_pos _) (target_USp k)
    (ind_C_of (w1_length _ _ _) _ _ _ hp (casDC_w1 (k + 3) 1 2 (by omega))) ?_
  simp only [rf, fact]; eval_gc
  obtain ⟨t, rfl⟩ : ∃ t, k = 8 + t := ⟨k - 8, by omega⟩
  grind

end

/-! ## The fundamental weights `ω_{p+1}`, `p ≥ 2` -/

/-- `(k+1) C(m,k+1) = (m-k) C(m,k)`. -/
theorem choose_step (m k : Nat) : (k + 1) * choose m (k + 1) = (m - k) * choose m k := by
  cases m with
  | zero => simp [choose]
  | succ m =>
      have h1 := choose_absorb m k
      have h2 := choose_absorb2 m k
      rw [h1, ← h2]

theorem choose_three (m : Nat) : 6 * choose m 3 = m * (m - 1) * (m - 2) := by
  have h3 := choose_step m 2
  have h2 := choose_two m
  have : 6 * choose m 3 = 2 * ((m - 2) * choose m 2) := by rw [← h3]; grind
  rw [this]
  generalize choose m 2 = c at h2 ⊢
  grind

theorem choose_ge_three (m : Nat) : ∀ j, 3 ≤ j → 2 * j ≤ m → choose m 3 ≤ choose m j
  | 0, h, _ => absurd h (by omega)
  | j + 1, h1, h2 => by
      by_cases hj : j + 1 = 3
      · rw [hj]; exact Nat.le_refl _
      have ih := choose_ge_three m j (by omega) (by omega)
      have hs := choose_step m j
      have : (j + 1) * choose m j ≤ (j + 1) * choose m (j + 1) := by
        rw [hs]; exact Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_trans ih (Nat.le_of_mul_le_mul_left this (by omega))

theorem ind_midC (p r : Nat) :
    (C (p + 1 + r)).ind (w1 (p + 1 + r) p 1) =
      ddC (p + 1 + r) * ((2 * r + 2) * ((p + 1) * choose (2 * p + 2 * r + 3) (p + 1))) := by
  have hp := dnC_mid p r
  rw [← w1_mid, Nat.mul_assoc (ddC _)] at hp
  refine ind_C_eq (w1_length _ _ _) _ _ _ _ hp (casDC_w1 (p + 1 + r) p 1 (by omega)) ?_
    (by omega)
  eval_gc
  rw [show 2 * (p + 1 + r) - p = p + 2 * r + 2 by omega]
  grind

theorem boundC_mid (p r : Nat) (hp : 2 ≤ p) (hn : 11 ≤ p + 1 + r) :
    (C (p + 1 + r)).target < (C (p + 1 + r)).ind (w1 (p + 1 + r) p 1) := by
  refine lt_of_vals _ _ _ (ddC_pos _) (target_USp' _ (by omega)) (ind_midC p r) ?_
  generalize hN : p + 1 + r = n at *
  have hab := choose_absorb (2 * n) p
  rw [show 2 * p + 2 * r + 3 = 2 * n + 1 by omega, hab]
  -- reduce to `4n(n+1) < (r+1) C(2n,p)`
  suffices h : 4 * n * (n + 1) < (r + 1) * choose (2 * n) p by
    have := Nat.mul_lt_mul_of_pos_left h (show 0 < 2 * (2 * (2 * n + 1)) by omega)
    grind
  by_cases hp2 : p = 2
  · subst hp2
    have h2 := choose_two (2 * n)
    have hr : r + 1 = n - 2 := by omega
    rw [hr]
    have : 2 * (4 * n * (n + 1)) < 2 * ((n - 2) * choose (2 * n) 2) := by
      rw [show 2 * ((n - 2) * choose (2 * n) 2) = (n - 2) * (2 * choose (2 * n) 2) from
        Nat.mul_left_comm _ _ _, h2]
      obtain ⟨t, rfl⟩ : ∃ t, n = 11 + t := ⟨n - 11, by omega⟩
      rw [show 11 + t - 2 = 9 + t by omega, show 2 * (11 + t) - 1 = 21 + 2 * t by omega]
      grind
    omega
  · have h3 := choose_three (2 * n)
    have hge := choose_ge_three (2 * n) p (by omega) (by omega)
    have hpoly : 6 * (4 * n * (n + 1)) < 2 * n * (2 * n - 1) * (2 * n - 2) := by
      obtain ⟨t, rfl⟩ : ∃ t, n = 11 + t := ⟨n - 11, by omega⟩
      rw [show 2 * (11 + t) - 1 = 21 + 2 * t by omega, show 2 * (11 + t) - 2 = 20 + 2 * t by omega]
      grind
    have : choose (2 * n) p ≤ (r + 1) * choose (2 * n) p :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega

/-! ## Reduction to the minimal forbidden weights -/

/-- The admissible weights `□ = ω₁`, `Λ²₀ = ω₂`, `adj = 2ω₁`. -/
def uspW (k : Nat) : List (List Nat) := [w1 (k + 3) 0 1, w1 (k + 3) 1 1, w1 (k + 3) 0 2]

/-- A weight supported on the first two nodes. -/
def shpC (a0 a1 : Nat) : Nat → Nat := fun i => if i = 0 then a0 else if i = 1 then a1 else 0

theorem shpC_eq (n : Nat) (f : Nat → Nat) (hz : ∀ p, 2 ≤ p → p < n → f p = 0) :
    wv n f = wv n (shpC (f 0) (f 1)) := by
  apply wv_congr; intro p hp
  unfold shpC
  by_cases h0 : p = 0
  · subst h0; simp
  · by_cases h1 : p = 1
    · subst h1; simp
    · simp [h0, h1, hz p (by omega) hp]

theorem shpC_w1 (n p x : Nat) (hp : p < 2) :
    w1 n p x = wv n (shpC (if p = 0 then x else 0) (if p = 1 then x else 0)) := by
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
  (unfold w1; apply wv_congr; intro i _; unfold shpC
   by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> simp [h0, h1] <;> omega)

theorem forb_USp (k : Nat) (hk : 8 ≤ k) (w : List Nat) (hlen : w.length = k + 3)
    (hne : w ≠ (C (k + 3)).zeroW) (hnot : w ∉ uspW k) :
    (C (k + 3)).target < (C (k + 3)).ind w := by
  obtain ⟨f, rfl⟩ : ∃ f, w = wv (k + 3) f := ⟨_, (eq_wv_getD w).trans (by rw [hlen])⟩
  have mono := fun p (h : LeP p (wv (k + 3) f)) => (C (k + 3)).ind_mono h
  by_cases hmid : ∃ p, 2 ≤ p ∧ p < k + 3 ∧ 1 ≤ f p
  · obtain ⟨p, hp1, hp2, hp⟩ := hmid
    obtain ⟨r, hr⟩ : ∃ r, k + 3 = p + 1 + r := ⟨k + 2 - p, by omega⟩
    have hb := boundC_mid p r hp1 (by omega)
    rw [← hr] at hb
    exact Nat.lt_of_lt_of_le hb (mono _ (LeP_w1 _ _ _ _ hp))
  have hz : ∀ p, 2 ≤ p → p < k + 3 → f p = 0 :=
    fun p h1 h2 => nz _ (fun h => hmid ⟨p, h1, h2, h⟩)
  by_cases hb2 : 2 ≤ f 1
  · exact Nat.lt_of_lt_of_le (boundC_22 k hk) (mono _ (LeP_w1 _ _ _ _ hb2))
  by_cases hab : 1 ≤ f 0 ∧ 1 ≤ f 1
  · exact Nat.lt_of_lt_of_le (boundC_12 k hk) (mono _ (LeP_w2 _ _ _ _ _ _ hab.1 hab.2))
  by_cases ha3 : 3 ≤ f 0
  · exact Nat.lt_of_lt_of_le (boundC_S3 k hk) (mono _ (LeP_w1 _ _ _ _ ha3))
  exfalso
  have key := shpC_eq (k + 3) f hz
  have hzero : (C (k + 3)).zeroW = wv (k + 3) (shpC 0 0) := by
    rw [SimpleData.zeroW, rank_C, ← wv_const_zero]
    apply wv_congr; intro i _; unfold shpC; split <;> (try split) <;> rfl
  rcases or01 _ hb2 with hb | hb
  · rcases or012 _ ha3 with ha | ha | ha
    · exact hne (by rw [hzero, key, ha, hb])
    · exact hnot (by rw [key, ha, hb, ← show w1 (k + 3) 0 1 = wv (k + 3) (shpC 1 0) from
        shpC_w1 _ _ _ (by omega)]; simp [uspW])
    · exact hnot (by rw [key, ha, hb, ← show w1 (k + 3) 0 2 = wv (k + 3) (shpC 2 0) from
        shpC_w1 _ _ _ (by omega)]; simp [uspW])
  · have ha := nz _ (fun h => hab ⟨h, by omega⟩)
    exact hnot (by rw [key, ha, hb, ← show w1 (k + 3) 1 1 = wv (k + 3) (shpC 0 1) from
      shpC_w1 _ _ _ (by omega)]; simp [uspW])

/-! ## Canonical representatives, reality, the knapsack -/

theorem hirr_USp (k : Nat) : ∀ w ∈ uspW k, (C (k + 3)).canon w ∈ uspW k ∧
    (C (k + 3)).ind ((C (k + 3)).canon w) = (C (k + 3)).ind w ∧
    (C (k + 3)).pseudoreal ((C (k + 3)).canon w) = (C (k + 3)).pseudoreal w := by
  intro w hw
  simp only [uspW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · rw [canon_fund]; simp [uspW]
  · rw [canon_asymC]; simp [uspW]
  · rw [canon_adjC]; simp [uspW]

theorem uspW_nodup (k : Nat) : (uspW k).Nodup := by
  have g1 : ∀ p x i, i < k + 3 → (w1 (k + 3) p x).getD i 0 = if i = p then x else 0 :=
    fun p x i hi => by rw [w1, wv_getD _ _ _ hi]
  simp only [uspW, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true]
  refine ⟨⟨ne_of_getD 0 ?_, ne_of_getD 0 ?_⟩, ne_of_getD 0 ?_, not_false⟩ <;>
    simp only [g1 _ _ _ (show 0 < k + 3 by omega)] <;> simp

def uspSolsW (k : Nat) : List (List Nat) := [[4 * (k + 3) + 4, 0, 0], [8, 1, 0], [0, 0, 1]]

theorem knapC_inner (k m1 m2 m3 : Nat) (hk : 1 ≤ k) :
    m1 + m2 * (2 * (2 * k + 4)) + m3 * (2 * (2 * k + 8)) = 2 * (2 * k + 8) ↔
      [m1, m2, m3] ∈ uspSolsW k := by
  constructor
  · intro E
    have h3 : m3 ≤ 1 := by
      rcases Nat.lt_or_ge m3 2 with h | h
      · omega
      · have := Nat.mul_le_mul_right (2 * (2 * k + 8)) h; omega
    have h2 : m2 ≤ 1 := by
      rcases Nat.lt_or_ge m2 2 with h | h
      · omega
      · have := Nat.mul_le_mul_right (2 * (2 * k + 4)) h; omega
    rcases (show m3 = 0 ∨ m3 = 1 by omega) with rfl | rfl <;>
    rcases (show m2 = 0 ∨ m2 = 1 by omega) with rfl | rfl <;>
    simp [uspSolsW] at E ⊢ <;> omega
  · intro h
    simp only [uspSolsW, List.mem_cons, List.cons.injEq, List.not_mem_nil, or_false,
      and_true] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega

theorem hknap_USp (k : Nat) (hk : 1 ≤ k) : ∀ m : List Nat, m.length = (uspW k).length →
    (dot m ((uspW k).map (C (k + 3)).wt) = (C (k + 3)).target ↔ m ∈ uspSolsW k) := by
  intro m hm
  match m, hm with
  | [m1, m2, m3], _ =>
    have hu : (C (k + 3)).wt (w1 (k + 3) 0 1) = ddC (k + 3) * ((2 * k + 6) * (2 * k + 7)) := by
      simp [SimpleData.wt, pseudoreal_fund, ind_fundC]
    have hW : (uspW k).map (C (k + 3)).wt =
        [ddC (k + 3) * ((2 * k + 6) * (2 * k + 7)),
         2 * (ddC (k + 3) * ((2 * k + 6) * (2 * k + 7) * (2 * k + 4))),
         2 * (ddC (k + 3) * ((2 * k + 6) * (2 * k + 7) * (2 * k + 8)))] := by
      simp only [uspW, List.map_cons, List.map_nil]
      rw [hu, wt_np (pseudoreal_asymC k), wt_np (pseudoreal_adjC k), ind_asymC, ind_adjC]
    rw [hW, target_USp, ← knapC_inner k m1 m2 m3 hk]
    have hZ : 0 < ddC (k + 3) * ((2 * k + 6) * (2 * k + 7)) :=
      Nat.mul_pos (ddC_pos _) (Nat.mul_pos (by omega) (by omega))
    have e1 : dot [m1, m2, m3]
        [ddC (k + 3) * ((2 * k + 6) * (2 * k + 7)),
         2 * (ddC (k + 3) * ((2 * k + 6) * (2 * k + 7) * (2 * k + 4))),
         2 * (ddC (k + 3) * ((2 * k + 6) * (2 * k + 7) * (2 * k + 8)))] =
        ddC (k + 3) * ((2 * k + 6) * (2 * k + 7)) *
          (m1 + m2 * (2 * (2 * k + 4)) + m3 * (2 * (2 * k + 8))) := by
      simp only [dot]; grind
    have e2 : ddC (k + 3) * (2 * ((2 * k + 6) * (2 * k + 7) * (2 * k + 8))) =
        ddC (k + 3) * ((2 * k + 6) * (2 * k + 7)) * (2 * (2 * k + 8)) := by grind
    rw [e1, e2]
    exact ⟨Nat.eq_of_mul_eq_mul_left hZ, fun h => by rw [h]⟩

/-! ## The theorem -/

theorem uspW_eq (k : Nat) :
    [ω (k + 3) 0, ω (k + 3) 1, single (k + 3) 0 2] = uspW k := by
  simp only [ω, single_eq_wv, uspW]; rfl

/-- **USp(2n), n ≥ 11.**  Counting half-hypers in the fundamental:
`(4n+4)·½□`, `Λ²₀ + 8·½□`, `adj`. -/
theorem classification_USp_of (n : Nat) (hn : 11 ≤ n) (c : List Hyper)
    (hv : ∀ h ∈ c, (C n).HyperValid h) :
    (C n).Conformal c ↔
      (∀ h ∈ c, h.w ∈ [ω n 0, ω n 1, single n 0 2]) ∧
      [ω n 0, ω n 1, single n 0 2].map ((C n).mult c) ∈
        [[4 * n + 4, 0, 0], [8, 1, 0], [0, 0, 1]] := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [uspW_eq]
  exact classify_of (g := C (k + 3)) (uspW k) (uspW k) (uspSolsW k) (uspW_nodup k)
    (fun w hw hne hnot => forb_USp k (by omega) w (by rw [hw, rank_C]) hne hnot)
    (hirr_USp k) (hknap_USp k (by omega)) c hv

end N2
