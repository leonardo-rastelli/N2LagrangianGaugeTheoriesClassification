import N2Classification.Semisimple.SUFacts

/-!
# `SU(n+1)`, all `n ≥ 1`: lower bounds on `dim` and `ind` of every irrep

Write `N = n+1` and `u = uA n = ind □`. For every non-trivial dominant weight `w` of `A n`:

* `dim_ind_ge`: `dim w ≥ N` and `ind w ≥ u`;
* `nonfund_ge`: if `w` is neither `□` nor `□̄`, then `2·dim w ≥ N(N-1)`, `ind w ≥ (N-2)·u`, and
  for `SU(2)` `ind w ≥ 4u`.

Proof: `w` dominates a fundamental weight `ωₖ` (`exists_single_le`), and `dim`, `ind` are
monotone. At all ranks `dim ωₖ = C(N, k+1)` (`dn_Dk`) and `casD ωₖ = (k+1)(n-k)(n+2)`
(`casD_w1`), so `ind ωₖ = C(N-2, k)·u`. A weight that is not `□`, `□̄` either dominates a
middle `ωₖ` (`1 ≤ k ≤ n-2`, i.e. `Λ³, …`) or one of `2ω₁ = S²`, `2ωₙ`, `ω₁+ωₙ = adj` (closed forms
of `Families/SU.lean` for `n ≥ 4`, kernel evaluation for `n ≤ 3`).

Also: `selfDual_fw` (`□` is not self-conjugate for `N ≥ 3`), `pseudoreal_adjoint_A`.
-/

namespace N2
namespace Semisimple

/-! ## Fundamental weights at all ranks -/

theorem dn_w1_one (n k : Nat) (hk : k < n) : dn (w1 n k 1) = dd n * choose (n + 1) (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - k - 1, by omega⟩
  rw [w1_mid, dn_Dk, show k + m + 2 = k + 1 + m + 1 by omega]

theorem casD_w1_one (n k : Nat) (hk : k < n) :
    (A n).casD (w1 n k 1) = (k + 1) * (n - k) * (n + 2) := by
  have h := casD_w1 n k 1 hk
  rw [G_of_le (Nat.le_refl k)] at h
  generalize n - k = d at *
  grind

theorem ind_w1_one (n k : Nat) (hk : k < n) :
    (A n).ind (w1 n k 1) = dd n * choose (n + 1) (k + 1) * ((k + 1) * (n - k) * (n + 2)) := by
  rw [ind_A n _ (w1_length _ _ _), dn_w1_one n k hk, casD_w1_one n k hk]

theorem dim_of_dn {n : Nat} {w : List Nat} (hlen : w.length = n) {P : Nat}
    (h : dn w = dd n * P) : (A n).dim w = P := by
  unfold SimpleData.dim
  rw [dimNum_A n w hlen, dimDen_A, h, Nat.mul_div_cancel_left _ (dd_pos n)]

/-- With `dn w · c = dd n · P`, `P < c · (dim w + 1)`. -/
theorem dim_lt_of_dn {n : Nat} {w : List Nat} (hlen : w.length = n) {c P : Nat} (hc : 0 < c)
    (h : dn w * c = dd n * P) : P < c * ((A n).dim w + 1) := by
  unfold SimpleData.dim
  rw [dimNum_A n w hlen, dimDen_A]
  have h1 := Nat.lt_mul_div_succ (dn w) (dd_pos n)
  have h2 : dd n * P < dd n * ((dn w / dd n + 1) * c) := by
    rw [← h, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h1 hc
  have := Nat.lt_of_mul_lt_mul_left h2
  rw [Nat.mul_comm] at this; exact this

theorem dim_w1_one (n k : Nat) (hk : k < n) : (A n).dim (w1 n k 1) = choose (n + 1) (k + 1) :=
  dim_of_dn (w1_length _ _ _) (dn_w1_one n k hk)

theorem w1_zero_eq_ω (n : Nat) : w1 n 0 1 = ω n 0 := (ω_eq_w1 n 0).symm

theorem uA_eq (n : Nat) (hn : 1 ≤ n) : uA n = dd n * (n + 1) * (1 * n * (n + 2)) := by
  unfold uA; rw [← w1_zero_eq_ω, ind_w1_one n 0 hn, choose_one]; simp

theorem choose_ge_self (N r : Nat) (h1 : 1 ≤ r) (h2 : r + 1 ≤ N) : N ≤ choose N r := by
  by_cases hr1 : r = 1
  · subst hr1; rw [choose_one]; exact Nat.le_refl _
  by_cases hr2 : r + 1 = N
  · subst hr2; rw [choose_pred]; exact Nat.le_refl _
  have hg := choose_ge_two N r (by omega) (by omega)
  have h2' := choose_two N
  have : N * 2 ≤ N * (N - 1) := Nat.mul_le_mul_left N (by omega)
  omega

/-- `(k+1)(n-k) ≥ n` for `k < n`. -/
theorem prod_ge_n (n k : Nat) (hk : k < n) : n ≤ (k + 1) * (n - k) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - k - 1, by omega⟩
  rw [show k + 1 + d - k = d + 1 by omega]
  have : (k + 1) * (d + 1) = k * d + k + d + 1 := by grind
  omega

/-- `(k+1)(n-k) ≥ 2(n-1)` for `1 ≤ k ≤ n-2`. -/
theorem prod_ge_mid (n k : Nat) (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ n) : 2 * (n - 1) ≤ (k + 1) * (n - k) := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = a + b + 3 := ⟨n - a - 3, by omega⟩
  rw [show a + b + 3 - (a + 1) = b + 2 by omega]
  have : (a + 1 + 1) * (b + 2) = a * b + 2 * a + 2 * b + 4 := by grind
  omega

/-! ## Every non-trivial irrep: `dim ≥ N`, `ind ≥ u` -/

theorem single_eq_w1 (n i : Nat) : single n i 1 = w1 n i 1 := by
  rw [single_eq_wv]; rfl

theorem dim_ind_w1_ge (n k : Nat) (hk : k < n) :
    n + 1 ≤ (A n).dim (w1 n k 1) ∧ uA n ≤ (A n).ind (w1 n k 1) := by
  have hc := choose_ge_self (n + 1) (k + 1) (by omega) (by omega)
  refine ⟨by rw [dim_w1_one n k hk]; exact hc, ?_⟩
  rw [uA_eq n (by omega), ind_w1_one n k hk]
  have hp := prod_ge_n n k hk
  have : (n + 1) * (1 * n * (n + 2)) ≤ choose (n + 1) (k + 1) * ((k + 1) * (n - k) * (n + 2)) := by
    rw [Nat.one_mul]
    exact Nat.mul_le_mul hc (Nat.mul_le_mul_right _ hp)
  rw [Nat.mul_assoc (dd n) (n + 1), Nat.mul_assoc (dd n) (choose _ _)]
  exact Nat.mul_le_mul_left _ this

theorem dim_ind_ge (n : Nat) (w : List Nat) (hlen : w.length = n)
    (hne : w ≠ List.replicate n 0) : n + 1 ≤ (A n).dim w ∧ uA n ≤ (A n).ind w := by
  have hne' : w ≠ List.replicate w.length 0 := by rw [hlen]; exact hne
  obtain ⟨i, hi, hle⟩ := exists_single_le w hne'
  rw [hlen] at hi hle
  rw [single_eq_w1] at hle
  have := dim_ind_w1_ge n i hi
  exact ⟨Nat.le_trans this.1 (dim_mono hle), Nat.le_trans this.2 ((A n).ind_mono hle)⟩

/-! ## Non-fundamental irreps -/

/-- `n(n+1) ≤ 2 dim p` and `(n-1) u ≤ ind p`. -/
def NFBound (n : Nat) (p : List Nat) : Prop :=
  n * (n + 1) ≤ 2 * (A n).dim p ∧ (n - 1) * uA n ≤ (A n).ind p

theorem NFBound.mono {n : Nat} {p w : List Nat} (h : NFBound n p) (hle : LeP p w) :
    NFBound n w :=
  ⟨Nat.le_trans h.1 (Nat.mul_le_mul_left 2 (dim_mono hle)),
    Nat.le_trans h.2 ((A n).ind_mono hle)⟩

theorem nf_mid (n k : Nat) (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ n) : NFBound n (w1 n k 1) := by
  have hk : k < n := by omega
  have hc := choose_ge_two (n + 1) (k + 1) (by omega) (by omega)
  have h2 := choose_two (n + 1)
  simp only [Nat.add_sub_cancel] at h2
  have hp := prod_ge_mid n k hk1 hk2
  refine ⟨by rw [dim_w1_one n k hk, Nat.mul_comm n]; omega, ?_⟩
  rw [uA_eq n (by omega), ind_w1_one n k hk]
  -- `2C ≥ (n+1)n`, `(k+1)(n-k) ≥ 2(n-1)`
  have h3 : (n + 1) * n * (2 * (n - 1)) ≤ (2 * choose (n + 1) (k + 1)) * ((k + 1) * (n - k)) :=
    Nat.mul_le_mul (by omega) hp
  have h4 : (n - 1) * ((n + 1) * (1 * n)) ≤ choose (n + 1) (k + 1) * ((k + 1) * (n - k)) := by
    have e1 : (n + 1) * n * (2 * (n - 1)) = 2 * ((n - 1) * ((n + 1) * (1 * n))) := by grind
    have e2 : (2 * choose (n + 1) (k + 1)) * ((k + 1) * (n - k)) =
        2 * (choose (n + 1) (k + 1) * ((k + 1) * (n - k))) := by grind
    omega
  have := Nat.mul_le_mul_left (dd n) (Nat.mul_le_mul_right (n + 2) h4)
  have e3 : (n - 1) * (dd n * (n + 1) * (1 * n * (n + 2))) =
      dd n * ((n - 1) * ((n + 1) * (1 * n)) * (n + 2)) := by grind
  have e4 : dd n * choose (n + 1) (k + 1) * ((k + 1) * (n - k) * (n + 2)) =
      dd n * (choose (n + 1) (k + 1) * ((k + 1) * (n - k)) * (n + 2)) := by grind
  rw [e3, e4]; exact this

section large
variable (j : Nat)

theorem uA_large : uA (j + 4) = dd (j + 4) * KA j * 1 := by
  unfold uA; rw [ω_eq_w1]; exact ind_first1 j

theorem nf_first2 : NFBound (j + 4) (w1 (j + 4) 0 2) := by
  have hp := dn_D1 2 (j + 3)
  rw [← w1_zero] at hp
  have hd := dim_lt_of_dn (w1_length _ _ _) (fact_pos 2) hp
  simp only [rf, fact] at hd
  refine ⟨by grind, ?_⟩
  rw [uA_large, ind_first2, show j + 4 - 1 = j + 3 by omega, Nat.mul_one, Nat.mul_comm (j + 3)]
  exact Nat.mul_le_mul_left _ (by omega)

theorem nf_last2 : NFBound (j + 4) (w1 (j + 4) (j + 3) 2) := by
  have hp := dn_D1 2 (j + 3)
  rw [← w1_zero, ← dn_w1_rev (j + 3 + 1) 0 2 (by omega),
    show j + 3 + 1 - 1 - 0 = j + 3 by omega] at hp
  have hd := dim_lt_of_dn (w1_length _ _ _) (fact_pos 2) hp
  simp only [rf, fact] at hd
  refine ⟨by grind, ?_⟩
  rw [uA_large, ind_last2, show j + 4 - 1 = j + 3 by omega, Nat.mul_one, Nat.mul_comm (j + 3)]
  exact Nat.mul_le_mul_left _ (by omega)

theorem nf_adj : NFBound (j + 4) (adjW (j + 4)) := by
  have hd := dim_lt_of_dn (show (adjW (j + 4)).length = j + 4 from w2_length _ _ _ _ _)
    (Nat.one_pos) (dn_adj' j)
  refine ⟨by grind, ?_⟩
  rw [uA_large, ind_adjW, show j + 4 - 1 = j + 3 by omega, Nat.mul_one, Nat.mul_comm (j + 3)]
  exact Nat.mul_le_mul_left _ (by omega)

end large

theorem nf_first2_all (n : Nat) (hn : 2 ≤ n) : NFBound n (w1 n 0 2) := by
  match n, hn with
  | 2, _ => unfold NFBound uA; decide
  | 3, _ => unfold NFBound uA; decide
  | j + 4, _ => exact nf_first2 j

theorem nf_last2_all (n : Nat) (hn : 2 ≤ n) : NFBound n (w1 n (n - 1) 2) := by
  match n, hn with
  | 2, _ => unfold NFBound uA; decide
  | 3, _ => unfold NFBound uA; decide
  | j + 4, _ => exact nf_last2 j

theorem nf_adj_all (n : Nat) (hn : 2 ≤ n) : NFBound n (adjW n) := by
  match n, hn with
  | 2, _ => unfold NFBound uA; decide
  | 3, _ => unfold NFBound uA; decide
  | j + 4, _ => exact nf_adj j

theorem fw_false_eq (n : Nat) : fw n false = w1 n 0 1 := by
  simp [fw, ω_eq_w1]

theorem fw_true_eq (n : Nat) : fw n true = w1 n (n - 1) 1 := by
  simp [fw, ω_eq_w1]

/-- **Non-fundamental irreps.** A non-trivial irrep `w` of `SU(n+1)` other than `□`, `□̄` has
`2 dim w ≥ n(n+1)` and `ind w ≥ (n-1)·ind □`. -/
theorem nonfund_ge (n : Nat) (hn : 1 ≤ n) (w : List Nat) (hlen : w.length = n)
    (hne : w ≠ List.replicate n 0) (hf0 : w ≠ fw n false) (hf1 : w ≠ fw n true) :
    NFBound n w := by
  obtain ⟨f, rfl⟩ : ∃ f, w = wv n f := ⟨_, (eq_wv_getD w).trans (by rw [hlen])⟩
  by_cases hn1 : n = 1
  · subst hn1
    have h0 : 2 ≤ f 0 := by
      have e : wv 1 f = [f 0] := rfl
      rw [e] at hne hf0
      have : f 0 ≠ 0 := fun h => hne (by rw [h]; rfl)
      have : f 0 ≠ 1 := fun h => hf0 (by rw [h]; decide)
      omega
    have hb : NFBound 1 [2] := by unfold NFBound uA; decide
    exact hb.mono (LeP_w1 1 0 2 f h0)
  by_cases hmid : ∃ k, 1 ≤ k ∧ k + 2 ≤ n ∧ 1 ≤ f k
  · obtain ⟨k, hk1, hk2, hk⟩ := hmid
    exact (nf_mid n k hk1 hk2).mono (LeP_w1 _ _ _ _ hk)
  have hz : ∀ k, 1 ≤ k → k + 2 ≤ n → f k = 0 :=
    fun k h1 h2 => Classical.byContradiction fun hc => hmid ⟨k, h1, h2, by omega⟩
  by_cases hx : 2 ≤ f 0
  · exact (nf_first2_all n (by omega)).mono (LeP_w1 _ _ _ _ hx)
  by_cases hy : 2 ≤ f (n - 1)
  · exact (nf_last2_all n (by omega)).mono (LeP_w1 _ _ _ _ hy)
  by_cases hxy : 1 ≤ f 0 ∧ 1 ≤ f (n - 1)
  · exact (nf_adj_all n (by omega)).mono (LeP_w2 _ _ _ _ _ _ hxy.1 hxy.2)
  exfalso
  have shape : ∀ a b : Nat, f 0 = a → f (n - 1) = b →
      wv n f = wv n (fun k => if k = 0 then a else if k = n - 1 then b else 0) := by
    intro a b ha hb; apply wv_congr; intro k hk
    by_cases k0 : k = 0
    · subst k0; simp [ha]
    · by_cases k1 : k = n - 1
      · subst k1; simp [k0, hb]
      · simp only [k0, k1, if_false]; exact hz k (by omega) (by omega)
  rcases (by omega : (f 0 = 0 ∧ f (n - 1) = 0) ∨ (f 0 = 1 ∧ f (n - 1) = 0) ∨
      (f 0 = 0 ∧ f (n - 1) = 1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · apply hne; rw [shape 0 0 h1 h2, ← wv_const_zero]; apply wv_congr; intro k _; simp
  · apply hf0; rw [shape 1 0 h1 h2, fw_false_eq]; unfold w1; apply wv_congr; intro k _
    by_cases k0 : k = 0 <;> simp [k0]
  · apply hf1; rw [shape 0 1 h1 h2, fw_true_eq]; unfold w1; apply wv_congr; intro k _
    by_cases k0 : k = 0
    · subst k0; simp [show ¬ (0 = n - 1) by omega]
    · simp [k0]

/-- For `SU(2)`, a non-fundamental irrep has `ind ≥ 4·ind □` (it dominates the adjoint `[2]`). -/
theorem nonfund_ge_A1 (w : List Nat) (hlen : w.length = 1) (hne : w ≠ List.replicate 1 0)
    (hf : w ≠ fw 1 false) : 4 * uA 1 ≤ (A 1).ind w := by
  match w, hlen with
  | [x], _ =>
    have : x ≠ 0 := fun h => hne (by rw [h]; rfl)
    have : x ≠ 1 := fun h => hf (by rw [h]; decide)
    have hle : LeP [2] [x] := .cons (by omega) .nil
    have := (A 1).ind_mono hle
    have e : (A 1).ind [2] = 4 * uA 1 := by unfold uA; decide
    omega

/-! ## Reality -/

theorem w1_ne_all (n p q : Nat) (hp : p < n) (h : p ≠ q) : w1 n p 1 ≠ w1 n q 1 := by
  intro e
  have := congrArg (fun l => l.getD p 0) e
  simp only [w1] at this
  rw [wv_getD _ _ _ hp, wv_getD _ _ _ hp] at this
  simp [h] at this

/-- `□` and `□̄` of `SU(N)`, `N ≥ 3`, are not self-conjugate. -/
theorem selfDual_fw (n : Nat) (hn : 2 ≤ n) (s : Bool) : (A n).selfDual (fw n s) = false := by
  match n, hn with
  | 2, _ => cases s <;> decide
  | 3, _ => cases s <;> decide
  | j + 4, _ =>
    cases s
    · rw [fw_false_eq]
      simp only [SimpleData.selfDual, dual_w1_first (j + 4) (by omega) 1 (by omega)]
      simpa using w1_ne_all (j + 4) (j + 3) 0 (by omega) (by omega)
    · rw [fw_true_eq]
      simp only [SimpleData.selfDual, dual_w1_last (j + 4) (by omega) 1 (by omega)]
      simpa using w1_ne_all (j + 4) 0 (j + 3) (by omega) (by omega)

theorem pseudoreal_fw_A1 (s : Bool) : (A 1).pseudoreal (fw 1 s) = true := by
  cases s <;> decide

theorem fw_A1 (s : Bool) : fw 1 s = [1] := by cases s <;> decide

theorem pseudoreal_adjoint_A (n : Nat) (hn : 1 ≤ n) : (A n).pseudoreal (A n).adjoint = false := by
  match n, hn with
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | j + 4, _ => rw [adjoint_A _ (by omega)]; exact pseudoreal_adj j

theorem selfDual_adjoint_A (n : Nat) (hn : 1 ≤ n) : (A n).selfDual (A n).adjoint = true := by
  match n, hn with
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | j + 4, _ =>
    rw [adjoint_A _ (by omega)]
    simp [SimpleData.selfDual, dual_adj (j + 4) (by omega)]

end Semisimple
end N2
