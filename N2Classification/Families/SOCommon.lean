import N2Classification.Families.SOAdj
import N2Classification.Families.SU

/-!
# Common tools for the `SO(N)` classifications

* `classify_of_wt`: the rank-free classification principle with the forbidden weights
  bounded through `wt` (needed for `2ω₁`, whose index is below the target, while a full hyper
  in it already exceeds it);
* `lt_scaled`: comparison of two indices through closed forms;
* `pow_gt`: `2ʲ` beats a linear function.
-/

namespace N2

section
variable {g : SimpleData}

/-- **Rank-free classification principle**, with `wt` in the forbidden-weight hypothesis. -/
theorem classify_of_wt (irreps adm sols : List (List Nat)) (hnd : adm.Nodup)
    (hforb : ∀ w, w.length = g.rank → w ≠ g.zeroW → w ∉ irreps → g.target < g.wt w)
    (hirr : ∀ w ∈ irreps, g.canon w ∈ adm ∧
      g.ind (g.canon w) = g.ind w ∧ g.pseudoreal (g.canon w) = g.pseudoreal w)
    (hknap : ∀ m : List Nat, m.length = adm.length →
      (dot m (adm.map g.wt) = g.target ↔ m ∈ sols))
    (c : List Hyper) (hv : ∀ h ∈ c, g.HyperValid h) :
    g.Conformal c ↔ (∀ h ∈ c, h.w ∈ irreps) ∧ adm.map (g.mult c) ∈ sols := by
  constructor
  · intro hconf
    have hb : ∀ h ∈ c, g.wt h.w ≤ g.target := by
      intro h hh
      have := lsum_le_of_mem' (List.mem_map_of_mem (f := g.contrib) hh)
      unfold SimpleData.Conformal at hconf
      exact Nat.le_trans (wt_le_contrib' h (hv h hh)) (hconf ▸ this)
    have hadm : ∀ h ∈ c, h.w ∈ irreps := by
      intro h hh
      by_cases hm : h.w ∈ irreps
      · exact hm
      · have := hforb h.w (hv h hh).1 (hv h hh).2.1 hm
        have := hb h hh
        omega
    refine ⟨hadm, ?_⟩
    have hS := lsum_contrib_of adm hnd c hv (fun h hh => hirr h.w (hadm h hh))
    unfold SimpleData.Conformal at hconf
    rw [hconf, Swt_eq_dot] at hS
    exact (hknap _ (by simp)).mp hS.symm
  · rintro ⟨hadm, hm⟩
    have hS := lsum_contrib_of adm hnd c hv (fun h hh => hirr h.w (hadm h hh))
    unfold SimpleData.Conformal
    rw [hS, Swt_eq_dot]
    exact (hknap _ (by simp)).mpr hm

end

theorem lt_scaled {dA dB dd cA cB PA PB CA CB k : Nat} (hdd : 0 < dd)
    (hA : dA * cA = dd * PA) (hB : dB * cB = dd * PB)
    (key : k * PA * CA * cB < PB * CB * cA) : k * (dA * CA) < dB * CB := by
  apply Nat.lt_of_mul_lt_mul_right (a := cA * cB)
  have e1 : k * (dA * CA) * (cA * cB) = dd * (k * PA * CA * cB) := by grind
  have e2 : dB * CB * (cA * cB) = dd * (PB * CB * cA) := by grind
  rw [e1, e2]
  exact Nat.mul_lt_mul_of_pos_left key hdd

theorem pow_gt (b : Nat) (hb : 1 ≤ b) : ∀ j, 2 * j + b < 2 ^ j → ∀ i, j ≤ i → 2 * i + b < 2 ^ i := by
  intro j hj i hi
  induction i with
  | zero => have : j = 0 := by omega
            subst this; exact hj
  | succ i ih =>
      by_cases h : j ≤ i
      · have := ih h
        rw [Nat.pow_succ]; omega
      · have : j = i + 1 := by omega
        subst this; exact hj

theorem ind_eq (g : SimpleData) (w : List Nat) : g.ind w = g.dimNum w * g.casD w := rfl

/-- A weight on `n` nodes whose labels vanish outside `{0, 1}`. -/
def sh2 (a0 a1 : Nat) : Nat → Nat := fun k => if k = 0 then a0 else if k = 1 then a1 else 0

theorem sh2_eq (n : Nat) (f : Nat → Nat) (hz : ∀ k, 2 ≤ k → k < n → f k = 0) :
    wv n f = wv n (sh2 (f 0) (f 1)) := by
  apply wv_congr; intro k hk
  simp only [sh2]
  by_cases h0 : k = 0
  · subst h0; rfl
  · by_cases h1 : k = 1
    · subst h1; rfl
    · simp only [h0, h1, if_false]; exact hz k (by omega) hk

theorem w1_sh2_0 (n x : Nat) : w1 n 0 x = wv n (sh2 x 0) := by
  unfold w1 sh2; apply wv_congr; intro k _; by_cases h : k = 0 <;> simp [h]

theorem w1_sh2_1 (n x : Nat) : w1 n 1 x = wv n (sh2 0 x) := by
  unfold w1 sh2; apply wv_congr; intro k _; by_cases h : k = 0 <;> simp [h]

theorem zero_sh2 (n : Nat) : List.replicate n 0 = wv n (sh2 0 0) := by
  rw [← wv_const_zero]; unfold sh2; apply wv_congr; intro k _; by_cases h : k = 0 <;> simp [h]

theorem ω_eq_w1 (n i : Nat) : ω n i = w1 n i 1 := by rw [ω, single_eq_wv]; rfl

theorem LeP_w1_w2 (n : Nat) : LeP (w1 n 1 1) (w2 n 0 1 1 1) := by
  unfold w1 w2; apply LeP.wv; intro k _; by_cases h : k = 0 <;> simp [h]

theorem LeP_w1_w1 (n : Nat) : LeP (w1 n 1 1) (w1 n 1 2) := by
  unfold w1; apply LeP.wv; intro k _; by_cases h : k = 1 <;> simp [h]

theorem getD_w1 (n p x k : Nat) (hk : k < n) : (w1 n p x).getD k 0 = if k = p then x else 0 := by
  rw [w1, wv_getD _ _ _ hk]

theorem getD_w2 (n p x q y k : Nat) (hk : k < n) :
    (w2 n p x q y).getD k 0 = if k = p then x else if k = q then y else 0 := by
  rw [w2, wv_getD _ _ _ hk]

theorem canon_self (g : SimpleData) (w : List Nat) (h : g.dual w = w) : g.canon w = w := by
  unfold SimpleData.canon; rw [h, lexLe_refl]; rfl

end N2
