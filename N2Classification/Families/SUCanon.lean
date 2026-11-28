import N2Classification.Families.SUDual
import N2Classification.Families.SUAdj
import N2Classification.Matter

/-!
# `A n`: duals, canonical representatives and reality of the admissible weights
-/

namespace N2

theorem roots_length_A (n : Nat) (hn : 4 ≤ n) : 2 * n ≤ (A n).roots.length := by
  have h := length_rootsA n
  have : n * 5 ≤ n * (n + 1) := Nat.mul_le_mul_left n (by omega)
  show 2 * n ≤ (rootsA n).length
  omega

theorem map_ofNat_wv (n : Nat) (f : Nat → Nat) :
    (wv n f).map Int.ofNat = iw n (fun k => (f k : Int)) := by
  simp [wv, iw, List.map_map]

theorem map_toNat_dyn (n : Nat) (Y : Nat → Int) :
    (dyn n Y).map (fun x => (-x).toNat) = wv n (fun k => (-(Y k - Y (k + 1))).toNat) := by
  simp [dyn, iw, wv, List.map_map]

/-- Reduce a dual computation to a chain. -/
theorem dual_of_chain (n : Nat) (a : List Nat) (f : Nat → Nat) (X Y : Nat → Int) (b : List Nat)
    (ha : a = wv n f) (hX : ∀ k, k < n → (f k : Int) = X k - X (k + 1))
    (hchain : (A n).toAntidominant ((A n).roots.length + 1) (dyn n X) = dyn n Y)
    (hb : b = wv n (fun k => (-(Y k - Y (k + 1))).toNat)) : (A n).dual a = b := by
  unfold SimpleData.dual
  rw [ha, map_ofNat_wv, show iw n (fun k => (f k : Int)) = dyn n X from iw_congr hX, hchain,
    map_toNat_dyn, hb]

section
variable (n : Nat) (hn : 4 ≤ n)
include hn

theorem dual_w1_first (v : Nat) (hv : 0 < v) : (A n).dual (w1 n 0 v) = w1 n (n - 1) v := by
  apply dual_of_chain n _ _ (Xr 0 v) (Xr n v) _ rfl
  · intro k hk; simp only [Xr]; (repeat' split) <;> omega
  · exact chain_right n v (by omega) n 0 _ (by omega) (by have := roots_length_A n hn; omega)
  · unfold w1; apply wv_congr; intro k hk; simp only [Xr]; (repeat' split) <;> omega

theorem dual_w1_last (v : Nat) (hv : 0 < v) : (A n).dual (w1 n (n - 1) v) = w1 n 0 v := by
  apply dual_of_chain n _ _ (Xl n v) (Xl 0 v) _ rfl
  · intro k hk; simp only [Xl]; (repeat' split) <;> omega
  · exact chain_left n v (by omega) n _ (by omega) (by have := roots_length_A n hn; omega)
  · unfold w1; apply wv_congr; intro k hk; simp only [Xl]; (repeat' split) <;> omega

theorem dual_w1_second : (A n).dual (w1 n 1 1) = w1 n (n - 2) 1 := by
  apply dual_of_chain n _ _ (XS 0) (XS (n - 1)) _ rfl
  · intro k hk; simp only [XS]; (repeat' split) <;> omega
  · exact chain_zigzag n (n - 1) 0 _ (by omega) (by have := roots_length_A n hn; omega)
  · unfold w1; apply wv_congr; intro k hk; simp only [XS]; (repeat' split) <;> omega

theorem dual_w1_penult : (A n).dual (w1 n (n - 2) 1) = w1 n 1 1 := by
  apply dual_of_chain n _ _ (XN (n - 1) n) (XN 0 1) _ rfl
  · intro k hk; simp only [XN]; (repeat' split) <;> omega
  · have hL := roots_length_A n hn
    have h1 := chain_N1 n (n - 1) ((A n).roots.length + 1 - n) (by omega) (by omega)
    rw [show (A n).roots.length + 1 - n + n = (A n).roots.length + 1 by omega] at h1
    rw [h1]
    exact chain_N2 n n _ (by omega) (by omega) (by omega)
  · unfold w1; apply wv_congr; intro k hk; simp only [XN]; (repeat' split) <;> omega

theorem dual_adj : (A n).dual (adjW n) = adjW n := by
  apply dual_of_chain n _ _ (XA 0 n) (XA n 0) _ rfl
  · intro k hk; simp only [XA]; (repeat' split) <;> omega
  · exact chain_A1 n (by omega) (n - 1) 0 _ (by omega) (by have := roots_length_A n hn; omega)
  · unfold adjW w2; apply wv_congr; intro k hk; simp only [XA]; (repeat' split) <;> omega

end

/-! ## Canonical representatives -/

theorem lexLe_refl : ∀ l : List Nat, lexLe l l = true
  | [] => rfl
  | x :: xs => by simp [lexLe, lexLe_refl xs]

theorem w1_first_cons (j v : Nat) : w1 (j + 4) 0 v = v :: List.replicate (j + 3) 0 := w1_zero _ _

theorem w1_last_cons (j v : Nat) : w1 (j + 4) (j + 3) v = 0 :: 0 :: w1 (j + 2) (j + 1) v := by
  rw [show j + 4 = j + 3 + 1 from rfl, w1_succ, show j + 2 + 1 = j + 3 from rfl,
    show j + 3 = j + 2 + 1 from rfl, w1_succ]

theorem w1_second_cons (j : Nat) : w1 (j + 4) 1 1 = 0 :: 1 :: List.replicate (j + 2) 0 := by
  rw [show j + 4 = j + 3 + 1 from rfl, w1_succ, show j + 3 = j + 2 + 1 from rfl, w1_zero]

theorem w1_penult_cons (j : Nat) : w1 (j + 4) (j + 2) 1 = 0 :: 0 :: w1 (j + 2) j 1 := by
  rw [show j + 4 = j + 3 + 1 from rfl, w1_succ, show j + 3 = j + 2 + 1 from rfl, w1_succ]

section
variable (j : Nat)

theorem canon_first (v : Nat) (hv : 0 < v) : (A (j + 4)).canon (w1 (j + 4) 0 v) = w1 (j + 4) (j + 3) v := by
  unfold SimpleData.canon
  rw [dual_w1_first (j + 4) (by omega) v hv, show j + 4 - 1 = j + 3 by omega,
    w1_first_cons, w1_last_cons]
  have : lexLe (v :: List.replicate (j + 3) 0) (0 :: 0 :: w1 (j + 2) (j + 1) v) = false := by
    simp [lexLe]; omega
  simp [this]

theorem canon_last (v : Nat) (hv : 0 < v) : (A (j + 4)).canon (w1 (j + 4) (j + 3) v) = w1 (j + 4) (j + 3) v := by
  unfold SimpleData.canon
  have h := dual_w1_last (j + 4) (by omega) v hv
  rw [show j + 4 - 1 = j + 3 by omega] at h
  rw [h, w1_first_cons, w1_last_cons]
  have : lexLe (0 :: 0 :: w1 (j + 2) (j + 1) v) (v :: List.replicate (j + 3) 0) = true := by
    simp [lexLe]; omega
  simp [this]

theorem canon_second : (A (j + 4)).canon (w1 (j + 4) 1 1) = w1 (j + 4) (j + 2) 1 := by
  unfold SimpleData.canon
  rw [dual_w1_second (j + 4) (by omega), show j + 4 - 2 = j + 2 by omega,
    w1_second_cons, w1_penult_cons]
  have : lexLe (0 :: 1 :: List.replicate (j + 2) 0) (0 :: 0 :: w1 (j + 2) j 1) = false := by
    simp [lexLe]
  simp [this]

theorem canon_penult : (A (j + 4)).canon (w1 (j + 4) (j + 2) 1) = w1 (j + 4) (j + 2) 1 := by
  unfold SimpleData.canon
  have h := dual_w1_penult (j + 4) (by omega)
  rw [show j + 4 - 2 = j + 2 by omega] at h
  rw [h, w1_second_cons, w1_penult_cons]
  have : lexLe (0 :: 0 :: w1 (j + 2) j 1) (0 :: 1 :: List.replicate (j + 2) 0) = true := by
    simp [lexLe]
  simp [this]

theorem canon_adj : (A (j + 4)).canon (adjW (j + 4)) = adjW (j + 4) := by
  unfold SimpleData.canon
  rw [dual_adj (j + 4) (by omega), lexLe_refl]; rfl

/-! ## Reality -/

theorem w1_ne (p q v : Nat) (hv : 0 < v) (hp : p < j + 4) (h : p ≠ q) :
    w1 (j + 4) p v ≠ w1 (j + 4) q v := by
  intro e
  have := congrArg (fun l => l.getD p 0) e
  simp only [w1] at this
  rw [wv_getD _ _ _ hp, wv_getD _ _ _ hp] at this
  simp [h] at this; omega

theorem pseudoreal_false_of_dual (w : List Nat) (h : (A (j + 4)).dual w ≠ w) :
    (A (j + 4)).pseudoreal w = false := by
  simp [SimpleData.pseudoreal, SimpleData.selfDual, h]

theorem pseudoreal_first (v : Nat) (hv : 0 < v) : (A (j + 4)).pseudoreal (w1 (j + 4) 0 v) = false := by
  apply pseudoreal_false_of_dual
  rw [dual_w1_first (j + 4) (by omega) v hv]
  exact (w1_ne j 0 _ v hv (by omega) (by omega)).symm

theorem pseudoreal_last (v : Nat) (hv : 0 < v) : (A (j + 4)).pseudoreal (w1 (j + 4) (j + 3) v) = false := by
  apply pseudoreal_false_of_dual
  have h := dual_w1_last (j + 4) (by omega) v hv
  rw [show j + 4 - 1 = j + 3 by omega] at h
  rw [h]
  exact w1_ne j 0 _ v hv (by omega) (by omega)

theorem pseudoreal_second : (A (j + 4)).pseudoreal (w1 (j + 4) 1 1) = false := by
  apply pseudoreal_false_of_dual
  rw [dual_w1_second (j + 4) (by omega)]
  exact (w1_ne j 1 _ 1 (by omega) (by omega) (by omega)).symm

theorem pseudoreal_penult : (A (j + 4)).pseudoreal (w1 (j + 4) (j + 2) 1) = false := by
  apply pseudoreal_false_of_dual
  have h := dual_w1_penult (j + 4) (by omega)
  rw [show j + 4 - 2 = j + 2 by omega] at h
  rw [h]
  exact w1_ne j 1 _ 1 (by omega) (by omega) (by omega)

end

theorem lsum_rootsA_reverse (n : Nat) (a : List Nat) (ha : a.length = n) :
    lsum ((rootsA n).map fun c => dot a.reverse c) = lsum ((rootsA n).map fun c => dot a c) := by
  have h1 : lsum ((rootsA n).map fun c => dot a.reverse c) =
      lsum (((rootsA n).map List.reverse).map fun c => dot a c) := by
    rw [List.map_map]
    apply lsum_map_congr
    intro c hc
    have hl := length_of_mem_rootsA hc
    simp only [Function.comp_apply]
    rw [← dot_reverse _ _ (by simp [hl, ha]), List.reverse_reverse]
  rw [h1, lsum_perm ((rootsA_reverse_perm n).map _)]

theorem dot_adj_split (n : Nat) (hn : 2 ≤ n) (c : List Nat) (hc : c.length = n) :
    dot (adjW n) c = dot (w1 n 0 1) c + dot (w1 n (n - 1) 1) c := by
  rw [eq_wv_getD c, hc, adjW, w2, w1, w1, dot_wv, dot_wv, dot_wv, ← lsum_map_add]
  apply lsum_map_congr; intro k _
  by_cases h0 : k = 0
  · subst h0; simp [show ¬ (0 = n - 1) by omega]
  · by_cases h1 : k = n - 1
    · simp [h1, show ¬ (n - 1 = 0) by omega]
    · simp [h0, h1]

theorem pseudoreal_adj (j : Nat) : (A (j + 4)).pseudoreal (adjW (j + 4)) = false := by
  have hrev : (w1 (j + 4) 0 1).reverse = w1 (j + 4) (j + 3) 1 := by
    rw [w1_rev _ _ _ (by omega), show j + 4 - 1 - 0 = j + 3 by omega]
  have h : (A (j + 4)).height2rho (adjW (j + 4)) =
      2 * lsum ((rootsA (j + 4)).map fun c => dot (w1 (j + 4) 0 1) c) := by
    unfold SimpleData.height2rho
    show lsum ((rootsA (j + 4)).map fun c => dot (adjW (j + 4)) c) = _
    rw [lsum_map_congr (fun c hc => dot_adj_split (j + 4) (by omega) c (length_of_mem_rootsA hc)),
      lsum_map_add, show j + 4 - 1 = j + 3 by omega, ← hrev,
      lsum_rootsA_reverse _ _ (w1_length _ _ _), Nat.two_mul]
  simp [SimpleData.pseudoreal, h]

end N2
