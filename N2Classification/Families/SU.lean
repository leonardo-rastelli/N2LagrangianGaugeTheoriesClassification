import N2Classification.Families.SUBounds
import N2Classification.Families.SUCanon
import N2Classification.Families.Classify
import N2Classification.Families.Defs

/-!
# Classification for `SU(N)`, `N ≥ 14`

Rank `n = j + 4`, `j ≥ 9`.  Assembles the index values of the admissible weights, the
bounds on the minimal forbidden weights, the reduction to those, the canonical
representatives, and the knapsack.
-/

namespace N2

/-! ## The admissible weights as `w1`/`w2` -/

def suIrrepsW (j : Nat) : List (List Nat) :=
  [w1 (j + 4) 0 1, w1 (j + 4) (j + 3) 1, w1 (j + 4) 1 1, w1 (j + 4) (j + 2) 1,
   w1 (j + 4) 0 2, w1 (j + 4) (j + 3) 2, adjW (j + 4)]

theorem addW_wv (n : Nat) (f g : Nat → Nat) : addW (wv n f) (wv n g) = wv n (fun k => f k + g k) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [wv_succ, wv_succ, wv_succ, addW, List.zipWith_cons_cons, ← addW, ih]

theorem suAdj_eq (j : Nat) : suAdj (j + 4) = adjW (j + 4) := by
  rw [suAdj, ω, ω, single_eq_wv, single_eq_wv, addW_wv, adjW, w2]
  apply wv_congr; intro k hk
  by_cases h : k = 0
  · subst h; simp
  · simp [h]

theorem suIrreps_eq (j : Nat) : suIrreps (j + 4) = suIrrepsW j := by
  simp only [suIrreps, suIrrepsW, ω, suAdj_eq, single_eq_wv,
    show j + 4 - 1 = j + 3 by omega, show j + 4 - 2 = j + 2 by omega]
  rfl

theorem suAdm_eq (j : Nat) : [suFund (j + 4), suAsym (j + 4), suSym (j + 4), suAdj (j + 4)] =
    [w1 (j + 4) (j + 3) 1, w1 (j + 4) (j + 2) 1, w1 (j + 4) (j + 3) 2, adjW (j + 4)] := by
  simp only [suFund, suAsym, suSym, ω, suAdj_eq, single_eq_wv,
    show j + 4 - 1 = j + 3 by omega, show j + 4 - 2 = j + 2 by omega]
  rfl

/-! ## Index values of the admissible weights -/

/-- `ind(□) = dd · KA`. -/
def KA (j : Nat) : Nat := (j + 4) * (j + 5) * (j + 6)

theorem ind_eq_of {n : Nat} {w : List Nat} (hlen : w.length = n) (c P C K m : Nat) (hc : 0 < c)
    (hp : dn w * c = dd n * P) (hC : 2 * (A n).casD w = C) (hPC : P * C = 2 * c * (K * m)) :
    (A n).ind w = dd n * K * m := by
  rw [ind_A n w hlen]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 * c by omega)
  grind

section
variable (j : Nat)

theorem ind_first1 : (A (j + 4)).ind (w1 (j + 4) 0 1) = dd (j + 4) * KA j * 1 := by
  have hp := dn_D1 1 (j + 3)
  rw [← w1_zero] at hp
  refine ind_eq_of (w1_length _ _ _) _ _ _ _ _ (fact_pos 1) hp
    (casD_w1 (j + 4) 0 1 (by omega)) ?_
  simp only [rf, fact, G, KA]; eval_mm; grind

theorem ind_last1 : (A (j + 4)).ind (w1 (j + 4) (j + 3) 1) = dd (j + 4) * KA j * 1 := by
  have hp := dn_D1 1 (j + 3)
  rw [← w1_zero, ← dn_w1_rev (j + 3 + 1) 0 1 (by omega),
    show j + 3 + 1 - 1 - 0 = j + 3 by omega] at hp
  refine ind_eq_of (w1_length _ _ _) _ _ _ _ _ (fact_pos 1) hp
    (casD_w1 (j + 4) (j + 3) 1 (by omega)) ?_
  simp only [rf, fact, G, KA]; eval_mm; grind

theorem ind_first2 : (A (j + 4)).ind (w1 (j + 4) 0 2) = dd (j + 4) * KA j * (j + 7) := by
  have hp := dn_D1 2 (j + 3)
  rw [← w1_zero] at hp
  refine ind_eq_of (w1_length _ _ _) _ _ _ _ _ (fact_pos 2) hp
    (casD_w1 (j + 4) 0 2 (by omega)) ?_
  simp only [rf, fact, G, KA]; eval_mm; grind

theorem ind_last2 : (A (j + 4)).ind (w1 (j + 4) (j + 3) 2) = dd (j + 4) * KA j * (j + 7) := by
  have hp := dn_D1 2 (j + 3)
  rw [← w1_zero, ← dn_w1_rev (j + 3 + 1) 0 2 (by omega),
    show j + 3 + 1 - 1 - 0 = j + 3 by omega] at hp
  refine ind_eq_of (w1_length _ _ _) _ _ _ _ _ (fact_pos 2) hp
    (casD_w1 (j + 4) (j + 3) 2 (by omega)) ?_
  simp only [rf, fact, G, KA]; eval_mm; grind

theorem ind_second : (A (j + 4)).ind (w1 (j + 4) 1 1) = dd (j + 4) * KA j * (j + 3) := by
  have hp := dn_D2 0 1 (j + 2)
  rw [← w1_zero, ← w1_succ] at hp
  refine ind_eq_of (w1_length _ _ _) _ _ _ _ _
    (Nat.mul_pos (fact_pos 1) (fact_pos _)) hp (casD_w1 (j + 4) 1 1 (by omega)) ?_
  simp only [rf, fact, G, KA]; eval_mm; grind

theorem ind_penult : (A (j + 4)).ind (w1 (j + 4) (j + 2) 1) = dd (j + 4) * KA j * (j + 3) := by
  have hp := dn_D2 0 1 (j + 2)
  rw [← w1_zero, ← w1_succ, ← dn_w1_rev (j + 2 + 1 + 1) 1 1 (by omega),
    show j + 2 + 1 + 1 - 1 - 1 = j + 2 by omega] at hp
  refine ind_eq_of (w1_length _ _ _) _ _ _ _ _
    (Nat.mul_pos (fact_pos 1) (fact_pos _)) hp (casD_w1 (j + 4) (j + 2) 1 (by omega)) ?_
  simp only [rf, fact, G, KA]; eval_mm; grind

theorem ind_adjW : (A (j + 4)).ind (adjW (j + 4)) = dd (j + 4) * KA j * (2 * (j + 5)) := by
  refine ind_eq_of (w2_length _ _ _ _ _) _ _ _ _ _ (by omega) (dn_adj' j) (casD_adj' j) ?_
  simp only [KA]; grind

theorem target_SU : (A (j + 4)).target = 2 * (dd (j + 4) * KA j * (2 * (j + 5))) := by
  rw [target_A _ (by omega), ← ind_A (j + 4) (adjW (j + 4)) (w2_length _ _ _ _ _), ind_adjW]

end

/-! ## Reduction to the minimal forbidden weights -/

theorem LeP_w1 (n p x : Nat) (f : Nat → Nat) (h : x ≤ f p) : LeP (w1 n p x) (wv n f) := by
  apply LeP.wv; intro k _
  by_cases hk : k = p
  · subst hk; simpa using h
  · simp [hk]

theorem LeP_w2 (n p x q y : Nat) (f : Nat → Nat) (hp : x ≤ f p) (hq : y ≤ f q) :
    LeP (w2 n p x q y) (wv n f) := by
  apply LeP.wv; intro k _
  by_cases hk : k = p
  · subst hk; simpa using hp
  · by_cases hk' : k = q
    · subst hk'; simpa [hk] using hq
    · simp [hk, hk']

theorem pts_eq (j : Nat) (f g : Nat → Nat) (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h2 : f (j + 2) = g (j + 2)) (h3 : f (j + 3) = g (j + 3))
    (hf : ∀ k, 2 ≤ k → k + 3 ≤ j + 4 → f k = 0) (hg : ∀ k, 2 ≤ k → k + 3 ≤ j + 4 → g k = 0) :
    wv (j + 4) f = wv (j + 4) g := by
  apply wv_congr; intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = j + 2 ∨ k = j + 3 ∨ (2 ≤ k ∧ k + 3 ≤ j + 4)) with
    h | h | h | h | ⟨h, h'⟩
  · subst h; exact h0
  · subst h; exact h1
  · subst h; exact h2
  · subst h; exact h3
  · rw [hf k h h', hg k h h']

macro "pts_tac" : tactic => `(tactic| (apply pts_eq <;> (try intro k hk1 hk2) <;>
  (try dsimp only) <;> (repeat' split) <;> first | omega | simp_all))

/-- A weight supported on the nodes `1, 2, n-1, n`. -/
def shp (j a0 a1 a2 a3 : Nat) : Nat → Nat :=
  fun k => if k = 0 then a0 else if k = 1 then a1 else if k = j + 2 then a2
    else if k = j + 3 then a3 else 0

theorem shp_eq (j : Nat) (f : Nat → Nat) (hz : ∀ k, 2 ≤ k → k + 3 ≤ j + 4 → f k = 0)
    (a0 a1 a2 a3 : Nat) (h0 : f 0 = a0) (h1 : f 1 = a1) (h2 : f (j + 2) = a2)
    (h3 : f (j + 3) = a3) : wv (j + 4) f = wv (j + 4) (shp j a0 a1 a2 a3) := by
  apply pts_eq j f _ _ _ _ _ hz <;> (try intro k hk1 hk2) <;> simp only [shp] <;>
    (repeat' split) <;> first | omega | simp_all

section
variable (j : Nat)
theorem shp_zero : List.replicate (j + 4) 0 = wv (j + 4) (shp j 0 0 0 0) := by
  rw [← wv_const_zero]; unfold shp; pts_tac
theorem shp_f1 : w1 (j + 4) 0 1 = wv (j + 4) (shp j 1 0 0 0) := by unfold w1 shp; pts_tac
theorem shp_l1 : w1 (j + 4) (j + 3) 1 = wv (j + 4) (shp j 0 0 0 1) := by unfold w1 shp; pts_tac
theorem shp_s1 : w1 (j + 4) 1 1 = wv (j + 4) (shp j 0 1 0 0) := by unfold w1 shp; pts_tac
theorem shp_p1 : w1 (j + 4) (j + 2) 1 = wv (j + 4) (shp j 0 0 1 0) := by unfold w1 shp; pts_tac
theorem shp_f2 : w1 (j + 4) 0 2 = wv (j + 4) (shp j 2 0 0 0) := by unfold w1 shp; pts_tac
theorem shp_l2 : w1 (j + 4) (j + 3) 2 = wv (j + 4) (shp j 0 0 0 2) := by unfold w1 shp; pts_tac
theorem shp_adj : adjW (j + 4) = wv (j + 4) (shp j 1 0 0 1) := by
  unfold adjW w2 shp; pts_tac
end

theorem nz (x : Nat) (h : ¬ 1 ≤ x) : x = 0 := by omega
theorem or01 (x : Nat) (h : ¬ 2 ≤ x) : x = 0 ∨ x = 1 := by omega
theorem or012 (x : Nat) (h : ¬ 3 ≤ x) : x = 0 ∨ x = 1 ∨ x = 2 := by omega
theorem one_le_of_eq {x a : Nat} (h : x = a) (ha : 1 ≤ a) : 1 ≤ x := h ▸ ha

theorem forb_SU (j : Nat) (hj : 9 ≤ j) (w : List Nat) (hlen : w.length = j + 4)
    (hne : w ≠ (A (j + 4)).zeroW) (hnot : w ∉ suIrrepsW j) :
    (A (j + 4)).target < (A (j + 4)).ind w := by
  obtain ⟨f, rfl⟩ : ∃ f, w = wv (j + 4) f := ⟨_, (eq_wv_getD w).trans (by rw [hlen])⟩
  have mono := fun p (h : LeP p (wv (j + 4) f)) => (A (j + 4)).ind_mono h
  by_cases hmid : ∃ k, 2 ≤ k ∧ k + 3 ≤ j + 4 ∧ 1 ≤ f k
  · obtain ⟨k, hk1, hk2, hk⟩ := hmid
    exact Nat.lt_of_lt_of_le (bound_mid j k hj hk1 hk2) (mono _ (LeP_w1 _ _ _ _ hk))
  have hz : ∀ k, 2 ≤ k → k + 3 ≤ j + 4 → f k = 0 :=
    fun k h1 h2 => nz _ (fun h => hmid ⟨k, h1, h2, h⟩)
  have hzero : (A (j + 4)).zeroW = List.replicate (j + 4) 0 := by
    rw [SimpleData.zeroW, rank_A]
  by_cases hb2 : 2 ≤ f 1
  · exact Nat.lt_of_lt_of_le (bound_P6 j hj) (mono _ (LeP_w1 _ _ _ _ hb2))
  by_cases hab : 1 ≤ f 0 ∧ 1 ≤ f 1
  · exact Nat.lt_of_lt_of_le (bound_P5 j hj) (mono _ (LeP_w2 _ _ _ _ _ _ hab.1 hab.2))
  by_cases hbc : 1 ≤ f 1 ∧ 1 ≤ f (j + 2)
  · exact Nat.lt_of_lt_of_le (bound_P7 j hj) (mono _ (LeP_w2 _ _ _ _ _ _ hbc.1 hbc.2))
  by_cases hbd : 1 ≤ f 1 ∧ 1 ≤ f (j + 3)
  · exact Nat.lt_of_lt_of_le (bound_P8 j hj) (mono _ (LeP_w2 _ _ _ _ _ _ hbd.1 hbd.2))
  by_cases hac : 1 ≤ f 0 ∧ 1 ≤ f (j + 2)
  · exact Nat.lt_of_lt_of_le (bound_P9 j hj) (mono _ (LeP_w2 _ _ _ _ _ _ hac.1 hac.2))
  by_cases hc2 : 2 ≤ f (j + 2)
  · exact Nat.lt_of_lt_of_le (bound_P10 j hj) (mono _ (LeP_w1 _ _ _ _ hc2))
  by_cases hcd : 1 ≤ f (j + 2) ∧ 1 ≤ f (j + 3)
  · exact Nat.lt_of_lt_of_le (bound_P11 j hj) (mono _ (LeP_w2 _ _ _ _ _ _ hcd.1 hcd.2))
  by_cases ha3 : 3 ≤ f 0
  · exact Nat.lt_of_lt_of_le (bound_P1 j hj) (mono _ (LeP_w1 _ _ _ _ ha3))
  by_cases hd3 : 3 ≤ f (j + 3)
  · exact Nat.lt_of_lt_of_le (bound_P2 j hj) (mono _ (LeP_w1 _ _ _ _ hd3))
  by_cases had : 2 ≤ f 0 ∧ 1 ≤ f (j + 3)
  · exact Nat.lt_of_lt_of_le (bound_P3 j hj) (mono _ (LeP_w2 _ _ _ _ _ _ had.1 had.2))
  by_cases hda : 1 ≤ f 0 ∧ 2 ≤ f (j + 3)
  · exact Nat.lt_of_lt_of_le (bound_P4 j hj) (mono _ (LeP_w2 _ _ _ _ _ _ hda.1 hda.2))
  exfalso
  have key := shp_eq j f hz
  rcases or01 _ hb2 with hb | hb
  · rcases or01 _ hc2 with hc | hc
    · rcases or012 _ ha3 with ha | ha | ha
      · rcases or012 _ hd3 with hd | hd | hd
        · exact hne (by rw [hzero, shp_zero, key _ _ _ _ ha hb hc hd])
        · exact hnot (by rw [key _ _ _ _ ha hb hc hd, ← shp_l1]; simp [suIrrepsW])
        · exact hnot (by rw [key _ _ _ _ ha hb hc hd, ← shp_l2]; simp [suIrrepsW])
      · rcases or01 _ (fun h => hda ⟨one_le_of_eq ha (by decide), h⟩) with hd | hd
        · exact hnot (by rw [key _ _ _ _ ha hb hc hd, ← shp_f1]; simp [suIrrepsW])
        · exact hnot (by rw [key _ _ _ _ ha hb hc hd, ← shp_adj]; simp [suIrrepsW])
      · have hd := nz _ (fun h => had ⟨Nat.le_of_eq ha.symm, h⟩)
        exact hnot (by rw [key _ _ _ _ ha hb hc hd, ← shp_f2]; simp [suIrrepsW])
    · have ha := nz _ (fun h => hac ⟨h, one_le_of_eq hc (by decide)⟩)
      have hd := nz _ (fun h => hcd ⟨one_le_of_eq hc (by decide), h⟩)
      exact hnot (by rw [key _ _ _ _ ha hb hc hd, ← shp_p1]; simp [suIrrepsW])
  · have ha := nz _ (fun h => hab ⟨h, one_le_of_eq hb (by decide)⟩)
    have hc := nz _ (fun h => hbc ⟨one_le_of_eq hb (by decide), h⟩)
    have hd := nz _ (fun h => hbd ⟨one_le_of_eq hb (by decide), h⟩)
    exact hnot (by rw [key _ _ _ _ ha hb hc hd, ← shp_s1]; simp [suIrrepsW])

/-! ## Canonical representatives -/

def suAdmW (j : Nat) : List (List Nat) :=
  [w1 (j + 4) (j + 3) 1, w1 (j + 4) (j + 2) 1, w1 (j + 4) (j + 3) 2, adjW (j + 4)]

theorem hirr_SU (j : Nat) : ∀ w ∈ suIrrepsW j, (A (j + 4)).canon w ∈ suAdmW j ∧
    (A (j + 4)).ind ((A (j + 4)).canon w) = (A (j + 4)).ind w ∧
    (A (j + 4)).pseudoreal ((A (j + 4)).canon w) = (A (j + 4)).pseudoreal w := by
  intro w hw
  simp only [suIrrepsW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [canon_first j 1 (by omega), ind_first1, ind_last1, pseudoreal_first j 1 (by omega),
      pseudoreal_last j 1 (by omega)]; simp [suAdmW]
  · rw [canon_last j 1 (by omega)]; simp [suAdmW]
  · rw [canon_second, ind_second, ind_penult, pseudoreal_second, pseudoreal_penult]; simp [suAdmW]
  · rw [canon_penult]; simp [suAdmW]
  · rw [canon_first j 2 (by omega), ind_first2, ind_last2, pseudoreal_first j 2 (by omega),
      pseudoreal_last j 2 (by omega)]; simp [suAdmW]
  · rw [canon_last j 2 (by omega)]; simp [suAdmW]
  · rw [canon_adj]; simp [suAdmW]

theorem ne_of_getD {a b : List Nat} (k : Nat) (h : a.getD k 0 ≠ b.getD k 0) : a ≠ b :=
  fun e => h (e ▸ rfl)

theorem suAdmW_nodup (j : Nat) : (suAdmW j).Nodup := by
  have g1 : ∀ p x k, k < j + 4 → (w1 (j + 4) p x).getD k 0 = if k = p then x else 0 :=
    fun p x k hk => by rw [w1, wv_getD _ _ _ hk]
  have g2 : ∀ k, k < j + 4 → (adjW (j + 4)).getD k 0 =
      if k = 0 then 1 else if k = j + 4 - 1 then 1 else 0 :=
    fun k hk => by rw [adjW, w2, wv_getD _ _ _ hk]
  simp only [suAdmW, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true]
  refine ⟨⟨ne_of_getD (j + 3) ?_, ne_of_getD (j + 3) ?_, ne_of_getD 0 ?_⟩,
    ⟨ne_of_getD (j + 3) ?_, ne_of_getD 0 ?_⟩, ne_of_getD 0 ?_, not_false⟩ <;>
    simp only [g1 _ _ _ (show j + 3 < j + 4 by omega), g1 _ _ _ (show 0 < j + 4 by omega),
      g2 _ (show 0 < j + 4 by omega)] <;> simp

/-! ## The knapsack -/

def suSolsW (j : Nat) : List (List Nat) :=
  [[2 * (j + 4 + 1), 0, 0, 0], [j + 4 + 3, 1, 0, 0], [4, 2, 0, 0],
   [j + 4 - 1, 0, 1, 0], [0, 1, 1, 0], [0, 0, 0, 1]]

theorem knap_inner (j m1 m2 m3 m4 : Nat) (hj : 2 ≤ j) :
    m1 + m2 * (j + 3) + m3 * (j + 7) + m4 * (2 * (j + 5)) = 2 * (j + 5) ↔
      [m1, m2, m3, m4] ∈ suSolsW j := by
  constructor
  · intro E
    have h4 : m4 ≤ 1 := by
      rcases Nat.lt_or_ge m4 2 with h | h
      · omega
      · have := Nat.mul_le_mul_right (2 * (j + 5)) h; omega
    have h3 : m3 ≤ 1 := by
      rcases Nat.lt_or_ge m3 2 with h | h
      · omega
      · have := Nat.mul_le_mul_right (j + 7) h; omega
    have h2 : m2 ≤ 2 := by
      rcases Nat.lt_or_ge m2 3 with h | h
      · omega
      · have := Nat.mul_le_mul_right (j + 3) h; omega
    rcases (show m4 = 0 ∨ m4 = 1 by omega) with rfl | rfl <;>
    rcases (show m3 = 0 ∨ m3 = 1 by omega) with rfl | rfl <;>
    rcases (show m2 = 0 ∨ m2 = 1 ∨ m2 = 2 by omega) with rfl | rfl | rfl <;>
    simp [suSolsW] at E ⊢ <;> omega
  · intro h
    simp only [suSolsW, List.mem_cons, List.cons.injEq, List.not_mem_nil, or_false,
      and_true] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> omega

theorem wt_np {g : SimpleData} {u : List Nat} (h : g.pseudoreal u = false) :
    g.wt u = 2 * g.ind u := by
  simp [SimpleData.wt, h]

theorem hknap_SU (j : Nat) (hj : 2 ≤ j) : ∀ m : List Nat, m.length = (suAdmW j).length →
    (dot m ((suAdmW j).map (A (j + 4)).wt) = (A (j + 4)).target ↔ m ∈ suSolsW j) := by
  intro m hm
  match m, hm with
  | [m1, m2, m3, m4], _ =>
    have hW : (suAdmW j).map (A (j + 4)).wt =
        [2 * (dd (j + 4) * KA j * 1), 2 * (dd (j + 4) * KA j * (j + 3)),
         2 * (dd (j + 4) * KA j * (j + 7)), 2 * (dd (j + 4) * KA j * (2 * (j + 5)))] := by
      have e2 := pseudoreal_penult j
      simp only [suAdmW, List.map_cons, List.map_nil]
      rw [wt_np (pseudoreal_last j 1 (by omega)), wt_np e2, wt_np (pseudoreal_last j 2 (by omega)),
        wt_np (pseudoreal_adj j), ind_last1, ind_penult, ind_last2, ind_adjW]
    rw [hW, target_SU, ← knap_inner j m1 m2 m3 m4 hj]
    have hZ : 0 < 2 * (dd (j + 4) * KA j) := by
      have := dd_pos (j + 4)
      have : 0 < KA j := by unfold KA; apply Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      apply Nat.mul_pos (by omega); apply Nat.mul_pos <;> assumption
    have e1 : dot [m1, m2, m3, m4]
        [2 * (dd (j + 4) * KA j * 1), 2 * (dd (j + 4) * KA j * (j + 3)),
         2 * (dd (j + 4) * KA j * (j + 7)), 2 * (dd (j + 4) * KA j * (2 * (j + 5)))] =
        2 * (dd (j + 4) * KA j) * (m1 + m2 * (j + 3) + m3 * (j + 7) + m4 * (2 * (j + 5))) := by
      simp only [dot]; grind
    have e2 : 2 * (dd (j + 4) * KA j * (2 * (j + 5))) = 2 * (dd (j + 4) * KA j) * (2 * (j + 5)) := by
      grind
    rw [e1, e2]
    exact ⟨Nat.eq_of_mul_eq_mul_left hZ, fun h => by rw [h]⟩

/-! ## The theorem -/

/-- **SU(N), N ≥ 14.**  The conformal contents are exactly
`2N □`, `Λ² + (N+2) □`, `2Λ² + 4□`, `S² + (N-2)□`, `S² + Λ²`, `adj`. -/
theorem classification_SU_of (n : Nat) (hn : 13 ≤ n) (c : List Hyper)
    (hv : ∀ h ∈ c, (A n).HyperValid h) :
    (A n).Conformal c ↔
      (∀ h ∈ c, h.w ∈ suIrreps n) ∧
      [suFund n, suAsym n, suSym n, suAdj n].map ((A n).mult c) ∈
        [[2 * (n + 1), 0, 0, 0], [n + 3, 1, 0, 0], [4, 2, 0, 0],
         [n - 1, 0, 1, 0], [0, 1, 1, 0], [0, 0, 0, 1]] := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
  rw [suIrreps_eq, suAdm_eq]
  exact classify_of (g := A (j + 4)) (suIrrepsW j) (suAdmW j) (suSolsW j) (suAdmW_nodup j)
    (fun w hw hne hnot => forb_SU j (by omega) w (by rw [hw, rank_A]) hne hnot)
    (hirr_SU j) (hknap_SU j (by omega)) c hv

end N2
