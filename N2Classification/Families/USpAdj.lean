import N2Classification.Families.USpDual
import N2Classification.Families.SUAdj
import N2Classification.Families.SUCanon
import N2Classification.Matter

/-!
# `C n`: the highest root, the adjoint, the target; reality of `ω₁`, `ω₂`, `2ω₁`

* `highestRoot = 2e₁ = 2α₁ + ⋯ + 2αₙ₋₁ + αₙ`, `adjoint = 2ω₁`, `target = 2 ind(2ω₁)`;
* `⟨ω₁, 2ρ^∨⟩ = 2n-1` (odd: `□` is pseudoreal), `⟨ω₂, 2ρ^∨⟩ = 4n-4` (even);
* `ω₁`, `ω₂`, `2ω₁` are self-dual, hence their own canonical representatives.
-/

namespace N2

/-! ## The highest root and the adjoint -/

theorem highestRoot_C (m : Nat) :
    (C (m + 1)).highestRoot = List.replicate m 2 ++ [1] := by
  simp only [SimpleData.highestRoot, SimpleData.roots, C, rootsC, rootBlockC]
  rw [getLastD_append', getLastD_append']
  simp

/-- The highest root as a function: `2` except `1` on the last node. -/
def thC (n : Nat) (j : Nat) : Nat := if j + 1 = n then 1 else 2

theorem highestRoot_C_wv (n : Nat) (hn : 1 ≤ n) : (C n).highestRoot = wv n (thC n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [highestRoot_C, wv_succ_right]
  congr 1
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [wv, thC] at h2 ⊢; omega
  · simp [thC]

theorem thC_of_lt {n j : Nat} (h : j + 1 < n) : thC n j = 2 := by
  unfold thC; split <;> omega
theorem thC_of_eq {n j : Nat} (h : j + 1 = n) : thC n j = 1 := by
  unfold thC; split <;> omega
theorem chainC_up_lt {n i : Nat} (h : i + 2 < n) : chainC n i (i + 1) = -1 := by
  unfold chainC chain; (repeat' split) <;> omega
theorem chainC_up_eq {n i : Nat} (h : i + 2 = n) : chainC n i (i + 1) = -2 := by
  unfold chainC chain; (repeat' split) <;> omega
theorem chainC_down {n i : Nat} (h1 : 1 ≤ i) (_h2 : i < n) : chainC n i (i - 1) = -1 := by
  unfold chainC chain; (repeat' split) <;> omega

theorem pairing_thC (n i : Nat) (hn : 3 ≤ n) (hi : i < n) :
    pairing (cartanC n) (wv n (thC n)) i = if i = 0 then 2 else 0 := by
  unfold pairing
  dsimp only
  have hrow : (cartanC n).getD i [] = (List.range n).map (chainC n i) := by
    simp [cartanC, chainCartan, chainC, hi]
  rw [hrow, wv, List.zipWith_map, List.zipWith_self]
  show isum ((List.range n).map fun j => ((thC n j : Nat) : Int) * chainC n i j) = _
  have hsplit : ∀ j, ((thC n j : Nat) : Int) * chainC n i j =
      (if j = i then 2 * (thC n i : Int) else 0) +
      ((if j = i + 1 then (thC n (i + 1) : Int) * chainC n i (i + 1) else 0) +
       (if j + 1 = i then (thC n (i - 1) : Int) * chainC n i (i - 1) else 0)) := by
    intro j; unfold chainC chain thC; grind
  rw [List.map_congr_left (fun j _ => hsplit j), isum_map_add, isum_map_add,
    isum_map_ite _ List.nodup_range]
  have e3 : isum ((List.range n).map fun j =>
      if j + 1 = i then (thC n (i - 1) : Int) * chainC n i (i - 1) else 0) =
      if 1 ≤ i then (thC n (i - 1) : Int) * chainC n i (i - 1) else 0 := by
    have : ∀ j : Nat, (if j + 1 = i then (thC n (i - 1) : Int) * chainC n i (i - 1) else 0) =
        if j = i - 1 then (if 1 ≤ i then (thC n (i - 1) : Int) * chainC n i (i - 1) else 0)
        else 0 := by
      intro j; by_cases h : j = i - 1 <;> by_cases h' : 1 ≤ i <;> simp [h, h'] <;> omega
    rw [List.map_congr_left (fun j _ => this j), isum_map_ite _ List.nodup_range]
    simp only [List.mem_range]; split <;> omega
  rw [e3, isum_map_ite _ List.nodup_range]
  simp only [List.mem_range]
  rcases (by omega : i = 0 ∨ (1 ≤ i ∧ i + 2 < n) ∨ i + 2 = n ∨ i + 1 = n) with
    h | ⟨h1, h2⟩ | h | h
  · subst h
    rw [thC_of_lt (j := 0) (by omega), thC_of_lt (j := 0 + 1) (by omega),
      chainC_up_lt (by omega)]
    simp [show 0 < n by omega, show 1 < n by omega]
  · rw [thC_of_lt (j := i) (by omega), thC_of_lt (j := i + 1) (by omega),
      thC_of_lt (j := i - 1) (by omega),
      chainC_up_lt (by omega), chainC_down (by omega) (by omega)]
    simp [show i < n by omega, show i + 1 < n by omega, h1, show i ≠ 0 by omega]
  · rw [thC_of_lt (j := i) (by omega), thC_of_eq (j := i + 1) (by omega),
      thC_of_lt (j := i - 1) (by omega),
      chainC_up_eq (by omega), chainC_down (by omega) (by omega)]
    simp [show i < n by omega, show i + 1 < n by omega, show 1 ≤ i by omega,
      show i ≠ 0 by omega]
  · rw [thC_of_eq (j := i) (by omega), thC_of_lt (j := i - 1) (by omega),
      chainC_down (by omega) (by omega)]
    simp [show i < n by omega, show ¬ i + 1 < n by omega, show 1 ≤ i by omega,
      show i ≠ 0 by omega]

theorem adjoint_C (n : Nat) (hn : 3 ≤ n) : (C n).adjoint = w1 n 0 2 := by
  unfold SimpleData.adjoint
  rw [highestRoot_C_wv n (by omega), rank_C]
  rw [w1]
  show _ = List.map _ (List.range n)
  apply List.map_congr_left; intro i hi
  have hi' := List.mem_range.mp hi
  simp only [C]
  rw [pairing_thC n i hn hi']
  split <;> rfl

theorem target_C (n : Nat) (hn : 3 ≤ n) : (C n).target = 2 * (C n).ind (w1 n 0 2) := by
  unfold SimpleData.target; rw [adjoint_C n hn]

/-! ## `⟨λ, 2ρ^∨⟩` -/

theorem headD_prefixesA : ∀ (L : Nat) (c : List Nat), c ∈ prefixesA L → c.headD 0 = 1
  | 0, _, h => by simp [prefixesA] at h
  | L + 1, c, h => by
      simp only [prefixesA, List.mem_cons, List.mem_map] at h
      rcases h with rfl | ⟨d, _, rfl⟩ <;> rfl

theorem length_mixedC : ∀ L, (mixedC L).length = L - 1
  | 0 => rfl
  | 1 => rfl
  | L + 2 => by simp [mixedC, length_mixedC (L + 1)]

theorem headD_mixedC : ∀ (L : Nat) (c : List Nat), c ∈ mixedC L → c.headD 0 = 1
  | 0, _, h => by simp [mixedC] at h
  | 1, _, h => by simp [mixedC] at h
  | L + 2, c, h => by
      simp only [mixedC, List.mem_cons, List.mem_map] at h
      rcases h with rfl | ⟨d, _, rfl⟩ <;> rfl

theorem lsum_map_const {α : Type} (l : List α) (f : α → Nat) (c : Nat) (h : ∀ x ∈ l, f x = c) :
    lsum (l.map f) = c * l.length := by
  induction l with
  | nil => simp [lsum]
  | cons x xs ih =>
      simp only [List.map, lsum, List.length_cons]
      rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      rw [Nat.mul_add, Nat.mul_one]; omega

/-- `∑_{α^∨>0} (α^∨)₁ = 2m+1` in rank `m+1`. -/
theorem lsum_head_corootsC (m : Nat) :
    lsum ((corootsC (m + 1)).map fun c => c.headD 0) = 2 * m + 1 := by
  simp only [corootsC, List.map_append, lsum_append, List.map_map]
  rw [lsum_map_const (corootsC m) ((fun c : List Nat => c.headD 0) ∘ (0 :: ·)) 0
      (fun c _ => rfl),
    lsum_map_const _ _ 1 (fun c hc => headD_prefixesA _ c hc),
    lsum_map_const _ _ 1 (fun c hc => headD_mixedC _ c hc), length_prefixesA, length_mixedC]
  omega

theorem lsum_second_corootsC (m : Nat) :
    lsum ((corootsC (m + 2)).map fun c => c.getD 1 0) = 4 * (m + 1) := by
  have h0 := lsum_head_corootsC m
  rw [corootsC]
  simp only [List.map_append, lsum_append, List.map_map]
  have e0 : lsum ((corootsC (m + 1)).map ((fun c : List Nat => c.getD 1 0) ∘ (0 :: ·))) =
      2 * m + 1 := by
    rw [← h0]; congr 1; apply List.map_congr_left; intro c _; cases c <;> rfl
  have ep : lsum ((prefixesA (m + 2)).map fun c => c.getD 1 0) = m + 1 := by
    simp only [prefixesA, List.map_cons, List.map_map, lsum]
    rw [lsum_map_const _ _ 1 (fun c hc => by
      simp only [Function.comp_apply, List.getD_cons_succ]
      have := headD_prefixesA _ c hc
      cases c <;> simp_all), length_prefixesA]
    simp [List.replicate]; omega
  have em : lsum ((mixedC (m + 2)).map fun c => c.getD 1 0) = m + 2 := by
    simp only [mixedC, List.map_cons, List.map_map, lsum]
    rw [lsum_map_const _ _ 1 (fun c hc => by
      simp only [Function.comp_apply, List.getD_cons_succ]
      have := headD_mixedC _ c hc
      cases c <;> simp_all), length_mixedC]
    simp [List.replicate]; omega
  rw [e0, ep, em]; omega

theorem dot_rep_zero_left (m : Nat) (c : List Nat) : dot (List.replicate m 0) c = 0 := by
  rw [dot_comm, dot_replicate_zero]

theorem dot_head (m x : Nat) (c : List Nat) : dot (x :: List.replicate m 0) c = x * c.headD 0 := by
  cases c <;> simp [dot, dot_rep_zero_left]

theorem dot_second (m x : Nat) (c : List Nat) :
    dot (0 :: x :: List.replicate m 0) c = x * c.getD 1 0 := by
  rcases c with _ | ⟨a, _ | ⟨b, c⟩⟩ <;> simp [dot, dot_rep_zero_left]

theorem height_first (m x : Nat) :
    (C (m + 2)).height2rho (w1 (m + 2) 0 x) = x * (2 * (m + 1) + 1) := by
  unfold SimpleData.height2rho
  simp only [SimpleData.coroots, C]
  rw [w1_zero, lsum_map_congr (fun c _ => dot_head (m + 1) x c), lsum_map_mul,
    lsum_head_corootsC]

theorem height_second (m : Nat) :
    (C (m + 2)).height2rho (w1 (m + 2) 1 1) = 4 * (m + 1) := by
  unfold SimpleData.height2rho
  simp only [SimpleData.coroots, C]
  rw [w1_succ, w1_zero, lsum_map_congr (fun c _ => dot_second m 1 c), lsum_map_mul,
    lsum_second_corootsC]; omega

/-! ## Reality and canonical representatives -/

section
variable (m : Nat)

theorem pseudoreal_fund : (C (m + 3)).pseudoreal (w1 (m + 3) 0 1) = true := by
  have hd := dualC_first (m + 3) (by omega) 1 (by omega)
  have hh := height_first (m + 1) 1
  simp only [SimpleData.pseudoreal, SimpleData.selfDual, hd, hh]
  simp

theorem pseudoreal_adjC : (C (m + 3)).pseudoreal (w1 (m + 3) 0 2) = false := by
  have hh := height_first (m + 1) 2
  simp only [SimpleData.pseudoreal, hh]
  simp

theorem pseudoreal_asymC : (C (m + 3)).pseudoreal (w1 (m + 3) 1 1) = false := by
  have hh := height_second (m + 1)
  simp only [SimpleData.pseudoreal, hh]
  simp; omega

theorem canon_of_selfDual {g : SimpleData} {w : List Nat} (h : g.dual w = w) : g.canon w = w := by
  unfold SimpleData.canon; rw [h, lexLe_refl]; rfl

theorem canon_fund : (C (m + 3)).canon (w1 (m + 3) 0 1) = w1 (m + 3) 0 1 :=
  canon_of_selfDual (dualC_first (m + 3) (by omega) 1 (by omega))

theorem canon_adjC : (C (m + 3)).canon (w1 (m + 3) 0 2) = w1 (m + 3) 0 2 :=
  canon_of_selfDual (dualC_first (m + 3) (by omega) 2 (by omega))

theorem canon_asymC : (C (m + 3)).canon (w1 (m + 3) 1 1) = w1 (m + 3) 1 1 :=
  canon_of_selfDual (dualC_second (m + 3) (by omega))

end

end N2
