import N2Classification.Quiver.AffineSums

/-!
# The affine catalogue: null vectors and label rigidity

* `cycle_isAffine'`, `dtilde_isAffine'`, `e6t_isAffine'`, `e7t_isAffine'`, `e8t_isAffine'`:
  each affine ADE pattern is affine (`adj δ = 2δ`), parametrically in the rank.
* `labels_cycle`, `labels_dtilde`, `labels_e6t`, `labels_e7t`, `labels_e8t` (Q3, affine
  half): every positive `N` with `adj N = 2N` is a positive multiple of `δ`.
-/

set_option linter.unusedSimpArgs false

namespace N2.Quiver

/-! ## Cycles -/

theorem succ_mod_of_lt {i m : Nat} (hi : i < m) :
    (i + 1) % m = if i + 1 = m then 0 else i + 1 := by
  split
  · rename_i h; rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem cycle_edges_bound (m : Nat) :
    ∀ e ∈ (cycle m).edges, e.1 < (cycle m).m ∧ e.2 < (cycle m).m := by
  intro e he
  simp only [cycle, List.mem_map, List.mem_range] at he
  obtain ⟨i, hi, rfl⟩ := he
  exact ⟨hi, Nat.mod_lt _ (by omega)⟩

/-- Neighbour sum on the cycle: successor plus predecessor. -/
theorem nbr_cycle (m : Nat) (N : Nat → Nat) (a : Nat) (ha : a < m) :
    nbr (cycle m).edges N a =
      N (if a + 1 = m then 0 else a + 1) + N (if a = 0 then m - 1 else a - 1) := by
  have h0 : nbr (cycle m).edges N a =
      fsum m (fun i => if i = a then N ((i + 1) % m) else 0) +
      fsum m (fun i => if (i + 1) % m = a then N i else 0) := by
    rw [← fsum_add]
    simp only [nbr, cycle, List.map_map]
    rfl
  rw [h0, fsum_ite_pred m a _ (fun i => N ((i + 1) % m)) (fun _ _ => Iff.rfl), if_pos ha,
    succ_mod_of_lt ha,
    fsum_ite_pred m (if a = 0 then m - 1 else a - 1) _ N (fun i hi => by
      rw [succ_mod_of_lt hi]
      constructor
      · intro h; split at h <;> split <;> omega
      · intro h; split at h <;> split <;> omega),
    if_pos (show (if a = 0 then m - 1 else a - 1) < m by split <;> omega)]

set_option linter.unusedVariables false in
/-- (`hm` is not needed: for `m = 0` the conditions are vacuous.) -/
theorem cycle_isAffine' (m : Nat) (hm : 0 < m) : (cycle m).IsAffine := by
  refine ⟨cycle_edges_bound m, fun _ _ => by simp [cycle], fun a ha => ?_⟩
  rw [Pattern.nbrSum_eq, nbr_cycle m _ a ha]
  simp [cycle]

/-- A function on `[0,m)` attains its maximum. -/
theorem exists_max (m : Nat) (hm : 0 < m) (N : Nat → Nat) :
    ∃ a₀ < m, ∀ a < m, N a ≤ N a₀ := by
  induction m with
  | zero => omega
  | succ m ih =>
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0; exact ⟨0, by omega, fun a ha => by rw [show a = 0 by omega]; exact Nat.le_refl _⟩
      · obtain ⟨a₀, ha₀, hmax⟩ := ih hpos
        by_cases hle : N m ≤ N a₀
        · exact ⟨a₀, by omega, fun a ha => by
            by_cases ham : a = m
            · subst ham; exact hle
            · exact hmax a (by omega)⟩
        · exact ⟨m, by omega, fun a ha => by
            by_cases ham : a = m
            · subst ham; exact Nat.le_refl _
            · have := hmax a (by omega); omega⟩

theorem labels_cycle (m : Nat) (hm : 0 < m) (N : Nat → Nat)
    (hpos : ∀ a < (cycle m).m, 0 < N a)
    (h : ∀ a < (cycle m).m, fsum (cycle m).m (fun b => (cycle m).adj a b * N b) = 2 * N a) :
    ∃ k, 0 < k ∧ ∀ a < (cycle m).m, N a = k * (cycle m).δ a := by
  have hm' : (cycle m).m = m := rfl
  have E : ∀ a < m, N (if a + 1 = m then 0 else a + 1) + N (if a = 0 then m - 1 else a - 1)
      = 2 * N a := by
    intro a ha
    have := h a ha
    rw [Pattern.fsum_adj_mul _ (cycle_edges_bound m), nbr_cycle m N a ha] at this
    exact this
  obtain ⟨a₀, ha₀, hmax⟩ := exists_max m hm N
  have up : ∀ j, a₀ + j < m → N (a₀ + j) = N a₀ := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
        intro hj
        have e := E (a₀ + j) (by omega)
        rw [if_neg (by omega)] at e
        have h1 := hmax (a₀ + j + 1) hj
        have h2 := hmax (if a₀ + j = 0 then m - 1 else a₀ + j - 1) (by split <;> omega)
        have := ih (by omega)
        rw [← Nat.add_assoc]; omega
  have down : ∀ j, j ≤ a₀ → N (a₀ - j) = N a₀ := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
        intro hj
        have e := E (a₀ - j) (by omega)
        rw [if_neg (show ¬ a₀ - j = 0 by omega)] at e
        have h1 := hmax (a₀ - (j + 1)) (by omega)
        have h2 := hmax (if a₀ - j + 1 = m then 0 else a₀ - j + 1) (by split <;> omega)
        have := ih (by omega)
        rw [show a₀ - j - 1 = a₀ - (j + 1) by omega] at e
        omega
  refine ⟨N a₀, hpos a₀ ha₀, fun a ha => ?_⟩
  show N a = N a₀ * 1
  rw [Nat.mul_one]
  by_cases hle : a₀ ≤ a
  · have := up (a - a₀) (by omega); rwa [Nat.add_sub_cancel' hle] at this
  · have := down (a₀ - a) (by omega); rwa [Nat.sub_sub_self (by omega)] at this

/-! ## `D̃_{L+4}` -/

theorem dtilde_edges_bound (L : Nat) :
    ∀ e ∈ (dtilde L).edges, e.1 < (dtilde L).m ∧ e.2 < (dtilde L).m := by
  intro e he
  simp only [dtilde, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  show e.1 < L + 5 ∧ e.2 < L + 5
  rcases he with (rfl | rfl | rfl | rfl) | he
  · simp only; omega
  · simp only; omega
  · simp only; omega
  · simp only; omega
  · have := mem_chainEdges he; omega

theorem nbr_dtilde (L : Nat) (N : Nat → Nat) (a : Nat) :
    nbr (dtilde L).edges N a =
      (if L + 1 = a then N 0 else 0) + (if 0 = a then N (L + 1) else 0) +
      ((if L + 2 = a then N 0 else 0) + (if 0 = a then N (L + 2) else 0)) +
      ((if L + 3 = a then N L else 0) + (if L = a then N (L + 3) else 0)) +
      ((if L + 4 = a then N L else 0) + (if L = a then N (L + 4) else 0)) +
      ((if 0 ≤ a ∧ a + 1 < 0 + (L + 1) then N (a + 1) else 0) +
        (if 0 < a ∧ a < 0 + (L + 1) then N (a - 1) else 0)) := by
  simp only [dtilde, nbr_append, nbr_cons, nbr_nil, nbr_chain, Nat.add_zero, Nat.add_assoc]

theorem dtilde_isAffine' (L : Nat) : (dtilde L).IsAffine := by
  refine ⟨dtilde_edges_bound L, fun a _ => ?_, fun a ha => ?_⟩
  · show 0 < (if a ≤ L then 2 else 1); split <;> omega
  · change a < L + 5 at ha
    rw [Pattern.nbrSum_eq, nbr_dtilde]
    show _ = 2 * (if a ≤ L then 2 else 1)
    rcases (by omega : (a = 0 ∧ L = 0) ∨ (a = 0 ∧ 0 < L) ∨ (0 < a ∧ a < L) ∨ (0 < a ∧ a = L) ∨
        a = L + 1 ∨ a = L + 2 ∨ a = L + 3 ∨ a = L + 4) with h | h | h | h | h | h | h | h <;>
      simp (disch := omega) only [dtilde, if_pos, if_neg] <;> omega

theorem labels_dtilde (L : Nat) (N : Nat → Nat)
    (hpos : ∀ a < (dtilde L).m, 0 < N a)
    (h : ∀ a < (dtilde L).m, fsum (dtilde L).m (fun b => (dtilde L).adj a b * N b) = 2 * N a) :
    ∃ k, 0 < k ∧ ∀ a < (dtilde L).m, N a = k * (dtilde L).δ a := by
  have E : ∀ a < L + 5, nbr (dtilde L).edges N a = 2 * N a := fun a ha => by
    have := h a ha; rwa [Pattern.fsum_adj_mul _ (dtilde_edges_bound L)] at this
  have e1 := E (L + 1) (by omega)
  have e2 := E (L + 2) (by omega)
  have e3 := E (L + 3) (by omega)
  have e4 := E (L + 4) (by omega)
  have e0 := E 0 (by omega)
  have eL := E L (by omega)
  simp (disch := omega) only [nbr_dtilde, if_pos, if_neg, ↓reduceIte, Nat.add_zero, Nat.zero_add] at e1 e2 e3 e4
  refine ⟨N (L + 1), hpos (L + 1) (by show L + 1 < L + 5; omega), fun a ha => ?_⟩
  change a < L + 5 at ha
  show N a = N (L + 1) * (if a ≤ L then 2 else 1)
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    simp (disch := omega) only [nbr_dtilde, if_pos, if_neg, ↓reduceIte, Nat.add_zero, Nat.zero_add] at e0
    simp only [Nat.zero_add, Nat.add_zero] at *
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) with rfl | rfl | rfl | rfl | rfl <;>
      (try simp (disch := omega) only [if_pos, if_neg, ↓reduceIte, Nat.zero_add]) <;> omega
  · simp (disch := omega) only [nbr_dtilde, if_pos, if_neg, ↓reduceIte, Nat.add_zero, Nat.zero_add] at e0 eL
    have chain : ∀ j, j + 1 ≤ L → N j = 2 * N (L + 1) ∧ N (j + 1) = 2 * N (L + 1) := by
      intro j
      induction j with
      | zero => intro _; simp only [Nat.zero_add]; omega
      | succ j ih =>
          intro hj
          have ej := E (j + 1) (by omega)
          simp (disch := omega) only [nbr_dtilde, if_pos, if_neg, ↓reduceIte, Nat.add_zero, Nat.zero_add] at ej
          simp only [Nat.add_sub_cancel] at ej
          have := ih (by omega)
          omega
    have hLm := (chain (L - 1) (by omega))
    rw [show L - 1 + 1 = L by omega] at hLm
    by_cases haL : a ≤ L
    · rw [if_pos haL]
      rcases Nat.eq_zero_or_pos a with rfl | hapos
      · omega
      · have := (chain (a - 1) (by omega)).2; rw [show a - 1 + 1 = a by omega] at this; omega
    · rw [if_neg haL]
      rcases (by omega : a = L + 1 ∨ a = L + 2 ∨ a = L + 3 ∨ a = L + 4) with
        rfl | rfl | rfl | rfl <;> omega

/-! ## Exceptional affine diagrams -/

theorem e6t_isAffine' : e6t.IsAffine := by unfold Pattern.IsAffine; decide

theorem e6t_edges : e6t.edges = [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)] := by decide

theorem labels_e6t (N : Nat → Nat)
    (hpos : ∀ a < e6t.m, 0 < N a)
    (h : ∀ a < e6t.m, fsum e6t.m (fun b => e6t.adj a b * N b) = 2 * N a) :
    ∃ k, 0 < k ∧ ∀ a < e6t.m, N a = k * e6t.δ a := by
  have E : ∀ a < 7, nbr e6t.edges N a = 2 * N a := fun a ha => by
    have := h a ha; rwa [Pattern.fsum_adj_mul _ e6t_isAffine'.1] at this
  have e0 := E 0 (by decide)
  have e1 := E 1 (by decide)
  have e2 := E 2 (by decide)
  have e3 := E 3 (by decide)
  have e4 := E 4 (by decide)
  have e5 := E 5 (by decide)
  have e6 := E 6 (by decide)
  simp [e6t_edges, nbr, lsum] at e0 e1 e2 e3 e4 e5 e6
  refine ⟨N 2, hpos 2 (by decide), fun a ha => ?_⟩
  change a < 7 at ha
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [e6t, tri] <;> omega

theorem e7t_isAffine' : e7t.IsAffine := by unfold Pattern.IsAffine; decide

theorem e7t_edges : e7t.edges = [(0, 1), (0, 2), (2, 3), (3, 4), (0, 5), (5, 6), (6, 7)] := by decide

theorem labels_e7t (N : Nat → Nat)
    (hpos : ∀ a < e7t.m, 0 < N a)
    (h : ∀ a < e7t.m, fsum e7t.m (fun b => e7t.adj a b * N b) = 2 * N a) :
    ∃ k, 0 < k ∧ ∀ a < e7t.m, N a = k * e7t.δ a := by
  have E : ∀ a < 8, nbr e7t.edges N a = 2 * N a := fun a ha => by
    have := h a ha; rwa [Pattern.fsum_adj_mul _ e7t_isAffine'.1] at this
  have e0 := E 0 (by decide)
  have e1 := E 1 (by decide)
  have e2 := E 2 (by decide)
  have e3 := E 3 (by decide)
  have e4 := E 4 (by decide)
  have e5 := E 5 (by decide)
  have e6 := E 6 (by decide)
  have e7 := E 7 (by decide)
  simp [e7t_edges, nbr, lsum] at e0 e1 e2 e3 e4 e5 e6 e7
  refine ⟨N 4, hpos 4 (by decide), fun a ha => ?_⟩
  change a < 8 at ha
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [e7t, tri] <;> omega

theorem e8t_isAffine' : e8t.IsAffine := by unfold Pattern.IsAffine; decide

theorem e8t_edges : e8t.edges = [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8)] := by decide

theorem labels_e8t (N : Nat → Nat)
    (hpos : ∀ a < e8t.m, 0 < N a)
    (h : ∀ a < e8t.m, fsum e8t.m (fun b => e8t.adj a b * N b) = 2 * N a) :
    ∃ k, 0 < k ∧ ∀ a < e8t.m, N a = k * e8t.δ a := by
  have E : ∀ a < 9, nbr e8t.edges N a = 2 * N a := fun a ha => by
    have := h a ha; rwa [Pattern.fsum_adj_mul _ e8t_isAffine'.1] at this
  have e0 := E 0 (by decide)
  have e1 := E 1 (by decide)
  have e2 := E 2 (by decide)
  have e3 := E 3 (by decide)
  have e4 := E 4 (by decide)
  have e5 := E 5 (by decide)
  have e6 := E 6 (by decide)
  have e7 := E 7 (by decide)
  have e8 := E 8 (by decide)
  simp [e8t_edges, nbr, lsum] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  refine ⟨N 8, hpos 8 (by decide), fun a ha => ?_⟩
  change a < 9 at ha
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [e8t, tri] <;> omega

/-! ## Canonical names (the stubs of the interface file) -/

theorem cycle_isAffine (m : Nat) (hm : 0 < m) : (cycle m).IsAffine := cycle_isAffine' m hm
theorem dtilde_isAffine (L : Nat) : (dtilde L).IsAffine := dtilde_isAffine' L
theorem e6t_isAffine : e6t.IsAffine := e6t_isAffine'
theorem e7t_isAffine : e7t.IsAffine := e7t_isAffine'
theorem e8t_isAffine : e8t.IsAffine := e8t_isAffine'

end N2.Quiver
