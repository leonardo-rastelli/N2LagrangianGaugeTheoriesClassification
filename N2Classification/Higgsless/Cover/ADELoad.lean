import N2Classification.Higgsless.Cover.ADEStar

/-!
# Loads at a node and edges of the effective graph (`ade_`)

* `ade_load_ge4`: the load of a node is at least the sum of the contributions of any four
  distinct incident edges.
* `ade_edge_of_adj`: an edge of the effective graph comes from a skeleton edge.
* `ade_dim_role`: the skeleton dimension `dim k r` of an orthosymplectic role is its
  dimension.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- `F 0 + ⋯ + F (n-1)`. -/
def ade_nsum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, F => ade_nsum n F + F n

theorem ade_nsum_succ' (F : Nat → Nat) : ∀ n, ade_nsum (n + 1) F = F 0 + ade_nsum n (fun k => F (k + 1))
  | 0 => by simp [ade_nsum]
  | n + 1 => by
    rw [ade_nsum, ade_nsum_succ' F n, ade_nsum]; omega

theorem ade_sum_eq_nsum {α : Type} (g : α → Nat) (d : α) :
    ∀ l : List α, (l.map g).sum = ade_nsum l.length (fun k => g (l.getD k d))
  | [] => rfl
  | x :: xs => by
    rw [List.map_cons, List.sum_cons, List.length_cons, ade_nsum_succ', ade_sum_eq_nsum g d xs]
    rfl

theorem ade_split {F : Nat → Nat} {n : Nat} :
    ∀ {is : List Nat}, is.Nodup → (is.map F).sum ≤ ((is.filter (· ≠ n)).map F).sum + F n
  | [], _ => by simp
  | x :: xs, h => by
    have hx : x ∉ xs := (List.nodup_cons.mp h).1
    have ih := ade_split (F := F) (n := n) (List.nodup_cons.mp h).2
    by_cases e : x = n
    · subst e
      have : xs.filter (· ≠ x) = xs := List.filter_eq_self.mpr (fun y hy => by
        simp only [ne_eq, decide_eq_true_eq]; intro h'; subst h'; exact hx hy)
      rw [List.filter_cons_of_neg (by simp), this, List.map_cons, List.sum_cons]; omega
    · rw [List.filter_cons_of_pos (by simp [e]), List.map_cons, List.map_cons, List.sum_cons,
        List.sum_cons]; omega

theorem ade_sum_le_nsum (F : Nat → Nat) :
    ∀ n (is : List Nat), is.Nodup → (∀ k ∈ is, k < n) → (is.map F).sum ≤ ade_nsum n F
  | 0, is, _, h => by
    cases is with
    | nil => simp [ade_nsum]
    | cons x _ => exact absurd (h x (List.mem_cons_self ..)) (by omega)
  | n + 1, is, hnd, h => by
    have := ade_split (F := F) (n := n) hnd
    have ih := ade_sum_le_nsum F n (is.filter (· ≠ n)) (hnd.filter _) (fun k hk => by
      have ⟨h1, h2⟩ := List.mem_filter.mp hk
      have := h k h1; simp at h2; omega)
    simp only [ade_nsum]; omega

/-- The contribution of an edge to the load at `i`. -/
def ade_contrib (s : Skeleton) (i : Nat) (e : Edge) : Nat :=
  let m := if e.half then 1 else 2
  (if e.a = i then m * ell (kindAt s i) e.ra * dim (kindAt s e.b) e.rb else 0) +
  (if e.b = i then m * ell (kindAt s i) e.rb * dim (kindAt s e.a) e.ra else 0)

theorem ade_load_eq (s : Skeleton) (i : Nat) :
    load s i = (s.edges.map (ade_contrib s i)).sum := rfl

/-- **Four distinct edges at a node.** -/
theorem ade_load_ge4 (s : Skeleton) (i : Nat) (ks : Nat → Nat)
    (hk : ∀ t < 4, ks t < s.edges.length) (hinj : ∀ t < 4, ∀ t' < 4, ks t = ks t' → t = t') :
    ade_contrib s i (s.edges.getD (ks 0) dE) + ade_contrib s i (s.edges.getD (ks 1) dE) +
      ade_contrib s i (s.edges.getD (ks 2) dE) + ade_contrib s i (s.edges.getD (ks 3) dE) ≤
      load s i := by
  rw [ade_load_eq, ade_sum_eq_nsum _ dE]
  have := ade_sum_le_nsum (fun k => ade_contrib s i (s.edges.getD k dE)) s.edges.length
    [ks 0, ks 1, ks 2, ks 3] (by
      have := hinj; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, and_true]
      refine ⟨?_, ?_, ?_⟩ <;> (try refine ⟨?_, ?_⟩) <;> (try intro h) <;>
        first
        | (rcases h with h | h | h <;> have := hinj _ (by omega) _ (by omega) h <;> omega)
        | (rcases h with h | h <;> have := hinj _ (by omega) _ (by omega) h <;> omega)
        | (have := hinj _ (by omega) _ (by omega) h; omega)
        | trivial) (by
      intro k hk'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
      rcases hk' with rfl | rfl | rfl | rfl <;> exact hk _ (by omega))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  omega

/-- **An effective edge is a skeleton edge.** -/
theorem ade_edge_of_adj {s : Skeleton} {i j : Nat} (h : 0 < effAdj s i j) :
    ∃ k < s.edges.length, ((s.edges.getD k dE).a = i ∧ (s.edges.getD k dE).b = j) ∨
      ((s.edges.getD k dE).a = j ∧ (s.edges.getD k dE).b = i) := by
  refine Classical.byContradiction fun hn => ?_
  have : effAdj s i j = 0 := by
    unfold effAdj
    apply lsum_zero_of
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    have hg : s.edges.getD k dE = s.edges[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
    rw [if_neg]
    intro hm; apply hn; exact ⟨k, hk, by rw [hg]; exact hm⟩
  omega

theorem ade_split_eq {F : Nat → Nat} {n : Nat} :
    ∀ {is : List Nat}, is.Nodup →
      (is.map F).sum = ((is.filter (· ≠ n)).map F).sum + (if n ∈ is then F n else 0)
  | [], _ => by simp
  | x :: xs, h => by
    have hx : x ∉ xs := (List.nodup_cons.mp h).1
    have ih := ade_split_eq (F := F) (n := n) (List.nodup_cons.mp h).2
    by_cases e : x = n
    · subst e
      have : xs.filter (· ≠ x) = xs := List.filter_eq_self.mpr (fun y hy => by
        simp only [ne_eq, decide_eq_true_eq]; intro h'; subst h'; exact hx hy)
      rw [List.filter_cons_of_neg (by simp), this, List.map_cons, List.sum_cons,
        if_pos (List.mem_cons_self ..)]; omega
    · rw [List.filter_cons_of_pos (by simp [e]), List.map_cons, List.map_cons, List.sum_cons,
        List.sum_cons, ih]
      by_cases hn : n ∈ xs
      · rw [if_pos hn, if_pos (List.mem_cons_of_mem _ hn)]; omega
      · rw [if_neg hn, if_neg (by simp [Ne.symm e, hn])]; omega

theorem ade_nsum_eq_sum (F : Nat → Nat) :
    ∀ n (is : List Nat), is.Nodup → (∀ k ∈ is, k < n) → (∀ k < n, k ∉ is → F k = 0) →
      ade_nsum n F = (is.map F).sum
  | 0, is, _, h, _ => by
    cases is with
    | nil => rfl
    | cons x _ => exact absurd (h x (List.mem_cons_self ..)) (by omega)
  | n + 1, is, hnd, h, hz => by
    rw [ade_split_eq (n := n) hnd]
    have ih := ade_nsum_eq_sum F n (is.filter (· ≠ n)) (hnd.filter _) (fun k hk => by
      have ⟨h1, h2⟩ := List.mem_filter.mp hk
      have := h k h1; simp at h2; omega) (fun k hk hni => hz k (by omega) (fun hm => hni
        (List.mem_filter.mpr ⟨hm, by simp; omega⟩)))
    simp only [ade_nsum]; rw [ih]
    by_cases hn : n ∈ is
    · rw [if_pos hn]
    · rw [if_neg hn, hz n (by omega) hn]

/-- Edge `k` joins `x` and `y` (either orientation). -/
def ade_joins (s : Skeleton) (k x y : Nat) : Prop :=
  ((s.edges.getD k dE).a = x ∧ (s.edges.getD k dE).b = y) ∨
    ((s.edges.getD k dE).a = y ∧ (s.edges.getD k dE).b = x)

theorem ade_skEffW_pos (s : Skeleton) (e : Edge) : 1 ≤ skEffW s e := by
  unfold skEffW; split
  · exact Nat.le_refl _
  · split <;> omega

/-- The terms of `effAdj`. -/
def ade_eterm (s : Skeleton) (x y : Nat) (e : Edge) : Nat :=
  if (e.a = x ∧ e.b = y) ∨ (e.a = y ∧ e.b = x) then skEffW s e else 0

theorem ade_effAdj_eq (s : Skeleton) (x y : Nat) :
    effAdj s x y = ade_nsum s.edges.length (fun k => ade_eterm s x y (s.edges.getD k dE)) := by
  unfold effAdj; rw [lsum_eq_sum]; exact ade_sum_eq_nsum _ dE _

/-- **Two distinct edges joining `x, y` give an effective double edge.** -/
theorem ade_effAdj_two {s : Skeleton} {x y k k' : Nat} (hk : k < s.edges.length)
    (hk' : k' < s.edges.length) (hne : k ≠ k') (h1 : ade_joins s k x y) (h2 : ade_joins s k' x y) :
    2 ≤ effAdj s x y := by
  rw [ade_effAdj_eq]
  have := ade_sum_le_nsum (fun k => ade_eterm s x y (s.edges.getD k dE)) s.edges.length [k, k']
    (by simp [hne]) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> assumption)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  unfold ade_eterm at this ⊢
  unfold ade_joins at h1 h2
  rw [if_pos h1, if_pos h2] at this
  have := ade_skEffW_pos s (s.edges.getD k dE); have := ade_skEffW_pos s (s.edges.getD k' dE)
  omega

theorem ade_effAdj_one {s : Skeleton} {x y k : Nat} (hk : k < s.edges.length)
    (h1 : ade_joins s k x y) : 1 ≤ effAdj s x y := by
  rw [ade_effAdj_eq]
  have := ade_sum_le_nsum (fun k => ade_eterm s x y (s.edges.getD k dE)) s.edges.length [k]
    (by simp) (by intro j hj; simp at hj; subst hj; assumption)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  unfold ade_eterm at this ⊢
  unfold ade_joins at h1
  rw [if_pos h1] at this
  have := ade_skEffW_pos s (s.edges.getD k dE)
  omega

/-- **Exact load**: if every edge at `x` is in the list `is`, the load is their sum. -/
theorem ade_load_exact (s : Skeleton) (x : Nat) (is : List Nat) (hnd : is.Nodup)
    (hlt : ∀ k ∈ is, k < s.edges.length)
    (hall : ∀ k < s.edges.length, ((s.edges.getD k dE).a = x ∨ (s.edges.getD k dE).b = x) →
      k ∈ is) :
    load s x = (is.map fun k => ade_contrib s x (s.edges.getD k dE)).sum := by
  rw [ade_load_eq, ade_sum_eq_nsum _ dE]
  apply ade_nsum_eq_sum _ _ _ hnd hlt
  intro k hk hni
  have : ¬ ((s.edges.getD k dE).a = x ∨ (s.edges.getD k dE).b = x) := fun h => hni (hall k hk h)
  have na : ¬ (s.edges.getD k dE).a = x := fun h => this (Or.inl h)
  have nb : ¬ (s.edges.getD k dE).b = x := fun h => this (Or.inr h)
  generalize s.edges.getD k dE = E at na nb
  simp [ade_contrib, na, nb]

/-- Skeleton dimension of an orthosymplectic role. -/
theorem ade_dim_role {k : Kind} {r : Rep} {ρ : Role} (h : roleOf k r = some ρ)
    (hs : (ade_SD ρ).isSome) : dim k r = roleDim ρ := by
  unfold roleOf at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp_all [dim, roleDim, ade_SD, cov_roleSD]
  all_goals first
    | omega
    | (rename_i n; rcases n with _ | _ | n <;> simp_all [dim, roleDim, ade_SD, cov_roleSD] <;> omega)
    | skip

end N2.HU
