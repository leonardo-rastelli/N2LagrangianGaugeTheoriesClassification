import N2Classification.Quiver.Rigidity

/-!
# Auxiliary finite-sum lemmas

Helpers for `Quiver/Pattern.lean`: exchange of `fsum` and `lsum`, single-point indicator
sums, permutation invariance of `lsum`, and reindexing a sum over a duplicate-free list of
vertices against a sum over all vertices.
-/

namespace N2.Quiver

theorem lsum_cons (x : Nat) (l : List Nat) : lsum (x :: l) = x + lsum l := rfl

theorem lsum_map_congr {α : Type} (l : List α) {f g : α → Nat} (h : ∀ x ∈ l, f x = g x) :
    lsum (l.map f) = lsum (l.map g) := by
  rw [List.map_congr_left h]

theorem lsum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    lsum (l.map fun x => f x + g x) = lsum (l.map f) + lsum (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, lsum_cons, ih]; omega

theorem lsum_map_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    lsum (l.map f) * c = lsum (l.map fun x => f x * c) := by
  induction l with
  | nil => simp [lsum]
  | cons x xs ih => simp only [List.map_cons, lsum_cons, Nat.add_mul, ih]

theorem lsum_map_zero {α : Type} (l : List α) : lsum (l.map fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, lsum_cons, ih]

/-- Exchange of `fsum` and a sum over a list. -/
theorem fsum_lsum {α : Type} (m : Nat) (l : List α) (F : α → Nat → Nat) :
    fsum m (fun b => lsum (l.map fun e => F e b)) = lsum (l.map fun e => fsum m (F e)) := by
  induction l with
  | nil => simp only [List.map_nil]; exact fsum_zero_fun m
  | cons x xs ih =>
      simp only [List.map_cons, lsum_cons]
      rw [fsum_add, ih]

/-- Single-point indicator sum. -/
theorem fsum_ite_eq (m c : Nat) (f : Nat → Nat) (hc : c < m) :
    fsum m (fun b => if c = b then f b else 0) = f c := by
  induction m with
  | zero => omega
  | succ m ih =>
      rw [fsum_succ]
      by_cases h : c = m
      · subst h
        have : fsum c (fun b => if c = b then f b else 0) = 0 := by
          refine (fsum_congr c (g := fun _ => 0) (fun i hi => ?_)).trans (fsum_zero_fun c)
          have : c ≠ i := by omega
          simp [this]
        rw [this]; simp
      · rw [ih (by omega)]
        simp [h]

theorem fsum_shift (k : Nat) (f : Nat → Nat) :
    fsum (k + 1) f = f 0 + fsum k (fun i => f (i + 1)) := by
  induction k with
  | zero => simp [fsum_succ]
  | succ k ih => rw [fsum_succ, ih, fsum_succ]; omega

/-- A sum over a list as an `fsum` over its positions. -/
theorem lsum_map_eq_fsum (l : List Nat) (g : Nat → Nat) :
    lsum (l.map g) = fsum l.length (fun a => g (l.getD a 0)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [List.length_cons, fsum_shift]
      simp only [List.map_cons, lsum_cons, ih]
      simp

theorem lsum_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : lsum l₁ = lsum l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [lsum_cons, ih]
  | swap x y l => simp only [lsum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Reindexing.** For a duplicate-free list `vs` of vertices `< n`, the sum over `vs` plus
the sum over the complement is the sum over all vertices. -/
theorem lsum_add_fsum_compl (n : Nat) (vs : List Nat) (hnd : vs.Nodup)
    (hlt : ∀ v ∈ vs, v < n) (g : Nat → Nat) :
    lsum (vs.map g) + fsum n (fun j => if j ∈ vs then 0 else g j) = fsum n g := by
  induction n generalizing vs with
  | zero =>
      cases vs with
      | nil => rfl
      | cons v vs => exact absurd (hlt v (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | succ n ih =>
      rw [fsum_succ, fsum_succ]
      by_cases hn : n ∈ vs
      · have hp : vs.Perm (n :: vs.erase n) := List.perm_cons_erase hn
        have hnd' : (vs.erase n).Nodup := hnd.erase n
        have hlt' : ∀ v ∈ vs.erase n, v < n := by
          intro v hv
          rw [hnd.mem_erase_iff] at hv
          have := hlt v hv.2
          have := hv.1
          omega
        have h1 := ih (vs.erase n) hnd' hlt'
        have hl : lsum (vs.map g) = g n + lsum ((vs.erase n).map g) := by
          rw [lsum_perm (hp.map g)]; rfl
        have hc : fsum n (fun j => if j ∈ vs then 0 else g j) =
            fsum n (fun j => if j ∈ vs.erase n then 0 else g j) := by
          apply fsum_congr; intro j hj
          have hiff : j ∈ vs.erase n ↔ j ∈ vs := by
            rw [hnd.mem_erase_iff]
            exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
          by_cases hjv : j ∈ vs
          · simp [hjv, hiff.mpr hjv]
          · have : j ∉ vs.erase n := fun h => hjv (hiff.mp h)
            simp [hjv, this]
        rw [hl, hc]
        simp only [hn, if_true]
        omega
      · have hlt' : ∀ v ∈ vs, v < n := by
          intro v hv
          have := hlt v hv
          have : v ≠ n := fun h => hn (h ▸ hv)
          omega
        have h1 := ih vs hnd hlt'
        simp only [hn, if_false]
        omega

theorem getD_mem (l : List Nat) (a : Nat) (ha : a < l.length) : l.getD a 0 ∈ l := by
  induction l generalizing a with
  | nil => simp at ha
  | cons x xs ih =>
      cases a with
      | zero => simp
      | succ a =>
          simp only [List.getD_cons_succ]
          exact List.mem_cons_of_mem _ (ih a (by simp at ha; omega))

theorem exists_getD_of_mem (l : List Nat) (j : Nat) (hj : j ∈ l) :
    ∃ a, a < l.length ∧ l.getD a 0 = j := by
  induction l with
  | nil => simp at hj
  | cons x xs ih =>
      rcases List.mem_cons.mp hj with h | h
      · exact ⟨0, by simp, by simp [h]⟩
      · obtain ⟨a, ha, he⟩ := ih h
        exact ⟨a + 1, by simp; omega, by rw [List.getD_cons_succ]; exact he⟩

theorem ite_pair_symm (p q r s : Prop) [Decidable p] [Decidable q] [Decidable r]
    [Decidable s] :
    ((if p ∧ q then 1 else 0) + (if r ∧ s then 1 else 0) : Nat) =
      (if s ∧ r then 1 else 0) + (if q ∧ p then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases hs : s <;>
    simp [hp, hq, hr, hs]

theorem ite_pair_mul (p q r s : Prop) [Decidable p] [Decidable q] [Decidable r]
    [Decidable s] (x : Nat) :
    ((if p ∧ q then 1 else 0) + (if r ∧ s then 1 else 0)) * x =
      (if q then (if p then x else 0) else 0) + (if s then (if r then x else 0) else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases hs : s <;>
    simp [hp, hq, hr, hs] <;> omega

end N2.Quiver
