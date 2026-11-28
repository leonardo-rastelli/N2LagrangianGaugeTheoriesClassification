import N2Classification.Basic

/-!
# Arithmetic and list preliminaries for the classical families

Products and sums over lists (append, permutation), `dot` on reversed / appended lists,
weights given by functions (`wv n f = [f 0, …, f (n-1)]`), factorials, rising factorials
and binomial coefficients.
-/

namespace N2

/-! ## Sums and products -/

theorem lprod_append (l m : List Nat) : lprod (l ++ m) = lprod l * lprod m := by
  induction l with
  | nil => simp [lprod]
  | cons x xs ih => simp [lprod, ih, Nat.mul_assoc]

theorem lsum_append (l m : List Nat) : lsum (l ++ m) = lsum l + lsum m := by
  induction l with
  | nil => simp [lsum]
  | cons x xs ih => simp [lsum, ih, Nat.add_assoc]

theorem lprod_perm {l m : List Nat} (h : l.Perm m) : lprod l = lprod m := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [lprod, ih]
  | swap x y l => simp only [lprod]; rw [Nat.mul_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem lsum_perm {l m : List Nat} (h : l.Perm m) : lsum l = lsum m := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [lsum, ih]
  | swap x y l => simp only [lsum]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem lsum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    lsum (l.map fun x => f x + g x) = lsum (l.map f) + lsum (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map, lsum, ih]; omega

theorem lsum_map_mul {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    lsum (l.map fun x => c * f x) = c * lsum (l.map f) := by
  induction l with
  | nil => simp [lsum]
  | cons x xs ih => simp only [List.map, lsum, ih, Nat.mul_add]

theorem lsum_map_zero {α : Type} (l : List α) : lsum (l.map fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map, lsum, ih]

theorem lsum_map_congr {α : Type} {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x = g x) :
    lsum (l.map f) = lsum (l.map g) := by
  rw [List.map_congr_left h]

theorem lprod_map_congr {α : Type} {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x = g x) :
    lprod (l.map f) = lprod (l.map g) := by
  rw [List.map_congr_left h]

/-- A one-point function summed over a duplicate-free list containing the point. -/
theorem lsum_map_ite (l : List Nat) (hl : l.Nodup) (p c : Nat) :
    lsum (l.map fun k => if k = p then c else 0) = if p ∈ l then c else 0 := by
  induction l with
  | nil => simp [lsum]
  | cons x xs ih =>
      rw [List.nodup_cons] at hl
      simp only [List.map, lsum, ih hl.2, List.mem_cons]
      by_cases hx : x = p
      · subst hx; simp [hl.1]
      · have : ¬ p = x := fun h => hx h.symm
        simp [hx, this]

theorem lsum_range_ite (n p c : Nat) (hp : p < n) :
    lsum ((List.range n).map fun k => if k = p then c else 0) = c := by
  rw [lsum_map_ite _ List.nodup_range]; simp [hp]

/-! ## `dot` -/

theorem dot_nil_right (a : List Nat) : dot a [] = 0 := by cases a <;> rfl

theorem dot_map_map {α : Type} (l : List α) (f g : α → Nat) :
    dot (l.map f) (l.map g) = lsum (l.map fun x => f x * g x) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map, dot, lsum, ih]

theorem dot_replicate_zero : ∀ (a : List Nat) (k : Nat), dot a (List.replicate k 0) = 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: as, k + 1 => by simp [List.replicate, dot, dot_replicate_zero as k]

theorem dot_append : ∀ (u v u' v' : List Nat), u.length = v.length →
    dot (u ++ u') (v ++ v') = dot u v + dot u' v'
  | [], [], _, _, _ => by simp [dot]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, u', v', h => by
      simp only [List.cons_append, dot]
      rw [dot_append xs ys u' v' (by simpa using h)]; omega

theorem dot_reverse : ∀ (u v : List Nat), u.length = v.length →
    dot u.reverse v.reverse = dot u v
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
      simp only [List.reverse_cons]
      rw [dot_append _ _ _ _ (by simpa using h), dot_reverse xs ys (by simpa using h)]
      simp [dot]; omega

theorem dot_comm : ∀ (u v : List Nat), dot u v = dot v u
  | [], v => by simp [dot, dot_nil_right]
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp only [dot, dot_comm xs ys, Nat.mul_comm]

/-! ## Weights given by functions -/

/-- `wv n f = [f 0, f 1, …, f (n-1)]`. -/
def wv (n : Nat) (f : Nat → Nat) : List Nat := (List.range n).map f

@[simp] theorem wv_length (n : Nat) (f : Nat → Nat) : (wv n f).length = n := by simp [wv]

theorem wv_zero (f : Nat → Nat) : wv 0 f = [] := rfl

theorem wv_succ (n : Nat) (f : Nat → Nat) : wv (n + 1) f = f 0 :: wv n (fun k => f (k + 1)) := by
  simp [wv, List.range_succ_eq_map, List.map_map]

theorem wv_succ_right (n : Nat) (f : Nat → Nat) : wv (n + 1) f = wv n f ++ [f n] := by
  simp [wv, List.range_succ]

theorem wv_congr {n : Nat} {f g : Nat → Nat} (h : ∀ k, k < n → f k = g k) : wv n f = wv n g := by
  unfold wv; apply List.map_congr_left; intro k hk; exact h k (List.mem_range.mp hk)

theorem wv_const_zero (n : Nat) : wv n (fun _ => 0) = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wv_succ, ih]; rfl

theorem wv_eq_of_zero {n : Nat} {f : Nat → Nat} (h : ∀ k, k < n → f k = 0) :
    wv n f = List.replicate n 0 := by
  rw [wv_congr h, wv_const_zero]

theorem wv_map (n : Nat) (f : Nat → Nat) (g : Nat → Nat) : (wv n f).map g = wv n (fun k => g (f k)) := by
  simp [wv, List.map_map]

theorem dot_wv (n : Nat) (f g : Nat → Nat) : dot (wv n f) (wv n g) = lsum ((List.range n).map fun k => f k * g k) :=
  dot_map_map _ _ _

theorem eq_wv_getD (a : List Nat) : a = wv a.length (fun k => a.getD k 0) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [wv, List.getElem?_eq_getElem h1]

theorem wv_reverse (n : Nat) (f : Nat → Nat) : (wv n f).reverse = wv n (fun k => f (n - 1 - k)) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [wv, List.getElem_reverse]

theorem wv_getD (n : Nat) (f : Nat → Nat) (k : Nat) (hk : k < n) : (wv n f).getD k 0 = f k := by
  simp [wv, hk]

theorem single_eq_wv (n i v : Nat) : single n i v = wv n (fun k => if k = i then v else 0) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
      rw [wv_succ]
      cases i with
      | zero =>
          simp only [single, if_true]
          rw [wv_eq_of_zero (by intro k _; simp)]
      | succ i =>
          simp only [single, ih i]
          simp

/-- Pointwise order on `wv`. -/
theorem LeP.wv {n : Nat} {f g : Nat → Nat} (h : ∀ k, k < n → f k ≤ g k) : LeP (wv n f) (wv n g) := by
  induction n generalizing f g with
  | zero => exact .nil
  | succ n ih =>
      rw [wv_succ, wv_succ]
      exact .cons (h 0 (by omega)) (ih (fun k hk => h (k + 1) (by omega)))

/-! ## Factorials, rising factorials, binomials -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

/-- Rising factorial `rf a m = (a+1)(a+2)⋯(a+m)`. -/
def rf (a : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => (a + 1) * rf (a + 1) m

theorem rf_pos : ∀ (a m : Nat), 0 < rf a m
  | _, 0 => Nat.one_pos
  | a, m + 1 => Nat.mul_pos (Nat.succ_pos a) (rf_pos (a + 1) m)

theorem rf_fact (a m : Nat) : rf a m * fact a = fact (a + m) := by
  induction m generalizing a with
  | zero => simp [rf]
  | succ m ih =>
      have h := ih (a + 1)
      rw [show a + (m + 1) = a + 1 + m by omega, ← h]
      show (a + 1) * rf (a + 1) m * fact a = rf (a + 1) m * ((a + 1) * fact a)
      rw [Nat.mul_left_comm, Nat.mul_assoc]

theorem rf_succ_right (a m : Nat) : rf a (m + 1) = rf a m * (a + m + 1) := by
  induction m generalizing a with
  | zero => simp [rf]
  | succ m ih =>
      rw [rf, ih (a + 1), rf]
      rw [show a + 1 + m + 1 = a + (m + 1) + 1 by omega]
      simp only [Nat.mul_assoc]

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_succ_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_eq_zero : ∀ (n k : Nat), n < k → choose n k = 0
  | 0, 0, h => absurd h (by omega)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (by omega)
  | n + 1, k + 1, h => by
      rw [choose_succ_succ, choose_eq_zero n k (by omega), choose_eq_zero n (k + 1) (by omega)]

theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by rw [choose_succ_succ, choose_self n, choose_eq_zero n (n + 1) (by omega)]

theorem choose_one : ∀ n, choose n 1 = n
  | 0 => rfl
  | n + 1 => by rw [choose_succ_succ, choose_zero_right, choose_one n]; omega

theorem choose_two : ∀ n, 2 * choose n 2 = n * (n - 1)
  | 0 => rfl
  | n + 1 => by
      rw [choose_succ_succ, choose_one, Nat.mul_add, choose_two n]
      cases n with
      | zero => rfl
      | succ n => simp only [Nat.add_sub_cancel]; grind

theorem choose_pred : ∀ n, choose (n + 1) n = n + 1
  | 0 => rfl
  | n + 1 => by rw [choose_succ_succ, choose_pred n, choose_self]

/-- Absorption: `(k+1) C(n+1,k+1) = (n+1) C(n,k)`. -/
theorem choose_absorb : ∀ (n k : Nat), (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [choose]
  | n + 1, 0 => by
      show 1 * choose (n + 2) 1 = (n + 2) * choose (n + 1) 0
      rw [choose_one, choose_zero_right]; omega
  | n + 1, k + 1 => by
      have p1 : choose (n + 2) (k + 2) = choose (n + 1) (k + 1) + choose (n + 1) (k + 2) := rfl
      have p2 : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
      have h1 := choose_absorb n k
      have h2 := choose_absorb n (k + 1)
      show (k + 2) * choose (n + 2) (k + 2) = (n + 2) * choose (n + 1) (k + 1)
      rw [p1, Nat.mul_add, h2, show (k + 2) * choose (n + 1) (k + 1) =
        (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) by simp only [Nat.add_mul, Nat.one_mul]; omega,
        h1, p2]
      rw [Nat.add_mul (n + 1) 1, Nat.one_mul, Nat.mul_add (n + 1)]
      omega

/-- Second absorption: `(m+1-k) C(m+1,k) = (m+1) C(m,k)`. -/
theorem choose_absorb2 (m : Nat) : ∀ k, (m + 1 - k) * choose (m + 1) k = (m + 1) * choose m k
  | 0 => by simp [choose_zero_right]
  | j + 1 => by
      by_cases hj : j ≤ m
      · have h1 := choose_absorb m j
        have p1 : choose (m + 1) (j + 1) = choose m j + choose m (j + 1) := rfl
        obtain ⟨r, rfl⟩ : ∃ r, m = j + r := ⟨m - j, by omega⟩
        rw [show j + r + 1 - (j + 1) = r by omega]
        have : (r + (j + 1)) * choose (j + r + 1) (j + 1) =
            (j + r + 1) * choose (j + r) j + (j + r + 1) * choose (j + r) (j + 1) := by
          rw [show r + (j + 1) = j + r + 1 by omega, p1, Nat.mul_add]
        rw [Nat.add_mul, h1] at this
        omega
      · rw [choose_eq_zero m (j + 1) (by omega), show m + 1 - (j + 1) = 0 by omega]; simp

/-- `C(n,k) ≥ C(n,2)` for `2 ≤ k ≤ n-2`. -/
theorem choose_ge_two : ∀ (n k : Nat), 2 ≤ k → k + 2 ≤ n → choose n 2 ≤ choose n k
  | 0, _, _, h => absurd h (by omega)
  | n + 1, k, h1, h2 => by
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have e2 : choose (n + 1) 2 = choose n 1 + choose n 2 := rfl
      rw [e2, choose_succ_succ n k, choose_one]
      by_cases hk : k = 1
      · subst hk; rw [choose_one]; exact Nat.le_refl _
      by_cases hk' : k + 2 = n
      · -- k + 1 = n - 1
        subst hk'
        rw [show k + 1 = (k + 1) from rfl, choose_pred (k + 1)]
        have h3 := choose_ge_two (k + 2) k (by omega) (by omega)
        omega
      · have a1 := choose_ge_two n k (by omega) (by omega)
        have a2 := choose_ge_two n (k + 1) (by omega) (by omega)
        have a3 := choose_two n
        have a4 : n ≤ choose n 2 := by
          have : 2 * n ≤ n * (n - 1) := by
            have : 3 ≤ n - 1 := by omega
            calc 2 * n ≤ 3 * n := by omega
              _ ≤ (n - 1) * n := Nat.mul_le_mul_right n this
              _ = n * (n - 1) := Nat.mul_comm _ _
          omega
        omega

end N2
