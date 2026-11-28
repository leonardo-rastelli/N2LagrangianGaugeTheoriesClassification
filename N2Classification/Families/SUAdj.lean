import N2Classification.Families.SUWeights
import N2Classification.Matter

/-!
# `A n`: the highest root, the adjoint weight and the target

`highestRoot = α₁ + ⋯ + αₙ`, `adjoint = ω₁ + ωₙ`, and `target = 2 ind(ω₁ + ωₙ)`.
-/

namespace N2

theorem getLastD_append' {α : Type} (l m : List α) (d : α) :
    (l ++ m).getLastD d = m.getLastD (l.getLastD d) := by
  induction l generalizing d with
  | nil => rfl
  | cons x l ih => simp only [List.cons_append, List.getLastD_cons, ih]

theorem getLastD_prefixesA : ∀ (L : Nat) (d : List Nat),
    (prefixesA (L + 1)).getLastD d = List.replicate (L + 1) 1
  | 0, d => rfl
  | L + 1, d => by
      simp only [prefixesA]
      rw [List.getLastD_cons]
      have : (1 :: List.replicate (L + 1) 0) = (fun c => 1 :: c) (List.replicate (L + 1) 0) := rfl
      rw [this, List.getLastD_map]
      have ih := getLastD_prefixesA L (List.replicate (L + 1) 0)
      simp only [prefixesA] at ih
      rw [ih]; rfl

theorem highestRoot_A (m : Nat) : (A (m + 1)).highestRoot = List.replicate (m + 1) 1 := by
  simp only [SimpleData.highestRoot, SimpleData.roots, A, rootsA]
  rw [getLastD_append', getLastD_prefixesA]

/-! ## Integer sums -/

def isum (l : List Int) : Int := l.foldr (· + ·) 0

theorem isum_map_add (l : List Nat) (f g : Nat → Int) :
    isum (l.map fun j => f j + g j) = isum (l.map f) + isum (l.map g) := by
  induction l with
  | nil => simp [isum]
  | cons x xs ih => simp only [isum, List.map, List.foldr] at ih ⊢; rw [ih]; omega

theorem isum_map_ite (l : List Nat) (hl : l.Nodup) (p : Nat) (c : Int) :
    isum (l.map fun k => if k = p then c else 0) = if p ∈ l then c else 0 := by
  induction l with
  | nil => simp [isum]
  | cons x xs ih =>
      rw [List.nodup_cons] at hl
      have ih' := ih hl.2
      simp only [isum, List.map, List.foldr, List.mem_cons] at ih' ⊢
      rw [ih']
      by_cases hx : x = p
      · subst hx; simp [hl.1]
      · have : ¬ p = x := fun h => hx h.symm
        simp [hx, this]

theorem isum_map_zero (l : List Nat) : isum (l.map fun _ => (0 : Int)) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [isum, List.map, List.foldr] at ih ⊢; rw [ih]; rfl

theorem zipWith_one (n : Nat) (l : List Int) (h : l.length = n) :
    List.zipWith (fun (b : Nat) (x : Int) => (b : Int) * x) (List.replicate n 1) l = l := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
      cases n with
      | zero => simp at h
      | succ n =>
          simp only [List.replicate_succ, List.zipWith_cons_cons]
          rw [ih n (by simpa using h)]; simp

theorem pairing_top (n i : Nat) (hn : 2 ≤ n) (hi : i < n) :
    pairing (cartanA n) (List.replicate n 1) i =
      (if i = 0 then 1 else 0) + (if i = n - 1 then 1 else 0) := by
  unfold pairing
  dsimp only
  have hrow : (cartanA n).getD i [] = (List.range n).map (chain i) := by
    simp [cartanA, chainCartan, hi]
  rw [hrow, zipWith_one n _ (by simp)]
  show isum ((List.range n).map (chain i)) = _
  have hsplit : ∀ j, chain i j = (if j = i then 2 else 0) +
      ((if j = i + 1 then -1 else 0) + (if j + 1 = i then -1 else 0)) := by
    intro j; unfold chain; grind
  rw [List.map_congr_left (fun j _ => hsplit j), isum_map_add, isum_map_add,
    isum_map_ite _ List.nodup_range, isum_map_ite _ List.nodup_range]
  cases i with
  | zero =>
      have : ∀ j : Nat, (if j + 1 = 0 then (-1 : Int) else 0) = 0 := by intro j; simp
      simp only [this]
      rw [isum_map_zero]; simp only [List.mem_range]; grind
  | succ i =>
      have : ∀ j : Nat, (if j + 1 = i + 1 then (-1 : Int) else 0) = if j = i then -1 else 0 := by
        intro j; simp
      simp only [this]
      rw [isum_map_ite _ List.nodup_range]
      simp only [List.mem_range]; grind

theorem adjoint_A (n : Nat) (hn : 2 ≤ n) : (A n).adjoint = adjW n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold SimpleData.adjoint
  rw [highestRoot_A, rank_A, adjW, w2]
  show List.map _ (List.range (m + 1)) = wv (m + 1) _
  unfold wv
  apply List.map_congr_left; intro i hi
  have hi' := List.mem_range.mp hi
  simp only [A]
  rw [pairing_top (m + 1) i hn hi']
  by_cases h0 : i = 0
  · subst h0; simp; omega
  · by_cases h1 : i = m + 1 - 1
    · have hm : m ≠ 0 := by omega
      have h1' : i = m := by omega
      simp [h1', hm]
    · have h1' : i ≠ m := by omega
      simp [h0, h1']

theorem target_A (n : Nat) (hn : 2 ≤ n) :
    (A n).target = 2 * (dn (adjW n) * (A n).casD (adjW n)) := by
  unfold SimpleData.target
  rw [adjoint_A n hn, ind_A n (adjW n) (w2_length _ _ _ _ _)]

end N2
