import N2Classification.ClassicalData
import N2Classification.Families.Prelim

/-!
# `A n`: the Weyl numerator through the interval description of the roots

* `dn a = ∏_{α>0} ⟨a+ρ, α^∨⟩` computed by peeling off the first Dynkin label:
  `dn (x :: b) = dn b · pf 0 ((x :: b) + 1)` (`dn_cons`), where `pf` is the product of the
  prefix sums.
* The root system is invariant under reversal of the Dynkin diagram, hence
  `dn a.reverse = dn a` (`dn_reverse`).
-/

namespace N2

theorem rank_A (n : Nat) : (A n).rank = n := by
  simp [SimpleData.rank, A, cartanA, chainCartan]

/-! ## Prefix products -/

/-- `pf s [b₀, b₁, …] = (s+b₀)(s+b₀+b₁)⋯`. -/
def pf : Nat → List Nat → Nat
  | _, [] => 1
  | s, x :: xs => (s + x) * pf (s + x) xs

theorem lprod_prefixes : ∀ (L s : Nat) (b : List Nat), b.length = L →
    lprod ((prefixesA L).map fun c => s + dot b c) = pf s b
  | 0, _, [], _ => rfl
  | 0, _, _ :: _, h => by simp at h
  | _ + 1, _, [], h => by simp at h
  | L + 1, s, x :: b, h => by
      simp only [prefixesA, List.map_cons, List.map_map, lprod, pf]
      have h1 : dot (x :: b) (1 :: List.replicate L 0) = x := by
        simp [dot, dot_replicate_zero]
      rw [h1]
      congr 1
      rw [← lprod_prefixes L (s + x) b (by simpa using h)]
      congr 1
      apply List.map_congr_left; intro c _; simp [dot]; omega

theorem pf_rep_append (s m : Nat) (l : List Nat) :
    pf s (List.replicate m 1 ++ l) = rf s m * pf (s + m) l := by
  induction m generalizing s with
  | zero => simp [rf]
  | succ m ih =>
      simp only [List.replicate_succ, List.cons_append, pf, rf, ih (s + 1)]
      rw [show s + 1 + m = s + (m + 1) by omega, Nat.mul_assoc]

theorem pf_rep (s m : Nat) : pf s (List.replicate m 1) = rf s m := by
  have := pf_rep_append s m []
  simpa [pf] using this

/-! ## The Weyl numerator -/

/-- `∏_{α>0} ⟨a+ρ, α^∨⟩` for `A (a.length)`. -/
def dn (a : List Nat) : Nat := lprod ((rootsA a.length).map fun c => dot (a.map (· + 1)) c)

theorem dimNum_A (n : Nat) (a : List Nat) (h : a.length = n) : (A n).dimNum a = dn a := by
  subst h; rfl

theorem dn_nil : dn [] = 1 := rfl

theorem dn_cons (x : Nat) (b : List Nat) : dn (x :: b) = dn b * pf 0 ((x :: b).map (· + 1)) := by
  unfold dn
  simp only [List.length_cons, rootsA, List.map_append, List.map_map, lprod_append]
  congr 1
  · congr 1; apply List.map_congr_left; intro c _; simp [dot]
  · rw [← lprod_prefixes (b.length + 1) 0 _ (by simp)]
    congr 1; apply List.map_congr_left; intro c _; simp

/-! ## Interval description and reversal symmetry -/

/-- The interval vector `αₛ + ⋯ + αₜ` in rank `n`. -/
def iv (n s t : Nat) : List Nat := wv n (fun k => if s ≤ k ∧ k ≤ t then 1 else 0)

theorem iv_zero_zero (n : Nat) : iv (n + 1) 0 0 = 1 :: List.replicate n 0 := by
  rw [iv, wv_succ, wv_eq_of_zero]; · simp
  intro k _; simp

theorem iv_zero_succ (n t : Nat) : iv (n + 1) 0 (t + 1) = 1 :: iv n 0 t := by
  rw [iv, wv_succ, iv]
  congr 1
  apply wv_congr; intro k _
  have : (0 ≤ k + 1 ∧ k + 1 ≤ t + 1) ↔ (0 ≤ k ∧ k ≤ t) := by omega
  simp only [this]

theorem iv_succ_succ (n s t : Nat) : iv (n + 1) (s + 1) (t + 1) = 0 :: iv n s t := by
  rw [iv, wv_succ, iv]
  congr 1
  apply wv_congr; intro k _
  have : (s + 1 ≤ k + 1 ∧ k + 1 ≤ t + 1) ↔ (s ≤ k ∧ k ≤ t) := by omega
  simp only [this]

theorem iv_getD_zero (n t : Nat) (hn : 0 < n) : (iv n 0 t).getD 0 0 = 1 := by
  rw [iv, wv_getD _ _ _ hn]; simp

theorem mem_prefixesA : ∀ (L : Nat) (c : List Nat), c ∈ prefixesA L ↔ ∃ t, t < L ∧ c = iv L 0 t
  | 0, c => by simp [prefixesA]
  | L + 1, c => by
      simp only [prefixesA, List.mem_cons, List.mem_map]
      constructor
      · rintro (h | ⟨c', hc', rfl⟩)
        · exact ⟨0, by omega, by rw [h, iv_zero_zero]⟩
        · obtain ⟨t, ht, rfl⟩ := (mem_prefixesA L c').mp hc'
          exact ⟨t + 1, by omega, by rw [iv_zero_succ]⟩
      · rintro ⟨t, ht, rfl⟩
        cases t with
        | zero => left; rw [iv_zero_zero]
        | succ t =>
            right
            exact ⟨iv L 0 t, (mem_prefixesA L _).mpr ⟨t, by omega, rfl⟩, by rw [iv_zero_succ]⟩

theorem mem_rootsA : ∀ (n : Nat) (c : List Nat),
    c ∈ rootsA n ↔ ∃ s t, s ≤ t ∧ t < n ∧ c = iv n s t
  | 0, c => by simp [rootsA]
  | m + 1, c => by
      simp only [rootsA, List.mem_append, List.mem_map, mem_prefixesA]
      constructor
      · rintro (⟨c', hc', rfl⟩ | ⟨t, ht, rfl⟩)
        · obtain ⟨s, t, hst, ht, rfl⟩ := (mem_rootsA m c').mp hc'
          exact ⟨s + 1, t + 1, by omega, by omega, by rw [iv_succ_succ]⟩
        · exact ⟨0, t, by omega, ht, rfl⟩
      · rintro ⟨s, t, hst, ht, rfl⟩
        cases s with
        | zero => right; exact ⟨t, ht, rfl⟩
        | succ s =>
            obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
            left
            exact ⟨iv m s t, (mem_rootsA m _).mpr ⟨s, t, by omega, by omega, rfl⟩,
              by rw [iv_succ_succ]⟩

theorem length_of_mem_rootsA {n : Nat} {c : List Nat} (h : c ∈ rootsA n) : c.length = n := by
  obtain ⟨s, t, _, _, rfl⟩ := (mem_rootsA n c).mp h
  simp [iv]

theorem nodup_map_cons (x : Nat) {l : List (List Nat)} (h : l.Nodup) : (l.map (x :: ·)).Nodup :=
  List.Pairwise.map _ (fun _ _ hab e => hab (List.cons.inj e).2) h

theorem nodup_prefixesA : ∀ L, (prefixesA L).Nodup
  | 0 => List.nodup_nil
  | L + 1 => by
      simp only [prefixesA]
      rw [List.nodup_cons]
      refine ⟨?_, nodup_map_cons 1 (nodup_prefixesA L)⟩
      intro hm
      obtain ⟨c', hc', he⟩ := List.mem_map.mp hm
      obtain ⟨t, ht, rfl⟩ := (mem_prefixesA L c').mp hc'
      have := (List.cons.inj he).2
      have h1 := iv_getD_zero L t (by omega)
      rw [this] at h1
      cases L with
      | zero => omega
      | succ L => simp at h1

theorem nodup_rootsA : ∀ n, (rootsA n).Nodup
  | 0 => List.nodup_nil
  | m + 1 => by
      simp only [rootsA]
      rw [List.nodup_append]
      refine ⟨nodup_map_cons 0 (nodup_rootsA m), nodup_prefixesA _, ?_⟩
      intro _ ha b hb hab
      obtain ⟨c', _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨t, _, rfl⟩ := (mem_prefixesA _ b).mp hb
      have h1 := iv_getD_zero (m + 1) t (by omega)
      rw [← hab] at h1
      simp at h1

theorem iv_reverse (n s t : Nat) (hst : s ≤ t) (ht : t < n) : (iv n s t).reverse = iv n (n - 1 - t) (n - 1 - s) := by
  rw [iv, wv_reverse, iv]
  apply wv_congr; intro k hk
  have : (s ≤ n - 1 - k ∧ n - 1 - k ≤ t) ↔ (n - 1 - t ≤ k ∧ k ≤ n - 1 - s) := by omega
  simp only [this]

theorem reverse_mem_rootsA {n : Nat} {c : List Nat} (h : c ∈ rootsA n) : c.reverse ∈ rootsA n := by
  obtain ⟨s, t, hst, ht, rfl⟩ := (mem_rootsA n c).mp h
  rw [iv_reverse n s t hst ht]
  exact (mem_rootsA n _).mpr ⟨n - 1 - t, n - 1 - s, by omega, by omega, rfl⟩

theorem rootsA_reverse_perm (n : Nat) : ((rootsA n).map List.reverse).Perm (rootsA n) := by
  have hnd : ((rootsA n).map List.reverse).Nodup :=
    List.Pairwise.map _ (fun a b hab e => hab (List.reverse_inj.mp e)) (nodup_rootsA n)
  rw [List.perm_iff_count]
  intro c
  rw [hnd.count, (nodup_rootsA n).count]
  have : c ∈ (rootsA n).map List.reverse ↔ c ∈ rootsA n := by
    constructor
    · intro h
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h
      exact reverse_mem_rootsA hc'
    · intro h
      exact List.mem_map.mpr ⟨c.reverse, reverse_mem_rootsA h, List.reverse_reverse c⟩
  simp only [this]

/-- The Weyl numerator is invariant under the diagram automorphism. -/
theorem dn_reverse (a : List Nat) : dn a.reverse = dn a := by
  unfold dn
  rw [List.length_reverse]
  have h1 : lprod ((rootsA a.length).map fun c => dot (a.reverse.map (· + 1)) c) =
      lprod (((rootsA a.length).map List.reverse).map fun c => dot (a.map (· + 1)) c) := by
    rw [List.map_map]
    apply lprod_map_congr
    intro c hc
    have hl := length_of_mem_rootsA hc
    simp only [Function.comp_apply, List.map_reverse]
    rw [← dot_reverse _ _ (by simp [hl]), List.reverse_reverse]
  rw [h1, lprod_perm ((rootsA_reverse_perm a.length).map _)]

theorem length_prefixesA : ∀ L, (prefixesA L).length = L
  | 0 => rfl
  | L + 1 => by simp [prefixesA, length_prefixesA L]

theorem length_rootsA : ∀ n, 2 * (rootsA n).length = n * (n + 1)
  | 0 => rfl
  | m + 1 => by
      simp only [rootsA, List.length_append, List.length_map, length_prefixesA]
      have := length_rootsA m
      grind

end N2
