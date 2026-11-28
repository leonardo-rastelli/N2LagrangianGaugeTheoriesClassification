import N2Classification.Catalogue.TrunkFinal

/-!
# The trunk path of a non-Dynkin plateau component (graph level)

On a quiver `A` on `[0, n)` with labels `Y`, let `Comp` be a set of vertices closed under
adjacency on which every vertex is a trunk, descending or end vertex of label `≤ 6`
(`VTypeC … 6`), and let `v` be an end vertex next to a trunk vertex `u`. Then the label-`6`
vertices of `Comp` form a path `z 0 = v, z 1 = u, …, z (L+1)`: the interior vertices are trunk
vertices, `z (L+1)` is an end vertex, and every other vertex of `Comp` has label `< 6` and is
descending (`trk_path`).
-/

namespace N2
namespace Semisimple
namespace Trunk

open Quiver (Reach)
open Quiver.CleanTrunk Quiver.SOUSpTrunk

/-- Pigeonhole for lists of naturals. -/
theorem trk_nodup_le : ∀ {l m : List Nat}, l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, hn, hs => by
    have hn' := List.nodup_cons.mp hn
    have ha := hs a List.mem_cons_self
    have := trk_nodup_le (m := m.erase a) hn'.2 fun x hx => by
      refine (List.mem_erase_of_ne ?_).mpr (hs x (List.mem_cons_of_mem _ hx))
      intro e; exact hn'.1 (e ▸ hx)
    rw [List.length_erase_of_mem ha] at this
    have : 0 < m.length := List.length_pos_of_mem ha
    simp; omega

/-- The least witness. -/
theorem trk_exists_min (P : Nat → Prop) : ∀ n, P n → ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases h : ∃ k < n, P k
    · obtain ⟨k, hk, hP⟩ := h; exact ih k hk hP
    · exact ⟨n, hn, fun k hk hP => h ⟨k, hk, hP⟩⟩

section Path
variable {n : Nat} {A : Nat → Nat → Nat} {Y : Nat → Nat}

open Classical in
/-- The label-`6` neighbour of `b` other than `a`. -/
noncomputable def trk_next (A : Nat → Nat → Nat) (Y : Nat → Nat) (a b : Nat) : Nat :=
  if h : ∃ y, 0 < A b y ∧ Y y = 6 ∧ y ≠ a then h.choose else b

/-- The path `v, u, …` through label-`6` vertices. -/
noncomputable def trk_z (A : Nat → Nat → Nat) (Y : Nat → Nat) (v u : Nat) : Nat → Nat
  | 0 => v
  | 1 => u
  | j + 2 => trk_next A Y (trk_z A Y v u j) (trk_z A Y v u (j + 1))

theorem trk_z_succ (v u j : Nat) :
    trk_z A Y v u (j + 2) = trk_next A Y (trk_z A Y v u j) (trk_z A Y v u (j + 1)) := rfl

/-- The neighbours of a trunk vertex of label `6`. -/
theorem trk_trunk_nbrs {x : Nat} (hT : TrunkV n A Y 6 x) (hsupp : Quiver.Supported n A)
    {a b : Nat} (ha : 0 < A x a) (hb : 0 < A x b) (hab : a ≠ b) :
    ∀ y, 0 < A x y → y = a ∨ y = b := by
  obtain ⟨-, u₁, u₂, h1, h2, h12, -, -, -, -, hN, -⟩ := hT
  have m : ∀ y, 0 < A x y → y = u₁ ∨ y = u₂ := fun y hy => by
    have := hN y (hsupp x y hy).2 hy
    simpa using this
  intro y hy
  rcases m y hy with rfl | rfl <;> rcases m a ha with rfl | rfl <;> rcases m b hb with rfl | rfl <;>
    simp_all

theorem trk_end_uniq (hsupp : Quiver.Supported n A) {x : Nat} (hE : EndV n A Y 6 x) {a b : Nat} (ha : 0 < A x a) (hya : Y a = 6)
    (hb : 0 < A x b) (hyb : Y b = 6) : a = b := by
  obtain ⟨-, w, -, -, -, hw⟩ := hE
  have e1 : a = w := Classical.byContradiction fun h => by
    have := hw a (hsupp x a ha).2 ha h; omega
  have e2 : b = w := Classical.byContradiction fun h => by
    have := hw b (hsupp x b hb).2 hb h; omega
  rw [e1, e2]

open Classical in
/-- The rank of a vertex: `L + 7 − j` on the path vertex `z j`, the label elsewhere. -/
noncomputable def trk_Rk (Y : Nat → Nat) (z : Nat → Nat) (L x : Nat) : Nat :=
  if h : ∃ j, j ≤ L + 1 ∧ z j = x then L + 7 - h.choose else Y x

theorem trk_Rk_z {z : Nat → Nat} {L : Nat}
    (h3 : ∀ i j, i ≤ L + 1 → j ≤ L + 1 → z i = z j → i = j) {j : Nat} (hj : j ≤ L + 1) :
    trk_Rk Y z L (z j) = L + 7 - j := by
  have h : ∃ i, i ≤ L + 1 ∧ z i = z j := ⟨j, hj, rfl⟩
  unfold trk_Rk; rw [dif_pos h]
  rw [h3 _ _ h.choose_spec.1 hj h.choose_spec.2]

theorem trk_Rk_off {z : Nat → Nat} {L x : Nat} (h : ¬ ∃ j, j ≤ L + 1 ∧ z j = x) :
    trk_Rk Y z L x = Y x := by
  unfold trk_Rk; rw [dif_neg h]

variable (hsym : ∀ i j, A i j = A j i) (hsupp : Quiver.Supported n A) (hloop : ∀ i, A i i = 0)
  (Comp : Nat → Prop) (hC : ∀ x y, Comp x → 0 < A x y → Comp y)
  (hV : ∀ x, Comp x → VTypeC n A Y 6 x) (hle : ∀ x, Comp x → Y x ≤ 6)
  {v u : Nat} (hv : Comp v) (hE : EndV n A Y 6 v) (hTu : TrunkV n A Y 6 u) (hvu : 0 < A v u)
include hsym hsupp hloop hC hV hle hv hE hTu hvu

omit hsym hsupp hloop hle hv hE hTu hvu in
/-- A label-`6` vertex of the component that is not a trunk vertex is an end vertex. -/
theorem trk_six {x : Nat} (hx : Comp x) (h6 : Y x = 6) (hle : ∀ x, Comp x → Y x ≤ 6) :
    TrunkV n A Y 6 x ∨ EndV n A Y 6 x := by
  rcases hV x hx with h | ⟨p, hp, hA, hlt, -⟩ | h
  · exact .inl h
  · have := hle p (hC x p hx hA); omega
  · exact .inr h

omit hV hle in
/-- The invariant of the path up to `k`. -/
theorem trk_path_inv : ∀ k, (∀ i, 1 ≤ i → i ≤ k → TrunkV n A Y 6 (trk_z A Y v u i)) →
    (∀ i ≤ k + 1, Comp (trk_z A Y v u i) ∧ Y (trk_z A Y v u i) = 6) ∧
    (∀ i ≤ k, 0 < A (trk_z A Y v u i) (trk_z A Y v u (i + 1))) ∧
    (∀ i j, i ≤ k + 1 → j ≤ k + 1 → trk_z A Y v u i = trk_z A Y v u j → i = j) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hvu' : v ≠ u := fun e => by rw [e, hloop] at hvu; omega
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i j hi hj e => ?_⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · exact ⟨hv, hE.1⟩
      · exact ⟨hC v u hv hvu, hTu.1⟩
    · rw [Nat.le_zero.mp hi]; exact hvu
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · rfl
      · exact absurd e hvu'
      · exact absurd e.symm hvu'
      · rfl
  | succ k ih =>
    intro hT
    obtain ⟨h1, h2, h3⟩ := ih fun i hi hik => hT i hi (by omega)
    -- the new vertex
    have hTk := hT (k + 1) (by omega) (Nat.le_refl _)
    have hadj : 0 < A (trk_z A Y v u (k + 1)) (trk_z A Y v u k) := by
      rw [hsym]; exact h2 k (Nat.le_refl _)
    obtain ⟨-, u₁, u₂, hu₁, hu₂, h12, a1, a2, y1, y2, -⟩ := hTk
    have hex : ∃ y, 0 < A (trk_z A Y v u (k + 1)) y ∧ Y y = 6 ∧ y ≠ trk_z A Y v u k := by
      by_cases e : u₁ = trk_z A Y v u k
      · exact ⟨u₂, a2, y2, fun e' => h12 (e.trans e'.symm)⟩
      · exact ⟨u₁, a1, y1, e⟩
    have hz : trk_z A Y v u (k + 2) = hex.choose := by
      rw [trk_z_succ]; unfold trk_next; rw [dif_pos hex]
    obtain ⟨n1, n2, n3⟩ := hex.choose_spec
    rw [← hz] at n1 n2 n3
    have hCk2 : Comp (trk_z A Y v u (k + 2)) := hC _ _ (h1 (k + 1) (Nat.le_refl _)).1 n1
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i j hi hj e => ?_⟩
    · by_cases h : i ≤ k + 1
      · exact h1 i h
      · rw [show i = k + 2 by omega]; exact ⟨hCk2, n2⟩
    · by_cases h : i ≤ k
      · exact h2 i h
      · rw [show i = k + 1 by omega]; exact n1
    · -- injectivity: the new vertex is new
      have new : ∀ i ≤ k + 1, trk_z A Y v u (k + 2) ≠ trk_z A Y v u i := by
        intro i hi e'
        by_cases hik : i = k + 1
        · subst hik; rw [e', hloop] at n1; omega
        by_cases hik' : i = k
        · subst hik'; exact n3 e'
        -- `z i` is adjacent to `z (k+1)`
        have hadj' : 0 < A (trk_z A Y v u i) (trk_z A Y v u (k + 1)) := by
          rw [← e', hsym]; exact n1
        by_cases hi0 : i = 0
        · subst hi0
          have e1 := trk_end_uniq hsupp hE hadj' (h1 (k + 1) (Nat.le_refl _)).2 hvu hTu.1
          have := h3 (k + 1) 1 (Nat.le_refl _) (by omega) e1
          omega
        · -- `z i` is a trunk vertex with neighbours `z (i-1)`, `z (i+1)`
          obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          have hTi := hT (i' + 1) (by omega) (by omega)
          have b1 : 0 < A (trk_z A Y v u (i' + 1)) (trk_z A Y v u i') := by
            rw [hsym]; exact h2 i' (by omega)
          have b2 : 0 < A (trk_z A Y v u (i' + 1)) (trk_z A Y v u (i' + 2)) := h2 (i' + 1) (by omega)
          have bne : trk_z A Y v u i' ≠ trk_z A Y v u (i' + 2) := fun e'' => by
            have := h3 i' (i' + 2) (by omega) (by omega) e''; omega
          rcases trk_trunk_nbrs hTi hsupp b1 b2 bne _ hadj' with e'' | e''
          · have := h3 (k + 1) i' (Nat.le_refl _) (by omega) e''; omega
          · have := h3 (k + 1) (i' + 2) (Nat.le_refl _) (by omega) e''; omega
      by_cases hi' : i ≤ k + 1 <;> by_cases hj' : j ≤ k + 1
      · exact h3 i j hi' hj' e
      · rw [show j = k + 2 by omega] at e ⊢; exact absurd e.symm (new i hi')
      · rw [show i = k + 2 by omega] at e ⊢; exact absurd e (new j hj')
      · omega

omit hsym hloop hC hle hv hE hTu hvu in
theorem trk_comp_lt {x : Nat} (hx : Comp x) : x < n := by
  rcases hV x hx with ⟨-, u₁, u₂, -, -, -, h, -⟩ | ⟨p, -, h, -⟩ | ⟨-, w, -, h, -⟩ <;>
    exact (hsupp x _ h).1

/-- **The trunk path.** -/
theorem trk_path : ∃ L, 1 ≤ L ∧
    (∀ i ≤ L + 1, Comp (trk_z A Y v u i) ∧ Y (trk_z A Y v u i) = 6) ∧
    (∀ i ≤ L, 0 < A (trk_z A Y v u i) (trk_z A Y v u (i + 1))) ∧
    (∀ i j, i ≤ L + 1 → j ≤ L + 1 → trk_z A Y v u i = trk_z A Y v u j → i = j) ∧
    (∀ i, 1 ≤ i → i ≤ L → TrunkV n A Y 6 (trk_z A Y v u i)) ∧
    EndV n A Y 6 (trk_z A Y v u (L + 1)) := by
  have inv := trk_path_inv hsym hsupp hloop Comp hC hv hE hTu hvu
  -- the trunk vertices stop
  have stop : ¬ (∀ i, 1 ≤ i → i ≤ n + 1 → TrunkV n A Y 6 (trk_z A Y v u i)) := by
    intro hall
    obtain ⟨h1, -, h3⟩ := inv (n + 1) hall
    have hnd : ((List.range (n + 3)).map (trk_z A Y v u)).Nodup := by
      refine List.nodup_iff_pairwise_ne.mpr ?_
      refine List.pairwise_map.mpr ((List.nodup_iff_pairwise_ne.mp List.nodup_range).imp_of_mem ?_)
      intro i j hi hj hne e
      exact hne (h3 i j (by simp at hi; omega) (by simp at hj; omega) e)
    have := trk_nodup_le (m := List.range n) hnd fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (trk_comp_lt hsupp Comp hV (h1 i (by simp at hi; omega)).1)
    simp at this; omega
  obtain ⟨m, hm, hmin⟩ := trk_exists_min
    (fun m => ¬ (∀ i, 1 ≤ i → i ≤ m → TrunkV n A Y 6 (trk_z A Y v u i))) _ stop
  have hm2 : 2 ≤ m := by
    refine Classical.byContradiction fun h => hm fun i hi1 him => ?_
    rw [show i = 1 by omega]; exact hTu
  obtain ⟨L, rfl⟩ : ∃ L, m = L + 1 := ⟨m - 1, by omega⟩
  have hall : ∀ i, 1 ≤ i → i ≤ L → TrunkV n A Y 6 (trk_z A Y v u i) :=
    Classical.byContradiction fun h => hmin L (by omega) h
  obtain ⟨h1, h2, h3⟩ := inv L hall
  refine ⟨L, by omega, h1, h2, h3, hall, ?_⟩
  have hnt : ¬ TrunkV n A Y 6 (trk_z A Y v u (L + 1)) := fun h => hm fun i hi1 hi => by
    by_cases e : i = L + 1
    · rw [e]; exact h
    · exact hall i hi1 (by omega)
  rcases trk_six Comp hC hV (h1 (L + 1) (Nat.le_refl _)).1 (h1 (L + 1) (Nat.le_refl _)).2 hle with h | h
  · exact absurd h hnt
  · exact h

omit hle hV hv hloop hC hTu hvu in
/-- The label-`6` neighbours of the path vertices. -/
theorem trk_path_nbrs {L : Nat}
    (h1 : ∀ i ≤ L + 1, Comp (trk_z A Y v u i) ∧ Y (trk_z A Y v u i) = 6)
    (h2 : ∀ i ≤ L, 0 < A (trk_z A Y v u i) (trk_z A Y v u (i + 1)))
    (h3 : ∀ i j, i ≤ L + 1 → j ≤ L + 1 → trk_z A Y v u i = trk_z A Y v u j → i = j)
    (hT : ∀ i, 1 ≤ i → i ≤ L → TrunkV n A Y 6 (trk_z A Y v u i))
    (hE' : EndV n A Y 6 (trk_z A Y v u (L + 1))) :
    ∀ i ≤ L + 1, ∀ y, 0 < A (trk_z A Y v u i) y → Y y = 6 →
      ∃ j ≤ L + 1, y = trk_z A Y v u j ∧ (j + 1 = i ∨ j = i + 1) := by
  intro i hi y hy hy6
  by_cases i0 : i = 0
  · subst i0
    have h20 := h2 0 (by omega)
    exact ⟨1, by omega, trk_end_uniq hsupp hE hy hy6 h20 (h1 1 (by omega)).2, .inr rfl⟩
  by_cases iL : i = L + 1
  · subst iL
    have hb : 0 < A (trk_z A Y v u (L + 1)) (trk_z A Y v u L) := by rw [hsym]; exact h2 L (Nat.le_refl _)
    exact ⟨L, by omega, trk_end_uniq hsupp hE' hy hy6 hb (h1 L (by omega)).2, .inl rfl⟩
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have b1 : 0 < A (trk_z A Y v u (i' + 1)) (trk_z A Y v u i') := by rw [hsym]; exact h2 i' (by omega)
  have b2 := h2 (i' + 1) (by omega)
  have bne : trk_z A Y v u i' ≠ trk_z A Y v u (i' + 2) := fun e => by
    have := h3 _ _ (by omega) (by omega) e; omega
  rcases trk_trunk_nbrs (hT (i' + 1) (by omega) (by omega)) hsupp b1 b2 bne y hy with rfl | rfl
  · exact ⟨i', by omega, rfl, .inl rfl⟩
  · exact ⟨i' + 2, by omega, rfl, .inr rfl⟩

/-- Vertices hanging from the path through descending vertices. -/
inductive TrkAnc (n : Nat) (A : Nat → Nat → Nat) (Y : Nat → Nat) (P : Nat → Prop) : Nat → Prop
  | base {y : Nat} : P y → TrkAnc n A Y P y
  | desc {y p : Nat} : Y y < 6 → DescV n A Y y → 0 < A y p → Y y < Y p → TrkAnc n A Y P p →
      TrkAnc n A Y P y

omit hloop hv hE hTu hvu in
/-- **Everything reachable from the path hangs from it.** Every vertex reachable from `v` is on
the path, or has label `< 6` and is descending. -/
theorem trk_hang {L : Nat}
    (hnb : ∀ i ≤ L + 1, ∀ y, 0 < A (trk_z A Y v u i) y → Y y = 6 →
      ∃ j ≤ L + 1, y = trk_z A Y v u j ∧ (j + 1 = i ∨ j = i + 1))
    (h1 : ∀ i ≤ L + 1, Comp (trk_z A Y v u i) ∧ Y (trk_z A Y v u i) = 6) :
    ∀ y, Reach A v y → (∃ j ≤ L + 1, y = trk_z A Y v u j) ∨ (Y y < 6 ∧ DescV n A Y y) := by
  let P : Nat → Prop := fun y => ∃ j ≤ L + 1, y = trk_z A Y v u j
  have hcomp : ∀ y, TrkAnc n A Y P y → Comp y := by
    intro y hy
    induction hy with
    | base h => obtain ⟨j, hj, rfl⟩ := h; exact (h1 j hj).1
    | @desc y p _ _ hA _ _ ih => exact hC p y ih (by rw [hsym]; exact hA)
  have step : ∀ y y', TrkAnc n A Y P y → 0 < A y y' → TrkAnc n A Y P y' := by
    intro y y' hy hA
    have hy0 := hy
    have hCy' : Comp y' := hC y y' (hcomp y hy) hA
    have dsc : Y y' < 6 → DescV n A Y y' := fun hlt => by
      rcases hV y' hCy' with h | h | h
      · exact absurd h.1 (by omega)
      · exact h
      · exact absurd h.1 (by omega)
    cases hy with
    | base h =>
      obtain ⟨i, hi, rfl⟩ := h
      by_cases h6 : Y y' = 6
      · obtain ⟨j, hj, rfl, -⟩ := hnb i hi y' hA h6
        exact .base ⟨j, hj, rfl⟩
      · have hlt : Y y' < 6 := by have := hle y' hCy'; omega
        exact .desc hlt (dsc hlt) (by rw [hsym]; exact hA) (by rw [(h1 i hi).2]; exact hlt) hy0
    | @desc _ p hlt hD hAp hlp hp =>
      by_cases e : y' = p
      · subst e; exact hp
      · obtain ⟨p0, -, hA0, hl0, hoth⟩ := hD
        have ep : p = p0 := Classical.byContradiction fun h => by
          have := hoth p (hsupp _ _ hAp).2 hAp h; omega
        subst ep
        have hy'lt : Y y' < Y y := hoth y' (hsupp _ _ hA).2 hA e
        exact .desc (by omega) (dsc (by omega)) (by rw [hsym]; exact hA) hy'lt hy0
  intro y hr
  have : TrkAnc n A Y P y := by
    induction hr with
    | refl => exact .base ⟨0, by omega, rfl⟩
    | step _ hA ih => exact step _ _ ih hA
  cases this with
  | base h => exact .inl h
  | desc hlt hD _ _ _ => exact .inr ⟨hlt, hD⟩

omit hle hV hv hloop hC hTu hvu hE in
/-- **The rank decreases away from `v`**: adjacent vertices have different ranks; every vertex
but `v` has exactly one neighbour of larger rank; the rank is at most `L + 7 = rk v`, and it
is `≤ 6` exactly off the path and at its far end. -/
theorem trk_Rk_props {L : Nat}
    (h3 : ∀ i j, i ≤ L + 1 → j ≤ L + 1 → trk_z A Y v u i = trk_z A Y v u j → i = j)
    (h1 : ∀ i ≤ L + 1, Y (trk_z A Y v u i) = 6)
    (hnb : ∀ i ≤ L + 1, ∀ y, 0 < A (trk_z A Y v u i) y → Y y = 6 →
      ∃ j ≤ L + 1, y = trk_z A Y v u j ∧ (j + 1 = i ∨ j = i + 1))
    (h2 : ∀ i ≤ L, 0 < A (trk_z A Y v u i) (trk_z A Y v u (i + 1)))
    (hang : ∀ y, Reach A v y → (∃ j ≤ L + 1, y = trk_z A Y v u j) ∨ (Y y < 6 ∧ DescV n A Y y)) :
    (∀ a b, Reach A v a → 0 < A a b → (trk_Rk Y (trk_z A Y v u) L) a ≠ (trk_Rk Y (trk_z A Y v u) L) b) ∧
    (∀ x, Reach A v x → x ≠ v → ∃ p, 0 < A x p ∧ (trk_Rk Y (trk_z A Y v u) L) x < (trk_Rk Y (trk_z A Y v u) L) p ∧
      ∀ y, 0 < A x y → (trk_Rk Y (trk_z A Y v u) L) x < (trk_Rk Y (trk_z A Y v u) L) y → y = p) ∧
    (∀ x, Reach A v x → (trk_Rk Y (trk_z A Y v u) L) x ≤ L + 7) ∧ (trk_Rk Y (trk_z A Y v u) L) v = L + 7 ∧
    (∀ x, Reach A v x → (trk_Rk Y (trk_z A Y v u) L) x ≤ 6 → (¬ ∃ j, j ≤ L + 1 ∧ trk_z A Y v u j = x) ∨
      x = trk_z A Y v u (L + 1)) := by
  have hz := fun {j} (hj : j ≤ L + 1) => trk_Rk_z (Y := Y) h3 hj
  -- the vertices reachable from `v`, by type
  have off : ∀ y, Reach A v y → (¬ ∃ j, j ≤ L + 1 ∧ trk_z A Y v u j = y) →
      Y y < 6 ∧ DescV n A Y y ∧ (trk_Rk Y (trk_z A Y v u) L) y = Y y := by
    intro y hy hn
    rcases hang y hy with ⟨j, hj, rfl⟩ | h
    · exact absurd ⟨j, hj, rfl⟩ hn
    · exact ⟨h.1, h.2, trk_Rk_off hn⟩
  have rv : Reach A v (trk_z A Y v u 0) := .refl _
  refine ⟨fun a b ha hab => ?_, fun x hx hxv => ?_, fun x hx => ?_, ?_, fun x hx hx6 => ?_⟩
  · have hb : Reach A v b := .step ha hab
    by_cases pa : ∃ j, j ≤ L + 1 ∧ trk_z A Y v u j = a
    · obtain ⟨i, hi, rfl⟩ := pa
      by_cases pb : ∃ j, j ≤ L + 1 ∧ trk_z A Y v u j = b
      · obtain ⟨j, hj, rfl⟩ := pb
        obtain ⟨j', hj', e, hjj⟩ := hnb i hi _ hab (h1 j hj)
        have := h3 _ _ hj hj' e
        subst this
        rw [hz hi, hz hj]; omega
      · obtain ⟨hl, -, hr⟩ := off b hb pb
        rw [hz hi, hr]; omega
    · obtain ⟨hl, hD, hr⟩ := off a ha pa
      by_cases pb : ∃ j, j ≤ L + 1 ∧ trk_z A Y v u j = b
      · obtain ⟨j, hj, rfl⟩ := pb
        rw [hz hj, hr]; omega
      · obtain ⟨hl', -, hr'⟩ := off b hb pb
        rw [hr, hr']
        obtain ⟨p, -, hAp, hlp, hoth⟩ := hD
        by_cases e : b = p
        · subst e; omega
        · have := hoth b (hsupp _ _ hab).2 hab e; omega
  · by_cases px : ∃ j, j ≤ L + 1 ∧ trk_z A Y v u j = x
    · obtain ⟨i, hi, rfl⟩ := px
      have hi0 : i ≠ 0 := fun h => hxv (by rw [h]; rfl)
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      refine ⟨trk_z A Y v u i', by rw [hsym]; exact h2 i' (by omega), ?_, fun y hy hlt => ?_⟩
      · rw [hz hi, hz (by omega)]; omega
      · have hry : Reach A v y := .step hx hy
        by_cases py : ∃ j, j ≤ L + 1 ∧ trk_z A Y v u j = y
        · obtain ⟨j, hj, rfl⟩ := py
          obtain ⟨j', hj', e, hjj⟩ := hnb _ hi _ hy (h1 j hj)
          have := h3 _ _ hj hj' e
          subst this
          rw [hz hi, hz hj] at hlt
          rcases hjj with h | h
          · rw [show j = i' by omega]
          · omega
        · obtain ⟨hl, -, hr⟩ := off y hry py
          rw [hz hi, hr] at hlt; omega
    · obtain ⟨hl, ⟨p, -, hAp, hlp, hoth⟩, hr⟩ := off x hx px
      have rk_gt : ∀ y, 0 < A x y → Y x < Y y → (trk_Rk Y (trk_z A Y v u) L) x < (trk_Rk Y (trk_z A Y v u) L) y := by
        intro y hy hyl
        by_cases py : ∃ j, j ≤ L + 1 ∧ trk_z A Y v u j = y
        · obtain ⟨j, hj, rfl⟩ := py; rw [hz hj, hr]; omega
        · rw [(off y (.step hx hy) py).2.2, hr]; exact hyl
      refine ⟨p, hAp, rk_gt p hAp hlp, fun y hy hlt => ?_⟩
      refine Classical.byContradiction fun e => ?_
      have hyl := hoth y (hsupp _ _ hy).2 hy e
      have hry : Reach A v y := .step hx hy
      by_cases py : ∃ j, j ≤ L + 1 ∧ trk_z A Y v u j = y
      · obtain ⟨j, hj, rfl⟩ := py; rw [h1 j hj] at hyl; omega
      · change (trk_Rk Y (trk_z A Y v u) L) _ < (trk_Rk Y (trk_z A Y v u) L) _ at hlt
        rw [(off y hry py).2.2, hr] at hlt; omega
  · by_cases px : ∃ j, j ≤ L + 1 ∧ trk_z A Y v u j = x
    · obtain ⟨i, hi, rfl⟩ := px; rw [hz hi]; omega
    · have := off x hx px; rw [this.2.2]; omega
  · have := hz (j := 0) (by omega); exact this
  · by_cases px : ∃ j, j ≤ L + 1 ∧ trk_z A Y v u j = x
    · obtain ⟨i, hi, rfl⟩ := px
      rw [hz hi] at hx6
      exact .inr (by rw [show i = L + 1 by omega])
    · exact .inl px

end Path

end Trunk
end Semisimple
end N2
