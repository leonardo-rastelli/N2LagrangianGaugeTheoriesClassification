import N2Classification.Quiver.Graph

/-!
# Simple connected graphs without cycles are trees (BFS form)

For a symmetric, loop-free, simple (`A ≤ 1`) graph `A` on `[0, n)`, connected from `r`, into
which no cycle `Ã_{m-1}` (`m ≥ 3`, `Quiver.cycle`) embeds, the breadth-first distance `br2_d`
from `r` makes it a rooted tree:

* **`br2_tree`**: every vertex has at most one neighbour one level up (`br2_GUp`) and no
  neighbour on its own level (`br2_GEq`).

Proof: at the lowest level with a bad vertex, two distinct vertices `y₁ ≠ y₂` of the level
below (or one, twice) are joined through the bad vertex; their ancestor chains, glued at the
first common ancestor (`br2_fork`), form an induced path, and `Graph.cycle_line_embF` embeds a
cycle.
-/

namespace N2
namespace Catalogue
namespace Search

open Quiver Quiver.Graph

/-! ## Walks and distances -/

/-- A walk of length `k` from `r` to `x`. -/
def br2_W (A : Nat → Nat → Nat) (r : Nat) : Nat → Nat → Prop
  | 0, x => x = r
  | k + 1, x => ∃ u, br2_W A r k u ∧ 0 < A u x

theorem br2_W_of_reach {A : Nat → Nat → Nat} {r x : Nat} (h : Reach A r x) :
    ∃ k, br2_W A r k x := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ hA ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, _, hk, hA⟩

theorem br2_min_ex {P : Nat → Prop} : ∀ k, P k → ∃ m, P m ∧ ∀ j < m, ¬ P j := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk
    by_cases h : ∃ j < k, P j
    · obtain ⟨j, hj, hpj⟩ := h; exact ih j hj hpj
    · exact ⟨k, hk, fun j hj hp => h ⟨j, hj, hp⟩⟩

open Classical in
/-- Breadth-first distance from `r`. -/
noncomputable def br2_d (A : Nat → Nat → Nat) (r x : Nat) : Nat :=
  if h : ∃ k, br2_W A r k x then
    Classical.choose (br2_min_ex (P := fun k => br2_W A r k x) _ (Classical.choose_spec h))
  else 0

section Dist
variable {A : Nat → Nat → Nat} {r : Nat}

theorem br2_d_spec {x : Nat} (h : ∃ k, br2_W A r k x) :
    br2_W A r (br2_d A r x) x ∧ ∀ j < br2_d A r x, ¬ br2_W A r j x := by
  unfold br2_d; rw [dif_pos h]
  exact Classical.choose_spec (br2_min_ex (P := fun k => br2_W A r k x) _ (Classical.choose_spec h))

theorem br2_d_le {x k : Nat} (h : br2_W A r k x) : br2_d A r x ≤ k :=
  Nat.le_of_not_lt fun hlt => (br2_d_spec ⟨k, h⟩).2 k hlt h

theorem br2_d_root : br2_d A r r = 0 := Nat.le_zero.mp (br2_d_le (k := 0) rfl)

theorem br2_d_zero {x : Nat} (h : ∃ k, br2_W A r k x) (h0 : br2_d A r x = 0) : x = r := by
  have := (br2_d_spec h).1; rw [h0] at this; exact this

theorem br2_d_adj {u x : Nat} (hu : ∃ k, br2_W A r k u) (hA : 0 < A u x) :
    br2_d A r x ≤ br2_d A r u + 1 :=
  br2_d_le (k := br2_d A r u + 1) ⟨u, (br2_d_spec hu).1, hA⟩

theorem br2_d_up {x : Nat} (h : ∃ k, br2_W A r k x) (hx : x ≠ r) :
    ∃ u, (∃ k, br2_W A r k u) ∧ 0 < A u x ∧ br2_d A r u + 1 = br2_d A r x := by
  obtain ⟨hw, -⟩ := br2_d_spec h
  match e : br2_d A r x, hw with
  | 0, hw => exact absurd hw hx
  | k + 1, ⟨u, hu, hA⟩ =>
    have h1 := br2_d_le hu
    have h2 := br2_d_adj ⟨k, hu⟩ hA
    exact ⟨u, ⟨k, hu⟩, hA, by omega⟩

end Dist

/-! ## The tree -/

section Tree
variable {n : Nat} {A : Nat → Nat → Nat} {r : Nat}

/-- At most one neighbour one level up. -/
def br2_GUp (A : Nat → Nat → Nat) (r x : Nat) : Prop :=
  ∀ y₁ y₂, 0 < A x y₁ → 0 < A x y₂ → br2_d A r y₁ + 1 = br2_d A r x →
    br2_d A r y₂ + 1 = br2_d A r x → y₁ = y₂

/-- No neighbour on the same level. -/
def br2_GEq (A : Nat → Nat → Nat) (r x : Nat) : Prop :=
  ∀ y, 0 < A x y → br2_d A r y ≠ br2_d A r x

/-- The hypotheses: a simple loop-free symmetric graph on `[0, n)`, connected from `r`,
without embedded cycles of length `≥ 3`. -/
structure Br2G (n : Nat) (A : Nat → Nat → Nat) (r : Nat) : Prop where
  symm : ∀ i j, A i j = A j i
  supp : ∀ i j, 0 < A i j → i < n ∧ j < n
  loop : ∀ i, A i i = 0
  le1 : ∀ i j, A i j ≤ 1
  root : r < n
  conn : ∀ x < n, Reach A r x
  cyc : ∀ m f, 3 ≤ m → ¬ EmbF n A (cycle m) f

variable (H : Br2G n A r)
include H

theorem Br2G.walk {x : Nat} (hx : x < n) : ∃ k, br2_W A r k x := br2_W_of_reach (H.conn x hx)

theorem Br2G.adj_le {u x : Nat} (hA : 0 < A u x) :
    br2_d A r x ≤ br2_d A r u + 1 ∧ br2_d A r u ≤ br2_d A r x + 1 :=
  ⟨br2_d_adj (H.walk (H.supp _ _ hA).1) hA,
    br2_d_adj (H.walk (H.supp _ _ hA).2) (by rw [H.symm]; exact hA)⟩

theorem Br2G.eq1 {u x : Nat} (hA : 0 < A u x) : A u x = 1 := by have := H.le1 u x; omega

theorem Br2G.up {x : Nat} (hx : x < n) (hr : x ≠ r) :
    ∃ u, u < n ∧ 0 < A x u ∧ br2_d A r u + 1 = br2_d A r x := by
  obtain ⟨u, -, hA, hd⟩ := br2_d_up (H.walk hx) hr
  exact ⟨u, (H.supp _ _ hA).1, by rw [H.symm]; exact hA, hd⟩

omit H in
open Classical in
/-- The parent (a neighbour one level up). -/
noncomputable def br2_par (n : Nat) (A : Nat → Nat → Nat) (r x : Nat) : Nat :=
  if h : ∃ u, u < n ∧ 0 < A x u ∧ br2_d A r u + 1 = br2_d A r x then Classical.choose h else x

theorem Br2G.par {x : Nat} (hx : x < n) (hr : x ≠ r) :
    br2_par n A r x < n ∧ 0 < A x (br2_par n A r x) ∧
      br2_d A r (br2_par n A r x) + 1 = br2_d A r x := by
  have h := H.up hx hr
  unfold br2_par; rw [dif_pos h]
  exact Classical.choose_spec h

theorem Br2G.d_pos {x : Nat} (hx : x < n) (hr : x ≠ r) : 0 < br2_d A r x := by
  have := (H.par hx hr).2.2; omega

theorem Br2G.d_zero {x : Nat} (hx : x < n) (h0 : br2_d A r x = 0) : x = r :=
  br2_d_zero (H.walk hx) h0

/-- Iterated parent. -/
noncomputable def br2_upk (n : Nat) (A : Nat → Nat → Nat) (r : Nat) : Nat → Nat → Nat
  | 0, y => y
  | k + 1, y => br2_par n A r (br2_upk n A r k y)

theorem Br2G.upk {y : Nat} (hy : y < n) :
    ∀ k, k ≤ br2_d A r y → br2_upk n A r k y < n ∧ br2_d A r (br2_upk n A r k y) = br2_d A r y - k
  | 0, _ => ⟨hy, by simp [br2_upk]⟩
  | k + 1, hk => by
    obtain ⟨h1, h2⟩ := Br2G.upk hy k (by omega)
    have hne : br2_upk n A r k y ≠ r := fun e => by
      rw [e, br2_d_root] at h2; omega
    obtain ⟨p1, -, p3⟩ := H.par h1 hne
    exact ⟨p1, by simp only [br2_upk]; omega⟩

/-- All vertices below level `k` are good. -/
def br2_R (n : Nat) (A : Nat → Nat → Nat) (r k : Nat) : Prop :=
  ∀ z < n, br2_d A r z < k → br2_GUp A r z ∧ br2_GEq A r z

theorem Br2G.par_uniq {x u : Nat} (hx : x < n) (hr : x ≠ r) (hg : br2_GUp A r x)
    (hA : 0 < A x u) (hd : br2_d A r u + 1 = br2_d A r x) : u = br2_par n A r x := by
  obtain ⟨-, p2, p3⟩ := H.par hx hr
  exact hg _ _ hA p2 hd p3

/-- Adjacent vertices of the good region: one is the parent of the other. -/
theorem Br2G.adj_region {k u v : Nat} (hR : br2_R n A r k) (hu : u < n) (hv : v < n)
    (hdu : br2_d A r u < k) (hdv : br2_d A r v < k) (hA : 0 < A u v) :
    (v = br2_par n A r u ∧ br2_d A r v + 1 = br2_d A r u) ∨
      (u = br2_par n A r v ∧ br2_d A r u + 1 = br2_d A r v) := by
  obtain ⟨gu, ge⟩ := hR u hu hdu
  have hne := ge v hA
  have hle := H.adj_le hA
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have hd : br2_d A r v + 1 = br2_d A r u := by omega
    have hur : u ≠ r := fun e => by rw [e, br2_d_root] at hd; omega
    exact .inl ⟨H.par_uniq hu hur gu hA hd, hd⟩
  · have hd : br2_d A r u + 1 = br2_d A r v := by omega
    have hvr : v ≠ r := fun e => by rw [e, br2_d_root] at hd; omega
    exact .inr ⟨H.par_uniq hv hvr (hR v hv hdv).1 (by rw [H.symm]; exact hA) hd, hd⟩

end Tree

/-! ## Gluing two ancestor chains -/

section Fork
variable {n : Nat} {A : Nat → Nat → Nat} {r : Nat} (H : Br2G n A r)
include H

theorem Br2G.fork {k l y₁ y₂ : Nat} (hR : br2_R n A r k) (h₁ : y₁ < n) (h₂ : y₂ < n)
    (hl₁ : br2_d A r y₁ = l) (hl₂ : br2_d A r y₂ = l) (hlk : l < k) :
    ∃ L : Nat, ∃ w : Nat → Nat, w 0 = y₁ ∧ w L = y₂ ∧ (y₁ ≠ y₂ → 1 ≤ L) ∧
      (∀ i ≤ L, w i < n ∧ br2_d A r (w i) ≤ l ∧ (br2_d A r (w i) = l → i = 0 ∨ i = L)) ∧
      (∀ i ≤ L, ∀ j ≤ L, w i = w j → i = j) ∧
      (∀ i ≤ L, ∀ j ≤ L, A (w i) (w j) = if j = i + 1 ∨ i = j + 1 then 1 else 0) := by
  have A1 : ∀ i ≤ l, br2_upk n A r i y₁ < n ∧ br2_d A r (br2_upk n A r i y₁) = l - i :=
    fun i hi => by rw [← hl₁]; exact H.upk h₁ i (by omega)
  have A2 : ∀ i ≤ l, br2_upk n A r i y₂ < n ∧ br2_d A r (br2_upk n A r i y₂) = l - i :=
    fun i hi => by rw [← hl₂]; exact H.upk h₂ i (by omega)
  have El : br2_upk n A r l y₁ = br2_upk n A r l y₂ := by
    have e1 := H.d_zero (A1 l (Nat.le_refl _)).1 (by rw [(A1 l (Nat.le_refl _)).2]; omega)
    have e2 := H.d_zero (A2 l (Nat.le_refl _)).1 (by rw [(A2 l (Nat.le_refl _)).2]; omega)
    rw [e1, e2]
  obtain ⟨t, Et, Emin⟩ := br2_min_ex (P := fun i => br2_upk n A r i y₁ = br2_upk n A r i y₂) l El
  have htl : t ≤ l := Nat.le_of_not_lt fun h => Emin l h El
  -- the path
  let w : Nat → Nat := fun i => if i ≤ t then br2_upk n A r i y₁ else br2_upk n A r (2 * t - i) y₂
  have wL : ∀ i, i ≤ t → w i = br2_upk n A r i y₁ := fun i hi => by simp only [w, if_pos hi]
  have wR : ∀ i, t < i → w i = br2_upk n A r (2 * t - i) y₂ := fun i hi => by
    simp only [w, if_neg (show ¬ i ≤ t by omega)]
  have wR' : ∀ i, t ≤ i → w i = br2_upk n A r (2 * t - i) y₂ := fun i hi => by
    by_cases e : i = t
    · subst e; rw [wL i (Nat.le_refl _), show 2 * i - i = i by omega]; exact Et
    · exact wR i (by omega)
  have lev : ∀ i ≤ 2 * t, w i < n ∧ br2_d A r (w i) = l - (if i ≤ t then i else 2 * t - i) := by
    intro i hi
    by_cases h : i ≤ t
    · rw [wL i h, if_pos h]; exact A1 i (by omega)
    · rw [wR i (by omega), if_neg h]; exact A2 _ (by omega)
  have reg : ∀ i ≤ 2 * t, br2_d A r (w i) < k := fun i hi => by have := (lev i hi).2; omega
  have parL : ∀ i, i < l → br2_par n A r (br2_upk n A r i y₁) = br2_upk n A r (i + 1) y₁ :=
    fun _ _ => rfl
  -- adjacency implies consecutive (one orientation)
  have mixed : ∀ i j, i ≤ t → t < j → j ≤ 2 * t → 0 < A (w i) (w j) → j = i + 1 := by
    intro i j hi hj hj2 hA
    rcases H.adj_region hR (lev i (by omega)).1 (lev j hj2).1 (reg i (by omega)) (reg j hj2) hA
      with ⟨e, hd⟩ | ⟨e, hd⟩
    · rw [(lev i (by omega)).2, (lev j hj2).2, if_pos hi, if_neg (by omega)] at hd
      rw [wL i hi, wR j hj] at e
      exfalso
      have hi' : i + 1 = 2 * t - j := by omega
      have : br2_upk n A r (i + 1) y₁ = br2_upk n A r (i + 1) y₂ := by
        rw [← parL i (by omega), ← e, hi']
      exact Emin (i + 1) (by omega) this
    · rw [(lev i (by omega)).2, (lev j hj2).2, if_pos hi, if_neg (by omega)] at hd
      have hi' : i = 2 * t - j + 1 := by omega
      by_cases hit : i < t
      · exfalso
        rw [wL i hi, wR j hj] at e
        have : br2_upk n A r i y₁ = br2_upk n A r i y₂ := by
          rw [e, hi']; rfl
        exact Emin i hit this
      · omega
  have adj_cons : ∀ i ≤ 2 * t, ∀ j ≤ 2 * t, 0 < A (w i) (w j) → j = i + 1 ∨ i = j + 1 := by
    intro i hi j hj hA
    by_cases h1 : i ≤ t <;> by_cases h2 : j ≤ t
    · rcases H.adj_region hR (lev i hi).1 (lev j hj).1 (reg i hi) (reg j hj) hA with ⟨-, hd⟩ | ⟨-, hd⟩ <;>
        rw [(lev i hi).2, (lev j hj).2, if_pos h1, if_pos h2] at hd <;> omega
    · exact .inl (mixed i j h1 (by omega) hj hA)
    · exact .inr (mixed j i h2 (by omega) hi (by rw [H.symm]; exact hA))
    · rcases H.adj_region hR (lev i hi).1 (lev j hj).1 (reg i hi) (reg j hj) hA with ⟨-, hd⟩ | ⟨-, hd⟩ <;>
        rw [(lev i hi).2, (lev j hj).2, if_neg h1, if_neg h2] at hd <;> omega
  -- consecutive vertices are adjacent
  have cons_adj : ∀ i, i + 1 ≤ 2 * t → 0 < A (w i) (w (i + 1)) := by
    intro i hi
    by_cases h1 : i + 1 ≤ t
    · rw [wL i (by omega), wL (i + 1) h1]
      have hne : br2_upk n A r i y₁ ≠ r := fun e => by
        have := (A1 i (by omega)).2; rw [e, br2_d_root] at this; omega
      exact (H.par (A1 i (by omega)).1 hne).2.1
    · rw [wR' i (by omega), wR (i + 1) (by omega)]
      have hj : 2 * t - i = (2 * t - (i + 1)) + 1 := by omega
      rw [hj, H.symm]
      have hne : br2_upk n A r (2 * t - (i + 1)) y₂ ≠ r := fun e => by
        have := (A2 (2 * t - (i + 1)) (by omega)).2; rw [e, br2_d_root] at this; omega
      exact (H.par (A2 _ (by omega)).1 hne).2.1
  refine ⟨2 * t, w, wL 0 (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_⟩
  · by_cases ht : t = 0
    · subst ht; rw [wL 0 (Nat.le_refl _)]; exact Et
    · rw [wR _ (by omega), Nat.sub_self]; rfl
  · intro hne; refine Nat.le_of_not_lt fun h => hne ?_
    have : t = 0 := by omega
    subst this; exact Et
  · intro i hi
    refine ⟨(lev i hi).1, by rw [(lev i hi).2]; omega, fun e => ?_⟩
    rw [(lev i hi).2] at e
    split at e <;> omega
  · intro i hi j hj e
    have dl := congrArg (br2_d A r) e
    rw [(lev i hi).2, (lev j hj).2] at dl
    by_cases h1 : i ≤ t <;> by_cases h2 : j ≤ t
    · rw [if_pos h1, if_pos h2] at dl; omega
    · rw [if_pos h1, if_neg h2] at dl
      exfalso
      have hij : i = 2 * t - j := by omega
      rw [wL i h1, wR j (by omega), ← hij] at e
      exact Emin i (by omega) e
    · rw [if_neg h1, if_pos h2] at dl
      exfalso
      have hij : j = 2 * t - i := by omega
      rw [wL j h2, wR i (by omega), ← hij] at e
      exact Emin j (by omega) e.symm
    · rw [if_neg h1, if_neg h2] at dl; omega
  · intro i hi j hj
    split
    · rename_i hc
      rcases hc with rfl | rfl
      · exact H.eq1 (cons_adj i hj)
      · rw [H.symm]; exact H.eq1 (cons_adj j hi)
    · rename_i hc
      exact Nat.eq_zero_of_not_pos fun hA => hc (adj_cons i hi j hj hA)

/-- **Goodness, level by level.** -/
theorem Br2G.good : ∀ k, br2_R n A r k
  | 0 => fun _ _ h => absurd h (Nat.not_lt_zero _)
  | k + 1 => by
    have hR := Br2G.good k
    have gup : ∀ x < n, br2_d A r x = k → br2_GUp A r x := by
      intro x hx hdx y₁ y₂ hA₁ hA₂ hd₁ hd₂
      refine Classical.byContradiction fun hne => ?_
      have hy₁ := (H.supp _ _ hA₁).2
      have hy₂ := (H.supp _ _ hA₂).2
      obtain ⟨L, w, w0, wL, hL, hw, hinj, hadj⟩ :=
        H.fork (l := k - 1) hR hy₁ hy₂ (by omega) (by omega) (by omega)
      have hL1 := hL hne
      have emb := cycle_line_embF H.symm w (s := 0) (t := L) (v := x) (by omega) (Nat.le_refl _)
        (fun a ha b hb => hadj a ha b hb) (fun a ha b hb e => hinj a ha b hb e)
        (fun a ha e => by have := (hw a ha).2.1; rw [e] at this; omega) (fun a ha => (hw a ha).1) hx
        (by rw [w0, H.symm]; exact hA₁) (by rw [wL, H.symm]; exact hA₂)
      exact H.cyc _ _ (by omega) emb
    have geq : ∀ x < n, br2_d A r x = k → br2_GEq A r x := by
      intro x hx hdx y hA hdy
      have hy := (H.supp _ _ hA).2
      have hxy : x ≠ y := fun e => by rw [e, H.loop] at hA; omega
      have hk : 1 ≤ k := by
        refine Nat.pos_of_ne_zero fun h0 => hxy ?_
        rw [H.d_zero hx (by omega), H.d_zero hy (by omega)]
      have hxr : x ≠ r := fun e => by rw [e, br2_d_root] at hdx; omega
      have hyr : y ≠ r := fun e => by rw [e, br2_d_root] at hdy; omega
      obtain ⟨px1, px2, px3⟩ := H.par hx hxr
      obtain ⟨py1, py2, py3⟩ := H.par hy hyr
      obtain ⟨L, w, w0, wL, hL, hw, hinj, hadj⟩ :=
        H.fork (l := k - 1) hR px1 py1 (by omega) (by omega) (by omega)
      have gy := gup y hy (by omega)
      let w' : Nat → Nat := fun i => if i ≤ L then w i else y
      have e1 : ∀ i ≤ L, w' i = w i := fun i hi => by simp only [w', if_pos hi]
      have e2 : w' (L + 1) = y := by simp only [w', if_neg (show ¬ L + 1 ≤ L by omega)]
      have wy : ∀ i ≤ L, A (w i) y = if i = L then 1 else 0 := by
        intro i hi
        split
        · rename_i h; subst h; rw [wL, H.symm]; exact H.eq1 py2
        · rename_i h
          refine Nat.eq_zero_of_not_pos fun hA' => ?_
          have := (H.adj_le hA').1
          have hdi := (hw i hi).2.1
          rcases (hw i hi).2.2 (by omega) with h0 | h0
          · subst h0
            rw [w0] at hA'
            have := gy _ _ (by rw [H.symm]; exact hA') py2 (by omega) py3
            have := hinj 0 (Nat.zero_le _) L (Nat.le_refl _) (by rw [w0, wL]; exact this)
            exact h this
          · exact h h0
      have emb := cycle_line_embF H.symm w' (s := 0) (t := L + 1) (v := x) (L := L + 1)
        (by omega) (Nat.le_refl _)
        (by
          intro a ha b hb
          by_cases h1 : a ≤ L <;> by_cases h2 : b ≤ L
          · rw [e1 a h1, e1 b h2]; exact hadj a h1 b h2
          · have hb' : b = L + 1 := by omega
            subst hb'; rw [e1 a h1, e2, wy a h1]
            by_cases h : a = L <;> simp [h] <;> omega
          · have ha' : a = L + 1 := by omega
            subst ha'; rw [e1 b h2, e2, H.symm, wy b h2]
            by_cases h : b = L <;> simp [h] <;> omega
          · have : a = b := by omega
            subst this; rw [H.loop]; simp)
        (by
          intro a ha b hb e
          by_cases h1 : a ≤ L <;> by_cases h2 : b ≤ L
          · rw [e1 a h1, e1 b h2] at e; exact hinj a h1 b h2 e
          · exfalso; rw [e1 a h1, show b = L + 1 by omega, e2] at e
            have := (hw a h1).2.1; rw [e] at this; omega
          · exfalso; rw [e1 b h2, show a = L + 1 by omega, e2] at e
            have := (hw b h2).2.1; rw [← e] at this; omega
          · omega)
        (by
          intro a ha e
          by_cases h1 : a ≤ L
          · rw [e1 a h1] at e; have := (hw a h1).2.1; rw [e] at this; omega
          · rw [show a = L + 1 by omega, e2] at e; exact hxy e.symm)
        (by
          intro a ha
          by_cases h1 : a ≤ L
          · rw [e1 a h1]; exact (hw a h1).1
          · rw [show a = L + 1 by omega, e2]; exact hy)
        hx
        (by rw [e1 0 (Nat.zero_le _), w0, H.symm]; exact px2)
        (by rw [e2, H.symm]; exact hA)
      exact H.cyc _ _ (by omega) emb
    intro z hz hdz
    by_cases h : br2_d A r z < k
    · exact hR z hz h
    · exact ⟨gup z hz (by omega), geq z hz (by omega)⟩

/-- **The BFS tree.** -/
theorem Br2G.tree {x : Nat} (hx : x < n) : br2_GUp A r x ∧ br2_GEq A r x :=
  H.good (br2_d A r x + 1) x hx (Nat.lt_succ_self _)

end Fork

end Search
end Catalogue
end N2
