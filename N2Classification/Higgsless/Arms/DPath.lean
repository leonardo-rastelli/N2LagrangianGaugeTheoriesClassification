import N2Classification.Higgsless.Arms.SegDt

/-!
# Tree contexts on `D_k = tri 1 1 r` (`armD_`)

`tri 1 1 r` (`r ≥ 1`): centre `0`, leaves `1, 2`, long arm `3, …, r + 2`; pattern edge `e` joins
`dLo e` (`0` for `e ≤ 2`, else `e`) and `e + 1`.  The arm positions `i = 0, …, r` are the pattern
vertices `dV i` (`dV 0 = 0`, the centre, `dV i = i + 2`), joined by the pattern edges `i + 2`.

* `armD_node0`, `armD_nodeL`, `armD_nodeI`, `armD_nodeN`: the node equations;
* `armD_seg`: the long arm from the centre as a segment (`ArmSeg`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

theorem armD_len {r : Nat} (hr : 1 ≤ r) : (tri 1 1 r).edges.length = r + 2 := by
  have hr0 : r ≠ 0 := by omega
  simp [tri, triEdges, chainEdges, hr0]; omega

theorem armD_m (r : Nat) : (tri 1 1 r).m = r + 3 := by
  show 1 + 1 + 1 + r = r + 3; omega

/-- The smaller end of pattern edge `e`. -/
def dLo (e : Nat) : Nat := if e ≤ 2 then 0 else e

theorem armD_pE {r e : Nat} (hr : 1 ≤ r) (he : e < r + 2) :
    pE (tri 1 1 r) e = (dLo e, e + 1) := by
  have hr0 : r ≠ 0 := by omega
  unfold pE tri triEdges dLo
  simp only [if_neg hr0, Nat.one_ne_zero, if_false]
  rcases e with _ | _ | _ | e
  · rfl
  · rfl
  · rfl
  · rw [if_neg (by omega)]
    show (chainEdges 3 r).getD e (0, 0) = _
    unfold chainEdges
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some]
    rw [Nat.add_comm 3 e]

theorem armD_sum3 (f : Nat → Nat) (a b c : Nat) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ n, (∀ e < n, e ≠ a → e ≠ b → e ≠ c → f e = 0) →
    ((List.range n).map f).sum =
      (if a < n then f a else 0) + (if b < n then f b else 0) + (if c < n then f c else 0)
  | 0, _ => by simp
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.sum_append,
      armD_sum3 f a b c hab hac hbc n (fun e he => h e (by omega))]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases h1 : n = a
    · subst h1; (repeat' split) <;> omega
    · by_cases h2 : n = b
      · subst h2; (repeat' split) <;> omega
      · by_cases h3 : n = c
        · subst h3; (repeat' split) <;> omega
        · have := h n (by omega) h1 h2 h3
          (repeat' split) <;> omega

/-- The pattern vertex of arm position `i` (`0`: the centre). -/
def dV (i : Nat) : Nat := if i = 0 then 0 else i + 2

theorem dV_zero : dV 0 = 0 := rfl
theorem dV_pos {i : Nat} (h : 0 < i) : dV i = i + 2 := by unfold dV; rw [if_neg (by omega)]

theorem armD_first {P : Nat → Prop} : ∀ n, P n → ∃ m, m ≤ n ∧ P m ∧ ∀ j < m, ¬ P j
  | 0, h => ⟨0, Nat.le_refl _, h, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, h => by
    by_cases h' : ∃ j, j ≤ n ∧ P j
    · obtain ⟨j, hj, hPj⟩ := h'
      obtain ⟨m, hm, hPm, hmin⟩ := armD_first j hPj
      exact ⟨m, by omega, hPm, hmin⟩
    · exact ⟨n + 1, Nat.le_refl _, h, fun j hj hPj => h' ⟨j, by omega, hPj⟩⟩

theorem dLo_dV (i : Nat) : dLo (i + 2) = dV i := by
  unfold dLo dV; (repeat' split) <;> omega

namespace TreeCtx
variable {s : Skeleton} {r : Nat} (C : TreeCtx s (tri 1 1 r))

theorem armD_endsE (hr : 1 ≤ r) {e : Nat} (he : e < r + 2) : C.Ends e (dLo e) (e + 1) :=
  Or.inl ⟨by rw [armD_pE hr he], by rw [armD_pE hr he]⟩

/-- The edges at the centre. -/
theorem armD_ends0 (hr : 1 ≤ r) {e : Nat} (he : e < 3) : C.Ends e 0 (e + 1) := by
  have := C.armD_endsE hr (e := e) (by omega)
  unfold dLo at this; rwa [if_pos (by omega)] at this

/-- The leaf edges, read from the centre. -/
theorem armD_endsL (hr : 1 ≤ r) {l : Nat} (hl : l = 1 ∨ l = 2) : C.Ends (l - 1) 0 l := by
  have := C.armD_endsE hr (e := l - 1) (by omega)
  rcases hl with rfl | rfl <;> exact this

/-- The arm edges, read outwards. -/
theorem armD_ends (hr : 1 ≤ r) {i : Nat} (hi : i < r) : C.Ends (i + 2) (dV i) (dV (i + 1)) := by
  have := C.armD_endsE hr (e := i + 2) (by omega)
  rw [dV_pos (by omega : 0 < i + 1)]
  rcases i with _ | i
  · exact this
  · rw [dV_pos (by omega)]
    unfold dLo at this; rw [if_neg (by omega)] at this
    exact this

/-- The load at a pattern vertex as a sum of edge costs. -/
theorem armD_load (hr : 1 ≤ r) (a : Nat) :
    faLoad C a = ((List.range (r + 2)).map fun e =>
      if dLo e = a ∨ e + 1 = a then C.Cn e a else 0).sum := by
  unfold faLoad
  rw [armD_len hr]
  congr 1
  apply List.map_congr_left
  intro e he
  have he' := List.mem_range.mp he
  have hlen : e < (tri 1 1 r).edges.length := by rw [armD_len hr]; exact he'
  have hE := C.armD_endsE hr he'
  rw [armD_pE hr he']
  dsimp only
  by_cases h1 : dLo e = a
  · rw [if_pos h1, if_pos (Or.inl h1)]
    subst h1
    exact (C.aff_cn hlen hE).symm
  · rw [if_neg h1]
    by_cases h2 : e + 1 = a
    · rw [if_pos h2, if_pos (Or.inr h2)]
      subst h2
      exact (C.aff_cn hlen (C.gen_ends_symm hE)).symm
    · rw [if_neg h2, if_neg (by rintro (h | h) <;> contradiction)]

variable (hb : budgetOK s = true)
  (hsurj : ∀ j < s.edges.length, ∃ e < (tri 1 1 r).edges.length, C.ks e = j)
include hb hsurj

/-- **Node equation at the centre.** -/
theorem armD_node0 (hr : 1 ≤ r) :
    C.gres 0 + C.Cn 0 0 + C.Cn 1 0 + C.Cn 2 0 = budget (C.K 0) := by
  have eq := fa_nodeEq C hb hsurj (a := 0) (by rw [armD_m]; omega)
  have key := armD_sum3 (fun e => if dLo e = 0 ∨ e + 1 = 0 then C.Cn e 0 else 0) 0 1 2
    (by decide) (by decide) (by decide) (r + 2) (fun e _ h0 h1 h2 => by
      try dsimp only
      rw [if_neg]; unfold dLo; rintro (h | h)
      · split at h <;> omega
      · omega)
  have e0 : dLo 0 = 0 := rfl
  have e1 : dLo 1 = 0 := rfl
  have e2 : dLo 2 = 0 := rfl
  simp only [e0, e1, e2, true_or, if_true, show 0 < r + 2 from by omega,
    show 1 < r + 2 from by omega, show 2 < r + 2 from by omega] at key
  rw [C.armD_load hr, key] at eq
  unfold gres; omega

/-- **Node equation at `a ≥ 1`**: the inner edge `a − 1`, and the outer edge `a` on the arm. -/
theorem armD_nodeA (hr : 1 ≤ r) {a : Nat} (h1 : 1 ≤ a) (ha : a < r + 3) :
    C.gres a + C.Cn (a - 1) a + (if 3 ≤ a ∧ a < r + 2 then C.Cn a a else 0) = budget (C.K a) := by
  have eq := fa_nodeEq C hb hsurj (a := a) (by rw [armD_m]; exact ha)
  have hin : (if dLo (a - 1) = a ∨ a - 1 + 1 = a then C.Cn (a - 1) a else 0) = C.Cn (a - 1) a := by
    rw [if_pos (Or.inr (by omega))]
  have hvan : ∀ e, e ≠ a - 1 → (e ≠ a ∨ ¬ (3 ≤ a)) →
      (if dLo e = a ∨ e + 1 = a then C.Cn e a else 0) = 0 := fun e h0 h1' => by
    rw [if_neg]; unfold dLo; rintro (h | h)
    · split at h <;> omega
    · omega
  by_cases h3 : 3 ≤ a ∧ a < r + 2
  · have key := armD_sum3 (fun e => if dLo e = a ∨ e + 1 = a then C.Cn e a else 0) (a - 1) a
      (r + 7) (by omega) (by omega) (by omega) (r + 2) (fun e _ h0 h1 h2 => hvan e h0 (Or.inl h1))
    have hout : (if dLo a = a ∨ a + 1 = a then C.Cn a a else 0) = C.Cn a a := by
      rw [if_pos (Or.inl (by unfold dLo; rw [if_neg (by omega)]))]
    simp only [hin, hout, show a - 1 < r + 2 from by omega, show a < r + 2 from by omega,
      show ¬ (r + 7 < r + 2) from by omega, if_true, if_false] at key
    rw [C.armD_load hr, key] at eq
    rw [if_pos h3]; unfold gres; omega
  · have key := armD_sum3 (fun e => if dLo e = a ∨ e + 1 = a then C.Cn e a else 0) (a - 1)
      (r + 7) (r + 8) (by omega) (by omega) (by omega) (r + 2) (fun e he h0 h1 h2 => by
        by_cases hea : e = a
        · subst hea
          try dsimp only
          rw [if_neg]; unfold dLo; rintro (h | h)
          · split at h <;> omega
          · omega
        · exact hvan e h0 (Or.inl hea))
    simp only [hin, show a - 1 < r + 2 from by omega, show ¬ (r + 7 < r + 2) from by omega,
      show ¬ (r + 8 < r + 2) from by omega, if_true, if_false] at key
    rw [C.armD_load hr, key] at eq
    rw [if_neg h3]; unfold gres; omega

/-- Node equation at a leaf. -/
theorem armD_nodeL (hr : 1 ≤ r) {l : Nat} (hl : l = 1 ∨ l = 2) :
    C.gres l + C.Cn (l - 1) l = budget (C.K l) := by
  have := C.armD_nodeA hb hsurj hr (a := l) (by omega) (by omega)
  rw [if_neg (by omega)] at this; omega

/-- Node equation at an interior arm vertex. -/
theorem armD_nodeI (hr : 1 ≤ r) {i : Nat} (h0 : 0 < i) (hi : i < r) :
    C.gres (dV i) + C.Cn (i + 1) (dV i) + C.Cn (i + 2) (dV i) = budget (C.K (dV i)) := by
  have := C.armD_nodeA hb hsurj hr (a := i + 2) (by omega) (by omega)
  rw [if_pos (by omega), show i + 2 - 1 = i + 1 by omega] at this
  rw [dV_pos h0]; exact this

/-- Node equation at the end of the arm. -/
theorem armD_nodeN (hr : 1 ≤ r) :
    C.gres (dV r) + C.Cn (r + 1) (dV r) = budget (C.K (dV r)) := by
  have := C.armD_nodeA hb hsurj hr (a := r + 2) (by omega) (by omega)
  rw [if_neg (by omega), show r + 2 - 1 = r + 1 by omega] at this
  rw [dV_pos (by omega)]; omega

/-- **The long arm from the centre** as a segment. -/
def armD_seg (hr : 1 ≤ r) : ArmSeg C r where
  av := dV
  ae := fun i => i + 2
  he := fun i hi => by rw [armD_len hr]; omega
  ends := fun i hi => C.armD_ends hr hi
  inj := fun i _ j _ h => by unfold dV at h; (repeat' split at h) <;> omega
  node := fun i h0 hi => by
    have := C.armD_nodeI hb hsurj hr h0 hi
    rw [show i - 1 + 2 = i + 1 by omega]; exact this

end TreeCtx

end N2.HU
