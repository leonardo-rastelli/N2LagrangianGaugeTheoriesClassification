import N2Classification.Quiver.Pattern
import N2Classification.Families.Prelim

/-!
# Balanced orthosymplectic dimension vectors on finite Dynkin trees (`fin_`)

The arithmetic core of the paper's §3.6 uniqueness ("Which Dynkin diagrams occur").  On a
pattern `P` let `t a` be the type of vertex `a` (`true` = `SO`, `false` = `USp`) and `D a` its
dimension.  Conformality of a bifundamental orthosymplectic quiver with no local matter is

  `∑_{b ∼ a} D b = 2 D a − 4`  (`SO`),   `∑_{b ∼ a} D b = 2 D a + 4`  (`USp`)

(`FinSol.bal`, in `ℕ`), with types alternating along edges.  **`fin_sol`**: if `P` is a finite
`A, D, E` diagram and `D a ≥ 2` (`≥ 3` for `SO`), then either

* `P = D_{2k+2} = tri 1 1 (2k−1)` and `(t, D)` is the dimension vector of (v) at `m = 4k`
  (`fdnT`, `fdnD k`), or
* `P = E₇ = tri 1 2 3` (`e7T`, `e7D`), or `P = E₈ = tri 1 2 4` (`e8T`, `e8D`).

`A_n`, odd `D_n`, `E₆` and the `SO`-centred `D_n` have no solution.  The proof walks along the
long arm from its end (`fin_delta`: the increments alternate between `D₀ ∓ 4` and `D₀`), so it is
uniform in the length of the arm.
-/

namespace N2.HU
open N2.Quiver

/-- `∑_{b ∼ a} D b`, read off the edge list. -/
def finNbr (P : Pattern) (D : Nat → Nat) (a : Nat) : Nat :=
  lsum (P.edges.map fun e => (if e.1 = a then D e.2 else 0) + (if e.2 = a then D e.1 else 0))

/-- A balanced alternating dimension vector. -/
structure FinSol (P : Pattern) (t : Nat → Bool) (D : Nat → Nat) : Prop where
  bal : ∀ a < P.m, finNbr P D a + (if t a then 4 else 0) = 2 * D a + (if t a then 0 else 4)
  alt : ∀ e ∈ P.edges, t e.1 ≠ t e.2
  pos : ∀ a < P.m, 2 ≤ D a
  pos3 : ∀ a < P.m, t a = true → 3 ≤ D a

/-! ## Neighbour sums on chains -/

theorem fin_chain_sum (st a : Nat) (D : Nat → Nat) : ∀ n,
    lsum (((List.range n).map fun i => (st + i, st + i + 1)).map fun e =>
      (if e.1 = a then D e.2 else 0) + (if e.2 = a then D e.1 else 0)) =
    (if st ≤ a ∧ a < st + n then D (a + 1) else 0) + (if st < a ∧ a ≤ st + n then D (a - 1) else 0)
  | 0 => by
    simp only [List.range_zero, List.map_nil, lsum]
    (repeat' split) <;> first | omega | simp_all | (simp_all; omega)
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, lsum_append, fin_chain_sum st a D n]
    simp only [List.map_cons, List.map_nil, lsum]
    rcases (show a = st + n ∨ a = st + n + 1 ∨ (a ≠ st + n ∧ a ≠ st + n + 1) by omega) with
      rfl | rfl | ⟨h1, h2⟩
    · (repeat' split) <;> first | omega | simp_all | (simp_all; omega)
    · simp only [Nat.add_sub_cancel]; (repeat' split) <;> first | omega | simp_all | (simp_all; omega)
    · simp only [show ¬ (st + n = a) from fun h => h1 h.symm,
        show ¬ (st + n + 1 = a) from fun h => h2 h.symm, if_false]
      (repeat' split) <;> first | omega | simp_all | (simp_all; omega)

theorem fin_chainEdges (st ℓ : Nat) :
    chainEdges st ℓ = (List.range (ℓ - 1)).map fun i => (st + i, st + i + 1) := rfl

/-! ## The paths `A_k` -/

theorem fin_nbr_path (k a : Nat) (D : Nat → Nat) :
    finNbr (path k) D a =
      (if a + 1 < k then D (a + 1) else 0) + (if 0 < a ∧ a < k then D (a - 1) else 0) := by
  unfold finNbr path
  simp only
  rw [fin_chainEdges, fin_chain_sum 0 a D (k - 1)]
  congr 1
  · by_cases h : a + 1 < k
    · rw [if_pos ⟨by omega, by omega⟩, if_pos h]
    · rw [if_neg (by omega), if_neg h]
  · by_cases h : 0 < a ∧ a < k
    · rw [if_pos ⟨by omega, by omega⟩, if_pos h]
    · rw [if_neg (by omega), if_neg h]

/-! ## Increments along an arm -/

/-- `4 ε` as an integer (`SO`: `+4`, `USp`: `−4`). -/
def fin_e4 (b : Bool) : Int := if b then 4 else -4

/-- **Increments along an arm** `d 0, d 1, …, d r` (`d 0` the end): from the end equation and
the interior equations, `d (j+1) − d j = d 0 − 4ε₀ [j even]`, and the types alternate. -/
theorem fin_delta (d : Nat → Int) (e : Nat → Bool) (r : Nat)
    (hleaf : 1 ≤ r → d 1 = 2 * d 0 - fin_e4 (e 0))
    (hint : ∀ j, 1 ≤ j → j < r → d (j - 1) + d (j + 1) = 2 * d j - fin_e4 (e j))
    (halt : ∀ j, j < r → e (j + 1) ≠ e j) :
    ∀ j, j < r → d (j + 1) - d j = d 0 - (if j % 2 = 0 then fin_e4 (e 0) else 0) ∧
      e (j + 1) = (if j % 2 = 0 then !e 0 else e 0) := by
  intro j
  induction j with
  | zero =>
    intro h
    refine ⟨by rw [hleaf (by omega)]; simp; omega, ?_⟩
    have := halt 0 h
    simp only [Nat.zero_mod, if_true]
    revert this; cases e 1 <;> cases e 0 <;> simp
  | succ j ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hi := hint (j + 1) (by omega) h
    simp only [Nat.add_sub_cancel] at hi
    have ha := halt (j + 1) h
    refine ⟨?_, ?_⟩
    · rw [h2] at hi
      by_cases hj : j % 2 = 0
      · rw [if_pos hj] at h1 hi
        rw [if_neg (by omega)]
        revert hi h1; cases e 0 <;> simp [fin_e4] <;> omega
      · rw [if_neg hj] at h1 hi
        rw [if_pos (by omega)]
        revert hi h1; cases e 0 <;> simp [fin_e4] <;> omega
    · rw [h2] at ha
      by_cases hj : j % 2 = 0
      · rw [if_pos hj] at ha; rw [if_neg (by omega)]
        revert ha; cases e (j + 1 + 1) <;> cases e 0 <;> simp
      · rw [if_neg hj] at ha; rw [if_pos (by omega)]
        revert ha; cases e (j + 1 + 1) <;> cases e 0 <;> simp

theorem fin_bal_int {P : Pattern} {t : Nat → Bool} {D : Nat → Nat} (h : FinSol P t D) {a : Nat}
    (ha : a < P.m) : (finNbr P D a : Int) = 2 * (D a : Int) - fin_e4 (t a) := by
  have := h.bal a ha
  unfold fin_e4
  revert this; cases t a <;> simp <;> omega

/-! ## No solution on `A_k` -/

theorem fin_path_none {k : Nat} {t : Nat → Bool} {D : Nat → Nat} (hk : 0 < k)
    (h : FinSol (path k) t D) : False := by
  have hm : (path k).m = k := rfl
  have hb : ∀ a < k, (finNbr (path k) D a : Int) = 2 * (D a : Int) - fin_e4 (t a) :=
    fun a ha => fin_bal_int h (by rw [hm]; exact ha)
  have hp := fun a (ha : a < k) => h.pos a (by rw [hm]; exact ha)
  have hp3 := fun a (ha : a < k) => h.pos3 a (by rw [hm]; exact ha)
  by_cases k1 : k = 1
  · subst k1
    have := hb 0 (by omega); rw [fin_nbr_path] at this
    have h0 := hp 0 (by omega); have h3 := hp3 0 (by omega)
    simp at this
    revert this h3; unfold fin_e4; cases t 0 <;> simp <;> omega
  have halt : ∀ j, j < k - 1 → t (j + 1) ≠ t j := by
    intro j hj
    have := h.alt (j, j + 1) (by
      show (j, j + 1) ∈ chainEdges 0 k
      rw [fin_chainEdges]; simp; omega)
    exact fun e => this e.symm
  have key := fin_delta (fun j => (D j : Int)) t (k - 1)
    (fun _ => by
      try dsimp only
      have := hb 0 (by omega); rw [fin_nbr_path] at this
      rw [if_pos (by omega), if_neg (by omega)] at this
      simp at this; omega)
    (fun j h1 h2 => by
      try dsimp only
      have := hb j (by omega); rw [fin_nbr_path] at this
      rw [if_pos (by omega), if_pos (by omega)] at this
      simp only [Int.natCast_add] at this; omega)
    halt
  obtain ⟨d1, e1⟩ := key (k - 2) (by omega)
  rw [show k - 2 + 1 = k - 1 by omega] at d1 e1
  have hend := hb (k - 1) (by omega)
  rw [fin_nbr_path, if_neg (by omega), if_pos (by omega), show k - 1 - 1 = k - 2 by omega] at hend
  have p0 := hp 0 (by omega); have pk := hp (k - 1) (by omega)
  have p30 := hp3 0 (by omega); have p3k := hp3 (k - 1) (by omega)
  simp only [Nat.zero_add] at hend
  rw [e1] at hend p3k
  by_cases hk2 : (k - 2) % 2 = 0
  · rw [if_pos hk2] at d1 hend p3k
    revert d1 hend p3k p30; unfold fin_e4; cases t 0 <;> simp <;> omega
  · rw [if_neg hk2] at d1 hend p3k
    revert d1 hend p3k p30; unfold fin_e4; cases t 0 <;> simp <;> omega


/-! ## `D_{r+3} = tri 1 1 r` -/

theorem fin_nbr_D (r a : Nat) (hr : 1 ≤ r) (D : Nat → Nat) :
    finNbr (tri 1 1 r) D a =
      (if a = 0 then D 1 + D 2 + D 3 else 0) + (if a = 1 ∨ a = 2 ∨ a = 3 then D 0 else 0) +
      ((if 3 ≤ a ∧ a < 3 + (r - 1) then D (a + 1) else 0) +
        (if 3 < a ∧ a ≤ 3 + (r - 1) then D (a - 1) else 0)) := by
  have hr' : r ≠ 0 := by omega
  unfold finNbr tri triEdges
  simp only [show (1 : Nat) ≠ 0 by omega, hr', if_false, List.cons_append, List.nil_append,
    List.map_cons, lsum, fin_chainEdges, Nat.sub_self, List.range_zero, List.map_nil]
  rw [show 1 + 1 + 1 = 3 by rfl, fin_chain_sum 3 a D (r - 1)]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ 4 ≤ a by omega) with rfl | rfl | rfl | rfl | h4
  · simp <;> omega
  · simp
  · simp
  · simp <;> omega
  · have e0 : ¬ 0 = a := by omega
    have e1 : ¬ 1 = a := by omega
    have e2 : ¬ 1 + 1 = a := by omega
    have e3 : ¬ 3 = a := by omega
    have e0' : ¬ a = 0 := by omega
    have e4 : ¬ (a = 1 ∨ a = 2 ∨ a = 3) := by omega
    simp only [e0, e1, e2, e3, e0', e4, if_false]; omega

/-- The dimension vector of (v) at `m = 4k` on `tri 1 1 (2k−1)` (the numbering of `skDn k`). -/
def fdnT (a : Nat) : Bool := if a = 0 then false else if a ≤ 2 then true else decide ((a - 3) % 2 = 0)
def fdnD (k a : Nat) : Nat :=
  if a = 0 then 4 * k else if a ≤ 2 then 2 * k + 2 else
    if (a - 3) % 2 = 0 then 4 * k - 2 * (a - 3) else 4 * k - 2 * (a - 3) - 2

theorem fin_alt_eq {t : Nat → Bool} {u v : Nat} (h : t u ≠ t v) : t v = !t u := by
  revert h; cases t u <;> cases t v <;> simp

theorem fin_D_sol {r : Nat} {t : Nat → Bool} {D : Nat → Nat} (hr : 1 ≤ r)
    (h : FinSol (tri 1 1 r) t D) :
    r % 2 = 1 ∧ ∀ a < r + 3, t a = fdnT a ∧ D a = fdnD ((r + 1) / 2) a := by
  have hm : (tri 1 1 r).m = r + 3 := by simp [tri]; omega
  have hb : ∀ a < r + 3, (finNbr (tri 1 1 r) D a : Int) = 2 * (D a : Int) - fin_e4 (t a) :=
    fun a ha => fin_bal_int h (by rw [hm]; exact ha)
  have hp := fun a (ha : a < r + 3) => h.pos a (by rw [hm]; exact ha)
  have hp3 := fun a (ha : a < r + 3) => h.pos3 a (by rw [hm]; exact ha)
  have hE : ∀ e, e ∈ (tri 1 1 r).edges ↔ e = (0, 1) ∨ e = (0, 2) ∨ e = (0, 3) ∨
      ∃ i, i < r - 1 ∧ e = (3 + i, 3 + i + 1) := by
    intro e
    have hr' : r ≠ 0 := by omega
    simp only [tri, triEdges, show (1 : Nat) ≠ 0 by omega, hr', if_false, List.cons_append,
      List.nil_append, fin_chainEdges, Nat.sub_self, List.range_zero, List.map_nil,
      List.mem_cons, List.mem_map, List.mem_range]
    constructor
    · rintro (h | h | h | ⟨i, hi, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩))
    · rintro (h | h | h | ⟨i, hi, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩))
  -- the arm, from its end `x 0 = r + 2` to the centre `x r = 0`
  let x : Nat → Nat := fun j => if j = r then 0 else 2 + r - j
  have hxr : x r = 0 := by simp [x]
  have hx : ∀ j, j < r → x j = 2 + r - j := fun j hj => by simp [x]; omega
  have nb := fun a (ha : a < r + 3) => by
    have := hb a ha; rw [fin_nbr_D r a hr] at this; exact this
  have halt : ∀ j, j < r → t (x (j + 1)) ≠ t (x j) := by
    intro j hj
    by_cases hj1 : j + 1 = r
    · rw [hj1, hxr, hx j hj]
      have := h.alt (0, 3) ((hE _).mpr (Or.inr (Or.inr (Or.inl rfl))))
      rw [show 2 + r - j = 3 by omega]; exact this
    · rw [hx j hj, hx (j + 1) (by omega)]
      have := h.alt (3 + (r - j - 2), 3 + (r - j - 2) + 1)
        ((hE _).mpr (Or.inr (Or.inr (Or.inr ⟨r - j - 2, by omega, rfl⟩))))
      rw [show 3 + (r - j - 2) = 2 + r - (j + 1) by omega,
        show 2 + r - (j + 1) + 1 = 2 + r - j by omega] at this
      exact this
  have key := fin_delta (fun j => (D (x j) : Int)) (fun j => t (x j)) r
    (fun _ => by
      try dsimp only
      rw [hx 0 (by omega)]
      have := nb (2 + r - 0) (by omega)
      by_cases hr1 : r = 1
      · subst hr1
        rw [hxr]
        simp at this; omega
      · rw [hx 1 (by omega)]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)] at this
        rw [show 2 + r - 1 = 2 + r - 0 - 1 by omega]; omega)
    (fun j h1 h2 => by
      try dsimp only
      rw [hx j h2, hx (j - 1) (by omega)]
      have := nb (2 + r - j) (by omega)
      by_cases hj : j + 1 = r
      · rw [hj, hxr]
        rw [show 2 + r - j = 3 by omega] at this ⊢
        rw [show 2 + r - (j - 1) = 3 + 1 by omega]
        rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega)] at this
        simp only [Int.natCast_add] at this; omega
      · rw [hx (j + 1) (by omega)]
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)] at this
        rw [show 2 + r - (j - 1) = 2 + r - j + 1 by omega,
          show 2 + r - (j + 1) = 2 + r - j - 1 by omega]
        simp only [Int.natCast_add] at this; omega)
    halt
  -- the centre and the two leaves
  obtain ⟨d1, e1⟩ := key (r - 1) (by omega)
  simp only [show r - 1 + 1 = r by omega, hxr] at d1 e1
  have x3 : x (r - 1) = 3 := by rw [hx (r - 1) (by omega)]; omega
  rw [x3] at d1
  have n0 := nb 0 (by omega); have n1 := nb 1 (by omega); have n2 := nb 2 (by omega)
  simp at n0 n1 n2
  have a1 := fin_alt_eq (h.alt (0, 1) ((hE _).mpr (Or.inl rfl)))
  have a2 := fin_alt_eq (h.alt (0, 2) ((hE _).mpr (Or.inr (Or.inl rfl))))
  dsimp only at a1 a2
  rw [a1] at n1; rw [a2] at n2
  have hx0 := hx 0 (by omega); simp only [Nat.sub_zero] at hx0
  rw [hx0] at d1 e1
  have p0 := hp 0 (by omega); have pe := hp (2 + r) (by omega)
  have p3e := hp3 (2 + r) (by omega)
  -- `D 3 = D 0`, hence the end is `SO(4)` and `r` is odd
  have hodd : (r - 1) % 2 = 0 ∧ t (2 + r) = true ∧ D (2 + r) = 4 := by
    by_cases hq : (r - 1) % 2 = 0
    · rw [if_pos hq] at d1 e1
      rw [e1] at n0 n1 n2
      revert d1 n0 n1 n2 p3e; unfold fin_e4; cases t (2 + r) <;> simp <;> omega
    · rw [if_neg hq] at d1 e1
      rw [e1] at n0 n1 n2
      revert d1 n0 n1 n2 p3e; unfold fin_e4; cases t (2 + r) <;> simp <;> omega
  obtain ⟨hq, te, de⟩ := hodd
  rw [if_pos hq, te] at e1
  simp only [Bool.not_true] at e1
  -- the arm, explicitly
  have arm : ∀ j, j ≤ r → D (x j) = 4 + 4 * (j / 2) ∧ t (x j) = decide (j % 2 = 0) := by
    intro j
    induction j with
    | zero => intro _; rw [hx0]; exact ⟨de, te⟩
    | succ j ih =>
      intro hj
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨k1, k2⟩ := key j (by omega)
      try dsimp only at k1 k2
      simp only [hx0, te, de] at k1 k2
      constructor
      · by_cases hj2 : j % 2 = 0
        · rw [if_pos hj2] at k1; simp [fin_e4] at k1; omega
        · rw [if_neg hj2] at k1; simp at k1; omega
      · rw [k2]; by_cases hj2 : j % 2 = 0
        · rw [if_pos hj2]; simp; omega
        · rw [if_neg hj2]; simp; omega
  refine ⟨by omega, fun a ha => ?_⟩
  obtain ⟨c1, c2⟩ := arm r (Nat.le_refl _)
  rw [hxr] at c1 c2
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | rfl | h3
  · unfold fdnT fdnD; simp only [if_true]
    refine ⟨by rw [c2]; simp; omega, by omega⟩
  · unfold fdnT fdnD; simp only [show (1 : Nat) ≠ 0 by omega, if_false, show 1 ≤ 2 by omega, if_true]
    rw [e1] at a1 n1
    refine ⟨by rw [a1]; rfl, ?_⟩
    simp [fin_e4] at n1; omega
  · unfold fdnT fdnD; simp only [show (2 : Nat) ≠ 0 by omega, if_false, show 2 ≤ 2 by omega, if_true]
    rw [e1] at a2 n2
    refine ⟨by rw [a2]; rfl, ?_⟩
    simp [fin_e4] at n2; omega
  · obtain ⟨c3, c4⟩ := arm (2 + r - a) (by omega)
    rw [hx (2 + r - a) (by omega), show 2 + r - (2 + r - a) = a by omega] at c3 c4
    unfold fdnT fdnD
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), c4]
    by_cases hu : (a - 3) % 2 = 0
    · rw [if_pos hu]; exact ⟨by simp; omega, by omega⟩
    · rw [if_neg hu]; exact ⟨by simp; omega, by omega⟩


/-! ## `E₆, E₇, E₈` -/

theorem fin_E6_none {t : Nat → Bool} {D : Nat → Nat} (h : FinSol (tri 1 2 2) t D) :
    False := by
  have hm : (tri 1 2 2).m = 6 := rfl
  have b0 := fin_bal_int h (a := 0) (by rw [hm]; omega)
  have p0 := h.pos 0 (by rw [hm]; omega)
  have q0 := h.pos3 0 (by rw [hm]; omega)
  have b1 := fin_bal_int h (a := 1) (by rw [hm]; omega)
  have p1 := h.pos 1 (by rw [hm]; omega)
  have q1 := h.pos3 1 (by rw [hm]; omega)
  have b2 := fin_bal_int h (a := 2) (by rw [hm]; omega)
  have p2 := h.pos 2 (by rw [hm]; omega)
  have q2 := h.pos3 2 (by rw [hm]; omega)
  have b3 := fin_bal_int h (a := 3) (by rw [hm]; omega)
  have p3 := h.pos 3 (by rw [hm]; omega)
  have q3 := h.pos3 3 (by rw [hm]; omega)
  have b4 := fin_bal_int h (a := 4) (by rw [hm]; omega)
  have p4 := h.pos 4 (by rw [hm]; omega)
  have q4 := h.pos3 4 (by rw [hm]; omega)
  have b5 := fin_bal_int h (a := 5) (by rw [hm]; omega)
  have p5 := h.pos 5 (by rw [hm]; omega)
  have q5 := h.pos3 5 (by rw [hm]; omega)
  simp [finNbr, tri, triEdges, chainEdges, lsum, List.range_succ] at b0 b1 b2 b3 b4 b5
  have a1 := fin_alt_eq (h.alt (0, 1) (by decide))
  have a2 := fin_alt_eq (h.alt (0, 2) (by decide))
  have a3 := fin_alt_eq (h.alt (2, 3) (by decide))
  have a4 := fin_alt_eq (h.alt (0, 4) (by decide))
  have a5 := fin_alt_eq (h.alt (4, 5) (by decide))
  dsimp only at a1 a2 a3 a4 a5
  rw [a1] at b1 q1
  rw [a2] at b2 q2
  rw [a2] at a3
  rw [a3] at b3 q3
  rw [a4] at b4 q4
  rw [a4] at a5
  rw [a5] at b5 q5
  revert b0 b1 b2 b3 b4 b5 q0 q1 q2 q3 q4 q5
  unfold fin_e4
  cases t 0 <;> simp <;> omega

/-- The `E₇` quiver (iii) on `tri 1 2 3`: centre `USp(16)`, arms `SO(10)`; `SO(12)–USp(4)`;
`SO(14)–USp(8)–SO(6)`. -/
def e7T (a : Nat) : Bool := [false, true, true, false, true, false, true].getD a false
def e7D (a : Nat) : Nat := [16, 10, 12, 4, 14, 8, 6].getD a 0
/-- The `E₈` quiver (iv) on `tri 1 2 4`: centre `USp(28)`, arms `SO(16)`; `SO(20)–USp(8)`;
`SO(24)–USp(16)–SO(12)–USp(4)`. -/
def e8T (a : Nat) : Bool := [false, true, true, false, true, false, true, false].getD a false
def e8D (a : Nat) : Nat := [28, 16, 20, 8, 24, 16, 12, 4].getD a 0

theorem fin_E7_sol {t : Nat → Bool} {D : Nat → Nat} (h : FinSol (tri 1 2 3) t D) :
    ∀ a < 7, t a = e7T a ∧ D a = e7D a := by
  -- (E7)
  have hm : (tri 1 2 3).m = 7 := rfl
  have b0 := fin_bal_int h (a := 0) (by rw [hm]; omega)
  have p0 := h.pos 0 (by rw [hm]; omega)
  have q0 := h.pos3 0 (by rw [hm]; omega)
  have b1 := fin_bal_int h (a := 1) (by rw [hm]; omega)
  have p1 := h.pos 1 (by rw [hm]; omega)
  have q1 := h.pos3 1 (by rw [hm]; omega)
  have b2 := fin_bal_int h (a := 2) (by rw [hm]; omega)
  have p2 := h.pos 2 (by rw [hm]; omega)
  have q2 := h.pos3 2 (by rw [hm]; omega)
  have b3 := fin_bal_int h (a := 3) (by rw [hm]; omega)
  have p3 := h.pos 3 (by rw [hm]; omega)
  have q3 := h.pos3 3 (by rw [hm]; omega)
  have b4 := fin_bal_int h (a := 4) (by rw [hm]; omega)
  have p4 := h.pos 4 (by rw [hm]; omega)
  have q4 := h.pos3 4 (by rw [hm]; omega)
  have b5 := fin_bal_int h (a := 5) (by rw [hm]; omega)
  have p5 := h.pos 5 (by rw [hm]; omega)
  have q5 := h.pos3 5 (by rw [hm]; omega)
  have b6 := fin_bal_int h (a := 6) (by rw [hm]; omega)
  have p6 := h.pos 6 (by rw [hm]; omega)
  have q6 := h.pos3 6 (by rw [hm]; omega)
  simp [finNbr, tri, triEdges, chainEdges, lsum, List.range_succ] at b0 b1 b2 b3 b4 b5 b6
  have a1 := fin_alt_eq (h.alt (0, 1) (by decide))
  have a2 := fin_alt_eq (h.alt (0, 2) (by decide))
  have a3 := fin_alt_eq (h.alt (2, 3) (by decide))
  have a4 := fin_alt_eq (h.alt (0, 4) (by decide))
  have a5 := fin_alt_eq (h.alt (4, 5) (by decide))
  have a6 := fin_alt_eq (h.alt (5, 6) (by decide))
  dsimp only at a1 a2 a3 a4 a5 a6
  rw [a1] at b1 q1
  rw [a2] at b2 q2
  rw [a2] at a3
  rw [a3] at b3 q3
  rw [a4] at b4 q4
  rw [a4] at a5
  rw [a5] at b5 q5
  rw [a5] at a6
  rw [a6] at b6 q6
  cases h0 : t 0
  · simp [h0, fin_e4] at b0 b1 b2 b3 b4 b5 b6 q0 q1 q2 q3 q4 q5 q6
    have hv : D 0 = 16 ∧ D 1 = 10 ∧ D 2 = 12 ∧ D 3 = 4 ∧ D 4 = 14 ∧ D 5 = 8 ∧ D 6 = 6 := by omega
    obtain ⟨v0, v1, v2, v3, v4, v5, v6⟩ := hv
    intro a ha
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [e7T, e7D, a1, a2, a3, a4, a5, a6, h0, v0, v1, v2, v3, v4, v5, v6]
  · simp [h0, fin_e4] at b0 b1 b2 b3 b4 b5 b6 q0 q1 q2 q3 q4 q5 q6
    exfalso
    omega
theorem fin_E8_sol {t : Nat → Bool} {D : Nat → Nat} (h : FinSol (tri 1 2 4) t D) :
    ∀ a < 8, t a = e8T a ∧ D a = e8D a := by
  have hm : (tri 1 2 4).m = 8 := rfl
  have b0 := fin_bal_int h (a := 0) (by rw [hm]; omega)
  have p0 := h.pos 0 (by rw [hm]; omega)
  have q0 := h.pos3 0 (by rw [hm]; omega)
  have b1 := fin_bal_int h (a := 1) (by rw [hm]; omega)
  have p1 := h.pos 1 (by rw [hm]; omega)
  have q1 := h.pos3 1 (by rw [hm]; omega)
  have b2 := fin_bal_int h (a := 2) (by rw [hm]; omega)
  have p2 := h.pos 2 (by rw [hm]; omega)
  have q2 := h.pos3 2 (by rw [hm]; omega)
  have b3 := fin_bal_int h (a := 3) (by rw [hm]; omega)
  have p3 := h.pos 3 (by rw [hm]; omega)
  have q3 := h.pos3 3 (by rw [hm]; omega)
  have b4 := fin_bal_int h (a := 4) (by rw [hm]; omega)
  have p4 := h.pos 4 (by rw [hm]; omega)
  have q4 := h.pos3 4 (by rw [hm]; omega)
  have b5 := fin_bal_int h (a := 5) (by rw [hm]; omega)
  have p5 := h.pos 5 (by rw [hm]; omega)
  have q5 := h.pos3 5 (by rw [hm]; omega)
  have b6 := fin_bal_int h (a := 6) (by rw [hm]; omega)
  have p6 := h.pos 6 (by rw [hm]; omega)
  have q6 := h.pos3 6 (by rw [hm]; omega)
  have b7 := fin_bal_int h (a := 7) (by rw [hm]; omega)
  have p7 := h.pos 7 (by rw [hm]; omega)
  have q7 := h.pos3 7 (by rw [hm]; omega)
  simp [finNbr, tri, triEdges, chainEdges, lsum, List.range_succ] at b0 b1 b2 b3 b4 b5 b6 b7
  have a1 := fin_alt_eq (h.alt (0, 1) (by decide))
  have a2 := fin_alt_eq (h.alt (0, 2) (by decide))
  have a3 := fin_alt_eq (h.alt (2, 3) (by decide))
  have a4 := fin_alt_eq (h.alt (0, 4) (by decide))
  have a5 := fin_alt_eq (h.alt (4, 5) (by decide))
  have a6 := fin_alt_eq (h.alt (5, 6) (by decide))
  have a7 := fin_alt_eq (h.alt (6, 7) (by decide))
  dsimp only at a1 a2 a3 a4 a5 a6 a7
  rw [a1] at b1 q1
  rw [a2] at b2 q2
  rw [a2] at a3
  rw [a3] at b3 q3
  rw [a4] at b4 q4
  rw [a4] at a5
  rw [a5] at b5 q5
  rw [a5] at a6
  rw [a6] at b6 q6
  rw [a6] at a7
  rw [a7] at b7 q7
  cases h0 : t 0
  · simp [h0, fin_e4] at b0 b1 b2 b3 b4 b5 b6 b7 q0 q1 q2 q3 q4 q5 q6 q7
    have hv : D 0 = 28 ∧ D 1 = 16 ∧ D 2 = 20 ∧ D 3 = 8 ∧ D 4 = 24 ∧ D 5 = 16 ∧ D 6 = 12 ∧ D 7 = 4 := by omega
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := hv
    intro a ha
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [e8T, e8D, a1, a2, a3, a4, a5, a6, a7, h0, v0, v1, v2, v3, v4, v5, v6, v7]
  · simp [h0, fin_e4] at b0 b1 b2 b3 b4 b5 b6 b7 q0 q1 q2 q3 q4 q5 q6 q7
    exfalso
    omega

/-! ## The classification -/

/-- **Balanced alternating dimension vectors on finite Dynkin diagrams** (paper §3.6): only the
`D_{2k+2}` quivers (v), `E₇` (iii) and `E₈` (iv). -/
theorem fin_sol {P : Pattern} {t : Nat → Bool} {D : Nat → Nat} (hP : IsFiniteADE P)
    (h : FinSol P t D) :
    (∃ k, 1 ≤ k ∧ P = tri 1 1 (2 * k - 1) ∧ ∀ a < 2 * k + 2, t a = fdnT a ∧ D a = fdnD k a) ∨
    (P = tri 1 2 3 ∧ ∀ a < 7, t a = e7T a ∧ D a = e7D a) ∨
    (P = tri 1 2 4 ∧ ∀ a < 8, t a = e8T a ∧ D a = e8D a) := by
  rcases hP with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | rfl | rfl | rfl
  · exact (fin_path_none hk h).elim
  · obtain ⟨hodd, hv⟩ := fin_D_sol (r := k - 3) (by omega) h
    refine Or.inl ⟨(k - 3 + 1) / 2, by omega, by congr 1; omega, fun a ha => hv a (by omega)⟩
  · exact (fin_E6_none h).elim
  · exact Or.inr (Or.inl ⟨rfl, fin_E7_sol h⟩)
  · exact Or.inr (Or.inr ⟨rfl, fin_E8_sol h⟩)

end N2.HU
