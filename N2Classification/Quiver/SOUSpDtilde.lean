import N2Classification.Quiver.SOUSpCores

/-!
# Q5 (b): exit lemma and core bound for `D̃_{L+4}`, `L ≥ 2` even (local model)

The chain `0 — 1 — ⋯ — L` carries a concave sequence (`Chain`); the two forks give the end
conditions `s₁ ≤ y₀ − y_p − y_q − X₀` and `2 y_p ≥ y₀ − 2` (USp leaves). In particular
`−2 ≤ s_L ≤ s₁ ≤ 2` for the first and last slopes.
-/

namespace N2.Quiver
namespace SOUSpBound

open Shifted SOUSp

/-! ## Concave chains -/

/-- A concave sequence on `0, …, L` with non-negative defects `e` at the interior points. -/
structure Chain (L : Nat) (F e : Nat → Int) : Prop where
  conc : ∀ i, 1 ≤ i → i < L → F (i - 1) + F (i + 1) + e i ≤ 2 * F i
  enn : ∀ i, 0 ≤ e i

variable {L : Nat} {F e : Nat → Int}

theorem Chain.slope_le (h : Chain L F e) : ∀ m i, 1 ≤ i → i + m ≤ L →
    F (i + m) - F (i + m - 1) ≤ F i - F (i - 1) := by
  intro m
  induction m with
  | zero => intro i _ _; simp
  | succ m ih =>
      intro i h1 h2
      have e1 := ih i h1 (by omega)
      have e2 := h.conc (i + m) (by omega) (by omega)
      have e3 := h.enn (i + m)
      rw [show i + (m + 1) - 1 = i + m by omega, show i + (m + 1) = i + m + 1 by omega]
      omega

theorem Chain.slope_le' (h : Chain L F e) {i j : Nat} (h1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ L) :
    F j - F (j - 1) ≤ F i - F (i - 1) := by
  have := h.slope_le (j - i) i h1 (by omega)
  rwa [show i + (j - i) = j by omega] at this

/-- After a non-positive slope the chain is non-increasing. -/
theorem Chain.dec (h : Chain L F e) {i : Nat} (h1 : 1 ≤ i) (hs : F i - F (i - 1) ≤ 0) :
    ∀ k j, i - 1 ≤ k → k ≤ j → j ≤ L → F j ≤ F k := by
  intro k j
  induction j with
  | zero => intro _ hk _; rw [show k = 0 by omega]; exact Int.le_refl _
  | succ j ih =>
      intro hk hkj hj
      by_cases hkj' : k = j + 1
      · subst hkj'; exact Int.le_refl _
      · have e1 := ih hk (by omega) (by omega)
        have e2 := h.slope_le' (i := i) (j := j + 1) h1 (by omega) hj
        simp only [show j + 1 - 1 = j by omega] at e2
        omega

/-- Before a non-negative slope the chain is non-decreasing. -/
theorem Chain.inc (h : Chain L F e) {i : Nat} (hi : i ≤ L) (hs : 0 ≤ F i - F (i - 1)) :
    ∀ j k, j ≤ k → k ≤ i → F j ≤ F k := by
  intro j k
  induction k with
  | zero => intro hj _; rw [show j = 0 by omega]; exact Int.le_refl _
  | succ k ih =>
      intro hjk hk
      by_cases hjk' : j = k + 1
      · subst hjk'; exact Int.le_refl _
      · have e1 := ih (by omega) (by omega)
        have e2 := h.slope_le' (i := k + 1) (j := i) (by omega) hk hi
        simp only [show k + 1 - 1 = k by omega] at e2
        omega

/-! ## `D̃_{L+4}` -/

/-- Neighbour lists of `D̃_{L+4}` (`L ≥ 1`). -/
def nbD (L b : Nat) : List Nat :=
  if b = 0 then [1, L + 1, L + 2] else if b < L then [b - 1, b + 1]
  else if b = L then [L - 1, L + 3, L + 4] else if b ≤ L + 2 then [0] else [L]

theorem dadj1 {L a b : Nat} (h : Graph.DAdj L a b) : 1 ≤ (dtilde L).adj a b := by
  rw [Graph.dtilde_adj, if_pos h]; exact Nat.le_refl 1

theorem nbD_ok (hL : 2 ≤ L) : NbOK (dtilde L) (nbD L) := by
  intro b hb
  have hm : (dtilde L).m = L + 5 := rfl
  rw [hm] at hb ⊢
  unfold nbD
  by_cases h0 : b = 0
  · rw [if_pos h0]; subst h0
    refine ⟨by simp <;> omega, fun c hc => ?_⟩
    simp at hc
    rcases hc with rfl | rfl | rfl <;>
      exact ⟨by omega, dadj1 (by unfold Graph.DAdj; omega)⟩
  rw [if_neg h0]
  by_cases h1 : b < L
  · rw [if_pos h1]
    refine ⟨by simp <;> omega, fun c hc => ?_⟩
    simp at hc
    rcases hc with rfl | rfl <;>
      exact ⟨by omega, dadj1 (by unfold Graph.DAdj; omega)⟩
  rw [if_neg h1]
  by_cases h2 : b = L
  · rw [if_pos h2]; subst h2
    refine ⟨by simp <;> omega, fun c hc => ?_⟩
    simp at hc
    rcases hc with rfl | rfl | rfl <;>
      exact ⟨by omega, dadj1 (by unfold Graph.DAdj; omega)⟩
  rw [if_neg h2]
  by_cases h3 : b ≤ L + 2
  · rw [if_pos h3]
    refine ⟨by simp, fun c hc => ?_⟩
    simp at hc; subst hc
    exact ⟨by omega, dadj1 (by unfold Graph.DAdj; omega)⟩
  · rw [if_neg h3]
    refine ⟨by simp, fun c hc => ?_⟩
    simp at hc; subst hc
    exact ⟨by omega, dadj1 (by unfold Graph.DAdj; omega)⟩

section dt
variable {τ : Nat → Bool} {Y X Z : Nat → Nat}

/-- The explicit local inequalities of `D̃_{L+4}`. -/
structure DFacts (L : Nat) (τ : Nat → Bool) (Y X Z : Nat → Nat) : Prop where
  b0 : Y 1 + Y (L + 1) + Y (L + 2) + X 0 + (if τ 0 then 0 else 2 * (3 + Z 0)) ≤
    2 * Y 0 + (if τ 0 then 0 else 4)
  bL : Y (L - 1) + Y (L + 3) + Y (L + 4) + X L + (if τ L then 0 else 2 * (3 + Z L)) ≤
    2 * Y L + (if τ L then 0 else 4)
  bi : ∀ i, 1 ≤ i → i < L → Y (i - 1) + Y (i + 1) + X i + (if τ i then 0 else 2 * (2 + Z i)) ≤
    2 * Y i + (if τ i then 0 else 4)
  lf0 : ∀ l, L + 1 ≤ l → l ≤ L + 2 → Y 0 + X l + (if τ l then 0 else 2 * (1 + Z l)) ≤
    2 * Y l + (if τ l then 0 else 4)
  lfL : ∀ l, L + 3 ≤ l → l ≤ L + 4 → Y L + X l + (if τ l then 0 else 2 * (1 + Z l)) ≤
    2 * Y l + (if τ l then 0 else 4)
  tL : τ L = τ 0
  tl0 : ∀ l, L + 1 ≤ l → l ≤ L + 2 → τ l = !τ 0
  tlL : ∀ l, L + 3 ≤ l → l ≤ L + 4 → τ l = !τ 0

theorem dfacts (hL2 : 2 ≤ L) (hev : L % 2 = 0) (hL : Loc (L + 5) (nbD L) τ Y X Z) :
    DFacts L τ Y X Z := by
  have nb0 : nbD L 0 = [1, L + 1, L + 2] := by unfold nbD; simp
  have nbL : nbD L L = [L - 1, L + 3, L + 4] := by unfold nbD; simp; omega
  have nbi : ∀ i, 1 ≤ i → i < L → nbD L i = [i - 1, i + 1] := by
    intro i h1 h2; unfold nbD; rw [if_neg (by omega), if_pos h2]
  have nbl0 : ∀ l, L + 1 ≤ l → l ≤ L + 2 → nbD L l = [0] := by
    intro l h1 h2; unfold nbD; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos h2]
  have nblL : ∀ l, L + 3 ≤ l → l ≤ L + 4 → nbD L l = [L] := by
    intro l h1 h2; unfold nbD; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
  have chain : ∀ i, i ≤ L → τ i = if i % 2 = 0 then τ 0 else !τ 0 := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 : τ i ≠ τ (i + 1) := hL.bip i (by omega) (i + 1) (by
          rcases Nat.eq_zero_or_pos i with rfl | hp
          · rw [nb0]; simp
          · rw [nbi i hp (by omega)]; simp)
        have h3 := bnot_of_ne h2
        rw [h3, h1]
        by_cases hp : i % 2 = 0
        · rw [if_pos hp, if_neg (by omega)]
        · rw [if_neg hp, if_pos (by omega)]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hL.bal 0 (by omega); rw [nb0] at this
    simp only [List.map, lsum, List.length_cons, List.length_nil, Nat.reduceAdd] at this; omega
  · have := hL.bal L (by omega); rw [nbL] at this
    simp only [List.map, lsum, List.length_cons, List.length_nil, Nat.reduceAdd] at this; omega
  · intro i h1 h2
    have := hL.bal i (by omega); rw [nbi i h1 h2] at this
    simp only [List.map, lsum, List.length_cons, List.length_nil, Nat.reduceAdd] at this; omega
  · intro l h1 h2
    have := hL.bal l (by omega); rw [nbl0 l h1 h2] at this
    simp only [List.map, lsum, List.length_cons, List.length_nil, Nat.reduceAdd] at this; omega
  · intro l h1 h2
    have := hL.bal l (by omega); rw [nblL l h1 h2] at this
    simp only [List.map, lsum, List.length_cons, List.length_nil, Nat.reduceAdd] at this; omega
  · rw [chain L (Nat.le_refl _), if_pos hev]
  · intro l h1 h2
    have := hL.bip l (by omega) 0 (by rw [nbl0 l h1 h2]; simp)
    exact bnot_of_ne (Ne.symm this)
  · intro l h1 h2
    have := hL.bip l (by omega) L (by rw [nblL l h1 h2]; simp)
    rw [chain L (Nat.le_refl _), if_pos hev] at this
    exact bnot_of_ne (Ne.symm this)

theorem dfacts_chain (D : DFacts L τ Y X Z) :
    Chain L (fun i => (Y i : Int)) (fun i => (X i : Int)) :=
  ⟨fun i h1 h2 => by have := D.bi i h1 h2; split at this <;> omega, fun i => by omega⟩

/-- The SO-branch colouring is forced, and the basic end inequalities. -/
theorem dfacts_so (hL2 : 2 ≤ L) (D : DFacts L τ Y X Z) (_hlo : ∀ b < L + 5, 1 ≤ Y b)
    (hlo2 : ∀ b < L + 5, τ b = false → 2 ≤ Y b) :
    τ 0 = true ∧
    Y 1 + Y (L + 1) + Y (L + 2) + X 0 ≤ 2 * Y 0 ∧
    Y (L - 1) + Y (L + 3) + Y (L + 4) + X L ≤ 2 * Y L ∧
    (∀ l, L + 1 ≤ l → l ≤ L + 2 → Y 0 + X l + 2 * Z l ≤ 2 * Y l + 2 ∧ 2 ≤ Y l) ∧
    (∀ l, L + 3 ≤ l → l ≤ L + 4 → Y L + X l + 2 * Z l ≤ 2 * Y l + 2 ∧ 2 ≤ Y l) ∧
    (Y L : Int) - Y (L - 1) ≤ (Y 1 : Int) - Y 0 := by
  have hC := dfacts_chain D
  have G4 := hC.slope_le' (i := 1) (j := L) (Nat.le_refl 1) (by omega) (Nat.le_refl L)
  simp only [show (1 : Nat) - 1 = 0 by rfl] at G4
  have b0 := D.b0; have bL := D.bL
  have p1 := D.lf0 (L + 1) (by omega) (by omega); have p2 := D.lf0 (L + 2) (by omega) (by omega)
  have p3 := D.lfL (L + 3) (by omega) (by omega); have p4 := D.lfL (L + 4) (by omega) (by omega)
  have c1 := D.tl0 (L + 1) (by omega) (by omega); have c2 := D.tl0 (L + 2) (by omega) (by omega)
  have c3 := D.tlL (L + 3) (by omega) (by omega); have c4 := D.tlL (L + 4) (by omega) (by omega)
  have q1 := hlo2 (L + 1) (by omega); have q2 := hlo2 (L + 2) (by omega)
  have q3 := hlo2 (L + 3) (by omega); have q4 := hlo2 (L + 4) (by omega)
  rw [D.tL] at bL
  rw [c1] at p1 q1; rw [c2] at p2 q2; rw [c3] at p3 q3; rw [c4] at p4 q4
  cases h0 : τ 0
  · simp only [h0, Bool.not_false, if_true, Bool.false_eq_true, if_false] at b0 bL p1 p2 p3 p4
    omega
  · simp only [h0, Bool.not_true, if_true, Bool.false_eq_true, if_false] at b0 bL p1 p2 p3 p4
    refine ⟨rfl, by omega, by omega, fun l h1 h2 => ?_, fun l h1 h2 => ?_, G4⟩
    · have e1 := D.lf0 l h1 h2; have e2 := hlo2 l (by omega); have e3 := D.tl0 l h1 h2
      rw [h0] at e3; rw [e3] at e1 e2
      simp only [Bool.not_true, Bool.false_eq_true, if_false, true_implies] at e1 e2; omega
    · have e1 := D.lfL l h1 h2; have e2 := hlo2 l (by omega); have e3 := D.tlL l h1 h2
      rw [h0] at e3; rw [e3] at e1 e2
      simp only [Bool.not_true, Bool.false_eq_true, if_false, true_implies] at e1 e2; omega

theorem dt_exit (hL2 : 2 ≤ L) (hev : L % 2 = 0) (hL : Loc (L + 5) (nbD L) τ Y X Z) {a z : Nat}
    (ha : a < L + 5) (hz : z ≤ X a) (hZ : 1 ≤ Z a) : z ≤ Y a := by
  have D := dfacts hL2 hev hL
  have hC := dfacts_chain D
  obtain ⟨_, b0, bL, lf0, lfL, G4⟩ := dfacts_so hL2 D hL.lo hL.lo2
  have p1 := lf0 (L + 1) (by omega) (by omega); have p2 := lf0 (L + 2) (by omega) (by omega)
  have p3 := lfL (L + 3) (by omega) (by omega); have p4 := lfL (L + 4) (by omega) (by omega)
  have y0 := hL.lo 0 (by omega); have yL := hL.lo L (by omega)
  rcases (show a = 0 ∨ (1 ≤ a ∧ a < L) ∨ a = L ∨ a = L + 1 ∨ a = L + 2 ∨ a = L + 3 ∨
      a = L + 4 by omega) with rfl | ⟨h1, h2⟩ | rfl | rfl | rfl | rfl | rfl
  · omega
  · have st := hC.conc a h1 h2
    have sa := hC.slope_le' (i := 1) (j := a) (Nat.le_refl 1) h1 (by omega)
    have sb := hC.slope_le' (i := a + 1) (j := L) (by omega) (by omega) (Nat.le_refl L)
    simp only [show (1 : Nat) - 1 = 0 by rfl, show a + 1 - 1 = a by omega] at sa sb st
    by_cases hneg : (Y a : Int) - Y (a - 1) < 0
    · have hd := hC.dec (i := a + 1) (by omega) (by simp only [show a + 1 - 1 = a by omega]; omega)
        (a + 1) L (by omega) (by omega) (Nat.le_refl L)
      (try simp only at hd); omega
    · by_cases hpos : 0 < (Y (a + 1) : Int) - Y a
      · have hi := hC.inc (i := a) (by omega) (by omega) 0 (a - 1) (by omega) (by omega)
        (try simp only at hi); omega
      · have hi := hC.inc (i := a) (by omega) (by omega) 0 a (by omega) (Nat.le_refl a)
        (try simp only at hi); omega
  · omega
  · have := p1.1; omega
  · omega
  · omega
  · omega

theorem dt_core (hL2 : 2 ≤ L) (hev : L % 2 = 0) (hL : Loc (L + 5) (nbD L) τ Y X Z) {a : Nat}
    (ha : a < L + 5) (h1 : 1 ≤ X a) (hZ : 1 ≤ Z a)
    (hso : τ a = true → 2 ≤ X a ∧ Y a ≤ 2 * X a + 2)
    (husp : τ a = false → Y a ≤ 2 * X a) : ∀ b < L + 5, Y b ≤ 18 := by
  have D := dfacts hL2 hev hL
  have hC := dfacts_chain D
  obtain ⟨ht0, b0, bL, lf0, lfL, G4⟩ := dfacts_so hL2 D hL.lo hL.lo2
  have p1 := lf0 (L + 1) (by omega) (by omega); have p2 := lf0 (L + 2) (by omega) (by omega)
  have p3 := lfL (L + 3) (by omega) (by omega); have p4 := lfL (L + 4) (by omega) (by omega)
  have y0 := hL.lo 0 (by omega); have yL := hL.lo L (by omega)
  have y1 := hL.lo 1 (by omega); have yL1 := hL.lo (L - 1) (by omega)
  have hYa : Y a ≤ 2 * X a + 2 := by
    cases h : τ a
    · have := husp h; omega
    · exact (hso h).2
  -- the chain is bounded by `18`
  have hch : ∀ i, i ≤ L → Y i ≤ 18 := by
    rcases (show a = 0 ∨ (1 ≤ a ∧ a < L) ∨ a = L ∨ a = L + 1 ∨ a = L + 2 ∨ a = L + 3 ∨
        a = L + 4 by omega) with rfl | ⟨ha1, ha2⟩ | hL' | hL' | hL' | hL' | hL'
    · have := (hso ht0).1
      intro i hi
      have hd := hC.dec (i := 1) (Nat.le_refl 1) (by simp only [show (1 : Nat) - 1 = 0 by rfl]; omega)
        0 i (by omega) (by omega) hi
      (try simp only at hd); omega
    · have st := hC.conc a ha1 ha2
      have sa := hC.slope_le' (i := 1) (j := a) (Nat.le_refl 1) ha1 (by omega)
      have sb := hC.slope_le' (i := a + 1) (j := L) (by omega) (by omega) (Nat.le_refl L)
      simp only [show (1 : Nat) - 1 = 0 by rfl, show a + 1 - 1 = a by omega] at sa sb st
      have hneg : 0 ≤ (Y a : Int) - Y (a - 1) := by
        by_cases hneg : (Y a : Int) - Y (a - 1) < 0
        · have hd := hC.dec (i := a + 1) (by omega)
            (by simp only [show a + 1 - 1 = a by omega]; omega) (a + 1) L (by omega) (by omega)
            (Nat.le_refl L)
          (try simp only at hd); omega
        · omega
      have hpos : (Y (a + 1) : Int) - Y a ≤ 0 := by
        by_cases hpos : 0 < (Y (a + 1) : Int) - Y a
        · have hi := hC.inc (i := a) (by omega) (by omega) 0 (a - 1) (by omega) (by omega)
          (try simp only at hi); omega
        · omega
      intro i hi
      rcases Nat.le_total i a with hia | hia
      · have := hC.inc (i := a) (by omega) hneg i a hia (Nat.le_refl a)
        (try simp only at this); omega
      · have := hC.dec (i := a + 1) (by omega) (by simp only [show a + 1 - 1 = a by omega]; omega)
          a i (by omega) hia hi
        (try simp only at this); omega
    · rw [hL'] at hso h1 hZ hYa
      have := (hso (D.tL.trans ht0)).1
      intro i hi
      have := hC.inc (i := L) (Nat.le_refl L) (by omega) i L hi (Nat.le_refl L)
      (try simp only at this); omega
    · rw [hL'] at husp h1 hZ hYa
      have hτ := D.tl0 (L + 1) (by omega) (by omega); rw [ht0] at hτ
      have := husp hτ
      intro i hi
      have hd := hC.dec (i := 1) (Nat.le_refl 1)
        (by simp only [show (1 : Nat) - 1 = 0 by rfl]; omega) 0 i (by omega) (by omega) hi
      (try simp only at hd); omega
    · rw [hL'] at husp h1 hZ hYa
      have hτ := D.tl0 (L + 2) (by omega) (by omega); rw [ht0] at hτ
      have := husp hτ
      intro i hi
      have hd := hC.dec (i := 1) (Nat.le_refl 1)
        (by simp only [show (1 : Nat) - 1 = 0 by rfl]; omega) 0 i (by omega) (by omega) hi
      (try simp only at hd); omega
    · rw [hL'] at husp h1 hZ hYa
      have hτ := D.tlL (L + 3) (by omega) (by omega); rw [ht0] at hτ
      have := husp hτ
      intro i hi
      have := hC.inc (i := L) (Nat.le_refl L) (by omega) i L hi (Nat.le_refl L)
      (try simp only at this); omega
    · rw [hL'] at husp h1 hZ hYa
      have hτ := D.tlL (L + 4) (by omega) (by omega); rw [ht0] at hτ
      have := husp hτ
      intro i hi
      have := hC.inc (i := L) (Nat.le_refl L) (by omega) i L hi (Nat.le_refl L)
      (try simp only at this); omega
  intro b hb
  have c0 := hch 0 (by omega); have cL := hch L (Nat.le_refl L)
  rcases (show b ≤ L ∨ b = L + 1 ∨ b = L + 2 ∨ b = L + 3 ∨ b = L + 4 by omega) with
    hb' | rfl | rfl | rfl | rfl
  · exact hch b hb'
  all_goals omega

end dt

end SOUSpBound
end N2.Quiver
