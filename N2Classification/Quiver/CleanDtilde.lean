import N2Classification.Quiver.CleanCores

/-!
# Clean quivers: exit lemma and core bound for `D̃_{L+4}`, `L ≥ 1` (untyped local model)

The trunk `0 — ⋯ — L` is a concave chain (`SOUSpBound.Chain`); the forks give
`s₁ ≤ 2 − X₀ − (X_p + X_q)/2` for the first slope and the symmetric bound for the last one.
-/

namespace N2.Quiver
namespace Clean

open Shifted SOUSp SOUSpBound

variable {L : Nat}

theorem nbD_ok' (hL : 1 ≤ L) : NbOK (dtilde L) (nbD L) := by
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
variable {Y X Z : Nat → Nat}

/-- A leaf fact. -/
def LeafF (Y X Z : Nat → Nat) (u l : Nat) : Prop :=
  ∃ α, Y u + X l ≤ 2 * Y l + α ∧ α ≤ 2 ∧ α + 2 ≤ 2 * Y l ∧
    (α = 0 ∨ (α = 2 ∧ Z l = 0) ∨ (α = 1 ∧ Z l = 1 ∧ Y l = 2)) ∧ (Y l = 1 → Z l = 0)

/-- The explicit local inequalities of `D̃_{L+4}`. -/
structure DF (L : Nat) (Y X Z : Nat → Nat) : Prop where
  b0 : Y 1 + Y (L + 1) + Y (L + 2) + X 0 ≤ 2 * Y 0
  bL : Y (L - 1) + Y (L + 3) + Y (L + 4) + X L ≤ 2 * Y L
  bi : ∀ i, 1 ≤ i → i < L → Y (i - 1) + Y (i + 1) + X i ≤ 2 * Y i
  lf0 : ∀ l, L + 1 ≤ l → l ≤ L + 2 → LeafF Y X Z 0 l
  lfL : ∀ l, L + 3 ≤ l → l ≤ L + 4 → LeafF Y X Z L l
  ge : ∀ i, i ≤ L → 2 ≤ Y i

theorem df_of (hL1 : 1 ≤ L) (hL : ULoc (L + 5) (nbD L) Y X Z) : DF L Y X Z := by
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
  have ge : ∀ i, i ≤ L → 2 ≤ Y i := by
    intro i hi
    rcases (show i = 0 ∨ (1 ≤ i ∧ i < L) ∨ i = L by omega) with rfl | ⟨h1, h2⟩ | rfl
    · exact hL.ge2 (by omega) (by rw [nb0]; simp)
    · exact hL.ge2 (by omega) (by rw [nbi i h1 h2]; simp)
    · exact hL.ge2 (by omega) (by rw [nbL]; simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ge⟩
  · have := hL.inner (b := 0) (by omega) (by rw [nb0]; simp); rw [nb0] at this
    simp only [List.map, lsum] at this; omega
  · have := hL.inner (b := L) (by omega) (by rw [nbL]; simp); rw [nbL] at this
    simp only [List.map, lsum] at this; omega
  · intro i h1 h2
    have := hL.two (b := i) (by omega) (nbi i h1 h2) (by omega) (by omega)
    have := ge (i - 1) (by omega); have := ge (i + 1) (by omega)
    omega
  · intro l h1 h2
    exact hL.leafα (b := l) (by omega) (nbl0 l h1 h2)
  · intro l h1 h2
    exact hL.leafα (b := l) (by omega) (nblL l h1 h2)

theorem df_chain (D : DF L Y X Z) : Chain L (fun i => (Y i : Int)) (fun i => (X i : Int)) :=
  ⟨fun i h1 h2 => by have := D.bi i h1 h2; omega, fun i => by omega⟩

set_option maxHeartbeats 4000000 in
theorem dt_exit' (hL1 : 1 ≤ L) (hL : ULoc (L + 5) (nbD L) Y X Z) {a z : Nat}
    (ha : a < L + 5) (hz : z ≤ X a) (hZ : 1 ≤ Z a) : z ≤ Y a := by
  have D := df_of hL1 hL
  have hC := df_chain D
  have G4 := hC.slope_le' (i := 1) (j := L) (Nat.le_refl 1) hL1 (Nat.le_refl L)
  simp only [show (1 : Nat) - 1 = 0 by rfl] at G4
  have b0 := D.b0; have bL := D.bL
  have p1 := D.lf0 (L + 1) (by omega) (by omega); have p2 := D.lf0 (L + 2) (by omega) (by omega)
  have p3 := D.lfL (L + 3) (by omega) (by omega); have p4 := D.lfL (L + 4) (by omega) (by omega)
  obtain ⟨α1, p1⟩ := p1; obtain ⟨α2, p2⟩ := p2; obtain ⟨α3, p3⟩ := p3; obtain ⟨α4, p4⟩ := p4
  have y0 := hL.lo 0 (by omega); have yL := hL.lo L (by omega)
  have y1 := hL.lo 1 (by omega); have yL1 := hL.lo (L - 1) (by omega)
  have g0 := D.ge 0 (by omega); have gL := D.ge L (by omega)
  have g1 := D.ge 1 (by omega); have gL1 := D.ge (L - 1) (by omega)
  have q1 := hL.lo (L + 1) (by omega); have q2 := hL.lo (L + 2) (by omega)
  have q3 := hL.lo (L + 3) (by omega); have q4 := hL.lo (L + 4) (by omega)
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
        have hd := hC.dec (i := a + 1) (by omega)
          (by simp only [show a + 1 - 1 = a by omega]; omega) a L (by omega) (by omega)
          (Nat.le_refl L)
        (try simp only at hi hd); omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 4000000 in
theorem dt_core' (hL1 : 1 ≤ L) (hL : ULoc (L + 5) (nbD L) Y X Z) {a : Nat}
    (ha : a < L + 5) (h1 : 1 ≤ X a) (hZ : 1 ≤ Z a) (hYa : Y a ≤ 2 * X a + 3) :
    ∀ b < L + 5, Y b ≤ 100 := by
  have D := df_of hL1 hL
  have hC := df_chain D
  have G4 := hC.slope_le' (i := 1) (j := L) (Nat.le_refl 1) hL1 (Nat.le_refl L)
  simp only [show (1 : Nat) - 1 = 0 by rfl] at G4
  have b0 := D.b0; have bL := D.bL
  have p1 := D.lf0 (L + 1) (by omega) (by omega); have p2 := D.lf0 (L + 2) (by omega) (by omega)
  have p3 := D.lfL (L + 3) (by omega) (by omega); have p4 := D.lfL (L + 4) (by omega) (by omega)
  obtain ⟨α1, p1⟩ := p1; obtain ⟨α2, p2⟩ := p2; obtain ⟨α3, p3⟩ := p3; obtain ⟨α4, p4⟩ := p4
  have y0 := hL.lo 0 (by omega); have yL := hL.lo L (by omega)
  have y1 := hL.lo 1 (by omega); have yL1 := hL.lo (L - 1) (by omega)
  have g0 := D.ge 0 (by omega); have gL := D.ge L (by omega)
  have g1 := D.ge 1 (by omega); have gL1 := D.ge (L - 1) (by omega)
  have q1 := hL.lo (L + 1) (by omega); have q2 := hL.lo (L + 2) (by omega)
  have q3 := hL.lo (L + 3) (by omega); have q4 := hL.lo (L + 4) (by omega)
  -- the trunk is bounded by `28`
  have hch : ∀ i, i ≤ L → Y i ≤ 28 := by
    have left : (Y 1 : Int) - Y 0 ≤ 0 → Y 0 ≤ 28 → ∀ i, i ≤ L → Y i ≤ 28 := by
      intro hs h0 i hi
      have hd := hC.dec (i := 1) (Nat.le_refl 1)
        (by simp only [show (1 : Nat) - 1 = 0 by rfl]; omega) 0 i (by omega) (by omega) hi
      (try simp only at hd); omega
    have right : 0 ≤ (Y L : Int) - Y (L - 1) → Y L ≤ 28 → ∀ i, i ≤ L → Y i ≤ 28 := by
      intro hs h0 i hi
      have := hC.inc (i := L) (Nat.le_refl L) hs i L hi (Nat.le_refl L)
      (try simp only at this); omega
    rcases (show a = 0 ∨ (1 ≤ a ∧ a < L) ∨ a = L ∨ a = L + 1 ∨ a = L + 2 ∨ a = L + 3 ∨
        a = L + 4 by omega) with rfl | ⟨ha1, ha2⟩ | rfl | rfl | rfl | rfl | rfl
    · exact left (by omega) (by omega)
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
    · exact right (by omega) (by omega)
    · exact left (by omega) (by omega)
    · exact left (by omega) (by omega)
    · exact right (by omega) (by omega)
    · exact right (by omega) (by omega)
  intro b hb
  have c0 := hch 0 (by omega); have cL := hch L (Nat.le_refl L)
  rcases (show b ≤ L ∨ b = L + 1 ∨ b = L + 2 ∨ b = L + 3 ∨ b = L + 4 by omega) with
    hb' | rfl | rfl | rfl | rfl
  · have := hch b hb'; omega
  all_goals omega

theorem ulocal_dt (hL1 : 1 ≤ L) : ULocalOK (dtilde L) (nbD L) 100 :=
  ⟨nbD_ok' hL1, by show 0 < L + 5; omega,
    fun _ _ _ hL _ _ ha hz hZ => dt_exit' hL1 hL ha hz hZ,
    fun _ _ _ hL _ ha h1 hZ hY => dt_core' hL1 hL ha h1 hZ hY⟩

end dt
end Clean
end N2.Quiver
