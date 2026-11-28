import N2Classification.Higgsless.Spo3.MixMom
import N2Classification.Higgsless.Cover.So4Members

/-!
# `Ẽ` member 12 (`so4M12Sk`) in **every** realisation (`mx2_`)

`SO(8)[USp(4)[SO(4)]³]`: the three `SO(8)` edges may use any `8`s.  As for its dual frames S098,
S103, S105 (`Spo3/Star.lean`): reference `4 ×` the uniform witness `so4M12C`; each arm moment is
nilpotent of type `[3,3,1,1]` (triality invariant), and the transports `T e l = R_l C e` with
exact `R_l ∈ O(8, ℚ(i))`, `R_l ρ_v(ξ) R_lᵀ = ρ_l(ξ)` (`scripts/higgsless_spo3/jordan.py`) keep the
`USp(4)`-side moments.  Certificate: the frame-converted `tr(K(M₁)K(M₂)K(M₁)K(M₂))`
(`LPat4.sp3_split4Mom`).  Data from `scripts/higgsless_mixe2/gen12.py`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

def mx2M12C : Config GI := mkC
  [[[(-4), 0, 0, 0], [0, (-4), 0, 0], [0, 0, 0, 4], [0, 0, 0, 0], [0, 0, ⟨0, -4⟩, 0], [0, ⟨0, -4⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, ⟨0, 4⟩]],
   [[0, 0, (-4), 0], [0, 4, 0, 0], [0, 0, 0, 0], [0, ⟨0, 4⟩, 0, 0], [⟨0, -4⟩, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, (-4)], [0, 0, 0, ⟨0, -4⟩]],
   [[4, 0, (-4), 0], [0, 0, 0, 4], [0, 4, 0, 4], [0, ⟨0, 4⟩, 0, ⟨0, 4⟩], [0, 0, ⟨0, 4⟩, 0], [0, ⟨0, -4⟩, 0, 0], [0, (-4), 0, 0], [0, 0, 0, ⟨0, 4⟩]],
   [[⟨0, 4⟩, 0, 0, 0], [0, 0, 4, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[4, 0, 0, 0], [0, 0, ⟨0, 4⟩, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[⟨0, 4⟩, 0, ⟨0, -4⟩, 0], [0, 0, 4, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
def mx2M12Tt : Config GI := mkC
  [[[0, 4, 0, 4], [0, 1, 0, (-1)], [(-4), ⟨0, -1⟩, 4, ⟨0, 1⟩], [(-1), ⟨0, -4⟩, (-1), ⟨0, -4⟩], [4, ⟨0, -4⟩, (-4), ⟨0, -4⟩], [1, ⟨0, -1⟩, 1, ⟨0, 1⟩], [⟨0, -3⟩, 1, ⟨0, 5⟩, (-1)], [⟨0, -3⟩, (-4), ⟨0, 5⟩, (-4)]],
   [[0, 4, 0, 4], [0, 1, 0, (-1)], [(-4), ⟨0, 1⟩, 4, ⟨0, -1⟩], [(-1), ⟨0, 4⟩, (-1), ⟨0, 4⟩], [(-4), ⟨0, -4⟩, 4, ⟨0, -4⟩], [(-1), ⟨0, -1⟩, (-1), ⟨0, 1⟩], [⟨0, -3⟩, (-1), ⟨0, 5⟩, 1], [⟨0, -3⟩, 4, ⟨0, 5⟩, 4]],
   [[0, ⟨-2, 1⟩, 0, ⟨2, 1⟩], [⟨1, -3⟩, ⟨-2, 1⟩, ⟨3, -1⟩, ⟨2, 1⟩], [0, ⟨2, 1⟩, 0, ⟨-2, 1⟩], [⟨1, 3⟩, ⟨-2, -1⟩, ⟨3, 1⟩, ⟨2, -1⟩], [⟨1, -2⟩, ⟨-1, 2⟩, ⟨-1, -2⟩, ⟨-1, -2⟩], [⟨-2, -1⟩, ⟨1, -2⟩, ⟨-2, 1⟩, ⟨1, 2⟩], [⟨1, 2⟩, ⟨-1, -2⟩, ⟨-1, 2⟩, ⟨-1, 2⟩], [⟨-2, 1⟩, ⟨1, 2⟩, ⟨-2, -1⟩, ⟨1, -2⟩]],
   [[0, ⟨2, 1⟩, 0, ⟨-2, 1⟩], [⟨-1, -3⟩, ⟨-2, -1⟩, ⟨-3, -1⟩, ⟨2, -1⟩], [0, ⟨2, -1⟩, 0, ⟨-2, -1⟩], [⟨1, -3⟩, ⟨2, -1⟩, ⟨3, -1⟩, ⟨-2, -1⟩], [⟨1, 2⟩, ⟨1, 2⟩, ⟨-1, 2⟩, ⟨1, -2⟩], [⟨2, -1⟩, ⟨1, 2⟩, ⟨2, 1⟩, ⟨1, -2⟩], [⟨-1, 2⟩, ⟨-1, 2⟩, ⟨1, 2⟩, ⟨-1, -2⟩], [⟨-2, -1⟩, ⟨-1, 2⟩, ⟨-2, 1⟩, ⟨-1, -2⟩]],
   [[⟨-1, -1⟩, 2, ⟨2, 2⟩, (-1)], [⟨-1, -3⟩, ⟨4, 2⟩, ⟨2, 6⟩, ⟨2, -1⟩], [⟨-1, 2⟩, ⟨4, -2⟩, 2, ⟨2, 1⟩], [⟨4, 1⟩, (-2), ⟨-4, -2⟩, 1], [⟨-3, 2⟩, ⟨0, 2⟩, (-2), ⟨0, 3⟩], [⟨0, 3⟩, ⟨2, -4⟩, ⟨4, 2⟩, ⟨3, -2⟩], [⟨3, 1⟩, ⟨2, 4⟩, ⟨-6, 6⟩, ⟨3, 2⟩], [⟨3, -1⟩, ⟨0, -2⟩, ⟨2, 2⟩, ⟨0, -3⟩]],
   [[⟨-1, 1⟩, 2, ⟨2, -2⟩, ⟨-1, 4⟩], [⟨-1, -1⟩, ⟨0, 2⟩, ⟨2, 2⟩, ⟨0, -1⟩], [⟨-1, -6⟩, ⟨0, 2⟩, 2, ⟨0, -1⟩], [⟨-6, -3⟩, 2, ⟨0, -2⟩, ⟨-1, -4⟩], [⟨7, -6⟩, ⟨0, 2⟩, 2, ⟨4, 3⟩], [⟨2, -3⟩, 2, ⟨0, -2⟩, 3], [⟨5, 3⟩, (-2), ⟨-2, 2⟩, (-3)], [⟨3, 3⟩, ⟨0, 2⟩, ⟨2, 2⟩, ⟨-4, 3⟩]]]
def mx2M12Mt : Config GI := mkC
  [[[0, 16, 0, 0, 0, ⟨0, 16⟩, 0, 0], [(-16), 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, ⟨0, 16⟩, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, ⟨0, -16⟩, 0, 0, 0, 0, 16], [⟨0, -16⟩, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, (-16), 0, 0, 0]],
   [[0, 0, 0, 8, 0, (-8), ⟨0, -8⟩, ⟨0, -8⟩], [0, 0, 8, 0, (-8), 0, ⟨0, 8⟩, ⟨0, 8⟩], [0, (-8), 0, 0, ⟨0, 8⟩, ⟨0, 8⟩, 0, 8], [(-8), 0, 0, 0, ⟨0, 8⟩, ⟨0, 8⟩, (-8), 0], [0, 8, ⟨0, -8⟩, ⟨0, -8⟩, 0, 0, 0, (-8)], [8, 0, ⟨0, -8⟩, ⟨0, -8⟩, 0, 0, 8, 0], [⟨0, 8⟩, ⟨0, -8⟩, 0, 8, 0, (-8), 0, 0], [⟨0, 8⟩, ⟨0, -8⟩, (-8), 0, 8, 0, 0, 0]],
   [[0, 0, 0, 8, 0, 8, ⟨0, -8⟩, ⟨0, -8⟩], [0, 0, 8, 0, 8, 0, ⟨0, 8⟩, ⟨0, 8⟩], [0, (-8), 0, 0, ⟨0, 8⟩, ⟨0, 8⟩, 0, (-8)], [(-8), 0, 0, 0, ⟨0, 8⟩, ⟨0, 8⟩, 8, 0], [0, (-8), ⟨0, -8⟩, ⟨0, -8⟩, 0, 0, 0, (-8)], [(-8), 0, ⟨0, -8⟩, ⟨0, -8⟩, 0, 0, 8, 0], [⟨0, 8⟩, ⟨0, -8⟩, 0, (-8), 0, (-8), 0, 0], [⟨0, 8⟩, ⟨0, -8⟩, 8, 0, 8, 0, 0, 0]],
   [[0, 0, 0, 0, 0, 0, 16, ⟨0, 16⟩], [0, 0, 0, 0, ⟨0, 16⟩, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, (-16), 0, 0, 0], [0, ⟨0, -16⟩, 0, 16, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [(-16), 0, 0, 0, 0, 0, 0, 0], [⟨0, -16⟩, 0, 0, 0, 0, 0, 0, 0]],
   [[0, ⟨-8, -8⟩, 0, 0, 0, 0, 8, ⟨0, 8⟩], [⟨8, 8⟩, 0, 0, 0, 0, 0, ⟨0, 8⟩, 8], [0, 0, 0, ⟨8, -8⟩, (-8), ⟨0, 8⟩, 0, 0], [0, 0, ⟨-8, 8⟩, 0, ⟨0, -8⟩, 8, 0, 0], [0, 0, 8, ⟨0, 8⟩, 0, ⟨-8, -8⟩, 0, 0], [0, 0, ⟨0, -8⟩, (-8), ⟨8, 8⟩, 0, 0, 0], [(-8), ⟨0, -8⟩, 0, 0, 0, 0, 0, ⟨-8, 8⟩], [⟨0, -8⟩, (-8), 0, 0, 0, 0, ⟨8, -8⟩, 0]],
   [[0, ⟨-8, 8⟩, 0, 0, 0, 0, 8, ⟨0, 8⟩], [⟨8, -8⟩, 0, 0, 0, 0, 0, ⟨0, 8⟩, 8], [0, 0, 0, ⟨8, 8⟩, (-8), ⟨0, 8⟩, 0, 0], [0, 0, ⟨-8, -8⟩, 0, ⟨0, -8⟩, 8, 0, 0], [0, 0, 8, ⟨0, 8⟩, 0, ⟨-8, 8⟩, 0, 0], [0, 0, ⟨0, -8⟩, (-8), ⟨8, -8⟩, 0, 0, 0], [(-8), ⟨0, -8⟩, 0, 0, 0, 0, 0, ⟨-8, -8⟩], [⟨0, -8⟩, (-8), 0, 0, 0, 0, ⟨8, 8⟩, 0]],
   [[0, (-16), 0, 0, 0, ⟨0, -16⟩, (-16), ⟨0, -16⟩], [16, 0, 0, 0, ⟨0, -16⟩, 0, 0, 0], [0, 0, 0, 0, ⟨0, -16⟩, 0, 0, 0], [0, 0, 0, 0, 16, 0, 0, 0], [0, ⟨0, 16⟩, ⟨0, 16⟩, (-16), 0, 0, 0, (-16)], [⟨0, 16⟩, 0, 0, 0, 0, 0, 0, 0], [16, 0, 0, 0, 0, 0, 0, 0], [⟨0, 16⟩, 0, 0, 0, 16, 0, 0, 0]],
   [[0, ⟨8, 8⟩, 0, (-8), 0, 8, ⟨-8, 8⟩, 0], [⟨-8, -8⟩, 0, (-8), 0, 8, 0, ⟨0, -16⟩, ⟨-8, -8⟩], [0, 8, 0, ⟨-8, 8⟩, ⟨8, -8⟩, ⟨0, -16⟩, 0, (-8)], [8, 0, ⟨8, -8⟩, 0, 0, ⟨-8, -8⟩, 8, 0], [0, (-8), ⟨-8, 8⟩, 0, 0, ⟨8, 8⟩, 0, 8], [(-8), 0, ⟨0, 16⟩, ⟨8, 8⟩, ⟨-8, -8⟩, 0, (-8), 0], [⟨8, -8⟩, ⟨0, 16⟩, 0, (-8), 0, 8, 0, ⟨8, -8⟩], [0, ⟨8, 8⟩, 8, 0, (-8), 0, ⟨-8, 8⟩, 0]],
   [[0, ⟨8, -8⟩, 0, (-8), 0, (-8), ⟨-8, 8⟩, 0], [⟨-8, 8⟩, 0, (-8), 0, (-8), 0, ⟨0, -16⟩, ⟨-8, -8⟩], [0, 8, 0, ⟨-8, -8⟩, ⟨8, -8⟩, ⟨0, -16⟩, 0, 8], [8, 0, ⟨8, 8⟩, 0, 0, ⟨-8, -8⟩, (-8), 0], [0, 8, ⟨-8, 8⟩, 0, 0, ⟨8, -8⟩, 0, 8], [8, 0, ⟨0, 16⟩, ⟨8, 8⟩, ⟨-8, 8⟩, 0, (-8), 0], [⟨8, -8⟩, ⟨0, 16⟩, 0, 8, 0, 8, 0, ⟨8, 8⟩], [0, ⟨8, 8⟩, (-8), 0, (-8), 0, ⟨-8, -8⟩, 0]]]

/-- The reference witness (`4 ×` `so4M12W`). -/
def mx2M12W : ExWitness so4M12Q (fun _ => true) [] where
  Q := mx2M12C
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨1, true⟩, ⟨1, false⟩, ⟨0, true⟩, ⟨0, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 7) (by decide) (by decide +kernel)
  sflat := by decide
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

/-- Transports: `T e l` with `φ_l(soC(T e l)) = φ_v(soC(C e))`. -/
def mx2M12T (e l : Nat) : Mat GI :=
  if l = 0 ∨ ¬ (e = 0 ∨ e = 1 ∨ e = 2) then mx2M12C e else mx2M12Tt (2 * e + (if l = 1 then 0 else 1))

theorem mx2M12_m_0_1 : MEq 8 8 (soC 4 (mx2M12T 0 1)) (mx2M12Mt 1) := by unfold MEq; decide +kernel
theorem mx2M12_p_0_1 : ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen 1 A) (mx2M12Mt 1)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (mx2M12Mt 0)) := by decide +kernel
theorem mx2M12_m_0_2 : MEq 8 8 (soC 4 (mx2M12T 0 2)) (mx2M12Mt 2) := by unfold MEq; decide +kernel
theorem mx2M12_p_0_2 : ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen 2 A) (mx2M12Mt 2)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (mx2M12Mt 0)) := by decide +kernel
theorem mx2M12_m_0_0 : MEq 8 8 (soC 4 (mx2M12C 0)) (mx2M12Mt 0) := by unfold MEq; decide +kernel
theorem mx2M12_m_1_1 : MEq 8 8 (soC 4 (mx2M12T 1 1)) (mx2M12Mt 4) := by unfold MEq; decide +kernel
theorem mx2M12_p_1_1 : ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen 1 A) (mx2M12Mt 4)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (mx2M12Mt 3)) := by decide +kernel
theorem mx2M12_m_1_2 : MEq 8 8 (soC 4 (mx2M12T 1 2)) (mx2M12Mt 5) := by unfold MEq; decide +kernel
theorem mx2M12_p_1_2 : ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen 2 A) (mx2M12Mt 5)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (mx2M12Mt 3)) := by decide +kernel
theorem mx2M12_m_1_0 : MEq 8 8 (soC 4 (mx2M12C 1)) (mx2M12Mt 3) := by unfold MEq; decide +kernel
theorem mx2M12_m_2_1 : MEq 8 8 (soC 4 (mx2M12T 2 1)) (mx2M12Mt 7) := by unfold MEq; decide +kernel
theorem mx2M12_p_2_1 : ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen 1 A) (mx2M12Mt 7)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (mx2M12Mt 6)) := by decide +kernel
theorem mx2M12_m_2_2 : MEq 8 8 (soC 4 (mx2M12T 2 2)) (mx2M12Mt 8) := by unfold MEq; decide +kernel
theorem mx2M12_p_2_2 : ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen 2 A) (mx2M12Mt 8)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (mx2M12Mt 6)) := by decide +kernel
theorem mx2M12_m_2_0 : MEq 8 8 (soC 4 (mx2M12C 2)) (mx2M12Mt 6) := by unfold MEq; decide +kernel

theorem mx2M12T_ge2 (e l : Nat) (hl : 2 ≤ l) : mx2M12T e l = mx2M12T e 2 := by
  unfold mx2M12T; simp [show l ≠ 0 by omega, show l ≠ 1 by omega]

theorem mx2M12_htr : ∀ e < so4M12Q.ne, so4M12P.s8 e = true → ∀ l A, A < 64 →
    tr 8 (mmul 8 (ml_so8Gen l A) (soC (so4M12Q.dim (so4M12Q.esp e)) (mx2M12T e l))) =
      tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (so4M12Q.dim (so4M12Q.esp e)) (mx2M12W.Q e))) := by
  intro e he hs l A hA
  have h8 : e = 0 ∨ e = 1 ∨ e = 2 := by revert e he hs; decide
  have hd : so4M12Q.dim (so4M12Q.esp e) = 4 := by rcases h8 with rfl | rfl | rfl <;> rfl
  rw [hd]
  rcases Nat.lt_or_ge l 1 with h0 | h1
  · obtain rfl : l = 0 := by omega
    unfold mx2M12T; simp only [true_or, if_true]; rfl
  have hl : (l = 1 ∨ 2 ≤ l) := by omega
  have key : ∀ l', (l' = 1 ∨ l' = 2) → ∀ A < 64,
      tr 8 (mmul 8 (ml_so8Gen l' A) (soC 4 (mx2M12T e l'))) =
        tr 8 (mmul 8 (ml_so8Gen 0 A) (soC 4 (mx2M12W.Q e))) := by
    intro l' hl A hA
    rcases h8 with h | h | h
    · subst h
      rcases hl with rfl | rfl
      · exact sp3_htr_of mx2M12_m_0_1 mx2M12_m_0_0 mx2M12_p_0_1 A hA
      · exact sp3_htr_of mx2M12_m_0_2 mx2M12_m_0_0 mx2M12_p_0_2 A hA
    · subst h
      rcases hl with rfl | rfl
      · exact sp3_htr_of mx2M12_m_1_1 mx2M12_m_1_0 mx2M12_p_1_1 A hA
      · exact sp3_htr_of mx2M12_m_1_2 mx2M12_m_1_0 mx2M12_p_1_2 A hA
    · subst h
      rcases hl with rfl | rfl
      · exact sp3_htr_of mx2M12_m_2_1 mx2M12_m_2_0 mx2M12_p_2_1 A hA
      · exact sp3_htr_of mx2M12_m_2_2 mx2M12_m_2_0 mx2M12_p_2_2 A hA
  rcases hl with rfl | hl
  · exact key 1 (Or.inl rfl) A hA
  · rw [mx2M12T_ge2 e l hl, ml_so8Gen_ge2 (by omega) (by omega)]
    exact key 2 (Or.inr rfl) A hA

theorem mx2M12_hsp3 : ∀ e < so4M12Q.ne, so4M12P.s8 e = true → ∀ l < 3, ∀ a < so4M12Q.dim (so4M12Q.esp e),
    ∀ b < so4M12Q.dim (so4M12Q.esp e), spC 8 (mx2M12T e l) a b = spC 8 (mx2M12W.Q e) a b := by
  decide +kernel

/-- **Member 12: a Higgs witness for every realisation** (any `8`s on the three `SO(8)` edges). -/
theorem mx2_m12_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes so4M12Sk fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  refine so4M12P.sp3_split4Mom D hfs hff hD mx2M12W (by simp) (by decide) (by decide) (by decide)
    (by decide) mx2M12T mx2M12_htr ?_ ?_ (u := 0) (es := [0, 1, 0, 1]) (by decide) (by decide)
    (by decide +kernel)
  · intro e he hs l a ha b hb
    rcases Nat.lt_or_ge l 3 with h3 | h3
    · exact mx2M12_hsp3 e he hs l h3 a ha b hb
    · rw [mx2M12T_ge2 e l (by omega)]; exact mx2M12_hsp3 e he hs 2 (by omega) a ha b hb
  · intro e he hs l
    have : ¬ (e = 0 ∨ e = 1 ∨ e = 2) := by
      rintro (rfl | rfl | rfl) <;> exact absurd hs (by decide)
    unfold mx2M12T; rw [if_pos (Or.inr this)]; rfl

end N2.HU
