import N2Classification.Higgsless.Converse.Span

/-!
# The spanning set of `USp(4)` on `4` detects a symmetric matrix (`cvc_span_spin5`)

The entry tables `cvc_K5_A` were printed with `#eval` and are re-checked by `decide`.  The model is `spinM 5 4 gam5 1 Jm true`
(`C 2` on `[1, 0]`, `B 2` on `[0, 1]`); ten of the pairing matrices `J ρ(T_A)` are a basis of the
symmetric `4 × 4` matrices up to units: four diagonal ones and three pairs.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- `J ρ(T_A)` for `USp(4)` on `4`. -/
def cvcK5 (A : Nat) : Mat GI := mmul 4 Jm ((spinM 5 4 gam5 1 Jm true).gen A)

theorem cvc_fro4 (K X : Mat GI) : fro 4 K X =
    K 0 0 * X 0 0 + K 0 1 * X 0 1 + K 0 2 * X 0 2 + K 0 3 * X 0 3 +
    (K 1 0 * X 1 0 + K 1 1 * X 1 1 + K 1 2 * X 1 2 + K 1 3 * X 1 3) +
    (K 2 0 * X 2 0 + K 2 1 * X 2 1 + K 2 2 * X 2 2 + K 2 3 * X 2 3) +
    (K 3 0 * X 3 0 + K 3 1 * X 3 1 + K 3 2 * X 3 2 + K 3 3 * X 3 3) := by
  unfold fro
  simp only [fsum_succ, fsum_zero]
  grind

theorem cvc_I_sq : GI.I * GI.I = -1 := by decide

theorem cvc_K5_1 : cvcK5 1 0 0 = GI.I ∧ cvcK5 1 0 1 = 0 ∧ cvcK5 1 0 2 = 0 ∧ cvcK5 1 0 3 = 0 ∧ cvcK5 1 1 0 = 0 ∧ cvcK5 1 1 1 = -GI.I ∧ cvcK5 1 1 2 = 0 ∧ cvcK5 1 1 3 = 0 ∧ cvcK5 1 2 0 = 0 ∧ cvcK5 1 2 1 = 0 ∧ cvcK5 1 2 2 = -GI.I ∧ cvcK5 1 2 3 = 0 ∧ cvcK5 1 3 0 = 0 ∧ cvcK5 1 3 1 = 0 ∧ cvcK5 1 3 2 = 0 ∧ cvcK5 1 3 3 = GI.I := by decide

theorem cvc_K5_2 : cvcK5 2 0 0 = -1 ∧ cvcK5 2 0 1 = 0 ∧ cvcK5 2 0 2 = 0 ∧ cvcK5 2 0 3 = 0 ∧ cvcK5 2 1 0 = 0 ∧ cvcK5 2 1 1 = -1 ∧ cvcK5 2 1 2 = 0 ∧ cvcK5 2 1 3 = 0 ∧ cvcK5 2 2 0 = 0 ∧ cvcK5 2 2 1 = 0 ∧ cvcK5 2 2 2 = 1 ∧ cvcK5 2 2 3 = 0 ∧ cvcK5 2 3 0 = 0 ∧ cvcK5 2 3 1 = 0 ∧ cvcK5 2 3 2 = 0 ∧ cvcK5 2 3 3 = 1 := by decide

theorem cvc_K5_3 : cvcK5 3 0 0 = 0 ∧ cvcK5 3 0 1 = -GI.I ∧ cvcK5 3 0 2 = 0 ∧ cvcK5 3 0 3 = 0 ∧ cvcK5 3 1 0 = -GI.I ∧ cvcK5 3 1 1 = 0 ∧ cvcK5 3 1 2 = 0 ∧ cvcK5 3 1 3 = 0 ∧ cvcK5 3 2 0 = 0 ∧ cvcK5 3 2 1 = 0 ∧ cvcK5 3 2 2 = 0 ∧ cvcK5 3 2 3 = GI.I ∧ cvcK5 3 3 0 = 0 ∧ cvcK5 3 3 1 = 0 ∧ cvcK5 3 3 2 = GI.I ∧ cvcK5 3 3 3 = 0 := by decide

theorem cvc_K5_4 : cvcK5 4 0 0 = 0 ∧ cvcK5 4 0 1 = 0 ∧ cvcK5 4 0 2 = 0 ∧ cvcK5 4 0 3 = -1 ∧ cvcK5 4 1 0 = 0 ∧ cvcK5 4 1 1 = 0 ∧ cvcK5 4 1 2 = 1 ∧ cvcK5 4 1 3 = 0 ∧ cvcK5 4 2 0 = 0 ∧ cvcK5 4 2 1 = 1 ∧ cvcK5 4 2 2 = 0 ∧ cvcK5 4 2 3 = 0 ∧ cvcK5 4 3 0 = -1 ∧ cvcK5 4 3 1 = 0 ∧ cvcK5 4 3 2 = 0 ∧ cvcK5 4 3 3 = 0 := by decide

theorem cvc_K5_7 : cvcK5 7 0 0 = 0 ∧ cvcK5 7 0 1 = -GI.I ∧ cvcK5 7 0 2 = 0 ∧ cvcK5 7 0 3 = 0 ∧ cvcK5 7 1 0 = -GI.I ∧ cvcK5 7 1 1 = 0 ∧ cvcK5 7 1 2 = 0 ∧ cvcK5 7 1 3 = 0 ∧ cvcK5 7 2 0 = 0 ∧ cvcK5 7 2 1 = 0 ∧ cvcK5 7 2 2 = 0 ∧ cvcK5 7 2 3 = -GI.I ∧ cvcK5 7 3 0 = 0 ∧ cvcK5 7 3 1 = 0 ∧ cvcK5 7 3 2 = -GI.I ∧ cvcK5 7 3 3 = 0 := by decide

theorem cvc_K5_8 : cvcK5 8 0 0 = 1 ∧ cvcK5 8 0 1 = 0 ∧ cvcK5 8 0 2 = 0 ∧ cvcK5 8 0 3 = 0 ∧ cvcK5 8 1 0 = 0 ∧ cvcK5 8 1 1 = 1 ∧ cvcK5 8 1 2 = 0 ∧ cvcK5 8 1 3 = 0 ∧ cvcK5 8 2 0 = 0 ∧ cvcK5 8 2 1 = 0 ∧ cvcK5 8 2 2 = 1 ∧ cvcK5 8 2 3 = 0 ∧ cvcK5 8 3 0 = 0 ∧ cvcK5 8 3 1 = 0 ∧ cvcK5 8 3 2 = 0 ∧ cvcK5 8 3 3 = 1 := by decide

theorem cvc_K5_9 : cvcK5 9 0 0 = 0 ∧ cvcK5 9 0 1 = 0 ∧ cvcK5 9 0 2 = GI.I ∧ cvcK5 9 0 3 = 0 ∧ cvcK5 9 1 0 = 0 ∧ cvcK5 9 1 1 = 0 ∧ cvcK5 9 1 2 = 0 ∧ cvcK5 9 1 3 = -GI.I ∧ cvcK5 9 2 0 = GI.I ∧ cvcK5 9 2 1 = 0 ∧ cvcK5 9 2 2 = 0 ∧ cvcK5 9 2 3 = 0 ∧ cvcK5 9 3 0 = 0 ∧ cvcK5 9 3 1 = -GI.I ∧ cvcK5 9 3 2 = 0 ∧ cvcK5 9 3 3 = 0 := by decide

theorem cvc_K5_13 : cvcK5 13 0 0 = GI.I ∧ cvcK5 13 0 1 = 0 ∧ cvcK5 13 0 2 = 0 ∧ cvcK5 13 0 3 = 0 ∧ cvcK5 13 1 0 = 0 ∧ cvcK5 13 1 1 = -GI.I ∧ cvcK5 13 1 2 = 0 ∧ cvcK5 13 1 3 = 0 ∧ cvcK5 13 2 0 = 0 ∧ cvcK5 13 2 1 = 0 ∧ cvcK5 13 2 2 = GI.I ∧ cvcK5 13 2 3 = 0 ∧ cvcK5 13 3 0 = 0 ∧ cvcK5 13 3 1 = 0 ∧ cvcK5 13 3 2 = 0 ∧ cvcK5 13 3 3 = -GI.I := by decide

theorem cvc_K5_14 : cvcK5 14 0 0 = 0 ∧ cvcK5 14 0 1 = 0 ∧ cvcK5 14 0 2 = -1 ∧ cvcK5 14 0 3 = 0 ∧ cvcK5 14 1 0 = 0 ∧ cvcK5 14 1 1 = 0 ∧ cvcK5 14 1 2 = 0 ∧ cvcK5 14 1 3 = -1 ∧ cvcK5 14 2 0 = -1 ∧ cvcK5 14 2 1 = 0 ∧ cvcK5 14 2 2 = 0 ∧ cvcK5 14 2 3 = 0 ∧ cvcK5 14 3 0 = 0 ∧ cvcK5 14 3 1 = -1 ∧ cvcK5 14 3 2 = 0 ∧ cvcK5 14 3 3 = 0 := by decide

theorem cvc_K5_19 : cvcK5 19 0 0 = 0 ∧ cvcK5 19 0 1 = 0 ∧ cvcK5 19 0 2 = 0 ∧ cvcK5 19 0 3 = -GI.I ∧ cvcK5 19 1 0 = 0 ∧ cvcK5 19 1 1 = 0 ∧ cvcK5 19 1 2 = -GI.I ∧ cvcK5 19 1 3 = 0 ∧ cvcK5 19 2 0 = 0 ∧ cvcK5 19 2 1 = -GI.I ∧ cvcK5 19 2 2 = 0 ∧ cvcK5 19 2 3 = 0 ∧ cvcK5 19 3 0 = -GI.I ∧ cvcK5 19 3 1 = 0 ∧ cvcK5 19 3 2 = 0 ∧ cvcK5 19 3 3 = 0 := by decide

/-- **`USp(4)` on `4`**: the spanning set detects a symmetric matrix. -/
theorem cvc_span_spin5 (X : Mat GI) (hX : ∀ i j, X j i = X i j)
    (h : ∀ A < 25, fro 4 (cvcK5 A) X = 0) : ∀ i < 4, ∀ j < 4, X i j = 0 := by
  have hI := cvc_I_sq
  have e1 := h 1 (by omega)
  rw [cvc_fro4] at e1
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ := cvc_K5_1
  rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33] at e1
  clear h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33
  have e2 := h 2 (by omega)
  rw [cvc_fro4] at e2
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ := cvc_K5_2
  rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33] at e2
  clear h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33
  have e3 := h 3 (by omega)
  rw [cvc_fro4] at e3
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ := cvc_K5_3
  rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33] at e3
  clear h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33
  have e4 := h 4 (by omega)
  rw [cvc_fro4] at e4
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ := cvc_K5_4
  rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33] at e4
  clear h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33
  have e7 := h 7 (by omega)
  rw [cvc_fro4] at e7
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ := cvc_K5_7
  rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33] at e7
  clear h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33
  have e8 := h 8 (by omega)
  rw [cvc_fro4] at e8
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ := cvc_K5_8
  rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33] at e8
  clear h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33
  have e9 := h 9 (by omega)
  rw [cvc_fro4] at e9
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ := cvc_K5_9
  rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33] at e9
  clear h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33
  have e13 := h 13 (by omega)
  rw [cvc_fro4] at e13
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ := cvc_K5_13
  rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33] at e13
  clear h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33
  have e14 := h 14 (by omega)
  rw [cvc_fro4] at e14
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ := cvc_K5_14
  rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33] at e14
  clear h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33
  have e19 := h 19 (by omega)
  rw [cvc_fro4] at e19
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ := cvc_K5_19
  rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33] at e19
  clear h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33
  have s01 := hX 0 1
  have s02 := hX 0 2
  have s03 := hX 0 3
  have s12 := hX 1 2
  have s13 := hX 1 3
  have s23 := hX 2 3
  have z00 : X 0 0 = 0 := cvc_gi_two (cvc_gi_two (by grind))
  have z11 : X 1 1 = 0 := cvc_gi_two (cvc_gi_two (by grind))
  have z22 : X 2 2 = 0 := cvc_gi_two (cvc_gi_two (by grind))
  have z33 : X 3 3 = 0 := cvc_gi_two (cvc_gi_two (by grind))
  have z01 : X 0 1 = 0 := cvc_gi_two (cvc_gi_two (by grind))
  have z23 : X 2 3 = 0 := cvc_gi_two (cvc_gi_two (by grind))
  have z03 : X 0 3 = 0 := cvc_gi_two (cvc_gi_two (by grind))
  have z12 : X 1 2 = 0 := cvc_gi_two (cvc_gi_two (by grind))
  have z02 : X 0 2 = 0 := cvc_gi_two (cvc_gi_two (by grind))
  have z13 : X 1 3 = 0 := cvc_gi_two (cvc_gi_two (by grind))
  intro i hi j hj
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
  first | assumption | (rw [hX]; assumption)

end N2.HU
