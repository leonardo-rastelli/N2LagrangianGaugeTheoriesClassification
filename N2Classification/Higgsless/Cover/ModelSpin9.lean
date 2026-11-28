import N2Classification.Higgsless.Cover.Models

/-! `RoleModel` for `Spin(9)` on `16` (kernel check, split in three; slow, kept separate). -/

namespace N2.HU
open N2.HW Semisimple

/-! ## `Spin(9)` on `16` -/

theorem cov_spin9_chk0 : ∀ A < 27, 0 ≤ A → ∀ i < 16, ∀ j < 16,
    (spinM 9 16 gam9 1 one false).gen A j i + (spinM 9 16 gam9 1 one false).gen A i j = 0 := by
  decide +kernel

theorem cov_spin9_chk1 : ∀ A < 54, 27 ≤ A → ∀ i < 16, ∀ j < 16,
    (spinM 9 16 gam9 1 one false).gen A j i + (spinM 9 16 gam9 1 one false).gen A i j = 0 := by
  decide +kernel

theorem cov_spin9_chk2 : ∀ A < 81, 54 ≤ A → ∀ i < 16, ∀ j < 16,
    (spinM 9 16 gam9 1 one false).gen A j i + (spinM 9 16 gam9 1 one false).gen A i j = 0 := by
  decide +kernel

theorem rm_B4_spin : RoleModel (.B 4) [0, 0, 0, 1] true 16 :=
  cov_rm (M := spinM 9 16 gam9 1 one false) rfl ⟨rfl, rfl, by simp, fun A hA => cov_pres_one
    (fun i hi j hj => if h1 : A < 27 then cov_spin9_chk0 A h1 (by omega) i hi j hj
      else if h2 : A < 54 then cov_spin9_chk1 A h2 (by omega) i hi j hj
      else cov_spin9_chk2 A hA (by omega) i hi j hj)⟩ rfl

end N2.HU
