import N2Classification.Higgsless.Upper.Checks.ExSpin

/-!
# Kernel checks of the `USp(6)` model on `14′ = Λ³₀ℂ⁶` (`lam3M`, `ex_`, branch `ub-exotic`)

* (a) `ex_spBr_i_j`: the brackets of the spanning set `T_(i,j) = Jm (e_ij + e_ji)`,
  `[T_ij, T_kl] = J_jk T_il + J_jl T_ik + J_ik T_jl + J_il T_jk` (the structure constants of `sp(6)`
  in this spanning set, read off the defining representation `spGen`, which is faithful; checked
  numerically in `scripts/exotic/`), hold in `lam3M` for all `i, j, k, l < 6`: `lam3M` is a
  representation of `sp(6)`.  (The same check on the defining representation is cheap in floating
  point but memory-heavy in the kernel, and is not repeated here.)
* (b) `ex_lam3_wt`: the Cartan elements `T_(2i,2i+1)` (`diag(+1 on eᵢ, −1 on fᵢ)` in the defining
  representation) are diagonal on `14′` with the weights `±e₀ ± e₁ ± e₂` (8) and `±eᵢ` (6): the
  character of `Λ³₀ = [0,0,1]`.
* (c) `rm_C3_L3`: the form is `Jm`, preserved by every spanning element (`RoleModel`).
-/

set_option Elab.async false

namespace N2.HU
open N2.HW Semisimple

/-- The `sp(2n)` bracket relations with first index `i`, all `j, k, l < N`, on the table `t`. -/
def exSpBrB (N d : Nat) (t : List (List (List GI))) (i j : Nat) : Bool :=
  (List.range N).all fun k => (List.range N).all fun l =>
    let g := fun a b => t.getD (N * a + b) []
    lzip (· - ·) (lmul d (g i j) (g k l)) (lmul d (g k l) (g i j)) ==
      lzip (· + ·) (lzip (· + ·) (lsc (Jm j k) (g i l)) (lsc (Jm j l) (g i k)))
        (lzip (· + ·) (lsc (Jm i k) (g j l)) (lsc (Jm i l) (g j k)))

theorem ex_spBr_0_0 : exSpBrB 6 14 lam3Tab 0 0 = true := by decide +kernel
theorem ex_spBr_0_1 : exSpBrB 6 14 lam3Tab 0 1 = true := by decide +kernel
theorem ex_spBr_0_2 : exSpBrB 6 14 lam3Tab 0 2 = true := by decide +kernel
theorem ex_spBr_0_3 : exSpBrB 6 14 lam3Tab 0 3 = true := by decide +kernel
theorem ex_spBr_0_4 : exSpBrB 6 14 lam3Tab 0 4 = true := by decide +kernel
theorem ex_spBr_0_5 : exSpBrB 6 14 lam3Tab 0 5 = true := by decide +kernel
theorem ex_spBr_1_0 : exSpBrB 6 14 lam3Tab 1 0 = true := by decide +kernel
theorem ex_spBr_1_1 : exSpBrB 6 14 lam3Tab 1 1 = true := by decide +kernel
theorem ex_spBr_1_2 : exSpBrB 6 14 lam3Tab 1 2 = true := by decide +kernel
theorem ex_spBr_1_3 : exSpBrB 6 14 lam3Tab 1 3 = true := by decide +kernel
theorem ex_spBr_1_4 : exSpBrB 6 14 lam3Tab 1 4 = true := by decide +kernel
theorem ex_spBr_1_5 : exSpBrB 6 14 lam3Tab 1 5 = true := by decide +kernel
theorem ex_spBr_2_0 : exSpBrB 6 14 lam3Tab 2 0 = true := by decide +kernel
theorem ex_spBr_2_1 : exSpBrB 6 14 lam3Tab 2 1 = true := by decide +kernel
theorem ex_spBr_2_2 : exSpBrB 6 14 lam3Tab 2 2 = true := by decide +kernel
theorem ex_spBr_2_3 : exSpBrB 6 14 lam3Tab 2 3 = true := by decide +kernel
theorem ex_spBr_2_4 : exSpBrB 6 14 lam3Tab 2 4 = true := by decide +kernel
theorem ex_spBr_2_5 : exSpBrB 6 14 lam3Tab 2 5 = true := by decide +kernel
theorem ex_spBr_3_0 : exSpBrB 6 14 lam3Tab 3 0 = true := by decide +kernel
theorem ex_spBr_3_1 : exSpBrB 6 14 lam3Tab 3 1 = true := by decide +kernel
theorem ex_spBr_3_2 : exSpBrB 6 14 lam3Tab 3 2 = true := by decide +kernel
theorem ex_spBr_3_3 : exSpBrB 6 14 lam3Tab 3 3 = true := by decide +kernel
theorem ex_spBr_3_4 : exSpBrB 6 14 lam3Tab 3 4 = true := by decide +kernel
theorem ex_spBr_3_5 : exSpBrB 6 14 lam3Tab 3 5 = true := by decide +kernel
theorem ex_spBr_4_0 : exSpBrB 6 14 lam3Tab 4 0 = true := by decide +kernel
theorem ex_spBr_4_1 : exSpBrB 6 14 lam3Tab 4 1 = true := by decide +kernel
theorem ex_spBr_4_2 : exSpBrB 6 14 lam3Tab 4 2 = true := by decide +kernel
theorem ex_spBr_4_3 : exSpBrB 6 14 lam3Tab 4 3 = true := by decide +kernel
theorem ex_spBr_4_4 : exSpBrB 6 14 lam3Tab 4 4 = true := by decide +kernel
theorem ex_spBr_4_5 : exSpBrB 6 14 lam3Tab 4 5 = true := by decide +kernel
theorem ex_spBr_5_0 : exSpBrB 6 14 lam3Tab 5 0 = true := by decide +kernel
theorem ex_spBr_5_1 : exSpBrB 6 14 lam3Tab 5 1 = true := by decide +kernel
theorem ex_spBr_5_2 : exSpBrB 6 14 lam3Tab 5 2 = true := by decide +kernel
theorem ex_spBr_5_3 : exSpBrB 6 14 lam3Tab 5 3 = true := by decide +kernel
theorem ex_spBr_5_4 : exSpBrB 6 14 lam3Tab 5 4 = true := by decide +kernel
theorem ex_spBr_5_5 : exSpBrB 6 14 lam3Tab 5 5 = true := by decide +kernel

/-- The weights of `14′` (coordinates on `e₀, e₁, e₂`), in the basis order. -/
def exLam3Wts : List (List Int) :=
  [[1, 1, 1], [-1, -1, -1], [1, 1, -1], [-1, -1, 1], [1, -1, 1], [-1, 1, -1], [1, -1, -1],
   [-1, 1, 1], [1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]]

theorem ex_lam3_wt : (List.range 14).all (fun r => (List.range 3).all fun k => (List.range 14).all
    fun s => lam3M.gen (6 * (2 * k) + (2 * k + 1)) r s ==
      if r = s then (⟨(exLam3Wts.getD r []).getD k 0, 0⟩ : GI) else 0) = true := by decide +kernel

theorem ex_lam3_form : exFormB lam3M 0 36 = true := by decide +kernel

theorem rm_C3_L3 : RoleModel (.C 3) [0, 0, 1] false 14 :=
  cov_rm (M := lam3M) rfl
    ⟨rfl, rfl, fun _ => rfl, fun A hA => cov_pres_J (by decide) (by
      have := exFormB_ok ex_lam3_form A (by simpa [ng] using hA)
      simpa [show lam3M.d = 14 from rfl] using this)⟩ rfl

end N2.HU
