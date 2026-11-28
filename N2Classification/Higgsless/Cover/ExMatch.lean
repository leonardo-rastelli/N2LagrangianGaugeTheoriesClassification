import N2Classification.Higgsless.Upper.Local
import N2Classification.Higgsless.Witness.ExLocal

/-!
# The local F-terms of the `V` and `W` certificates (kernel checks, `ex_`)

`exV_match χ`: for the `½32_s` (`χ = false`) / `½32_c` (`χ = true`) of `SO(12)` with value
`exVy = e₀ − 2i e₁`, `Ω(y, ρ(T_A) y) = ⟨T_A, Λ⟩` for all 144 spanning elements, `Λ = exΛ χ` the
moment map to be cancelled at the `SO(12)` node of `exV χ`.  `exW_match`: the same for the `½14′`
of `USp(6)` (`exWy = e₀ − 2 e₁`, `Λ = exΛW`, pairing `Jm T_A`).
-/

set_option Elab.async false

namespace N2.HU
open N2.HW

/-! ## The local F-terms (kernel checks) -/

/-- The value of the local `½32` (`y = e₀ − 2i e₁`). -/
def exVy (r : Nat) : GI := if r = 0 then 1 else if r = 1 then ⟨0, -2⟩ else 0

/-- The local spinor model of chirality `χ`. -/
def exVM (χ : Bool) : IrrepModel :=
  if χ then fockM 12 6 fockC12Base fockC12Cp else fockM 12 6 fockS12Base fockS12Cp

theorem exV_match_red (χ : Bool) : ∀ A < 144, fro 12 (vecGen 12 A) (exΛ χ) =
    fsum 2 fun r => fsum 32 fun t => exVy r * (exVM χ).form r t *
      fsum 2 fun s => (exVM χ).gen A t s * exVy s := by
  cases χ <;> decide +kernel

theorem exV_match (χ : Bool) : ∀ A < 144, fro 12 (vecGen 12 A) (exΛ χ) = locVal (exVM χ) exVy A := by
  intro A hA
  rw [exV_match_red χ A hA, locVal_supp _ _ _ (k := 2) (by cases χ <;> decide)
    (fun r hr => by unfold exVy; rw [if_neg (by omega), if_neg (by omega)])]
  cases χ <;> rfl

/-- The value of the local `½14′` (`y = e₀ − 2 e₁`). -/
def exWy (r : Nat) : GI := if r = 0 then 1 else if r = 1 then -2 else 0

theorem exW_match_red : ∀ A < 36, fro 6 (mmul 6 Jm (spGen 6 A)) exΛW =
    fsum 2 fun r => fsum 14 fun t => exWy r * lam3M.form r t *
      fsum 2 fun s => lam3M.gen A t s * exWy s := by
  decide +kernel

theorem exW_match : ∀ A < 36, fro 6 (mmul 6 Jm (spGen 6 A)) exΛW = locVal lam3M exWy A := by
  intro A hA
  rw [exW_match_red A hA, locVal_supp _ _ _ (k := 2) (by decide)
    (fun r hr => by unfold exWy; rw [if_neg (by omega), if_neg (by omega)])]
  rfl

end N2.HU
