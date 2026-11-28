import N2Classification.Higgsless.Upper.Tables
import N2Classification.Higgsless.Upper.TablesEx
import N2Classification.Higgsless.Upper.TablesHs
import N2Classification.Higgsless.Witness.Spin
import N2Classification.Semisimple.Defs
import N2Classification.Semisimple.BTList
import N2Classification.Families.Defs

/-!
# Explicit models of the irreps that occur in flavor-free contents

For every simple factor `f` we fix a finite **spanning set** `T_A` (`A < ng f`) of its Lie
algebra `𝔤_f` (redundant: `T_{(i,j)}` and `T_{(j,i)} = -T_{(i,j)}` are both listed), and for each
modelled irrep `w` of `f` an `IrrepModel`: its dimension `d`, the matrices `ρ_w(T_A)` (`gen A`,
`d × d`, entries in `ℤ[i]`) and an invariant non-degenerate bilinear form `B_w` (`form`):
`δ` (`asym = false`, orthogonal irreps) or the standard symplectic form `Jm` (`asym = true`,
pseudoreal irreps), except for `su3adM` (Killing/6), `vs16M` and `lam48M` (integral
antisymmetric forms that are not `Jm`; `Upper/Checks/ExHs.lean`).

**Spanning sets.**
* `so`-type factors (`SO(N)`: `B n`, `D n`; `SU(2) ≅ SO(3)`; `SU(4) ≅ SO(6)`;
  `USp(4) ≅ SO(5)`, i.e. `C 2` as well): `T_{(i,j)} = 2 (e_{ij} - e_{ji})` in the vector
  representation, `A = N i + j`, `i, j < N` (`vecM N`).
* `C n`, `n ≠ 2`: `T_{(i,j)} = Jm (e_{ij} + e_{ji})` in the defining representation (`spM n`).

**Models.**
| factor | weight | model | `d` | form |
|---|---|---|---|---|
| `A 1` | `[1]` | `spinM 3 gam3 1`: `T_{ij} ↦ σᵢσⱼ` | 2 | `J` |
| `A 1` | `[2]` | `vecM 3` | 3 | `δ` |
| `A 3` | `[0,1,0]` | `vecM 6` (`Λ²` of `SU(4)` = vector of `SO(6)`) | 6 | `δ` |
| `B n` | `ω₀` | `vecM (2n+1)` | `2n+1` | `δ` |
| `B 2`, `C 2` | `[0,1]`, `[1,0]` | `spinM 5 gam5 1` (`USp(4)` on `4`) | 4 | `J` |
| `C 2` | `[0,1]` | `vecM 5` (`5` of `USp(4)`) | 5 | `δ` |
| `B 3` | `[0,0,1]` | `T_{ij} ↦ -LᵢLⱼ` (octonions, `Witness/Spin.lean`) | 8 | `δ` |
| `B 4` | `[0,0,0,1]` | `spinM 9 gam9 1` | 16 | `δ` |
| `C n` | `ω₀` | `spM n` | `2n` | `J` |
| `D n` | `ω₀` | `vecM (2n)` | `2n` | `δ` |
| `D 4` | `[0,0,0,1]`, `[0,0,1,0]` | half-spinors `8₊`, `8₋` of `Cl(8)` | 8 | `δ` |
| `G₂` | `[1,0]` | `g2M` (`g₂ = Der 𝕆 ⊂ so(7)`, spanning set `3π(2(e_ij−e_ji))`) | 7 | `δ` |
| `A 2` | `[1,1]` | `su3adM` (adjoint, Chevalley basis) | 8 | Killing/6 |
| `D 6` | `[0,0,0,0,0,1]`, `[0,0,0,0,1,0]` | `32_s`, `32_c`: Fock spinors (`fockM`, branch `ub-exotic`) | 32 | `J` |
| `B 5` | `[0,0,0,0,1]` | `32`: Fock spinor of `Cl(11)` (`fockM`) | 32 | `J` |
| `C 3` | `[0,0,1]` | `14′ = Λ³₀`: `lam3M` (weight basis, table `lam3Tab`) | 14 | `J` |
| `B 2`, `C 2` | `[1,1]` | `16`: `vs16M` (gamma-traceless vector-spinors in `5 ⊗ 4`) | 16 | `δ ⊗ J` restricted |
| `C 4` | `[0,0,1,0]` | `48 = Λ³₀ℂ⁸`: `lam48M` (sparse table `lam48Tab`) | 48 | `∧³ J` restricted |
| any | `0` | trivial | 1 | `1` |

Every other irrep (complex irreps, exceptional factors other than `G₂`, …) is *not
modelled*: `irrepOf` returns `none`, and `HasHiggsWitness` (`Upper/Defs.lean`) forces such hypers
to vanish.  This keeps the definition sound for every content.

The facts that make the models faithful are kernel-checked in `Upper/Checks.lean` (files
`Upper/Checks/C*.lean`): they are representations of the same Lie algebra (bracket relations
against the vector representation; `g₂ = Der 𝕆` derivation and rank checks; `sl(3)` Jacobi), and
they are the irreps with the stated highest weights (characters of a generic Cartan element).
Form preservation is `RoleModel` (`Cover/Models.lean`, branch `hl-cover`).  The `D 4` half-spinor labels follow the
weights: with Cartan `T_{(2k, 2k+1)}`, `8₊` has the weights `½(±1,±1,±1,±1)` with an even number
of minus signs (`ω₄ = [0,0,0,1]`), `8₋` an odd number (`ω₃ = [0,0,1,0]`); the opposite convention
differs by the outer automorphism of `O(8)` that fixes the vector, which maps every witness to a
witness.
-/

namespace N2.HU
open N2.HW Semisimple

/-- A model of an irrep of a simple factor. -/
structure IrrepModel where
  d : Nat
  gen : Nat → Mat GI
  form : Mat GI
  asym : Bool

/-- Entry of a table of matrices. -/
def tget (t : List (List (List GI))) (k r s : Nat) : GI := ((t.getD k []).getD r []).getD s 0

/-- The trivial representation. -/
def trivM : IrrepModel := ⟨1, fun _ _ _ => 0, fun _ _ => 1, false⟩

/-- Vector of `so(N)`: `T_{(i,j)} = 2 (e_{ij} - e_{ji})`, `A = N i + j`. -/
def vecGen (N A : Nat) : Mat GI := fun r s =>
  if A / N ≠ A % N ∧ r = A / N ∧ s = A % N then 2
  else if A / N ≠ A % N ∧ r = A % N ∧ s = A / N then -2 else 0

def vecM (N : Nat) : IrrepModel := ⟨N, vecGen N, one, false⟩

/-- Spinor-type model from Clifford generators `γ` (a table): `T_{(i,j)} ↦ σ γᵢγⱼ` (`i ≠ j`). -/
def spinM (N d : Nat) (γ : List (List (List GI))) (σ : GI) (form : Mat GI) (asym : Bool) :
    IrrepModel :=
  ⟨d, fun A r s => if A / N = A % N then 0 else
      σ * fsum d (fun l => tget γ (A / N) r l * tget γ (A % N) l s), form, asym⟩

/-- `Spin(7)` on `8`: `T_{(i,j)} ↦ -LᵢLⱼ` (octonions). -/
def spin7M : IrrepModel :=
  ⟨8, fun A r s => if A / 7 = A % 7 then 0 else
      -fsum 8 (fun l => (⟨((List.getD Lraw (A / 7) []).getD r []).getD l 0, 0⟩ : GI) *
        ⟨((List.getD Lraw (A % 7) []).getD l []).getD s 0, 0⟩), one, false⟩

/-- `D 4` half-spinors (tables of the generators). -/
def d4M (t : List (List (List GI))) : IrrepModel := ⟨8, fun A r s => tget t A r s, one, false⟩

/-- `sp(2n)`: `T_{(i,j)} = Jm (e_{ij} + e_{ji})`, `A = 2n i + j`. -/
def spGen (N A : Nat) : Mat GI := fun r s =>
  (if s = A % N then Jm r (A / N) else 0) + (if s = A / N then Jm r (A % N) else 0)

def spM (n : Nat) : IrrepModel := ⟨2 * n, spGen (2 * n), Jm, true⟩

/-- `G₂ ⊂ SO(7)` on `7`: the spanning set `3 π(2(e_ij − e_ji))` of `g₂` (`π`: projection
`so(7) → g₂`), so the F-term is the projection of the `so(7)` moment map onto `g₂`. -/
def g2M : IrrepModel := ⟨7, fun A r s => tget g2gen A r s, one, false⟩

/-- `SU(3)` adjoint: `ad` of the Chevalley basis, invariant form Killing/6. -/
def su3adM : IrrepModel := ⟨8, fun A r s => tget su3ad A r s, fun r s => tget su3K 0 r s, false⟩

/-! ### Exotic local irreps (branch `ub-exotic`, `Upper/TablesEx.lean`) -/

/-- Number of set bits of `S` among the first `k`. -/
def exPopBelow (S k : Nat) : Nat := ((List.range k).filter fun l => S / 2 ^ l % 2 = 1).length

/-- **Fock Clifford generators**: `γᵢ |S⟩ = c |S'⟩` on `Λ(ℂⁿ)` (`i < 2n`: `γ_{2k} = a_k + a_k†`,
`γ_{2k+1} = i (a_k† − a_k)`; `i = 2n`: `(−1)^{|S|}`). -/
def exGam (n i S : Nat) : Nat × GI :=
  if i = 2 * n then (S, if exPopBelow S n % 2 = 0 then 1 else -1) else
    let k := i / 2
    let sg : GI := if exPopBelow S k % 2 = 0 then 1 else -1
    let occ := S / 2 ^ k % 2 = 1
    let T := if occ then S - 2 ^ k else S + 2 ^ k
    if i % 2 = 0 then (T, sg) else (T, if occ then -(GI.I * sg) else GI.I * sg)

/-- Mask of the basis vector `r` of a Fock model (`2p`: `base p`, `2p + 1`: its complement). -/
def fockMask (n : Nat) (base : List Nat) (r : Nat) : Nat :=
  if r % 2 = 0 then base.getD (r / 2) 0 else (2 ^ n - 1) - base.getD (r / 2) 0

/-- Coefficient of the basis vector `r` (`±1`). -/
def fockCoef (cp : List Int) (r : Nat) : GI := if r % 2 = 0 then 1 else ⟨cp.getD (r / 2) 1, 0⟩

/-- `ρ(T_(i,j))_{rs} = (γᵢγⱼ)_{rs}` in the basis `fockMask`/`fockCoef` (`A = N i + j`). -/
def fockGen (N n : Nat) (base : List Nat) (cp : List Int) (A r s : Nat) : GI :=
  if A / N = A % N then 0 else
    let p1 := exGam n (A % N) (fockMask n base s)
    let p2 := exGam n (A / N) p1.1
    if p2.1 = fockMask n base r then fockCoef cp s * p1.2 * p2.2 * fockCoef cp r else 0

/-- **Fock spinor model** (`Spin(12)` `32_s`/`32_c`, `Spin(11)` `32`), form `Jm`. -/
def fockM (N n : Nat) (base : List Nat) (cp : List Int) : IrrepModel :=
  ⟨2 * base.length, fockGen N n base cp, Jm, true⟩

/-- `USp(6)` on `14′ = Λ³₀ℂ⁶`, form `Jm`. -/
def lam3M : IrrepModel := ⟨14, fun A r s => tget lam3Tab A r s, Jm, true⟩

/-- Entry of a sparse table of integer matrices (rows of `(column, entry)`). -/
def sget (t : List (List (List (Nat × Int)))) (k r s : Nat) : GI :=
  ⟨(((t.getD k []).getD r []).lookup s).getD 0, 0⟩

/-- `USp(4) = Spin(5)` on the `16 = [1,1]`: gamma-traceless vector-spinors (`Upper/TablesHs.lean`). -/
def vs16M : IrrepModel :=
  ⟨16, fun A r s => tget vs16Tab A r s, fun r s => tget [vs16Form] 0 r s, true⟩

/-- `USp(8)` on the `48 = Λ³₀ℂ⁸` (`Upper/TablesHs.lean`). -/
def lam48M : IrrepModel :=
  ⟨48, fun A r s => sget lam48Tab A r s, fun r s => sget [lam48Form] 0 r s, true⟩

/-- Size of the spanning set of `𝔤_f` (`0`: no modelled non-trivial irrep). -/
def ng : Factor → Nat
  | .A 1 => 9
  | .A 2 => 8
  | .A 3 => 36
  | .B n => (2 * n + 1) * (2 * n + 1)
  | .C n => if n = 2 then 25 else (2 * n) * (2 * n)
  | .D n => (2 * n) * (2 * n)
  | .G2 => 49
  | _ => 0

/-- **The modelled irreps.** -/
def irrepOf (f : Factor) (w : List Nat) : Option IrrepModel :=
  if w.all (· == 0) then some trivM else
  match f with
  | .A 1 => if w = [1] then some (spinM 3 2 gam3 1 Jm true)
            else if w = [2] then some (vecM 3) else none
  | .A 2 => if w = [1, 1] then some su3adM else none
  | .A 3 => if w = [0, 1, 0] then some (vecM 6) else none
  | .B n => if w = ω n 0 then some (vecM (2 * n + 1))
            else if n = 2 ∧ w = [0, 1] then some (spinM 5 4 gam5 1 Jm true)
            else if n = 3 ∧ w = [0, 0, 1] then some spin7M
            else if n = 4 ∧ w = [0, 0, 0, 1] then some (spinM 9 16 gam9 1 one false)
            else if n = 5 ∧ w = [0, 0, 0, 0, 1] then some (fockM 11 5 fockB11Base fockB11Cp)
            else if n = 2 ∧ w = [1, 1] then some vs16M
            else none
  | .C n => if n = 2 then
              (if w = [1, 0] then some (spinM 5 4 gam5 1 Jm true)
               else if w = [0, 1] then some (vecM 5)
               else if w = [1, 1] then some vs16M else none)
            else if w = ω n 0 then some (spM n)
            else if n = 3 ∧ w = [0, 0, 1] then some lam3M
            else if n = 4 ∧ w = [0, 0, 1, 0] then some lam48M else none
  | .D n => if w = ω n 0 then some (vecM (2 * n))
            else if n = 4 ∧ w = [0, 0, 0, 1] then some (d4M d4p)
            else if n = 4 ∧ w = [0, 0, 1, 0] then some (d4M d4m)
            else if n = 6 ∧ w = [0, 0, 0, 0, 0, 1] then some (fockM 12 6 fockS12Base fockS12Cp)
            else if n = 6 ∧ w = [0, 0, 0, 0, 1, 0] then some (fockM 12 6 fockC12Base fockC12Cp)
            else none
  | .G2 => if w = [1, 0] then some g2M else none
  | _ => none

end N2.HU
