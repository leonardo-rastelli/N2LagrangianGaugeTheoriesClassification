import N2Classification.ClassicalData
import N2Classification.ExceptionalData
import N2Classification.Families.Defs

/-!
# [BT] Tables 3–4 as a decidable predicate

**Simple factors** are named by `Factor` (`A n = 𝔰𝔲(n+1)`, `B n = 𝔰𝔬(2n+1)`, `C n = 𝔲𝔰𝔭(2n)`,
`D n = 𝔰𝔬(2n)`, exceptional), with the admissible ranks `A₁…`, `B₂…`, `C₂…`, `D₄…`
(`Factor.Adm`). Both `B 2` and `C 2` are allowed (`𝔰𝔬(5) ≅ 𝔲𝔰𝔭(4)` with the two labellings).

**Roles.** [BT] name representations by the classical group they are the defining
representation of. Because of the low-rank coincidences `𝔰𝔲(2) = 𝔲𝔰𝔭(2) = 𝔰𝔬(3)`,
`𝔰𝔲(4) = 𝔰𝔬(6)`, `𝔰𝔬(5) = 𝔲𝔰𝔭(4)` and `SO(8)` triality, one labelled representation can play
several roles (`roles`):

| role | realised by |
|---|---|
| `suF N` (□ of `SU(N)`) | `A n`: `ω₁`, `ωₙ` (`N = n+1`) |
| `uspF m` (□ of `USp(2m)`) | `C m`: `ω₁`; `A 1`: `ω₁`; `B 2`: `ω₂` |
| `soV N` (vector of `SO(N)`) | `B n`: `ω₁` (`N = 2n+1`); `D n`: `ω₁` (`N = 2n`); `A 1`: `2ω₁` (`N = 3`); `A 3`: `ω₂` (`N = 6`); `C 2`: `ω₂` (`N = 5`); `D 4`: `ω₃`, `ω₄` (triality) |
| `so7S`, `so9S` | spinors `ω₃` of `B 3`, `ω₄` of `B 4` |
| `g2F` | `7` of `G₂` |
| `su3Adj` | adjoint `ω₁+ω₂` of `A 2` |

**[BT] Table 3** (2-gons), ordered pairs of roles:

* `btFull` (full hypers): `SU(n)×SU(m)`, `n ≤ 2m ∧ m ≤ 2n`; `SU(m)×SO(n)`, `n/2 ≤ m ≤ n−2`;
  `SU(m)×USp(2n)`, `n ≤ m ≤ 2n+2`; `USp(2m)×USp(2n)`, `|m−n| ≤ 1`; `SO(7)_S×SU(n)`, `n = 4, 5`;
  `G₂×SU(4)`.
* `btHalf` (half-hypers): `SO(n)×USp(2m)`, `n−4 ≤ 4m ∧ 2m ≤ 2n−4`; `SO(7)_S×USp(2m)`,
  `1 ≤ m ≤ 5`; `G₂×USp(2m)`, `1 ≤ m ≤ 4`; `SU(3)_adj×SU(2)`; `SO(9)_S×USp(6)`.

A *full* hyper in a pseudoreal representation is two half-hypers, so `btPairOK` accepts the
`btHalf` rows for full hypers too.

**[BT] Table 4** (3-gons): `SU(2)³` and `SU(2)²×USp(4)` (`btTripleOK`); no 4-gons.
-/

namespace N2
namespace Semisimple

inductive Factor
  | A (n : Nat) | B (n : Nat) | C (n : Nat) | D (n : Nat)
  | G2 | F4 | E6 | E7 | E8
deriving Repr, DecidableEq

namespace Factor

/-- The data of the factor. -/
def data : Factor → SimpleData
  | A n => N2.A n | B n => N2.B n | C n => N2.C n | D n => N2.D n
  | G2 => N2.G2 | F4 => N2.F4 | E6 => N2.E6 | E7 => N2.E7 | E8 => N2.E8

/-- Admissible ranks. -/
def Adm : Factor → Prop
  | A n => 1 ≤ n | B n => 2 ≤ n | C n => 2 ≤ n | D n => 4 ≤ n
  | _ => True

end Factor

inductive Role
  | suF (N : Nat) | uspF (m : Nat) | soV (N : Nat) | so7S | so9S | g2F | su3Adj
deriving Repr, DecidableEq

/-- The roles a labelled irrep plays in [BT]'s tables. -/
def roles : Factor → List Nat → List Role
  | .A n, w =>
      (if w = ω n 0 ∨ w = ω n (n - 1) then [.suF (n + 1)] else []) ++
      (if n = 1 ∧ w = [1] then [.uspF 1] else []) ++
      (if n = 1 ∧ w = [2] then [.soV 3] else []) ++
      (if n = 3 ∧ w = [0, 1, 0] then [.soV 6] else []) ++
      (if n = 2 ∧ w = [1, 1] then [.su3Adj] else [])
  | .B n, w =>
      (if w = ω n 0 then [.soV (2 * n + 1)] else []) ++
      (if n = 2 ∧ w = [0, 1] then [.uspF 2] else []) ++
      (if n = 3 ∧ w = [0, 0, 1] then [.so7S] else []) ++
      (if n = 4 ∧ w = [0, 0, 0, 1] then [.so9S] else [])
  | .C n, w =>
      (if w = ω n 0 then [.uspF n] else []) ++
      (if n = 2 ∧ w = [0, 1] then [.soV 5] else [])
  | .D n, w =>
      (if w = ω n 0 then [.soV (2 * n)] else []) ++
      (if n = 4 ∧ (w = [0, 0, 1, 0] ∨ w = [0, 0, 0, 1]) then [.soV 8] else [])
  | .G2, w => if w = [1, 0] then [.g2F] else []
  | _, _ => []

/-- [BT] Table 3, full hypers (ordered). -/
def btFull : Role → Role → Bool
  | .suF n, .suF m => n ≤ 2 * m && m ≤ 2 * n
  | .suF m, .soV n => n ≤ 2 * m && m + 2 ≤ n
  | .suF m, .uspF n => n ≤ m && m ≤ 2 * n + 2
  | .uspF m, .uspF n => m ≤ n + 1 && n ≤ m + 1
  | .so7S, .suF n => n == 4 || n == 5
  | .g2F, .suF n => n == 4
  | _, _ => false

/-- [BT] Table 3, half-hypers (ordered). -/
def btHalf : Role → Role → Bool
  | .soV n, .uspF m => n ≤ 4 * m + 4 && 2 * m + 4 ≤ 2 * n
  | .so7S, .uspF m => 1 ≤ m && m ≤ 5
  | .g2F, .uspF m => 1 ≤ m && m ≤ 4
  | .su3Adj, .uspF m => m == 1
  | .so9S, .uspF m => m == 3
  | _, _ => false

/-- A hyper in `R_a ⊗ R_b` (full unless `half`) is a 2-gon of [BT] Table 3. -/
def btPairOK (fa : Factor) (wa : List Nat) (fb : Factor) (wb : List Nat) (half : Bool) : Bool :=
  (roles fa wa).any fun ra => (roles fb wb).any fun rb =>
    btHalf ra rb || btHalf rb ra || (!half && (btFull ra rb || btFull rb ra))

def isU1 (r : Role) : Bool := r == .uspF 1
def isU2 (r : Role) : Bool := r == .uspF 2

/-- [BT] Table 4: `SU(2)³` (half or full = two halves) and `SU(2)² × USp(4)` (half). -/
def btTripleOK (fa : Factor) (wa : List Nat) (fb : Factor) (wb : List Nat) (fd : Factor)
    (wd : List Nat) (half : Bool) : Bool :=
  (roles fa wa).any fun ra => (roles fb wb).any fun rb => (roles fd wd).any fun rd =>
    (isU1 ra && isU1 rb && isU1 rd) ||
    (half && ((isU1 ra && isU1 rb && isU2 rd) || (isU1 ra && isU2 rb && isU1 rd) ||
      (isU2 ra && isU1 rb && isU1 rd)))

end Semisimple
end N2
