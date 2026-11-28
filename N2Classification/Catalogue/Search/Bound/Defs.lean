import N2Classification.Catalogue.Search.Bound.Step
import N2Classification.Catalogue.Search.Tab14

/-!
# Large root labels: the invariant of subtrees hanging from a generic vertex of label `≥ 11`

For a subtree `S` with summary `(y, ok, D, D')` hanging from a parent of kind `kp` and label
`yp`, put `E = D'·yp − D·y` (the slack term of the identity `D·y + E = D'·yp`).

**`bnd_inv kp yp s`**: `S` is of finite type and either
* `A`-type: `D = n + 1`, `D' = n` (`1 ≤ n ≤ yp + 2`) and `E ≤ ε(kp, n)`, where `ε = 2` if (`kp` is `SO` and
  `n` odd) or (`kp` is `USp` and `n` even), else `0`; or
* `D`-type: `D = D' = 4` and `E ≤ 8`.

The low part (child label `≤ 10`) is a kernel check on the canonical entry states
`bnd_cst kc pc rb b` (`br_congr`), one search step over the memo table `tab14`.
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

/-- Type of a kind: `0` SU, `1` SO, `2` USp, `3` other. -/
def bnd_ty : Kind → Nat
  | .fac (.A _) => 0
  | .fac (.B _) => 1
  | .fac (.D _) => 1
  | .fac (.C _) => 2
  | _ => 3

/-- The allowance `ε(kp, n)`. -/
def bnd_eps (kp : Kind) (n : Nat) : Int :=
  if bnd_ty kp = 1 then (if n % 2 = 1 then 2 else 0)
  else if bnd_ty kp = 2 then (if n % 2 = 0 then 2 else 0) else 0

theorem bnd_eps_le (kp : Kind) (n : Nat) : bnd_eps kp n ≤ 2 := by
  unfold bnd_eps; split <;> (try split) <;> (try split) <;> omega

theorem bnd_eps_nonneg (kp : Kind) (n : Nat) : 0 ≤ bnd_eps kp n := by
  unfold bnd_eps; split <;> (try split) <;> (try split) <;> omega

/-- **The invariant** (Boolean form). -/
def bnd_inv (kp : Kind) (yp : Nat) (s : Sm) : Bool :=
  s.ok && ((s.D == s.P + 1 && decide (1 ≤ s.P) && decide (s.P ≤ (yp : Int) + 2) &&
      decide (s.P * (yp : Int) - s.D * (s.y : Int) ≤ bnd_eps kp s.P.toNat)) ||
    (s.D == 4 && s.P == 4 && decide (4 * (yp : Int) - 4 * (s.y : Int) ≤ 8)))

/-- The canonical entry state below a generic parent. -/
def bnd_cst (kc : Kind) (pc : Nat) (rb : Rep) (b : Bool) : St :=
  ⟨kc, pc, [(rb, if b then .fac (.C 6) else .fac (.D 7), .F)], 11, false, false⟩

/-- Generic parents of label `11 … 40`. -/
def bnd_par : List Kind := (kindsUpTo 40).filter fun k => 11 ≤ minLabel k

/-- The entry check for one parent. -/
def bnd_chkP (kp : Kind) : Bool :=
  (kindsUpTo 10).all fun kc => (edgeOpts kp kc).all fun e =>
    let pc := cost kc e.2.1 kp e.1 e.2.2
    !(decide (pc ≤ budget kc)) ||
      (let st := bnd_cst kc pc e.2.1 (uspGe2 kp e.1)
       closedAt tab14.dom st && (stepS tab14.T st).all (bnd_inv kp (minLabel kp)))

end Search
end Catalogue
end N2
