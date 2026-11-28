import N2Classification.Higgsless.Classify.Search
import N2Classification.Higgsless.Classify.BigPl
import N2Classification.Higgsless.Arms.Fill

/-!
# The path automaton (`arm_`)

Reading an `A`-shaped flavor-free member from one end, the state at vertex `a` is
`(K a, R, rl, pso4, fl)`: the kind, the budget left after the left edge, the irrep of `a` on the
left edge (`none` at the first vertex), whether `a − 1` is the `so4` node, and the `D̃` flag
(`fl`: some earlier interior `USp` vertex `x` with a large/leaf `½□` residual, single role, real
neighbours, and a chain of single-role non-`so4` vertices from `x` to `a`, none of them an `SO(8)`
before `a`: the flag does not pass through an `SO(8)`, so that a detected `D̃` has no `SO(8)` path
vertex and its `δ` witness needs no triality uniformity, `ArmDt.witness'`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

structure ArmSt where
  K : Kind
  R : Nat
  rl : Option Rep
  pso4 : Bool
  fl : Bool
deriving DecidableEq, Repr

def arm_isC : Kind → Bool
  | .fac (.C _) => true
  | _ => false

def arm_isD4 (K : Kind) : Bool := K == .fac (.D 4)

/-- Single role at the current vertex (left irrep `rl`, right irrep `iu`). -/
def arm_nm (K : Kind) (rl : Option Rep) (iu : Rep) : Bool :=
  match rl with
  | none => true
  | some r => roleOf K r == roleOf K iu

/-- A valid end of a `D̃` chain at the current vertex (residual `r`, right irrep `iu`). -/
def arm_leaf (st : ArmSt) (iu : Rep) (r : Nat) (K' : Kind) : Bool :=
  arm_isC st.K && iu == .F && clLeafOK st.K r && arm_nm st.K st.rl iu && st.rl.isSome &&
    !st.pso4 && !aff_isSo4 K'

/-- Result of a transition: a new state, or a detected `D̃` (`none`). -/
def arm_next (st : ArmSt) (iu : Rep) (K' : Kind) (iv : Rep) : Option ArmSt :=
  let r := st.R - ell st.K iu * dim K' iv
  if st.fl && arm_leaf st iu r K' then none
  else some ⟨K', budget K' - ell K' iv * dim st.K iu, some iv, aff_isSo4 st.K,
    (st.fl && arm_nm st.K st.rl iu && !aff_isSo4 st.K && !aff_isSo4 K' && !arm_isD4 st.K) ||
      arm_leaf st iu r K'⟩

/-- The transition is allowed (edge validity, costs, residual test at the current vertex). -/
def arm_ok (B : Nat) (st : ArmSt) (iu : Rep) (K' : Kind) (iv : Rep) : Bool :=
  decide (aff_lab K' ≤ B) && aff_eok st.K iu K' iv &&
    decide (ell st.K iu * dim K' iv ≤ st.R) && decide (ell K' iv * dim st.K iu ≤ budget K') &&
    clResOK st.K (st.R - ell st.K iu * dim K' iv) && armFF st.K (st.R - ell st.K iu * dim K' iv)

/-- All allowed transitions (`none` = a `D̃` found). -/
def arm_step (B : Nat) (st : ArmSt) : List (Option ArmSt) :=
  (aff_reps st.K).flatMap fun iu => (aff_kinds B).flatMap fun K' =>
    (aff_reps K').filterMap fun iv =>
      if arm_ok B st iu K' iv then some (arm_next st iu K' iv) else none

def arm_start (B : Nat) : List ArmSt := (aff_kinds B).map fun K => ⟨K, budget K, none, false, false⟩

def arm_acc (st : ArmSt) : Bool := clResOK st.K st.R && armFF st.K st.R

end N2.HU
