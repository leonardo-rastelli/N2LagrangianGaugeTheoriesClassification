import N2Classification.Higgsless.Upper.Lemmas

/-!
# `RoleModel`: the per-irrep facts the bridge needs at a node

`RoleModel f w so d`: the irrep `w` of the factor `f` is modelled (`irrepOf f w = some M`) by a
model of dimension `d`, whose form is `δ` (`so = true`, `asym = false`) or the standard
symplectic `Jm` (`so = false`, `asym = true`) on `d × d`, and whose spanning set
(`A < ng f`) preserves that form. This is what a node of an orthosymplectic quiver `Γ`
(`Γ.so v = so`, `Γ.dim v = d`) placed at a factor `f` acting through `w` requires
(`QModel.ndim/nform/npres`, `Upper/Realize.lean`).

(A two-factor `SO(4) = SU(2) × SU(2)` node will get a separate predicate; `RoleModel` is the
one-factor case.)
-/

namespace N2.HU
open N2.HW Semisimple

/-- The form of an orthosymplectic node. -/
def nodeForm (so : Bool) : Mat GI := if so then one else Jm

/-- **Per-irrep node facts.** -/
def RoleModel (f : Factor) (w : List Nat) (so : Bool) (d : Nat) : Prop :=
  ∃ M : IrrepModel, irrepOf f w = some M ∧ M.d = d ∧ M.asym = !so ∧
    MEq d d M.form (nodeForm so) ∧
    ∀ A < ng f, MEq d d (madd (mmul d (tp (M.gen A)) (nodeForm so))
      (mmul d (nodeForm so) (M.gen A))) (fun _ _ => 0)

end N2.HU
