import N2Classification.Higgsless.Classify.BigPl
import N2Classification.Higgsless.Classify.DtLit

/-!
# Placed `D̃` without uniformity (`cl_`)

The classification of the finite shapes turns a detected placed `D̃` into a Higgs witness.  In
earlier versions this used `D4Uniform`, then the weaker hypothesis `DtOK` ("every placed `D̃` has a
witness").  No hypothesis is needed any more: the `D̃` flag of the path automaton does not pass
through an `SO(8)` (`Arms/Auto.lean`), so every `D̃` that the classification detects has no
`SO(8)` path vertex, and such a placement is locally uniform:

* `FirPl.uni_dtNoD4` (`Cover/FinIrrPl.lean`), `ClPl.uni_dtNoD4` (`Classify/BigPl.lean`);
* `ArmDt.witness'` (`Arms/Dt.lean`): along the arms;
* `cl_dt_wit0` (`Classify/DtLit.lean`), `cl_dtBig_wit0` (`Classify/BigPl.lean`): the six `D̃`
  skeleta of the `E` shapes;
* `fb_g2_shape0` (`Cover/FbG2.lean`): the family `fa_skV3`.

With the modified flag the finite walks of the automata are unchanged (213 path walks, 138 `D`
walks); the only new members are the `c = 6` plateau chains with a `½□` at both end `USp(6)`,
which are `fa_skC L a b` like the others.
-/
