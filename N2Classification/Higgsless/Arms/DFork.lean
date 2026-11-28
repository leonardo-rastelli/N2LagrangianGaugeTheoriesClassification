import N2Classification.Higgsless.Arms.SegRunG
import N2Classification.Higgsless.Arms.DSk
import N2Classification.Higgsless.Cover.ADEDualV
import N2Classification.Higgsless.Affine.Cover

/-!
# Centre configurations of a `D` shape (`armD_`)

* `Fork`: the centre kind and its two leaves (irreps, kinds); `armD_forks`: all forks with
  labels `≤ 21` passing the edge, cost and residual tests at the leaves;
* `forkSt`: the state of the path automaton at the centre (budget left after the two leaves, the
  irrep of the first leaf, its `so4` flag, and the `D̃` flag of a `USp` centre with two `□`
  leaves);
* `armD_wsk f P`: the skeleton of a fork and a path skeleton `P` starting at the centre, in
  pattern order (centre, leaves, arm);
* `armD_tgt`, `armD_cov`: the targets of the finite walks and the covering test.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

structure Fork where
  K0 : Kind
  iu1 : Rep
  K1 : Kind
  iv1 : Rep
  iu2 : Rep
  K2 : Kind
  iv2 : Rep
deriving Repr, DecidableEq

/-- The leaf `(iu, K1, iv)` of a centre of kind `K0` is allowed. -/
def armD_leafOK (K0 : Kind) (iu : Rep) (K1 : Kind) (iv : Rep) : Bool :=
  aff_eok K0 iu K1 iv && decide (ell K1 iv * dim K0 iu ≤ budget K1) &&
    clResOK K1 (budget K1 - ell K1 iv * dim K0 iu) && armFF K1 (budget K1 - ell K1 iv * dim K0 iu)

def armD_leafCands (K0 : Kind) : List (Rep × Kind × Rep) :=
  (aff_reps K0).flatMap fun iu => (aff_kinds 21).flatMap fun K1 =>
    (aff_reps K1).filterMap fun iv => if armD_leafOK K0 iu K1 iv then some (iu, K1, iv) else none

/-- All centre configurations with labels `≤ 21`. -/
def armD_forks : List Fork :=
  (aff_kinds 21).flatMap fun K0 =>
    (armD_leafCands K0).flatMap fun a => (armD_leafCands K0).filterMap fun b =>
      if ell K0 a.1 * dim a.2.1 a.2.2 + ell K0 b.1 * dim b.2.1 b.2.2 ≤ budget K0
      then some ⟨K0, a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2⟩ else none

/-- The state of the path automaton at the centre. -/
def forkSt (f : Fork) : ArmSt :=
  ⟨f.K0, budget f.K0 - ell f.K0 f.iu1 * dim f.K1 f.iv1 - ell f.K0 f.iu2 * dim f.K2 f.iv2,
    some f.iu1, aff_isSo4 f.K1,
    arm_isC f.K0 && f.iu1 == .F && f.iu2 == .F && !aff_isSo4 f.K1 && !aff_isSo4 f.K2⟩

/-- The skeleton of a fork and a path skeleton `P` from the centre, in pattern order. -/
def armD_wsk (f : Fork) (P : Skeleton) : Skeleton :=
  ⟨[P.nodes.getD 0 dfltNode,
     ⟨f.K1, 0, budget f.K1 - ell f.K1 f.iv1 * dim f.K0 f.iu1⟩,
     ⟨f.K2, 0, budget f.K2 - ell f.K2 f.iv2 * dim f.K0 f.iu2⟩] ++ P.nodes.drop 1,
   [⟨0, 1, f.iu1, f.iv1, true⟩, ⟨0, 2, f.iu2, f.iv2, true⟩] ++
     P.edges.map fun e => ⟨if e.a = 0 then 0 else e.a + 2, if e.b = 0 then 0 else e.b + 2,
       e.ra, e.rb, e.half⟩⟩

/-- The parametric targets of the finite walks: `(v)`-type families at small `k`, the regular
members and the dual frames. -/
def armD_fam : List Skeleton :=
  [fa_skV1 3, fa_skV1 4, fa_skV1 5, fa_skV2 3, fa_skV2 4, fa_skV2 5,
   fa_skV4 3 true, fa_skV4 4 true, fa_skV4 5 true, fa_skV4 3 false, fa_skV4 4 false,
   fa_skV4 5 false, fa_skW 2, fa_skW 3, fa_skW 4,
   skDn 1, skDn 2, skDn 3, skDn 4, skDn 5,
   skDnDual 2, skDnDual 3, skDnDual 4, skDnDual 5, skDual1 1]

def armD_tgt : List Skeleton := fa_spSk ++ armD_fam

/-- The covering test of a finite walk. -/
def armD_cov (certs : List AffCert) (f : Fork) (P : Skeleton) : Bool :=
  clGT (armD_wsk f P) || certs.any (fun cc => decide (cc.1 < armD_tgt.length) &&
    aff_skB (aff_b2c2 (armD_wsk f P)) (armD_tgt.getD cc.1 ⟨[], []⟩) cc.2.1 cc.2.2.1 cc.2.2.2)

end N2.HU
