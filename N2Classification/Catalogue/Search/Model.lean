import N2Classification.Catalogue.Data

/-!
# The census search model (`scripts/census/gen.py`), skeleton level

This file states, at the level of skeleta (`Catalogue/Data.lean`: `Kind`, `Rep`, `budget`,
`ell`, `dim`), the transition relation of the census enumeration (CENSUS §2.1), and a
kernel-computable enumerator for it (`enum`). The completeness theorem `enum_complete`
(`Search/Enum.lean`) says that every rooted tree satisfying the relation is found by the
enumerator, up to the order of the children (`SimF`).

## The model

A **rooted tree** `RT.node k y res ch` has a node kind `k`, a clean label `y`, a residual budget
`res` (filled by node-local matter) and a list of children `(ra, rb, half, t)`: the 2-gon to the
child `t` uses the irrep `ra` here and `rb` at the child, as a half-hyper (`half`) or a full
hyper.

A **state** `St` records what the parent imposes on a node: its kind, the cost `pc` of the parent
edge at the node, the parent-edge usage (for the clean label), the parent label `yp` (at the root:
the root label), whether the node is the root, and whether its label must be `< yp` (the parent
has the same label as *its* parent: no plateau).

`Br f st t` (`f` is fuel, `≥` the height of `t`):
* the kind of `t` is `st.k` and is admissible (`KAdm`);
* the label of `t` is the clean label `labelOf` of its 2-gon usage (CENSUS §1.2), equal to the
  root label at the root and `≤ yp` (`< yp` if `strict`) below it (weak concavity, `wconc'`);
* **budget**: `pc + ∑ (child edge costs here) + res = budget k`, with
  `cost = mul · ℓ(here) · dim(there)` (CENSUS §1.1) — the node equation of a skeleton
  (`Data.load`, `budgetOK`);
* the residual is fillable by local matter (`fillOK`; `fillable` of `core.py`: all residuals at
  `SU(2)` and `USp`, even ones at `SU(N ≥ 3)`, multiples of `4` at `SO` and `G₂`, `0` at the
  virtual `SO(4)`);
* **no plateau**: at most one child of the node's own label, none if the parent has it;
* every child edge is a tree 2-gon of [BT] Table 3 (`edgeOK`: roles `repRoles`, rows `btHalf`,
  `btFull`; full hypers only through `btFull` (weight-1 edges), no rare row; the virtual `SO(4)`
  only by the half-edge `½(4, 2, 2)` to a `USp(4)`), and the child satisfies `Br` in the state
  induced by the edge.

The relation is exactly the one of `gen.py` (`Gen.enum`); `enum` reproduces its state and tree
counts (`Search/Branch.lean`).
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

/-! ## Kinds, roles, edges -/

/-- The admissible skeleton kinds: `SU(N ≥ 2)`, `SO(N ≥ 7)`, `USp(2n ≥ 4)`, `G₂`, the virtual
`SO(4)`. (`SO(3), SO(4), SO(5), SO(6)` are `SU(2)`, `so4`, `USp(4)`, `SU(4)`; `F₄ … E₈` are
isolated.) -/
def KAdm : Kind → Bool
  | .fac (.A n) => 1 ≤ n
  | .fac (.B n) => 3 ≤ n
  | .fac (.C n) => 2 ≤ n
  | .fac (.D n) => 4 ≤ n
  | .fac .G2 => true
  | .so4 => true
  | _ => false

/-- The smallest clean label of a kind. -/
def minLabel : Kind → Nat
  | .fac (.A n) => if n = 1 then 1 else n + 1
  | .fac (.B n) => 2 * n - 1
  | .fac (.C n) => if n = 2 then 3 else 2 * n
  | .fac (.D n) => 2 * n - 2
  | .fac .G2 => 4
  | .so4 => 2
  | _ => 0

/-- The possible clean labels of a kind. -/
def labsOf : Kind → List Nat
  | .fac (.A 1) => [1, 2]
  | .fac (.C 2) => [3, 4]
  | k => [minLabel k]

/-- The [BT] roles played by the skeleton irrep `r` at kind `k` (`SO(8)`: all `8`s are `V`). -/
def repRoles : Kind → Rep → List Role
  | .fac (.A n), .F => if n = 1 then [.suF 2, .uspF 1] else [.suF (n + 1)]
  | .fac (.A n), .adj => if n = 1 then [.soV 3] else []
  | .fac (.A n), .L2 => if n = 3 then [.soV 6] else []
  | .fac (.C n), .F => [.uspF n]
  | .fac (.C n), .L2 => if n = 2 then [.soV 5] else []
  | .fac (.B n), .V => [.soV (2 * n + 1)]
  | .fac (.B n), .S => if n = 3 then [.so7S] else []
  | .fac (.D n), .V => [.soV (2 * n)]
  | .fac .G2, .seven => [.g2F]
  | _, _ => []

/-- A tree 2-gon between roles: a half-hyper row, or a full-hyper row (weight-1 edge; the
`G₂ × SU(4)` row is rare and excluded). -/
def pairOK (ρa ρb : Role) (half : Bool) : Bool :=
  if half then btHalf ρa ρb || btHalf ρb ρa
  else (btFull ρa ρb || btFull ρb ρa) && ρa != .g2F && ρb != .g2F

/-- A tree edge from a node of kind `ka` (irrep `ra`) to one of kind `kb` (irrep `rb`). -/
def edgeOK (ka kb : Kind) (ra rb : Rep) (half : Bool) : Bool :=
  KAdm ka && KAdm kb && 0 < dim ka ra && 0 < dim kb rb &&
  if ka == .so4 || kb == .so4 then
    (ka == .fac (.C 2) && ra == .F && kb == .so4 && rb == .V && half) ||
    (ka == .so4 && ra == .V && kb == .fac (.C 2) && rb == .F && half)
  else (repRoles ka ra).any fun ρa => (repRoles kb rb).any fun ρb => pairOK ρa ρb half

def allReps : List Rep := [.F, .V, .adj, .L2, .S, .seven]

theorem mem_allReps (r : Rep) : r ∈ allReps := by cases r <;> simp [allReps]

/-- All tree edges between two kinds. -/
def edgeOpts (ka kb : Kind) : List (Rep × Rep × Bool) :=
  (allReps.flatMap fun ra => allReps.flatMap fun rb => [(ra, rb, true), (ra, rb, false)]).filter
    fun e => edgeOK ka kb e.1 e.2.1 e.2.2

theorem mem_edgeOpts {ka kb : Kind} {ra rb : Rep} {h : Bool} (he : edgeOK ka kb ra rb h = true) :
    (ra, rb, h) ∈ edgeOpts ka kb := by
  unfold edgeOpts
  rw [List.mem_filter]
  refine ⟨?_, he⟩
  simp only [List.mem_flatMap]
  exact ⟨ra, mem_allReps ra, rb, mem_allReps rb, by cases h <;> simp⟩

/-- Cost at a node of kind `k` (irrep `r`) of an edge to a partner of kind `k'` (irrep `r'`):
`mul · ℓ_k(r) · dim_{k'}(r')`. -/
def cost (k : Kind) (r : Rep) (k' : Kind) (r' : Rep) (half : Bool) : Nat :=
  (if half then 1 else 2) * ell k r * dim k' r'

/-- The residual budget can be filled by node-local matter (`fillable` of `core.py`). -/
def fillOK : Kind → Nat → Bool
  | .fac (.A n), r => n == 1 || r % 2 == 0
  | .fac (.C _), _ => true
  | .fac (.B _), r => r % 4 == 0
  | .fac (.D _), r => r % 4 == 0
  | .fac .G2, r => r % 4 == 0
  | .so4, r => r == 0
  | _, _ => false

/-- The partner irrep `pr` at kind `pk` plays `uspF m` with `m ≥ 2`. -/
def uspGe2 (pk : Kind) (pr : Rep) : Bool :=
  match pk with
  | .fac (.C _) => pr == .F
  | _ => false

/-- **Clean label** from the 2-gon usage `(irrep here, partner kind, partner irrep)` (CENSUS
§1.2, `core.label`). -/
def labelOf (k : Kind) (u : List (Rep × Kind × Rep)) : Nat :=
  match k with
  | .fac (.A 1) => if u.any (fun x => x.1 == .adj) then 1 else 2
  | .fac (.C 2) =>
      if u.any (fun x => x.1 == .F && x.2.1 != .so4) &&
          !(u.any fun x => x.1 == .L2 && uspGe2 x.2.1 x.2.2) then 4 else 3
  | .fac .G2 => 4
  | .fac (.B n) => 2 * n - 1
  | .fac (.D n) => 2 * n - 2
  | .fac (.A n) => n + 1
  | .fac (.C n) => 2 * n
  | .so4 => 2
  | _ => 0

/-- Admissible kinds of minimal label `≤ y`. -/
def kindsUpTo (y : Nat) : List Kind :=
  ((List.range (y + 1)).flatMap fun n =>
    [Kind.fac (.A n), .fac (.B n), .fac (.C n), .fac (.D n)]).filter
      (fun k => KAdm k && minLabel k ≤ y) ++
    (if 4 ≤ y then [Kind.fac .G2] else []) ++ (if 2 ≤ y then [Kind.so4] else [])

theorem mem_kindsUpTo {k : Kind} {y : Nat} (ha : KAdm k = true) (hy : minLabel k ≤ y) :
    k ∈ kindsUpTo y := by
  unfold kindsUpTo
  simp only [List.mem_append, List.mem_filter, List.mem_flatMap, List.mem_range]
  match k, ha with
  | .fac (.A n), ha =>
    simp [KAdm, minLabel] at ha hy ⊢; by_cases e1 : n = 1 <;> by_cases e2 : n = 2 <;> simp_all <;> omega
  | .fac (.B n), ha => simp [KAdm, minLabel] at ha hy ⊢; omega
  | .fac (.C n), ha =>
    simp [KAdm, minLabel] at ha hy ⊢; by_cases e1 : n = 1 <;> by_cases e2 : n = 2 <;> simp_all <;> omega
  | .fac (.D n), ha => simp [KAdm, minLabel] at ha hy ⊢; omega
  | .fac .G2, _ => simp [minLabel] at hy ⊢; omega
  | .so4, _ => simp [minLabel] at hy ⊢; omega

/-! ## Rooted trees and states -/

/-- A rooted tree: kind, clean label, residual, children `(irrep here, irrep at child, half,
child)`. -/
inductive RT where
  | node (k : Kind) (y res : Nat) (ch : List (Rep × Rep × Bool × RT))
deriving Repr

instance : Inhabited RT := ⟨.node .so4 0 0 []⟩

namespace RT
def k : RT → Kind | node k _ _ _ => k
def y : RT → Nat | node _ y _ _ => y
def res : RT → Nat | node _ _ r _ => r
def ch : RT → List (Rep × Rep × Bool × RT) | node _ _ _ c => c
end RT

/-- A child entry. -/
abbrev CE := Rep × Rep × Bool × RT

/-- The default child entry. -/
def dCE : CE := (.F, .F, true, default)

/-- The usage entry of a child at its parent of kind `k`. -/
def use (_k : Kind) (c : CE) : Rep × Kind × Rep := (c.1, c.2.2.2.k, c.2.1)
/-- The cost of a child edge at its parent of kind `k`. -/
def pcost (k : Kind) (c : CE) : Nat := cost k c.1 c.2.2.2.k c.2.1 c.2.2.1

/-- What the parent imposes on a node. -/
structure St where
  k : Kind
  pc : Nat
  up : List (Rep × Kind × Rep)
  yp : Nat
  root : Bool
  strict : Bool
deriving Repr, DecidableEq

/-- The state of a child of kind `kc` reached through `(ra, rb, h)` from a node of kind `k` and
label `y` in state `st`. -/
def cst (st : St) (y : Nat) (k kc : Kind) (ra rb : Rep) (h : Bool) : St :=
  ⟨kc, cost kc rb k ra h, [(rb, k, ra)], y, false, !(st.root || y != st.yp)⟩

/-- At most one neighbour of equal label (no plateau). -/
def cap (st : St) (y : Nat) : Nat := if st.root || y != st.yp then 1 else 0

/-- The label constraint. -/
def labOK (st : St) (y : Nat) : Bool :=
  if st.root then y == st.yp else y ≤ st.yp && (!st.strict || y < st.yp)

/-- The equal-label children. -/
def eqCount (y : Nat) (ch : List CE) : Nat := (ch.filter fun c => c.2.2.2.y == y).length

/-- **The transition relation** (fuel `f`). -/
def Br : Nat → St → RT → Prop
  | 0, _, _ => False
  | f + 1, st, .node k y res ch =>
    k = st.k ∧ KAdm k = true ∧ y = labelOf k (st.up ++ ch.map (use k)) ∧ labOK st y = true ∧
    st.pc + lsum (ch.map (pcost k)) + res = budget k ∧ fillOK k res = true ∧
    eqCount y ch ≤ cap st y ∧
    ∀ c ∈ ch, edgeOK k c.2.2.2.k c.1 c.2.1 c.2.2.1 = true ∧
      Br f (cst st y k c.2.2.2.k c.1 c.2.1 c.2.2.1) c.2.2.2

/-- Pointwise relation of two lists. -/
def Rel2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Rel2 R as bs
  | _, _ => False

/-- Equality up to the order of children (fuel `f`). -/
def SimF : Nat → RT → RT → Prop
  | 0, _, _ => False
  | f + 1, .node k y r ch, .node k' y' r' ch' =>
    k = k' ∧ y = y' ∧ r = r' ∧ ∃ m : List CE, m.Perm ch' ∧
      Rel2 (fun c d => c.1 = d.1 ∧ c.2.1 = d.2.1 ∧ c.2.2.1 = d.2.2.1 ∧ SimF f c.2.2.2 d.2.2.2)
        ch m

/-! ## The enumerator -/

/-- All non-decreasing index lists in `[i, n)` with positive costs `cs` of total `≤ R`
(fuel `f > R`). -/
def seqs (cs : List Nat) (n : Nat) : Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => [[]]
  | f + 1, R, i => [] :: (List.range' i (n - i)).flatMap fun j =>
      if 0 < cs.getD j 0 ∧ cs.getD j 0 ≤ R then
        (seqs cs n f (R - cs.getD j 0) j).map (j :: ·)
      else []

/-- The candidate children (all edges, all child trees) of a node of label `y` with remaining
budget `R`. -/
def cands (E : St → List RT) (st : St) (y R : Nat) : List CE :=
  (kindsUpTo y).flatMap fun kc => (edgeOpts st.k kc).flatMap fun e =>
    if cost st.k e.1 kc e.2.1 e.2.2 ≤ R then
      (E (cst st y st.k kc e.1 e.2.1 e.2.2)).map fun t => (e.1, e.2.1, e.2.2, t)
    else []

/-- The node built from a choice of children, if it passes the filters. -/
def mkNode (st : St) (y R : Nat) (ch : List CE) : Option RT :=
  let tot := lsum (ch.map (pcost st.k))
  if fillOK st.k (R - tot) && labelOf st.k (st.up ++ ch.map (use st.k)) == y &&
      decide (eqCount y ch ≤ cap st y) then
    some (.node st.k y (R - tot) ch)
  else none

/-- **The enumerator** (fuel `f`). -/
def enum : Nat → St → List RT
  | 0, _ => []
  | f + 1, st =>
    if KAdm st.k && st.pc ≤ budget st.k then
      ((labsOf st.k).filter (labOK st)).flatMap fun y =>
        let R := budget st.k - st.pc
        let C := cands (enum f) st y R
        let cs := C.map (pcost st.k)
        (seqs cs cs.length (R + 1) R 0).filterMap fun s =>
          mkNode st y R (s.map fun j => C.getD j dCE)
    else []

end Search
end Catalogue
end N2
