import N2Classification.Catalogue.Search.Branch

/-!
# Shape summaries of rooted trees: the determinant test for ADE

For a rooted tree `S` (simple edges) let `D(S) = det(2 − A_S)` and `D'(S) = det(2 − A_{S − root})
= ∏_children D(S_c)`. Expanding along the root,

  `D(S) = 2 ∏_c D(S_c) − ∑_c D'(S_c) ∏_{c' ≠ c} D(S_{c'})`.

Gaussian elimination from the leaves shows: `S` is of finite type (`2 − A_S` positive definite) iff
`D(S_v) > 0` for every vertex `v` of `S`; a tree is finite or affine (`2 − A` positive
semidefinite) iff `D(S_v) > 0` at every non-root vertex and `D ≥ 0` at the root. Only the
direction "test passes ⇒ finite or affine" is used downstream; it follows from the explicit
positive labelling `N_u = ∏_{w ≠ root} (w ancestor-or-self of u ? D'(S_w) : D(S_w))`, which is
balanced (`A N ≤ 2 N`; `Quiver.classification_balanced`).

* `ddStep`/`ddOf`: the pair `(D, D')` from the children's pairs (a fold, order-independent:
  `ddOf_perm`);
* `Sm`: the summary of a subtree: its label `y`, whether it is of finite type (non-root) / finite
  or affine (root) (`ok`), and `(D, D')` (zeroed if not `ok`);
* `smAt root y cs`, `smT root f t` (fuel `f`): the summary of a node from its children's
  summaries, and of a tree; **`adeT f t := (smT true f t).ok`**: the effective graph of `t` is a
  finite or affine ADE diagram (all edges of the model are simple).
-/

namespace N2
namespace Catalogue
namespace Search

/-- One step of the fold: `(P, S)` with `P = ∏ D_c`, `S = ∑_c D'_c ∏_{c' ≠ c} D_{c'}`. -/
def ddStep (acc : Int × Int) (c : Int × Int) : Int × Int :=
  (acc.1 * c.1, acc.2 * c.1 + c.2 * acc.1)

/-- `(D, D')` of a node from the `(D, D')` of its children. -/
def ddOf (l : List (Int × Int)) : Int × Int :=
  let r := l.foldl ddStep (1, 0)
  (2 * r.1 - r.2, r.1)

theorem ddStep_comm (z x y : Int × Int) : ddStep (ddStep z x) y = ddStep (ddStep z y) x := by
  obtain ⟨P, S⟩ := z; obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  simp only [ddStep, Prod.mk.injEq]
  constructor
  · rw [Int.mul_assoc, Int.mul_comm a c, ← Int.mul_assoc]
  · simp only [Int.add_mul]
    simp only [Int.mul_comm, Int.mul_left_comm]; omega

theorem ddOf_perm {l m : List (Int × Int)} (h : l.Perm m) : ddOf l = ddOf m := by
  unfold ddOf
  rw [h.foldl_eq' (fun x _ y _ z => ddStep_comm z x y)]

/-- The summary of a rooted subtree. -/
structure Sm where
  y : Nat
  ok : Bool
  D : Int
  P : Int
deriving DecidableEq, Repr

instance : Inhabited Sm := ⟨⟨0, false, 0, 0⟩⟩

/-- The summary of a node of label `y` with children summaries `cs` (`root`: the test is
`D ≥ 0` instead of `D > 0`). -/
def smAt (root : Bool) (y : Nat) (cs : List Sm) : Sm :=
  if cs.all (·.ok) then
    let d := ddOf (cs.map fun s => (s.D, s.P))
    if (if root then decide (0 ≤ d.1) else decide (0 < d.1)) then ⟨y, true, d.1, d.2⟩
    else ⟨y, false, 0, 0⟩
  else ⟨y, false, 0, 0⟩

theorem smAt_perm (root : Bool) (y : Nat) {l m : List Sm} (h : l.Perm m) :
    smAt root y l = smAt root y m := by
  unfold smAt
  rw [h.all_eq, ddOf_perm (h.map _)]

/-- The summary of a tree (fuel `f`). -/
def smT (root : Bool) : Nat → RT → Sm
  | 0, _ => default
  | f + 1, .node _ y _ ch => smAt root y (ch.map fun c => smT false f c.2.2.2)

/-- **The ADE test**: the tree is a finite or affine ADE diagram. -/
def adeT (f : Nat) (t : RT) : Bool := (smT true f t).ok

theorem smAt_y (root : Bool) (y : Nat) (cs : List Sm) : (smAt root y cs).y = y := by
  unfold smAt
  split
  · simp only []
    split <;> (split <;> rfl)
  · rfl

theorem smT_y : ∀ {root : Bool} {f : Nat} {t : RT}, 0 < f → (smT root f t).y = t.y
  | _, _ + 1, .node _ _ _ _, _ => smAt_y _ _ _

end Search
end Catalogue
end N2
