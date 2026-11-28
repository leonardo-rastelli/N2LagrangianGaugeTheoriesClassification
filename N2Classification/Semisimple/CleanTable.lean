import N2Classification.Semisimple.FinalRoles

/-!
# The clean labelling: the per-edge table

For a 2-gon `h` of [BT] Table 3 between `i` (role `ra`) and `j` (role `rb`), in the clean
labels `Y` with budget `2 Y + cm` (`Semisimple/FinalClean.lean`):

  `κ(ra) · ew · (Y_j + β) ≤ (2 Y_i + cm_i) · mulH · dim(rb)`,

with `β = 0` (`cm = 0`), `β = 2` (`cm = 4`, except `β = 1` at the defect `SU(2) – USp(4)₅`), and
`β ∈ {2, 4}` (`cm = 6`, the `USp(4)` using both its `4` and its `5`).
-/

namespace N2
namespace Semisimple

/-- Admissible own data `(Y, cm)` for a role. -/
def OwnOK : Role → Nat → Nat → Prop
  | .suF N, Y, cm => (3 ≤ N ∧ Y = N ∧ cm = 0) ∨ (N = 2 ∧ Y = 2 ∧ cm = 4)
  | .uspF m, Y, cm => (Y = 2 * m ∧ cm = 4) ∨ (m = 2 ∧ Y = 3 ∧ cm = 6)
  | .soV N, Y, cm => (3 ≤ N ∧ Y + 2 = N ∧ cm = 0) ∨ (N = 5 ∧ Y = 4 ∧ cm = 4) ∨
      (N = 5 ∧ Y = 3 ∧ cm = 6)
  | .so7S, Y, cm => Y = 5 ∧ cm = 0
  | .so9S, Y, cm => Y = 7 ∧ cm = 0
  | .g2F, Y, cm => Y = 4 ∧ cm = 0
  | .su3Adj, Y, cm => Y = 3 ∧ cm = 0

/-- Upper bound for the label of the partner, seen through the pair of roles. -/
def PB (ra : Role) : Role → Nat → Prop
  | .suF N, Y => Y ≤ N
  | .uspF m, Y => Y ≤ 2 * m
  | .soV N, Y => Y + 2 ≤ N ∨ (N = 5 ∧ Y ≤ 4 ∧ ∀ m, ra = .uspF m → m = 1)
  | .so7S, Y => Y ≤ 5
  | .so9S, Y => Y ≤ 7
  | .g2F, Y => Y ≤ 4
  | .su3Adj, Y => Y ≤ 3

/-- A role whose representation is complex. -/
def Role.cx : Role → Bool
  | .suF N => 3 ≤ N
  | _ => false

/-- The vector-of-`SO(5)` edge to a `USp(2m)`, `m ≥ 2`. -/
def bigV : Role → Role → Prop
  | .soV N, .uspF m => N = 5 ∧ 2 ≤ m
  | _, _ => False

/-- Range of the parameter of a role. -/
def Role.ok : Role → Prop
  | .suF N => 2 ≤ N
  | .uspF m => 1 ≤ m
  | .soV N => 3 ≤ N
  | _ => True

/-- Scale of the budget against `κ`: `κ · scD = (2 Y + cm) · scN`. -/
def scN : Role → Nat
  | .suF N => if 3 ≤ N then 2 else 1
  | _ => 1

def scD : Role → Nat → Nat
  | .soV _, cm => if cm = 0 then 1 else 2
  | .so9S, _ => 2
  | .su3Adj, _ => 3
  | _, _ => 1

theorem scD_pos (ra : Role) (cm : Nat) : 0 < scD ra cm := by
  cases ra <;> simp only [scD] <;> (try split) <;> omega

theorem kappa_sc {ra : Role} {Yi cmi : Nat} (hown : OwnOK ra Yi cmi) :
    ra.κ * scD ra cmi = (2 * Yi + cmi) * scN ra := by
  cases ra <;> simp only [OwnOK, Role.κ, scD, scN] at hown ⊢
  · rename_i N
    rcases hown with ⟨h1, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [if_pos h1]; omega
    · simp
  · rcases hown with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  · rcases hown with ⟨h1, h2, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp <;> omega
  all_goals omega

set_option maxHeartbeats 4000000 in
/-- **The per-edge table**, reduced by the scale. -/
theorem table_red (ra rb : Role) (hra : ra.ok) (hrb : rb.ok) (half : Bool)
    (hcond : (btHalf ra rb || btHalf rb ra || (!half && (btFull ra rb || btFull rb ra))) = true)
    {Yi cmi Yj ew mul β : Nat} (hown : OwnOK ra Yi cmi)
    (hP5 : bigV ra rb → cmi = 4 → False)
    (hYj : PB ra rb Yj)
    (hmul : mul = if half then 1 else 2) (hew1 : 1 ≤ ew) (hew : ew ≤ mul)
    (hcx : (ra.cx || rb.cx || (ra.prR && rb.prR)) = true → ew = 1)
    (hβ0 : cmi = 0 → β = 0)
    (hβ4 : cmi = 4 → 1 ≤ β ∧ β ≤ 2 ∧ (β = 1 → rb = .soV 5 ∧ Yj = 4) ∧
      (β = 2 → ¬ (ra = .uspF 1 ∧ rb = .soV 5 ∧ Yj = 4)))
    (hβ6 : cmi = 6 → (bigV ra rb → β = 4) ∧ (¬ bigV ra rb → β = 2)) :
    scN ra * ew * (Yj + β) ≤ scD ra cmi * mul * rb.dimR := by
  have hew' : ew = 1 ∨ ew = 2 := by cases half <;> simp at hmul <;> omega
  cases ra <;> cases rb <;> cases half <;>
    simp only [btHalf, btFull, OwnOK, PB, scN, scD, Role.dimR, Role.ok, Role.uspF.injEq,
      Role.soV.injEq, Role.suF.injEq, forall_eq', Role.cx, Role.prR, bigV,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, if_true, if_false,
      false_or, or_false, false_and, and_false, true_and, and_true, reduceCtorEq] at * <;>
    rcases hew' with rfl | rfl <;> subst hmul <;>
    (repeat' split) <;>
    (try simp only [Decidable.imp_iff_not_or] at *) <;>
    (try simp only [true_or, or_true, not_true_eq_false, false_or, or_false, and_true, true_and,
      not_false_eq_true, Nat.one_mul, Nat.mul_one] at *) <;>
    omega
