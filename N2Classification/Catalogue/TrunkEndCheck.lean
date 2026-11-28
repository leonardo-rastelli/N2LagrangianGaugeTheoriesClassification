import N2Classification.Catalogue.Trunk

/-!
# Census C7: the typed local check at a non-`Forky` end (kernel enumeration)

**True per-edge costs.** In units `ℓ(□ SU) = 1` (the units of `Catalogue/Data.lean`) the budget of
a factor is `budF f` (`4N`, `4n+4`, `4N−8`, `16` for `SU(N)`, `USp(2n)`, `SO(N)`, `G₂`) and a
2-gon whose roles are `ra` (here) and `rb` (there) costs `mulH · ℓ(ra) · dim(rb)` here, where
`ℓ(r) = budF / κ(r)` (`Role.ell`). A virtual `SO(4)` edge (the 3-gon `½(2,2,4)`) costs `4` at the
`USp(4)` and saturates the `SU(2)` leg (`8`). Edge ends are `EEnd`s: a role, `vU` (the `USp(4)`
end of a virtual edge) or `vS` (its `SU(2)` end).

**The check.** `chkE2`, `chkE1`, `chkDD` enumerate, for every plateau label `4 ≤ c ≤ 10`, every
trunk edge type `TEdge c` at the end vertex `v` and every typed realisation of the clean shapes
(E2), (E1), double defect (`Quiver.CleanTrunk.EndE2/EndE1/EndDD`) with all clean labels and true
budgets. The kernel (`decide +kernel`) finds:
* (DD) never;
* (E2) only `c = 6`, `v = SO(8)` with trunk edge `½(8, 6)` to a `USp(6)`, three `½(8, 2)` leaves;
* (E1) only `c = 6`, `v = SO(8)` with trunk edge `½(8, 6)` to a `USp(6)`, the leaf `½(8, 2)`,
  `½(8, 4)` to a `USp(4)` whose tail is one of: the full bifundamental `(4, 2)`, `½(5, 2)`
  (`USp(4)` as `SO(5)`), the virtual `SO(4)`, or `½(5, 2)` followed by `½(2, 3)` (an `SU(2)`
  as `SO(3)`).
These are exactly the five exotic ends of the census (`so8Ends.take 5`).
-/

namespace N2
namespace Semisimple
namespace Trunk

/-- Budget of a factor in units `ℓ(□ SU) = 1` (`Catalogue.budget`). -/
def budF : Factor → Nat
  | .A n => 4 * (n + 1)
  | .C n => 4 * n + 4
  | .B n => 4 * (2 * n + 1) - 8
  | .D n => 4 * (2 * n) - 8
  | .G2 => 16
  | _ => 0

/-- Dynkin index of a role in units `ℓ(□ SU) = 1`. -/
def _root_.N2.Semisimple.Role.ell : Role → Nat
  | .suF _ => 1 | .uspF _ => 1 | .soV N => if N = 3 then 4 else 2
  | .so7S => 2 | .so9S => 4 | .g2F => 2 | .su3Adj => 6

/-- Decidable form of `OwnOK`. -/
def ownB : Role → Nat → Nat → Bool
  | .suF N, Y, cm => (3 ≤ N && Y == N && cm == 0) || (N == 2 && Y == 2 && cm == 4)
  | .uspF m, Y, cm => (Y == 2 * m && cm == 4) || (m == 2 && Y == 3 && cm == 6)
  | .soV N, Y, cm => (3 ≤ N && Y + 2 == N && cm == 0) || (N == 5 && Y == 4 && cm == 4) ||
      (N == 5 && Y == 3 && cm == 6)
  | .so7S, Y, cm => Y == 5 && cm == 0
  | .so9S, Y, cm => Y == 7 && cm == 0
  | .g2F, Y, cm => Y == 4 && cm == 0
  | .su3Adj, Y, cm => Y == 3 && cm == 0

theorem ownB_of {r : Role} {Y cm : Nat} (h : OwnOK r Y cm) : ownB r Y cm = true := by
  cases r <;> simp only [OwnOK, ownB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h ⊢ <;> omega

/-- Decidable form of `TEdge`. -/
def tedgeB (c : Nat) : Role → Role → Bool → Bool
  | .soV N, .uspF m, h => N == c + 2 && 2 * m == c && h
  | .uspF m, .soV N, h => (N == c + 2 && 2 * m == c && h) || (c == 3 && m == 2 && N == 5 && h)
  | .suF N, .suF M, h => N == c && M == c && !h
  | .suF N, .uspF m, h => N == c && 2 * m == c && !h
  | .uspF m, .suF N, h => c == 2 && m == 1 && N == 2 && !h
  | .uspF m, .uspF m', h => c == 2 && m == 1 && m' == 1 && !h
  | .g2F, .uspF m, h => c == 4 && m == 2 && h
  | _, _, _ => false

theorem tedgeB_of {c : Nat} {ra rb : Role} {h : Bool} (t : TEdge c ra rb h) :
    tedgeB c ra rb h = true := by
  cases ra <;> cases rb <;> cases h <;> simp_all [TEdge, tedgeB] <;> omega

/-- An end of an effective edge. -/
inductive EEnd
  | r (x : Role)
  | vU
  | vS
deriving DecidableEq, Repr

def EEnd.bud : EEnd → Nat
  | .r x => x.κ * x.ell
  | .vU => 12
  | .vS => 8

/-- The factor of a role, up to the low-rank identifications (`SU(2) = USp(2) = SO(3)`,
`SU(4) = SO(6)`, `USp(4) = SO(5)`): `(0, N)` `SU(N)`, `(1, m)` `USp(2m)` (`m ≥ 2`), `(2, N)`
`SO(N)` (`N ≥ 7`), `(3, 0)` `G₂`. -/
def rkey : Role → Nat × Nat
  | .suF N => (0, N)
  | .uspF m => if m = 1 then (0, 2) else (1, m)
  | .soV N => if N = 3 then (0, 2) else if N = 5 then (1, 2) else if N = 6 then (0, 4) else (2, N)
  | .so7S => (2, 7) | .so9S => (2, 9) | .g2F => (3, 0) | .su3Adj => (0, 3)

def EEnd.key : EEnd → Nat × Nat
  | .r x => rkey x
  | .vU => (1, 2)
  | .vS => (0, 2)

def EEnd.ok : EEnd → Nat → Nat → Bool
  | .r x, Y, cm => ownB x Y cm
  | .vU, Y, _ => Y == 3 || Y == 4
  | .vS, Y, cm => Y == 2 && cm == 4

/-- The pair of ends is an effective edge. -/
def edgeOK : EEnd → EEnd → Bool → Bool
  | .r x, .r y, h => btHalf x y || btHalf y x || (!h && (btFull x y || btFull y x))
  | .vU, .vS, _ => true
  | .vS, .vU, _ => true
  | _, _, _ => false

/-- Cost at the first end. -/
def ecost : EEnd → EEnd → Bool → Nat
  | .r x, .r y, h => (if h then 1 else 2) * x.ell * y.dimR
  | .vU, _, _ => 4
  | .vS, _, _ => 8
  | _, _, _ => 0

/-- Roles that occur (`roles_real`): `SU(N ≥ 2)`, `USp(2m ≥ 2)`, `SO(3)`, `SO(N ≥ 5)`. -/
def realR : Role → Prop
  | .suF N => 2 ≤ N
  | .uspF m => 1 ≤ m
  | .soV N => N = 3 ∨ 5 ≤ N
  | _ => True

/-- The roles with parameters `≤ 14` and the two virtual ends. -/
def allR : List Role :=
  (List.range 11).map (fun i => .suF (i + 2)) ++ (List.range 6).map (fun i => .uspF (i + 1)) ++
    [.soV 3] ++ (List.range 10).map (fun i => .soV (i + 5)) ++ [.so7S, .so9S, .g2F, .su3Adj]

def allE : List EEnd := allR.map .r ++ [.vU, .vS]

def cms : List Nat := [0, 4, 6]

theorem ownB_mem {r : Role} {Y cm : Nat} (h : ownB r Y cm = true) (hr : realR r) (hY : Y ≤ 12) :
    r ∈ allR := by
  cases r with
  | suF N =>
    simp only [ownB, realR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h hr
    simp only [allR, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨N - 2, by omega, by congr 1; omega⟩)))
  | uspF m =>
    simp only [ownB, realR, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h hr
    simp only [allR, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨m - 1, by omega, by congr 1; omega⟩)))
  | soV N =>
    simp only [ownB, realR, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h hr
    simp only [allR, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
    rcases hr with rfl | hr
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inr ⟨N - 5, by omega, by congr 1; omega⟩)
  | _ => simp [allR]

theorem ok_mem {e : EEnd} {Y cm : Nat} (h : e.ok Y cm = true) (hr : ∀ x, e = .r x → realR x)
    (hY : Y ≤ 12) : e ∈ allE := by
  cases e with
  | r x => exact List.mem_append_left _ (List.mem_map_of_mem (ownB_mem h (hr x rfl) hY))
  | vU => simp [allE]
  | vS => simp [allE]

theorem cm_mem {cm : Nat} (h : cm = 0 ∨ cm = 4 ∨ cm = 6) : cm ∈ cms := by
  simp only [cms, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- A typed neighbour of a vertex with end set `(Y, cm, bud)`: the end `a` here, the end `b` and
the data `(Y', cm')` there, the half flag. -/
def nbOK (Y cm bud : Nat) (a b : EEnd) (h : Bool) (Y' cm' : Nat) : Bool :=
  a.ok Y cm && a.bud == bud && edgeOK a b h && b.ok Y' cm' && ecost b a h ≤ b.bud

/-! ## The checks -/

def bools : List Bool := [true, false]

/-- Iterate over the typed neighbours of label `< ymax` of a vertex `(Y, cm, bud)`. -/
def nbAll (Y cm : Nat) (key : Nat × Nat) (ymax : Nat)
    (k : EEnd → EEnd → Bool → Nat → Nat → Bool) : Bool :=
  allE.all fun a => !(a.ok Y cm && a.key == key) || allE.all fun b => bools.all fun h =>
    !(edgeOK a b h) || (List.range ymax).all fun Y' => Y' == 0 || cms.all fun cm' =>
      !(b.ok Y' cm' && ecost b a h ≤ b.bud) || k a b h Y' cm'

/-- Iterate over the trunk edges at an end vertex of label `c`. -/
def trAll (c : Nat) (k : Nat → Nat × Nat → Nat → Role → Role → Bool → Bool) : Bool :=
  cms.all fun cm => allR.all fun rv => !(ownB rv c cm) || allR.all fun ru => bools.all fun h =>
    !(tedgeB c ru rv h) || k cm (rkey rv) (rv.κ * rv.ell) rv ru h

def isE (x : Role) : EEnd := .r x

/-- Conclusion for the trunk edge and the end vertex. -/
def concV (c bud : Nat) (rv ru : Role) (h : Bool) : Bool :=
  c == 6 && bud == 24 && rv == .soV 8 && ru == .uspF 3 && h

def leafE (a b : EEnd) (h : Bool) : Bool := a == .r (.soV 8) && b == .r (.uspF 1) && h

/-- The four `USp(4)` tails. -/
def tailE (a b : EEnd) (h : Bool) : Bool :=
  (a == .r (.uspF 2) && (b == .r (.uspF 1) || b == .r (.suF 2)) && !h) ||
  (a == .r (.soV 5) && b == .r (.uspF 1) && h) || (a == .vU && b == .vS)

def chkE2 : Bool :=
  (List.range 11).all fun c => c < 4 || trAll c fun cm key bud rv ru h =>
    let c0 := ecost (.r rv) (.r ru) h
    nbAll c cm key c fun a1 b1 h1 Y1 _ => Y1 != 2 ||
    nbAll c cm key c fun a2 b2 h2 Y2 _ => Y2 != 2 ||
    nbAll c cm key c fun a3 b3 h3 Y3 _ => Y3 != 2 ||
      !(c0 + ecost a1 b1 h1 + ecost a2 b2 h2 + ecost a3 b3 h3 ≤ bud) ||
      (concV c bud rv ru h && leafE a1 b1 h1 && leafE a2 b2 h2 && leafE a3 b3 h3)

set_option maxRecDepth 100000 in
theorem chkE2_ok : chkE2 = true := by decide +kernel

/-- The `SO(3)` tail of the fourth `USp(4)` tail. -/
def so3E (a b : EEnd) (h : Bool) : Bool := a == .r (.uspF 1) && b == .r (.soV 3) && h

def chkE1 : Bool :=
  (List.range 11).all fun c => c < 4 || trAll c fun cm key bud rv ru h =>
    let c0 := ecost (.r rv) (.r ru) h
    nbAll c cm key c fun a1 b1 h1 _ _ =>
    nbAll c cm key c fun a2 b2 h2 Y2 cm2 => !(c0 + ecost a1 b1 h1 + ecost a2 b2 h2 ≤ bud) ||
    nbAll Y2 cm2 b2.key (Y2 + 1) fun a3 b3 h3 Y3 cm3 =>
      !(ecost b2 a2 h2 + ecost a3 b3 h3 ≤ b2.bud) ||
      ((concV c bud rv ru h && leafE a1 b1 h1 && a2 == .r (.soV 8) && b2 == .r (.uspF 2) && h2 &&
        tailE a3 b3 h3) &&
      nbAll Y3 cm3 b3.key 2 fun a4 b4 h4 _ _ =>
        !(ecost b3 a3 h3 + ecost a4 b4 h4 ≤ b3.bud) ||
        (a3 == .r (.soV 5) && b3 == .r (.uspF 1) && h3 && so3E a4 b4 h4))

def chkDD : Bool :=
  trAll 4 fun cm key bud rv ru h =>
    let c0 := ecost (.r rv) (.r ru) h
    nbAll 4 cm key 4 fun a1 b1 h1 Y1 cm1 => Y1 != 2 ||
    nbAll Y1 cm1 b1.key 2 fun a3 b3 h3 _ _ => !(ecost b1 a1 h1 + ecost a3 b3 h3 ≤ b1.bud) ||
    nbAll 4 cm key 4 fun a2 b2 h2 Y2 cm2 => Y2 != 2 ||
    nbAll Y2 cm2 b2.key 2 fun a4 b4 h4 _ _ => !(ecost b2 a2 h2 + ecost a4 b4 h4 ≤ b2.bud) ||
      !(c0 + ecost a1 b1 h1 + ecost a2 b2 h2 ≤ bud)

set_option maxRecDepth 100000 in
theorem chkE1_ok : chkE1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chkDD_ok : chkDD = true := by decide +kernel

/-! ## Reading the checks -/

theorem bools_mem (b : Bool) : b ∈ bools := by cases b <;> simp [bools]

theorem range_elim {k : Nat → Bool} {m i : Nat} (h : (List.range m).all k = true) (hi : i < m) :
    k i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem trAll_elim {c : Nat} {k : Nat → Nat × Nat → Nat → Role → Role → Bool → Bool}
    (h : trAll c k = true) {cm : Nat} {rv ru : Role} {hf : Bool} (hcm : cm ∈ cms)
    (hrv : rv ∈ allR) (ho : ownB rv c cm = true) (hru : ru ∈ allR) (ht : tedgeB c ru rv hf = true) :
    k cm (rkey rv) (rv.κ * rv.ell) rv ru hf = true := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h cm hcm) rv hrv
  rw [ho] at h1
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 ru hru) hf (bools_mem hf)
  rw [ht] at h2
  simpa using h2

theorem nbAll_elim {Y cm ymax : Nat} {key : Nat × Nat} {k : EEnd → EEnd → Bool → Nat → Nat → Bool}
    (h : nbAll Y cm key ymax k = true) {a b : EEnd} {hf : Bool} {Y' cm' : Nat}
    (ha : a ∈ allE) (hoa : a.ok Y cm = true) (hka : a.key = key) (hb : b ∈ allE)
    (he : edgeOK a b hf = true) (hY : Y' < ymax) (hY1 : 1 ≤ Y') (hcm : cm' ∈ cms)
    (hob : b.ok Y' cm' = true) (hcost : ecost b a hf ≤ b.bud) : k a b hf Y' cm' = true := by
  have h1 := List.all_eq_true.mp h a ha
  simp only [hoa, hka, beq_self_eq_true, Bool.and_true, Bool.not_true, Bool.false_or] at h1
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 b hb) hf (bools_mem hf)
  simp only [he, Bool.not_true, Bool.false_or] at h2
  have h3 := range_elim h2 hY
  have hY0 : (Y' == 0) = false := by simp; omega
  simp only [hY0, Bool.false_or] at h3
  have h4 := List.all_eq_true.mp h3 cm' hcm
  simpa [hob, hcost] using h4

/-- Data of a typed neighbour (for the readers below). -/
structure NbD (Y cm : Nat) (key : Nat × Nat) (ymax : Nat) (a b : EEnd) (hf : Bool) (Y' cm' : Nat) :
    Prop where
  ha : a ∈ allE
  oka : a.ok Y cm = true
  ka : a.key = key
  hb : b ∈ allE
  e : edgeOK a b hf = true
  lt : Y' < ymax
  pos : 1 ≤ Y'
  cm : cm' ∈ cms
  okb : b.ok Y' cm' = true
  cost : ecost b a hf ≤ b.bud

theorem NbD.elim {Y cm ymax : Nat} {key : Nat × Nat} {k : EEnd → EEnd → Bool → Nat → Nat → Bool}
    {a b : EEnd} {hf : Bool} {Y' cm' : Nat} (d : NbD Y cm key ymax a b hf Y' cm')
    (h : nbAll Y cm key ymax k = true) : k a b hf Y' cm' = true :=
  nbAll_elim h d.ha d.oka d.ka d.hb d.e d.lt d.pos d.cm d.okb d.cost

/-- **(DD) never occurs.** -/
theorem dd_none {cm : Nat} {rv ru : Role} {hf : Bool} (hcm : cm ∈ cms) (hrv : rv ∈ allR)
    (ho : ownB rv 4 cm = true) (hru : ru ∈ allR) (ht : tedgeB 4 ru rv hf = true)
    {a1 b1 a3 b3 a2 b2 a4 b4 : EEnd} {h1 h3 h2 h4 : Bool} {Y1 cm1 Y3 cm3 Y2 cm2 Y4 cm4 : Nat}
    (d1 : NbD 4 cm (rkey rv) 4 a1 b1 h1 Y1 cm1) (y1 : Y1 = 2)
    (d3 : NbD Y1 cm1 b1.key 2 a3 b3 h3 Y3 cm3) (s1 : ecost b1 a1 h1 + ecost a3 b3 h3 ≤ b1.bud)
    (d2 : NbD 4 cm (rkey rv) 4 a2 b2 h2 Y2 cm2) (y2 : Y2 = 2)
    (d4 : NbD Y2 cm2 b2.key 2 a4 b4 h4 Y4 cm4) (s2 : ecost b2 a2 h2 + ecost a4 b4 h4 ≤ b2.bud)
    (s : ecost (.r rv) (.r ru) hf + ecost a1 b1 h1 + ecost a2 b2 h2 ≤ rv.κ * rv.ell) : False := by
  subst y1 y2
  have h := trAll_elim chkDD_ok hcm hrv ho hru ht
  have h := d1.elim h
  simp only [bne_self_eq_false, Bool.false_or] at h
  have h := d3.elim h
  simp only [s1, decide_true, Bool.not_true, Bool.false_or] at h
  have h := d2.elim h
  simp only [bne_self_eq_false, Bool.false_or] at h
  have h := d4.elim h
  simp only [s2, s, decide_true, Bool.not_true, Bool.false_or] at h
  exact Bool.false_ne_true h

/-- **(E2)**: only the exotic end `SO(8)[USp(2)³]`. -/
theorem e2_read {c cm : Nat} (hc : 4 ≤ c) (hc' : c ≤ 10) {rv ru : Role} {hf : Bool}
    (hcm : cm ∈ cms) (hrv : rv ∈ allR) (ho : ownB rv c cm = true) (hru : ru ∈ allR)
    (ht : tedgeB c ru rv hf = true)
    {a1 b1 a2 b2 a3 b3 : EEnd} {h1 h2 h3 : Bool} {Y1 cm1 Y2 cm2 Y3 cm3 : Nat}
    (d1 : NbD c cm (rkey rv) c a1 b1 h1 Y1 cm1) (y1 : Y1 = 2)
    (d2 : NbD c cm (rkey rv) c a2 b2 h2 Y2 cm2) (y2 : Y2 = 2)
    (d3 : NbD c cm (rkey rv) c a3 b3 h3 Y3 cm3) (y3 : Y3 = 2)
    (s : ecost (.r rv) (.r ru) hf + ecost a1 b1 h1 + ecost a2 b2 h2 + ecost a3 b3 h3 ≤
      rv.κ * rv.ell) :
    concV c (rv.κ * rv.ell) rv ru hf = true ∧ leafE a1 b1 h1 = true ∧ leafE a2 b2 h2 = true ∧
      leafE a3 b3 h3 = true := by
  have h := range_elim chkE2_ok (show c < 11 by omega)
  simp only [show decide (c < 4) = false by simp; omega, Bool.false_or] at h
  have h := trAll_elim h hcm hrv ho hru ht
  have h := d1.elim h
  simp only [y1, bne_self_eq_false, Bool.false_or] at h
  have h := d2.elim h
  simp only [y2, bne_self_eq_false, Bool.false_or] at h
  have h := d3.elim h
  simp only [y3, bne_self_eq_false, Bool.false_or, s, decide_true, Bool.not_true,
    Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- **(E1)**: only the four exotic `SO(8)[USp(2), USp(4)[x]]`. -/
theorem e1_read {c cm : Nat} (hc : 4 ≤ c) (hc' : c ≤ 10) {rv ru : Role} {hf : Bool}
    (hcm : cm ∈ cms) (hrv : rv ∈ allR) (ho : ownB rv c cm = true) (hru : ru ∈ allR)
    (ht : tedgeB c ru rv hf = true)
    {a1 b1 a2 b2 a3 b3 : EEnd} {h1 h2 h3 : Bool} {Y1 cm1 Y2 cm2 Y3 cm3 : Nat}
    (d1 : NbD c cm (rkey rv) c a1 b1 h1 Y1 cm1)
    (d2 : NbD c cm (rkey rv) c a2 b2 h2 Y2 cm2)
    (s : ecost (.r rv) (.r ru) hf + ecost a1 b1 h1 + ecost a2 b2 h2 ≤ rv.κ * rv.ell)
    (d3 : NbD Y2 cm2 b2.key (Y2 + 1) a3 b3 h3 Y3 cm3)
    (s2 : ecost b2 a2 h2 + ecost a3 b3 h3 ≤ b2.bud) :
    concV c (rv.κ * rv.ell) rv ru hf = true ∧ leafE a1 b1 h1 = true ∧ a2 = .r (.soV 8) ∧
      b2 = .r (.uspF 2) ∧ h2 = true ∧ tailE a3 b3 h3 = true ∧
      ∀ {a4 b4 : EEnd} {h4 : Bool} {Y4 cm4 : Nat}, NbD Y3 cm3 b3.key 2 a4 b4 h4 Y4 cm4 →
        ecost b3 a3 h3 + ecost a4 b4 h4 ≤ b3.bud →
        a3 = .r (.soV 5) ∧ b3 = .r (.uspF 1) ∧ h3 = true ∧ so3E a4 b4 h4 = true := by
  have h := range_elim chkE1_ok (show c < 11 by omega)
  simp only [show decide (c < 4) = false by simp; omega, Bool.false_or] at h
  have h := trAll_elim h hcm hrv ho hru ht
  have h := d1.elim h
  have h := d2.elim h
  simp only [s, decide_true, Bool.not_true, Bool.false_or] at h
  have h := d3.elim h
  simp only [s2, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hv, hl⟩, e2⟩, e3⟩, e4⟩, ht3⟩, hk⟩ := h
  refine ⟨hv, hl, e2, e3, e4, ht3, fun d4 s4 => ?_⟩
  have h := d4.elim hk
  simp only [s4, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

end Trunk
end Semisimple
end N2
