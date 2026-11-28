import N2Classification.Higgsless.Arms.PlatRun

/-!
# Plateau data and kernel checks (`plr_`)

Generated tables (from the automaton, `SO(5) = USp(4)`-normalised):
* `plrPref`: for each plateau prefix of `armPref`, the reversed end gadget `(Ar, rAr)`, its
  junction irrep `jA`, whether the first `USp(6)` carries a `½□` (`q`), the gadget index `a` of
  `fa_cEnd` and an isomorphism certificate;
* `plrSuf`: the suffix words after the plateau, by exit irrep, with gadget index and certificate.

Kernel checks: `plrPref_ok`, `plrSuf_ok` (the certificates), `plrChk_ok` (from a plateau state the
run continues the plateau with the fixed letters, or exits from a `USp(6)` into a listed suffix).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

abbrev PlPE := List (Kind × Nat) × List (Rep × Rep) × Rep × Nat × Nat × List Nat × List Nat × List Edge
abbrev PlSE := Rep × List (Kind × Nat) × List (Rep × Rep) × Nat × List Nat × List Nat × List Edge

def plrPref : List PlPE := [([(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 1), (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.G2), 0)],
  [(N2.Catalogue.Rep.F, N2.Catalogue.Rep.seven)],
  N2.Catalogue.Rep.seven,
  1,
  18,
  [0, 1],
  [0, 1],
  []),
 ([(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0)],
  [(N2.Catalogue.Rep.adj, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.L2),
   (N2.Catalogue.Rep.L2, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.V)],
  N2.Catalogue.Rep.V,
  1,
  17,
  [0, 1, 2, 3, 4],
  [0, 1, 2, 3, 4],
  []),
 ([(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0)],
  [(N2.Catalogue.Rep.adj, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.L2),
   (N2.Catalogue.Rep.L2, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.V)],
  N2.Catalogue.Rep.S,
  0,
  8,
  [0, 1, 2, 3, 4],
  [0, 1, 2, 3, 4],
  []),
 ([(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 1),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0)],
  [(N2.Catalogue.Rep.adj, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.L2),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.V)],
  N2.Catalogue.Rep.V,
  1,
  15,
  [0, 1, 2, 3],
  [0, 1, 2, 3],
  []),
 ([(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 1),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0)],
  [(N2.Catalogue.Rep.adj, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.L2),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.V)],
  N2.Catalogue.Rep.S,
  0,
  6,
  [0, 1, 2, 3],
  [0, 1, 2, 3],
  []),
 ([(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0)],
  [(N2.Catalogue.Rep.adj, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.L2),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.S)],
  N2.Catalogue.Rep.V,
  1,
  13,
  [0, 1, 2, 3],
  [0, 1, 2, 3],
  []),
 ([(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0)],
  [(N2.Catalogue.Rep.adj, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.L2),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.S)],
  N2.Catalogue.Rep.S,
  0,
  4,
  [0, 1, 2, 3],
  [0, 1, 2, 3],
  []),
 ([(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0)],
  [(N2.Catalogue.Rep.adj, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.L2),
   (N2.Catalogue.Rep.L2, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.V)],
  N2.Catalogue.Rep.V,
  1,
  17,
  [0, 1, 2, 3, 4],
  [0, 1, 2, 3, 4],
  []),
 ([(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0)],
  [(N2.Catalogue.Rep.adj, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.L2),
   (N2.Catalogue.Rep.L2, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.V)],
  N2.Catalogue.Rep.S,
  0,
  8,
  [0, 1, 2, 3, 4],
  [0, 1, 2, 3, 4],
  []),
 ([(N2.Catalogue.Kind.so4, 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 1),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0)],
  [(N2.Catalogue.Rep.V, N2.Catalogue.Rep.F), (N2.Catalogue.Rep.F, N2.Catalogue.Rep.V)],
  N2.Catalogue.Rep.V,
  1,
  14,
  [0, 1, 2],
  [0, 1, 2],
  []),
 ([(N2.Catalogue.Kind.so4, 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 1),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0)],
  [(N2.Catalogue.Rep.V, N2.Catalogue.Rep.F), (N2.Catalogue.Rep.F, N2.Catalogue.Rep.V)],
  N2.Catalogue.Rep.S,
  0,
  5,
  [0, 1, 2],
  [0, 1, 2],
  []),
 ([(N2.Catalogue.Kind.so4, 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0)],
  [(N2.Catalogue.Rep.V, N2.Catalogue.Rep.F), (N2.Catalogue.Rep.F, N2.Catalogue.Rep.S)],
  N2.Catalogue.Rep.V,
  1,
  12,
  [0, 1, 2],
  [0, 1, 2],
  []),
 ([(N2.Catalogue.Kind.so4, 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0)],
  [(N2.Catalogue.Rep.V, N2.Catalogue.Rep.F), (N2.Catalogue.Rep.F, N2.Catalogue.Rep.S)],
  N2.Catalogue.Rep.S,
  0,
  3,
  [0, 1, 2],
  [0, 1, 2],
  []),
 ([(N2.Catalogue.Kind.so4, 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0)],
  [(N2.Catalogue.Rep.V, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.L2, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.V)],
  N2.Catalogue.Rep.V,
  1,
  16,
  [0, 1, 2, 3],
  [0, 1, 2, 3],
  []),
 ([(N2.Catalogue.Kind.so4, 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0)],
  [(N2.Catalogue.Rep.V, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.L2, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.V)],
  N2.Catalogue.Rep.S,
  0,
  7,
  [0, 1, 2, 3],
  [0, 1, 2, 3],
  [])]

def plrSuf : List PlSE := [(N2.Catalogue.Rep.S,
  [(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 1),
   (N2.Catalogue.Kind.so4, 0)],
  [(N2.Catalogue.Rep.V, N2.Catalogue.Rep.F), (N2.Catalogue.Rep.F, N2.Catalogue.Rep.V)],
  5,
  [0, 1, 2],
  [0, 1, 2],
  []),
 (N2.Catalogue.Rep.S,
  [(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0)],
  [(N2.Catalogue.Rep.V, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.L2),
   (N2.Catalogue.Rep.L2, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.adj)],
  8,
  [0, 1, 2, 3, 4],
  [0, 1, 2, 3, 4],
  []),
 (N2.Catalogue.Rep.S,
  [(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.so4, 0)],
  [(N2.Catalogue.Rep.V, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.L2),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.V)],
  7,
  [0, 1, 2, 3],
  [0, 1, 2, 3],
  []),
 (N2.Catalogue.Rep.S,
  [(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 1),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0)],
  [(N2.Catalogue.Rep.V, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.L2, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.adj)],
  6,
  [0, 1, 2, 3],
  [0, 1, 2, 3],
  []),
 (N2.Catalogue.Rep.S,
  [(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.so4, 0)],
  [(N2.Catalogue.Rep.S, N2.Catalogue.Rep.F), (N2.Catalogue.Rep.F, N2.Catalogue.Rep.V)],
  3,
  [0, 1, 2],
  [0, 1, 2],
  []),
 (N2.Catalogue.Rep.S,
  [(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0)],
  [(N2.Catalogue.Rep.S, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.L2, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.adj)],
  4,
  [0, 1, 2, 3],
  [0, 1, 2, 3],
  []),
 (N2.Catalogue.Rep.V,
  [(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 1),
   (N2.Catalogue.Kind.so4, 0)],
  [(N2.Catalogue.Rep.V, N2.Catalogue.Rep.F), (N2.Catalogue.Rep.F, N2.Catalogue.Rep.V)],
  14,
  [0, 1, 2],
  [0, 1, 2],
  []),
 (N2.Catalogue.Rep.V,
  [(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0)],
  [(N2.Catalogue.Rep.V, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.L2),
   (N2.Catalogue.Rep.L2, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.adj)],
  17,
  [0, 1, 2, 3, 4],
  [0, 1, 2, 3, 4],
  []),
 (N2.Catalogue.Rep.V,
  [(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.so4, 0)],
  [(N2.Catalogue.Rep.V, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.L2),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.V)],
  16,
  [0, 1, 2, 3],
  [0, 1, 2, 3],
  []),
 (N2.Catalogue.Rep.V,
  [(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 1),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0)],
  [(N2.Catalogue.Rep.V, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.L2, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.adj)],
  15,
  [0, 1, 2, 3],
  [0, 1, 2, 3],
  []),
 (N2.Catalogue.Rep.V,
  [(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.so4, 0)],
  [(N2.Catalogue.Rep.S, N2.Catalogue.Rep.F), (N2.Catalogue.Rep.F, N2.Catalogue.Rep.V)],
  12,
  [0, 1, 2],
  [0, 1, 2],
  []),
 (N2.Catalogue.Rep.V,
  [(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.B 3), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.C 2), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0),
   (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 0)],
  [(N2.Catalogue.Rep.S, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.L2, N2.Catalogue.Rep.F),
   (N2.Catalogue.Rep.F, N2.Catalogue.Rep.adj)],
  13,
  [0, 1, 2, 3],
  [0, 1, 2, 3],
  []),
 (N2.Catalogue.Rep.seven,
  [(N2.Catalogue.Kind.fac (N2.Semisimple.Factor.G2), 0), (N2.Catalogue.Kind.fac (N2.Semisimple.Factor.A 1), 1)],
  [(N2.Catalogue.Rep.seven, N2.Catalogue.Rep.F)],
  18,
  [0, 1],
  [0, 1],
  [])]

/-- Boolean form of `pskNoSo`. -/
def plrNoSoB (ns : List (Kind × Nat)) : Bool :=
  (List.range ns.length).all fun e =>
    !(decide ((ns.getD e pnD).1 = .so4) && decide ((ns.getD (e + 1) pnD).1 = .so4))

theorem plrNoSoB_sound {ns : List (Kind × Nat)} (h : plrNoSoB ns = true) : pskNoSo ns := by
  intro e he hh
  have := List.all_eq_true.mp h e (List.mem_range.mpr (by omega))
  rw [decide_eq_true hh.1, decide_eq_true hh.2] at this
  cases this

/-- The residual at the last `USp(6)` for the exit irrep `j`. -/
def plrRb (j : Rep) : Nat := if j == .S then 0 else 1

/-- The entry `w` describes the prefix `p`. -/
def plrPOK (p : List ArmL) (w : PlPE) : Bool :=
  (p.map plrN == w.1 ++ (if w.2.2.2.1 = 0 then [] else [(.fac (.C 3), 1)])) &&
  (p.map plrR == w.2.1 ++ (w.2.2.1, .F) :: (if w.2.2.2.1 = 0 then [] else [(.F, .V)])) &&
  ((p.getD (p.length - 1) armLd).2.2.1 ==
    (if w.2.2.2.1 = 0 then .fac (.C 3) else .fac (.D 4))) &&
  decide (0 < p.length) && decide (w.2.2.2.1 ≤ 1) && decide (0 < w.1.length) &&
  decide (w.2.1.length = w.1.length - 1) && plrNoSoB w.1 &&
  decide ((w.1.getD (w.1.length - 1) pnD).1 ≠ .so4) &&
  aff_skB (pSk w.1.reverse (w.2.1.reverse.map Prod.swap)) (faCE w.2.2.2.2.1).1
    w.2.2.2.2.2.1 w.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2 &&
  decide (w.2.2.2.2.2.1.getD 0 0 = 0) && decide (w.2.2.2.2.1 < fa_cEnd.length) &&
  ((faCE w.2.2.2.2.1).2.1 == w.2.2.1) &&
  decide ((if (faCE w.2.2.2.2.1).2.2 then 1 else 0) = w.2.2.2.1)

set_option maxRecDepth 100000 in
theorem plrPref_ok : armPref.all (fun p => plrPref.any (plrPOK p)) = true := by decide +kernel

/-- The suffix entry is valid. -/
def plrSOK (w : PlSE) : Bool :=
  decide (0 < w.2.1.length) && decide ((w.2.1.getD 0 pnD).1 ≠ .so4) &&
  aff_skB (pSk w.2.1 w.2.2.1) (faCE w.2.2.2.1).1 w.2.2.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2 &&
  decide (w.2.2.2.2.1.getD 0 0 = 0) && decide (w.2.2.2.1 < fa_cEnd.length) &&
  ((faCE w.2.2.2.1).2.1 == w.1) &&
  decide ((if (faCE w.2.2.2.1).2.2 then 1 else 0) = plrRb w.1)

set_option maxRecDepth 100000 in
theorem plrSuf_ok : plrSuf.all plrSOK = true := by decide +kernel

/-- The word-level test: the suffix after an exit through `iv` is listed. -/
def plrCov (iv : Rep) (pre : List ArmL) (st : ArmSt) : Bool :=
  plrSuf.any fun w => w.1 == iv && w.2.1 == pre.map plrN ++ [(aff_b2k st.K, st.R)] &&
    w.2.2.1 == pre.map plrR

/-- The letters of the plateau. -/
def plrLab (K : Kind) : Rep × Kind × Rep :=
  if K == .fac (.C 3) then (.F, .fac (.D 4), .V) else (.V, .fac (.C 3), .F)

/-- **The plateau check** at a plateau state. -/
def plrChk (st : ArmSt) : Bool :=
  !arm_acc st && (arm_trans 21 st).all fun tr =>
    match tr.2.2.2 with
    | none => true
    | some t => !armGood.contains t ||
        (if armIsPlat t then (tr.1, tr.2.1, tr.2.2.1) == plrLab st.K
         else st.K == .fac (.C 3) && tr.1 == .F &&
           (8 - ell st.K tr.1 * dim tr.2.1 tr.2.2.1 == plrRb tr.2.2.1) &&
           (aff_b2r tr.2.1 tr.2.2.1 == tr.2.2.1) &&
           armDfsW (armGood.contains ·) armIsPlat (plrCov tr.2.2.1) armFuel [] t)

def plrPlats : List ArmSt :=
  [⟨.fac (.C 3), 8, some .F, false, false⟩, ⟨.fac (.C 3), 8, some .F, false, true⟩,
   ⟨.fac (.D 4), 12, some .V, false, false⟩, ⟨.fac (.D 4), 12, some .V, false, true⟩]

set_option maxRecDepth 100000 in
theorem plrChk_ok : plrPlats.all plrChk = true := by decide +kernel

theorem plr_isPlat {st : ArmSt} (h : armIsPlat st = true) : st ∈ plrPlats := by
  obtain ⟨K, R, rl, p, f⟩ := st
  unfold armIsPlat at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  unfold plrPlats
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ <;> subst h1 h2 h3 h4 <;>
    cases f <;> simp

/-- The plateau letters project to the trunk nodes and irreps. -/
theorem plr_platLet : plrPlats.all (fun st =>
    plrN (st, (plrLab st.K).1, (plrLab st.K).2.1, (plrLab st.K).2.2) == (st.K, 0) &&
    plrR (st, (plrLab st.K).1, (plrLab st.K).2.1, (plrLab st.K).2.2) ==
      (if st.K = .fac (.C 3) then (.F, .V) else (.V, .F)) &&
    (st.K == .fac (.C 3) || st.K == .fac (.D 4)) &&
    (if st.K = .fac (.C 3) then (plrLab st.K).2.1 == .fac (.D 4) && st.R == 8
     else (plrLab st.K).2.1 == .fac (.C 3))) = true := by decide

theorem plr_chk {st : ArmSt} (h : armIsPlat st = true) : plrChk st = true :=
  List.all_eq_true.mp plrChk_ok st (plr_isPlat h)

end N2.HU
