import N2Classification.Catalogue.Data
import N2Classification.Semisimple.FinalClean
import N2Classification.Semisimple.FinalSplit

/-!
# The explicit catalogue of connected conformal semisimple contents (`docs/CENSUS.md`)

A **skeleton** (`Catalogue/Data.lean`) is a list of nodes (kind, clean label, residual budget)
and a list of edges (both end irreps as `Rep`, half/full). This file says when a content
`(fs, c)` *realises* a skeleton, and defines the families of the catalogue.

## Realisation (`Realizes s fs c`)

There are maps `φ ψ : ℕ → ℕ` from skeleton nodes to factors of `fs` such that
* the factors of the nodes (`nodeFacs`: `[φ i]`, or `[φ i, ψ i]` for a virtual `so4` node, the
  `SU(2)²` of a 3-gon `½(2,2,4)`) are a permutation of `[0, fs.length)` (`facList`);
* the factor of a node has the node's kind (`KindOK`; the skeleton kind `USp(4) = C 2` is also
  realised by the factor `B 2 = SO(5)`, and an `so4` node by two `SU(2)` factors);
* every edge `e` is realised by one hyper (or, for a full edge, by two half-hypers: a full
  hyper in a pseudoreal representation is two half-hypers) charged exactly at the factors of its
  ends, whose weight at each end plays the [BT] role `roleOf kind rep` (`roles`, so complex
  conjugation of `SU(N)` fundamentals and `SO(8)` triality are built in); an edge into an `so4`
  node is the 3-gon `½(4,2,2)` of `USp(4) × SU(2) × SU(2)` (`EdgeHyp`);
* all other hypers are node-local and valid, and the local hypers at the factors of node `i`
  fill exactly its residual: `budget · ∑ contrib = residual · target` (the units of the
  skeleton are `ℓ(□ SU) = 1`; `target = (budget/ℓ-unit) · ind`).

All hypers of a realisation are valid (`Valid`: legitimate hypermultiplets); the substance of
soundness (`Catalogue/Sound.lean`) is conformality.

## Families

* `InSingle`   — one simple factor with a Phase 1/2 conformal content;
* `Rare`       — the three rare theories R1–R3 (`rareList`, item 4 of `bt_classification`);
* `InSU2World` — every factor `SU(2)`, every hyper of spin `≤ 1` at each factor, and the explicit
  load `mulH · ℓ(wₐ) · ∏_{b ≠ a} dim(w_b)` (`ℓ = 1, 4`, `dim = 2, 3` for `□`, `adj`) is `8` at
  every node ([BT] §3.4, Gaiotto's class; CENSUS §3.2);
* `InCycle`    — the `Ã` loops: `suLoop` (`SU(N)` loops, both orientation classes via `roles`),
  `soUspLoop` (`SO(2n+2) – USp(2n)` alternating, `n ≥ 2`; length 2 = the full bifundamental),
  `mixLoop` (cyclic words in `SU(4)`/`USp(4)` with every `USp(4)` between two `SU(4)`s through
  `Λ²`); CENSUS §3.3;
* `InADE`      — a skeleton whose effective graph (`effAdj`: half edge `1`, full pseudoreal edge
  `2`, other full edge `1`) is a finite ADE diagram or an affine `D̃`/`Ẽ` tree, with the node
  equations `load + residual = budget` (`budgetOK`); CENSUS §3.4;
* `InTrunk`    — `trunk ea eb L` with `ea` one of the 5 exotic `SO(8)` ends and `eb` any end, with
  the parity of `L`; CENSUS §3.5;
* `InSporadic` — one of the 265 sporadic skeleta (951 theories), CENSUS §4.
-/

namespace N2
namespace Catalogue

open Semisimple

/-! ## Roles of skeleton irreps -/

/-- The [BT] role played by the irrep `r` at a node of kind `k`. -/
def roleOf : Kind → Rep → Option Role
  | .fac (.A 1), .adj => some (.soV 3)
  | .fac (.A 3), .L2 => some (.soV 6)
  | .fac (.A n), .F => some (.suF (n + 1))
  | .fac (.C 2), .L2 => some (.soV 5)
  | .fac (.C n), .F => some (.uspF n)
  | .fac (.B 3), .S => some .so7S
  | .fac (.B n), .V => some (.soV (2 * n + 1))
  | .fac (.D n), .V => some (.soV (2 * n))
  | .fac .G2, .seven => some .g2F
  | _, _ => none

/-- The factor `f` realises the node kind `k` (of positive budget, i.e. not `F₄ … E₈`). -/
def KindOK (k : Kind) (f : Factor) : Prop :=
  match k with
  | .fac g => 0 < budget (.fac g) ∧ (f = g ∨ (g = .C 2 ∧ f = .B 2))
  | .so4 => f = .A 1

/-- The default node (as in `kindAt`). -/
def dfltNode : Node := ⟨.so4, 0, 0⟩

/-- The factors realising node `i`. -/
def nodeFacs (s : Skeleton) (φ ψ : Nat → Nat) (i : Nat) : List Nat :=
  if kindAt s i = .so4 then [φ i, ψ i] else [φ i]

/-- All factors realising the nodes, in node order. -/
def facList (s : Skeleton) (φ ψ : Nat → Nat) : List Nat :=
  (List.range s.nodes.length).flatMap (nodeFacs s φ ψ)

/-- `h` is charged exactly at the three distinct factors `a, b, d`. -/
def Charged3 (gs : List SimpleData) (h : SHyper) (a b d : Nat) : Prop :=
  a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ a < gs.length ∧ b < gs.length ∧ d < gs.length ∧
    ¬ TrivAt gs h a ∧ ¬ TrivAt gs h b ∧ ¬ TrivAt gs h d ∧
    ∀ e < gs.length, e ≠ a → e ≠ b → e ≠ d → TrivAt gs h e

/-- `h` is charged exactly at the factor `a`. -/
def LocalAt (gs : List SimpleData) (h : SHyper) (a : Nat) : Prop :=
  a < gs.length ∧ ¬ TrivAt gs h a ∧ ∀ b < gs.length, b ≠ a → TrivAt gs h b

/-- Format conditions of `Valid`: one weight per factor, of the right length. -/
def Fmt (gs : List SimpleData) (h : SHyper) : Prop :=
  h.ws.length = gs.length ∧ ∀ a < gs.length, (wAt h a).length = (fac gs a).rank

/-- The hyper `h` realises (a half of) the edge `e` of `s` under `φ, ψ`. -/
def EdgeHyp (fs : List Factor) (φ ψ : Nat → Nat) (s : Skeleton) (e : Edge) (h : SHyper) : Prop :=
  Valid (gaugeOf fs) h ∧
  if kindAt s e.b = .so4 then
    kindAt s e.a = .fac (.C 2) ∧ e.ra = .F ∧ e.rb = .V ∧ e.half = true ∧ h.half = true ∧
    Charged3 (gaugeOf fs) h (φ e.a) (φ e.b) (ψ e.b) ∧
    Role.uspF 2 ∈ roles (fs.getD (φ e.a) .G2) (wAt h (φ e.a)) ∧
    wAt h (φ e.b) = [1] ∧ wAt h (ψ e.b) = [1]
  else
    Gon2 (gaugeOf fs) h (φ e.a) (φ e.b) ∧
    (∃ ρ, roleOf (kindAt s e.a) e.ra = some ρ ∧ ρ ∈ roles (fs.getD (φ e.a) .G2) (wAt h (φ e.a))) ∧
    (∃ ρ, roleOf (kindAt s e.b) e.rb = some ρ ∧ ρ ∈ roles (fs.getD (φ e.b) .G2) (wAt h (φ e.b)))

/-- The hypers `hs` realise the edge `e`: one hyper with the edge's half flag, or two
half-hypers for a full edge. -/
def EdgeReal (fs : List Factor) (φ ψ : Nat → Nat) (s : Skeleton) (e : Edge)
    (hs : List SHyper) : Prop :=
  (∃ h, hs = [h] ∧ h.half = e.half ∧ EdgeHyp fs φ ψ s e h) ∨
  (∃ h₁ h₂, hs = [h₁, h₂] ∧ e.half = false ∧ h₁.half = true ∧ h₂.half = true ∧
    EdgeHyp fs φ ψ s e h₁ ∧ EdgeHyp fs φ ψ s e h₂)

/-- **The content `(fs, c)` realises the skeleton `s`** (see the module docstring). -/
def Realizes (s : Skeleton) (fs : List Factor) (c : List SHyper) : Prop :=
  ∃ φ ψ : Nat → Nat,
    (facList s φ ψ).Perm (List.range fs.length) ∧
    (∀ i < s.nodes.length, ∀ a ∈ nodeFacs s φ ψ i, KindOK (kindAt s i) (fs.getD a .G2)) ∧
    (∀ e ∈ s.edges, e.a < s.nodes.length ∧ e.b < s.nodes.length) ∧
    ∃ (R : List (Edge × List SHyper)) (Lc : List SHyper),
      R.map Prod.fst = s.edges ∧
      (∀ p ∈ R, EdgeReal fs φ ψ s p.1 p.2) ∧
      c.Perm ((R.flatMap Prod.snd) ++ Lc) ∧
      (∀ h ∈ Lc, Valid (gaugeOf fs) h ∧ ∃ a, LocalAt (gaugeOf fs) h a) ∧
      ∀ i < s.nodes.length, ∀ a ∈ nodeFacs s φ ψ i,
        budget (kindAt s i) * lsum (Lc.map (contribAt (gaugeOf fs) a)) =
          (s.nodes.getD i dfltNode).residual * (fs.getD a .G2).data.target

/-! ## The effective graph of a skeleton -/

/-- The irrep is pseudoreal (`□` of `USp`, `SU(2)`). -/
def repPr : Kind → Rep → Bool
  | .fac (.A 1), .F => true
  | .fac (.C _), .F => true
  | _, _ => false

/-- The irrep is self-conjugate (all but `□` of `SU(N ≥ 3)`). -/
def repSd : Kind → Rep → Bool
  | .fac (.A n), .F => n == 1
  | _, _ => true

/-- Weight of an edge in the effective graph: half edge `1`; full edge in a pseudoreal
representation (two half-hypers) `2`; other full edge `1`. -/
def skEffW (s : Skeleton) (e : Edge) : Nat :=
  if e.half then 1
  else if repSd (kindAt s e.a) e.ra && repSd (kindAt s e.b) e.rb &&
      (repPr (kindAt s e.a) e.ra != repPr (kindAt s e.b) e.rb) then 2 else 1

/-- The effective graph (CENSUS §1.2): the 2-gon graph plus the virtual `so4` nodes. -/
def effAdj (s : Skeleton) (i j : Nat) : Nat :=
  lsum (s.edges.map fun e =>
    if (e.a = i ∧ e.b = j) ∨ (e.a = j ∧ e.b = i) then skEffW s e else 0)

/-- The tree-shaped finite and affine simply-laced diagrams: `A_k, D_k, E_{6,7,8}`,
`D̃_k, Ẽ_{6,7,8}` (the `Ã` loops are `InCycle`). -/
def IsTreeADE (P : Quiver.Pattern) : Prop :=
  Quiver.IsFiniteADE P ∨ (∃ L, P = Quiver.dtilde L) ∨ P = Quiver.e6t ∨ P = Quiver.e7t ∨
    P = Quiver.e8t

/-- The effective graph of `s` is the pattern `P`. -/
def EffShape (s : Skeleton) (P : Quiver.Pattern) : Prop :=
  ∃ vs, Quiver.IsoTo s.nodes.length (effAdj s) P vs

/-! ## The cycles (affine `Ã`) -/

/-- `SU(n+1)` loop of length `k ≥ 2`: bifundamentals `i — i+1 (mod k)`. Both orientation
classes (and all conjugations) are realisations, through `roles`. -/
def suLoop (n k : Nat) : Skeleton :=
  ⟨List.replicate k ⟨.fac (.A n), n + 1, 0⟩,
   (List.range k).map fun i => ⟨i, (i + 1) % k, .F, .F, false⟩⟩

/-- The `SO(2n+2)` node of an `SO–USp` loop: `D (n+1)`, or `SU(4) = SO(6)` when `n = 2`. -/
def soNode (n : Nat) : Node := if n = 2 then ⟨.fac (.A 3), 4, 0⟩ else ⟨.fac (.D (n + 1)), 2 * n, 0⟩

/-- Its vector. -/
def soRep (n : Nat) : Rep := if n = 2 then .L2 else .V

/-- `SO(2n+2) – USp(2n)` alternating loop with `k` `SO` nodes (`2k` nodes; even nodes `SO`):
half-bifundamentals; for `k = 1` the full bifundamental. -/
def soUspLoop (n k : Nat) : Skeleton :=
  ⟨(List.range (2 * k)).map fun i => if i % 2 = 0 then soNode n else ⟨.fac (.C n), 2 * n, 0⟩,
   if k = 1 then [⟨0, 1, soRep n, .F, false⟩] else
   (List.range (2 * k)).map fun i =>
     if i % 2 = 0 then ⟨i, (i + 1) % (2 * k), soRep n, .F, true⟩
     else ⟨i, (i + 1) % (2 * k), .F, soRep n, true⟩⟩

/-- A cyclic word in `SU(4)` (`true`) and `USp(4)` (`false`) with no two cyclically adjacent
`USp(4)`s. -/
def MixOK (w : List Bool) : Prop :=
  ∀ i < w.length, w.getD i true = true ∨ w.getD ((i + 1) % w.length) true = true

/-- The edge between consecutive letters `x, y` at nodes `i, j` of a mixed loop. -/
def mixEdge (x y : Bool) (i j : Nat) (half : Bool) : Edge :=
  match x, y with
  | true, true => ⟨i, j, .F, .F, false⟩
  | true, false => ⟨i, j, .L2, .F, half⟩
  | false, true => ⟨i, j, .F, .L2, half⟩
  | false, false => ⟨i, j, .F, .F, true⟩

/-- The mixed label-4 loop of the word `w` (`SU(4) – SU(4)` bifundamentals,
`SU(4) –½(6,4)– USp(4)` through `Λ² = SO(6)`); the length-2 word `[T, F]` is the full
`(6, 4)`. -/
def mixLoop (w : List Bool) : Skeleton :=
  ⟨w.map fun x => if x then ⟨.fac (.A 3), 4, 0⟩ else ⟨.fac (.C 2), 4, 0⟩,
   if w.length = 2 ∧ w ≠ [true, true] then
     [mixEdge (w.getD 0 true) (w.getD 1 true) 0 1 false]
   else (List.range w.length).map fun i =>
     mixEdge (w.getD i true) (w.getD ((i + 1) % w.length) true) i ((i + 1) % w.length) true⟩

/-- The explicit cycle skeleta. -/
def IsCycleSkel (s : Skeleton) : Prop :=
  (∃ n k, 1 ≤ n ∧ 2 ≤ k ∧ s = suLoop n k) ∨
  (∃ n k, 2 ≤ n ∧ 1 ≤ k ∧ s = soUspLoop n k) ∨
  (∃ w, 2 ≤ w.length ∧ MixOK w ∧ s = mixLoop w)

/-! ## The families -/

/-- One simple factor with a conformal Phase 1/2 content (explicit lists: `Exceptional.lean`,
`Classical/`, `Targets/Families.lean`). -/
def InSingle (fs : List Factor) (c : List SHyper) : Prop :=
  ∃ f cs, fs = [f] ∧ c = cs.map ofHyper ∧ f.data.Conformal cs ∧ ∀ x ∈ cs, f.data.HyperValid x

/-- The three rare theories, in both factor orders and all conjugations:
R1 `SU(3) × SU(2)`, `½(8, 2)`; R2 `G₂ × SU(4)`, `(7, 4) ⊕ 4`; R3 `SO(9) × USp(6)`,
`½(16, 6) ⊕ 9`. -/
def rareList : List (List Factor × List SHyper) :=
  [([.A 2, .A 1], [⟨[[1, 1], [1]], true⟩]),
   ([.A 1, .A 2], [⟨[[1], [1, 1]], true⟩]),
   ([.G2, .A 3], [⟨[[1, 0], [1, 0, 0]], false⟩, ⟨[[0, 0], [1, 0, 0]], false⟩]),
   ([.G2, .A 3], [⟨[[1, 0], [1, 0, 0]], false⟩, ⟨[[0, 0], [0, 0, 1]], false⟩]),
   ([.G2, .A 3], [⟨[[1, 0], [0, 0, 1]], false⟩, ⟨[[0, 0], [1, 0, 0]], false⟩]),
   ([.G2, .A 3], [⟨[[1, 0], [0, 0, 1]], false⟩, ⟨[[0, 0], [0, 0, 1]], false⟩]),
   ([.A 3, .G2], [⟨[[1, 0, 0], [1, 0]], false⟩, ⟨[[1, 0, 0], [0, 0]], false⟩]),
   ([.A 3, .G2], [⟨[[1, 0, 0], [1, 0]], false⟩, ⟨[[0, 0, 1], [0, 0]], false⟩]),
   ([.A 3, .G2], [⟨[[0, 0, 1], [1, 0]], false⟩, ⟨[[1, 0, 0], [0, 0]], false⟩]),
   ([.A 3, .G2], [⟨[[0, 0, 1], [1, 0]], false⟩, ⟨[[0, 0, 1], [0, 0]], false⟩]),
   ([.B 4, .C 3], [⟨[[0, 0, 0, 1], [1, 0, 0]], true⟩, ⟨[[1, 0, 0, 0], [0, 0, 0]], false⟩]),
   ([.C 3, .B 4], [⟨[[1, 0, 0], [0, 0, 0, 1]], true⟩, ⟨[[0, 0, 0], [1, 0, 0, 0]], false⟩])]

/-- One of the three rare theories (up to the order of the hypers). -/
def Rare (fs : List Factor) (c : List SHyper) : Prop :=
  ∃ p ∈ rareList, fs = p.1 ∧ c.Perm p.2

/-- `ℓ` of an `SU(2)` irrep of spin `≤ 1` (units `ℓ(□) = 1`). -/
def ellS : List Nat → Nat
  | [1] => 1
  | [2] => 4
  | _ => 0

/-- Dimension of an `SU(2)` irrep of spin `≤ 1`. -/
def dimS : List Nat → Nat
  | [1] => 2
  | [2] => 3
  | _ => 1

/-- The load of `h` at the `SU(2)` factor `a` (units `ℓ(□) = 1`, budget `8`). -/
def su2Load (n : Nat) (h : SHyper) (a : Nat) : Nat :=
  mulH h * ellS (wAt h a) * fprod n fun b => if b = a then 1 else dimS (wAt h b)

/-- **The `SU(2)` world** (Gaiotto's class, CENSUS §3.2): all factors `SU(2)`, all hypers valid
of spin `≤ 1` at every factor (trifundamentals `½(2,2,2)`, bifundamentals, `½(2,3)`,
fundamentals, adjoints), and load exactly `8` at every node. -/
def InSU2World (fs : List Factor) (c : List SHyper) : Prop :=
  (∀ f ∈ fs, f = .A 1) ∧
  (∀ h ∈ c, Valid (gaugeOf fs) h ∧ ∀ a < fs.length, wAt h a ∈ [[0], [1], [2]]) ∧
  ∀ a < fs.length, lsum (c.map fun h => su2Load fs.length h a) = 8

/-- **Cycles** (affine `Ã`, CENSUS §3.3). -/
def InCycle (fs : List Factor) (c : List SHyper) : Prop :=
  ∃ s, IsCycleSkel s ∧ Realizes s fs c

/-- **Dynkin and affine trees** (CENSUS §3.4): the effective graph is a finite ADE or affine
`D̃`/`Ẽ` tree and the node equations `load + residual = budget` hold. -/
def InADE (fs : List Factor) (c : List SHyper) : Prop :=
  ∃ s, budgetOK s = true ∧ (∃ P, IsTreeADE P ∧ EffShape s P) ∧ Realizes s fs c

/-- **`SO(8) – USp(6)` trunks** with at least one exotic end (CENSUS §3.5): `ea` one of the five
exotic `SO(8)` ends; `L` odd towards an `SO(8)` end, even towards a `USp(6)` end. -/
def InTrunk (fs : List Factor) (c : List SHyper) : Prop :=
  ∃ ea ∈ so8Ends.take 5, ∃ L,
    (∃ eb ∈ so8Ends, L % 2 = 1 ∧ Realizes (trunk ea eb L) fs c) ∨
    (∃ eb ∈ usp6Ends, L % 2 = 0 ∧ Realizes (trunk ea eb L) fs c)

/-- **The sporadic list** (CENSUS §4): one of the 265 skeleta. -/
def InSporadic (fs : List Factor) (c : List SHyper) : Prop :=
  ∃ s ∈ sporadic, Realizes s fs c

/-- **The catalogue.** -/
def InCatalogue (fs : List Factor) (c : List SHyper) : Prop :=
  InSingle fs c ∨ Rare fs c ∨ InSU2World fs c ∨ InCycle fs c ∨ InADE fs c ∨ InTrunk fs c ∨
    InSporadic fs c

end Catalogue
end N2
