import N2Classification.Catalogue.Search.Skel

/-!
# Certified shape tests on skeleta: ADE recognition and isomorphism with listed skeleta

Both tests are *certifying*: an unverified search proposes a witness (a pattern code and a
vertex list, resp. a node bijection), and a Boolean checker, proved sound, validates it. Only
the soundness direction is proved; a test that fails to find a witness just returns `false`
(the finite P6 check `Search/Reduce.lean: P6Check` then fails, it never becomes unsound).

* **ADE** (`adeB s`): `s` satisfies `budgetOK` and its effective graph `effAdj` is isomorphic
  (`Quiver.IsoTo`) to a finite ADE or affine `D̃`/`Ẽ` pattern. Sound: `adeB_sound`,
  `adeB_inADE : adeB s → Realizes s fs c → InADE fs c`.
  The witness search (`adeCand`) works on trees: degrees `≤ 2` ⇒ a path; one vertex of degree
  3 ⇒ `T(p,q,r)` (arms sorted), compared with `D_k, E_{6,7,8}, Ẽ_{6,7,8}`; two vertices of
  degree 3 each with two leaves ⇒ `D̃_{L+4}`; one vertex of degree 4 with four leaves ⇒ `D̃₄`.
* **Isomorphism** (`isoB s₁ s₂`): a node bijection found by matching canonical codes of the
  trees rooted at node `0` of `s₁` and at every node of `s₂`, checked by `skMapB`
  (`skMapB_sound`), so `isoB_realizes : isoB s₁ s₂ → Realizes s₁ fs c → Realizes s₂ fs c`
  (edges may be reversed, except the `½(4,2,2)` edges).
-/

namespace N2
namespace Catalogue
namespace Search

open Quiver

/-! ## Checked isomorphisms -/

/-- The node map of a list. -/
def lmap (l : List Nat) (i : Nat) : Nat := l.getD i 0

/-- Reverse an edge iff its plain image is not an edge of `s₂`. -/
def flOf (s₂ : Skeleton) (σ : Nat → Nat) (e : Edge) : Bool := !(s₂.edges.contains (mapE σ e))

/-- **Checker** for `SkMap s₁ s₂ (lmap σl) (lmap τl) (flOf s₂ (lmap σl))`. -/
def skMapB (s₁ s₂ : Skeleton) (σl τl : List Nat) : Bool :=
  let n := s₁.nodes.length
  let σ := lmap σl
  let τ := lmap τl
  (s₂.nodes.length == n) &&
  (List.range n).all (fun i => decide (σ i < n) && decide (τ i < n) && τ (σ i) == i &&
    σ (τ i) == i && kindAt s₂ (σ i) == kindAt s₁ i &&
    (s₂.nodes.getD (σ i) dfltNode).residual == (s₁.nodes.getD i dfltNode).residual) &&
  s₂.edges.isPerm (s₁.edges.map (imgE σ (flOf s₂ σ))) &&
  s₁.edges.all (fun e => !flOf s₂ σ e || (kindAt s₁ e.a != .so4 && kindAt s₁ e.b != .so4))

theorem skMapB_sound {s₁ s₂ : Skeleton} {σl τl : List Nat} (h : skMapB s₁ s₂ σl τl = true) :
    SkMap s₁ s₂ (lmap σl) (lmap τl) (flOf s₂ (lmap σl)) := by
  simp only [skMapB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, List.isPerm_iff, Bool.or_eq_true, Bool.not_eq_true',
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hn, hi⟩, he⟩, hf⟩ := h
  refine ⟨hn, fun i h => (hi i h).1.1.1.1.1, fun i h => (hi i h).1.1.1.1.2,
    fun i h => (hi i h).1.1.1.2, fun i h => (hi i h).1.1.2, fun i h => (hi i h).1.2,
    fun i h => (hi i h).2, he, ?_⟩
  · intro e hes hfl
    rcases hf e hes with h | h
    · rw [hfl] at h; cases h
    · exact h

/-! ## Canonical codes of rooted skeleta (unverified search) -/

def kindCode : Kind → Nat
  | .fac (.A n) => 10 * n + 1
  | .fac (.B n) => 10 * n + 2
  | .fac (.C n) => 10 * n + 3
  | .fac (.D n) => 10 * n + 4
  | .fac .G2 => 5
  | .so4 => 6
  | _ => 7

def repCode : Rep → Nat
  | .F => 0 | .V => 1 | .adj => 2 | .L2 => 3 | .S => 4 | .seven => 5

/-- Neighbours of `i` with the edge oriented away from `i` (irrep at `i` first). -/
def nbrs (s : Skeleton) (i : Nat) : List (Nat × Rep × Rep × Bool) :=
  s.edges.filterMap fun e =>
    if e.a = i then some (e.b, e.ra, e.rb, e.half)
    else if e.b = i then some (e.a, e.rb, e.ra, e.half) else none

/-- Lexicographic order on codes. -/
def lexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x < y || (x == y && lexLt xs ys)

/-- Insertion sort by code. -/
def insC {α : Type} (x : List Nat × α) : List (List Nat × α) → List (List Nat × α)
  | [] => [x]
  | y :: ys => if lexLt y.1 x.1 then y :: insC x ys else x :: y :: ys

def sortC {α : Type} : List (List Nat × α) → List (List Nat × α)
  | [] => []
  | x :: xs => insC x (sortC xs)

/-- Canonical code of the subtree of `s` at `i` (parent `p`), fuel `f`. -/
def code (s : Skeleton) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, p, i =>
    let nd := s.nodes.getD i dfltNode
    let cs := ((nbrs s i).filter fun x => x.1 != p).map fun x =>
      let c := [repCode x.2.1, repCode x.2.2.1, if x.2.2.2 then 1 else 0] ++ code s f i x.1
      c.length :: c
    [kindCode nd.k, nd.label, nd.residual, cs.length] ++
      (sortC (cs.map fun c => (c, ()))).flatMap Prod.fst

/-- The children of `i` (parent `p`) sorted by code. -/
def sortedCh (s : Skeleton) (f p i : Nat) : List (List Nat × Nat) :=
  sortC (((nbrs s i).filter fun x => x.1 != p).map fun x =>
    ([repCode x.2.1, repCode x.2.2.1, if x.2.2.2 then 1 else 0] ++ code s f i x.1, x.1))

/-- Pair the nodes of two rooted skeleta with equal codes (fuel `f`). -/
def pairUp (s₁ s₂ : Skeleton) : Nat → Nat → Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, i, _, j => [(i, j)]
  | f + 1, p, i, q, j =>
    (i, j) :: ((sortedCh s₁ f p i).zip (sortedCh s₂ f q j)).flatMap fun x =>
      pairUp s₁ s₂ f i x.1.2 j x.2.2

/-- The node map from a pairing. -/
def pmap (n : Nat) (ps : List (Nat × Nat)) : List Nat :=
  (List.range n).map fun i => ((ps.find? fun x => x.1 == i).map Prod.snd).getD 0

def pinv (n : Nat) (ps : List (Nat × Nat)) : List Nat :=
  (List.range n).map fun j => ((ps.find? fun x => x.2 == j).map Prod.fst).getD 0

/-- **Isomorphism test**: rooted at node `0` of `s₁` and at some node `r` of `s₂`. -/
def isoB (s₁ s₂ : Skeleton) : Bool :=
  let n := s₁.nodes.length
  (s₂.nodes.length == n) &&
  (List.range n).any fun r =>
    let ps := pairUp s₁ s₂ (n + 1) n 0 n r
    skMapB s₁ s₂ (pmap n ps) (pinv n ps)

theorem isoB_sound {s₁ s₂ : Skeleton} (h : isoB s₁ s₂ = true) :
    ∃ σ τ fl, SkMap s₁ s₂ σ τ fl := by
  simp only [isoB, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨_, r, _, hr⟩ := h
  exact ⟨_, _, _, skMapB_sound hr⟩

/-- **Realisations transfer along a checked isomorphism.** -/
theorem isoB_realizes {s₁ s₂ : Skeleton} (h : isoB s₁ s₂ = true) {fs : List Semisimple.Factor}
    {c : List Semisimple.SHyper} (hR : Realizes s₁ fs c) : Realizes s₂ fs c := by
  obtain ⟨σ, τ, fl, H⟩ := isoB_sound h
  exact realizes_map H hR

/-! ## ADE recognition -/

/-- Codes of the tree-shaped ADE patterns. -/
inductive ACode
  | A (k : Nat) | D (k : Nat) | E6 | E7 | E8 | Dt (L : Nat) | E6t | E7t | E8t
deriving Repr

def ACode.pat : ACode → Pattern
  | .A k => path k
  | .D k => tri 1 1 (k - 3)
  | .E6 => tri 1 2 2
  | .E7 => tri 1 2 3
  | .E8 => tri 1 2 4
  | .Dt L => dtilde L
  | .E6t => e6t
  | .E7t => e7t
  | .E8t => e8t

def ACode.ok : ACode → Bool
  | .A k => decide (0 < k)
  | .D k => decide (4 ≤ k)
  | _ => true

theorem ACode.tree {c : ACode} (h : c.ok = true) : Catalogue.IsTreeADE c.pat := by
  cases c with
  | A k => exact .inl (.inl ⟨k, by simpa [ACode.ok] using h, rfl⟩)
  | D k => exact .inl (.inr (.inl ⟨k, by simpa [ACode.ok] using h, rfl⟩))
  | E6 => exact .inl (.inr (.inr (.inl rfl)))
  | E7 => exact .inl (.inr (.inr (.inr (.inl rfl))))
  | E8 => exact .inl (.inr (.inr (.inr (.inr rfl))))
  | Dt L => exact .inr (.inl ⟨L, rfl⟩)
  | E6t => exact .inr (.inr (.inl rfl))
  | E7t => exact .inr (.inr (.inr (.inl rfl)))
  | E8t => exact .inr (.inr (.inr (.inr rfl)))

/-- **Checker** for `Quiver.IsoTo n A P vs`. -/
def isoToB (n : Nat) (A : Nat → Nat → Nat) (P : Pattern) (vs : List Nat) : Bool :=
  (vs.length == P.m) && decide vs.Nodup && vs.all (fun v => decide (v < n)) &&
  (List.range n).all (fun j => vs.contains j) &&
  (List.range P.m).all fun a => (List.range P.m).all fun b =>
    A (vs.getD a 0) (vs.getD b 0) == P.adj a b

theorem isoToB_sound {n : Nat} {A : Nat → Nat → Nat} {P : Pattern} {vs : List Nat}
    (h : isoToB n A P vs = true) : IsoTo n A P vs := by
  simp only [isoToB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, fun a b ha hb => h5 a ha b hb⟩


/-! ### A fast checker through edge lists -/

/-- Number of edges `a — b` in an edge list (both orientations; `Pattern.adj`). -/
def cnt (L : List (Nat × Nat)) (a b : Nat) : Nat :=
  lsum (L.map fun e => (if e.1 = a ∧ e.2 = b then 1 else 0) + (if e.2 = a ∧ e.1 = b then 1 else 0))

theorem adj_cnt (P : Pattern) (a b : Nat) : P.adj a b = cnt P.edges a b := rfl

/-- Orient an edge `(min, max)`. -/
def nrm (e : Nat × Nat) : Nat × Nat := if e.1 ≤ e.2 then e else (e.2, e.1)

theorem lsum_congr_mem {α : Type} {f g : α → Nat} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → lsum (l.map f) = lsum (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, lsum]
    rw [h x (List.mem_cons_self ..), lsum_congr_mem (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem cnt_nrm (L : List (Nat × Nat)) (a b : Nat) : cnt (L.map nrm) a b = cnt L a b := by
  unfold cnt
  rw [List.map_map]
  apply lsum_congr_mem
  intro e _
  simp only [Function.comp, nrm]
  split
  · rfl
  · exact Nat.add_comm _ _

theorem cnt_perm {L L' : List (Nat × Nat)} (h : L.Perm L') (a b : Nat) : cnt L a b = cnt L' a b :=
  Quiver.lsum_perm (h.map _)

theorem effAdj_cnt {s : Skeleton} (h : ∀ e ∈ s.edges, skEffW s e = 1 ∧ e.a ≠ e.b) (i j : Nat) :
    effAdj s i j = cnt (s.edges.map fun e => (e.a, e.b)) i j := by
  unfold effAdj cnt
  rw [List.map_map]
  apply lsum_congr_mem
  intro e he
  obtain ⟨h1, h2⟩ := h e he
  simp only [Function.comp]
  rw [h1]
  by_cases c1 : e.a = i ∧ e.b = j
  · rw [if_pos (.inl c1), if_pos c1, if_neg (by omega)]
  · by_cases c2 : e.a = j ∧ e.b = i
    · rw [if_pos (.inr c2), if_neg c1, if_pos (by omega)]
    · rw [if_neg (by omega), if_neg c1, if_neg (by omega)]

theorem cnt_img {E : List (Nat × Nat)} {vs : List Nat} (hE : ∀ e ∈ E, e.1 < vs.length ∧ e.2 < vs.length)
    (hnd : vs.Nodup) {a b : Nat} (ha : a < vs.length) (hb : b < vs.length) :
    cnt (E.map fun e => (vs.getD e.1 0, vs.getD e.2 0)) (vs.getD a 0) (vs.getD b 0) =
      cnt E a b := by
  unfold cnt
  rw [List.map_map]
  apply lsum_congr_mem
  intro e he
  obtain ⟨h1, h2⟩ := hE e he
  simp only [Function.comp]
  simp only [List.getD_inj h1 ha hnd, List.getD_inj h2 hb hnd, List.getD_inj h2 ha hnd,
    List.getD_inj h1 hb hnd]

/-- **Fast checker** for `Quiver.IsoTo n (effAdj s) P vs` (all effective edges simple). -/
def isoToF (s : Skeleton) (P : Pattern) (vs : List Nat) : Bool :=
  (vs.length == P.m) && decide vs.Nodup && vs.all (fun v => decide (v < s.nodes.length)) &&
  (List.range s.nodes.length).all (fun j => vs.contains j) &&
  P.edges.all (fun e => decide (e.1 < P.m) && decide (e.2 < P.m)) &&
  s.edges.all (fun e => skEffW s e == 1 && e.a != e.b) &&
  (s.edges.map fun e => nrm (e.a, e.b)).isPerm
    (P.edges.map fun e => nrm (vs.getD e.1 0, vs.getD e.2 0))

theorem isoToF_sound {s : Skeleton} {P : Pattern} {vs : List Nat} (h : isoToF s P vs = true) :
    IsoTo s.nodes.length (effAdj s) P vs := by
  simp only [isoToF, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, List.contains_iff_mem, List.isPerm_iff, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h2, h3, h4, fun a b ha hb => ?_⟩
  have h7' : ((s.edges.map fun e => (e.a, e.b)).map nrm).Perm
      ((P.edges.map fun e => (vs.getD e.1 0, vs.getD e.2 0)).map nrm) := by
    simpa only [List.map_map, Function.comp_def] using h7
  rw [effAdj_cnt h6, ← cnt_nrm, cnt_perm h7', cnt_nrm, cnt_img (fun e he => by rw [h1]; exact h5 e he) h2 (by rw [h1]; exact ha)
      (by rw [h1]; exact hb), adj_cnt]

/-- Degree in the skeleton. -/
def degS (s : Skeleton) (i : Nat) : Nat := (nbrs s i).length

/-- Walk from `i` away from `p` along vertices of degree `≤ 2` (fuel `f`). -/
def walk (s : Skeleton) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, p, i =>
    i :: match ((nbrs s i).filter fun x => x.1 != p).map Prod.fst with
      | [j] => if degS s i ≤ 2 then walk s f i j else []
      | _ => []

/-- The leaf neighbours of `i`, and its non-leaf neighbours. -/
def leafNbrs (s : Skeleton) (i : Nat) : List Nat :=
  ((nbrs s i).map Prod.fst).filter fun j => degS s j == 1

/-- Proposed ADE code and vertex list of a skeleton (unverified). -/
def adeCand (s : Skeleton) : Option (ACode × List Nat) :=
  let n := s.nodes.length
  let vs := List.range n
  let d3 := vs.filter fun i => 3 ≤ degS s i
  match d3 with
  | [] =>
    match vs.find? fun i => degS s i ≤ 1 with
    | some i => some (.A n, walk s (n + 1) n i)
    | none => none
  | [z] =>
    if degS s z == 3 then
      let arms := ((nbrs s z).map Prod.fst).map fun j => walk s (n + 1) z j
      match (sortC (arms.map fun a => ([a.length], a))).map Prod.snd with
      | [a₁, a₂, a₃] =>
        let code : Option ACode :=
          match a₁.length, a₂.length, a₃.length with
          | 1, 1, r => some (.D (r + 3))
          | 1, 2, 2 => some .E6
          | 1, 2, 3 => some .E7
          | 1, 2, 4 => some .E8
          | 2, 2, 2 => some .E6t
          | 1, 3, 3 => some .E7t
          | 1, 2, 5 => some .E8t
          | _, _, _ => none
        code.map fun c => (c, z :: (a₁ ++ a₂ ++ a₃))
      | _ => none
    else if degS s z == 4 then
      let ls := leafNbrs s z
      if ls.length == 4 then some (.Dt 0, z :: ls) else none
    else none
  | [x, y] =>
    if degS s x == 3 && degS s y == 3 && (leafNbrs s x).length == 2 &&
        (leafNbrs s y).length == 2 then
      -- the path from `x` to `y`
      let start := ((nbrs s x).map Prod.fst).filter fun j => degS s j != 1
      match start with
      | [j] =>
        let path := x :: walk s (n + 1) x j
        let L := path.length - 1
        if path.getLast? == some y then
          some (.Dt L, path ++ leafNbrs s x ++ leafNbrs s y)
        else none
      | [] => if (nbrs s x).any (fun z => z.1 == y) then none else none
      | _ => none
    else none
  | _ => none

/-- **ADE test** (certified): `budgetOK` and an effective-graph isomorphism to a tree ADE
pattern. -/
def adeB (s : Skeleton) : Bool :=
  budgetOK s &&
  match adeCand s with
  | some (c, vs) => c.ok && isoToF s c.pat vs
  | none => false

theorem adeB_sound {s : Skeleton} (h : adeB s = true) :
    budgetOK s = true ∧ ∃ P, IsTreeADE P ∧ EffShape s P := by
  unfold adeB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hb, h⟩ := h
  refine ⟨hb, ?_⟩
  split at h
  · simp only [Bool.and_eq_true] at h
    exact ⟨_, ACode.tree h.1, _, isoToF_sound h.2⟩
  · cases h

theorem adeB_inADE {s : Skeleton} (h : adeB s = true) {fs : List Semisimple.Factor}
    {c : List Semisimple.SHyper} (hR : Realizes s fs c) : InADE fs c := by
  obtain ⟨hb, P, hP, hS⟩ := adeB_sound h
  exact ⟨s, hb, ⟨P, hP, hS⟩, hR⟩

end Search
end Catalogue
end N2
