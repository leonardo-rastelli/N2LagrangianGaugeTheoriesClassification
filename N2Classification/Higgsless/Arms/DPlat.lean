import N2Classification.Higgsless.Arms.DSmall
import N2Classification.Higgsless.Arms.DPlatRun
import N2Classification.Higgsless.Arms.PlatFork
import N2Classification.Higgsless.Arms.PlatMain

/-!
# `D` shapes through the plateau are `c = 6` chains (`armD_plat`)

Skeleton lemmas and kernel facts for the plateau case of the `D` shapes.

* `armD_wsk_b2c2`, `armD_wsk_psk`: the skeleton of a fork and a path word is the fork gadget
  `armD_gF f` with the tail of the word attached;
* `armD_pref_ok`: the plateau prefixes are an `SO(7)` centre entering a `USp(6)` through the
  spinor (plateau state at step 1) or the vector (`USp(6)+½□`, plateau state at step 2);
* `armD_forkB3_ok`: the leaves of such a centre are `SU(2)`s through `S` or `V`;
* `armD_gad_ok`: the fork gadgets are the end gadgets `0, 1, 2` (through `S`), `9, 10, 11`
  (through `V`) of the `c = 6` chains.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- The fork as a rooted skeleton (root `0`, residual `0` at the centre). -/
def armD_gF (f : Fork) : Skeleton :=
  ⟨[⟨f.K0, 0, 0⟩, ⟨f.K1, 0, budget f.K1 - ell f.K1 f.iv1 * dim f.K0 f.iu1⟩,
     ⟨f.K2, 0, budget f.K2 - ell f.K2 f.iv2 * dim f.K0 f.iu2⟩],
   [⟨0, 1, f.iu1, f.iv1, true⟩, ⟨0, 2, f.iu2, f.iv2, true⟩]⟩

theorem aff_b2r_ne {K : Kind} (h : K ≠ .fac (.B 2)) (r : Rep) : aff_b2r K r = r := by
  unfold aff_b2r; split
  · exact absurd rfl h
  · rfl

theorem aff_b2k_ne {K : Kind} (h : K ≠ .fac (.B 2)) : aff_b2k K = K := by
  unfold aff_b2k; split
  · exact absurd rfl h
  · rfl

theorem gd_drop1 {α : Type} (l : List α) (d : α) (a : Nat) :
    (l.drop 1).getD a d = l.getD (a + 1) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]

/-- The kinds of `armD_wsk`. -/
theorem armD_wsk_kind (f : Fork) (P : Skeleton) (a : Nat) :
    kindAt (armD_wsk f P) (if a = 0 then 0 else a + 2) = kindAt P a := by
  by_cases h : a = 0
  · subst h; rfl
  · rw [if_neg h]
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    show (([P.nodes.getD 0 dfltNode, _, _] ++ P.nodes.drop 1).getD (a' + 1 + 2) dfltNode).k = _
    rw [show a' + 1 + 2 = [P.nodes.getD 0 dfltNode,
      (⟨f.K1, 0, budget f.K1 - ell f.K1 f.iv1 * dim f.K0 f.iu1⟩ : Node),
      ⟨f.K2, 0, budget f.K2 - ell f.K2 f.iv2 * dim f.K0 f.iu2⟩].length + a' from by simp; omega,
      sko_getD_ge, gd_drop1]
    rfl

/-- **Normalisation commutes with `armD_wsk`** (no `SO(5)` in the fork). -/
theorem armD_wsk_b2c2 (f : Fork) (P : Skeleton) (h0 : kindAt P 0 ≠ .fac (.B 2))
    (h1 : f.K1 ≠ .fac (.B 2)) (h2 : f.K2 ≠ .fac (.B 2)) :
    aff_b2c2 (armD_wsk f P) = armD_wsk f (aff_b2c2 P) := by
  have hk0 : kindAt (armD_wsk f P) 0 = kindAt P 0 := armD_wsk_kind f P 0
  have hk1 : kindAt (armD_wsk f P) 1 = f.K1 := rfl
  have hk2 : kindAt (armD_wsk f P) 2 = f.K2 := rfl
  unfold aff_b2c2
  congr 1
  · show ([P.nodes.getD 0 dfltNode, _, _] ++ P.nodes.drop 1).map _ =
      [(P.nodes.map _).getD 0 dfltNode, _, _] ++ (P.nodes.map _).drop 1
    rw [List.map_append, List.map_drop]
    congr 1
    simp only [List.map_cons, List.map_nil, aff_b2k_ne h1, aff_b2k_ne h2]
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases P.nodes[0]? <;> rfl
  · show ([(⟨0, 1, f.iu1, f.iv1, true⟩ : Edge), ⟨0, 2, f.iu2, f.iv2, true⟩] ++ P.edges.map _).map
        (aff_b2E (armD_wsk f P)) =
      [(⟨0, 1, f.iu1, f.iv1, true⟩ : Edge), ⟨0, 2, f.iu2, f.iv2, true⟩] ++
        (P.edges.map (aff_b2E P)).map _
    rw [List.map_append, List.map_map, List.map_map]
    congr 1
    · simp only [List.map_cons, List.map_nil, aff_b2E, hk0, hk1, hk2, aff_b2r_ne h0,
        aff_b2r_ne h1, aff_b2r_ne h2]
    · apply List.map_congr_left
      intro e _
      simp only [Function.comp_apply, aff_b2E, armD_wsk_kind]
      try rfl

/-- **The skeleton of a fork and a path word**: the fork gadget with the tail of the word. -/
theorem armD_wsk_psk (f : Fork) (n0 : Kind × Nat) (N' : List (Kind × Nat)) (r0 : Rep × Rep)
    (R' : List (Rep × Rep)) (hn0 : n0.1 ≠ .so4) (hN : 0 < N'.length) :
    armD_wsk f (pSk (n0 :: N') (r0 :: R')) =
      faAtt ⟨[⟨n0.1, 0, n0.2⟩, ⟨f.K1, 0, budget f.K1 - ell f.K1 f.iv1 * dim f.K0 f.iu1⟩,
          ⟨f.K2, 0, budget f.K2 - ell f.K2 f.iv2 * dim f.K0 f.iu2⟩],
        [⟨0, 1, f.iu1, f.iv1, true⟩, ⟨0, 2, f.iu2, f.iv2, true⟩]⟩ (pSk N' R')
        ⟨0, 3, r0.1, r0.2, true⟩ := by
  unfold armD_wsk faAtt
  congr 1
  · rw [psk_nodes, psk_nodes]; rfl
  · rw [psk_edges, psk_edges]
    show _ ++ ((List.range (N'.length + 1 - 1)).map (pskE (n0 :: N') (r0 :: R'))).map _ = _
    rw [show N'.length + 1 - 1 = (N'.length - 1) + 1 by omega, List.range_succ_eq_map,
      List.map_cons, List.map_cons, List.map_map, List.map_map, List.map_map]
    congr 2
    · unfold pskE
      show (⟨_, _, _, _, _⟩ : Edge) = _
      simp only [List.getD_cons_zero, if_neg hn0]
      rfl
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, pskE, List.getD_cons_succ, faShE]
      split
      · simp only [if_neg (show ¬ (i + 1 + 1 = 0) by omega), if_neg (show ¬ (i + 1 = 0) by omega)]
        congr 1
      · simp only [if_neg (show ¬ (i + 1 + 1 = 0) by omega), if_neg (show ¬ (i + 1 = 0) by omega)]
        congr 1

/-- A plateau prefix of a `D` shape. -/
def armD_prefOK (p : List ArmL) : Bool :=
  (p.getD 0 armLd).1.K == .fac (.B 3) && (p.getD 0 armLd).1.R == 12 &&
  plrN (p.getD 0 armLd) == (.fac (.B 3), 0) && (p.getD 0 armLd).2.2.1 == .fac (.C 3) &&
  ((p.length == 1 && plrR (p.getD 0 armLd) == (.S, .F)) ||
   (p.length == 2 && plrR (p.getD 0 armLd) == (.V, .F) &&
     plrN (p.getD 1 armLd) == (.fac (.C 3), 1) && plrR (p.getD 1 armLd) == (.F, .V) &&
     (p.getD 1 armLd).2.2.1 == .fac (.D 4)))

theorem armD_pref_ok : armD_pref.all armD_prefOK = true := by decide

/-- The leaves of an `SO(7)` centre with budget `12` left are `SU(2)`s through `S` or `V`. -/
def armD_forkB3 (f : Fork) : Bool :=
  !((forkSt f).K == .fac (.B 3) && (forkSt f).R == 12) ||
  (f.K1 == .fac (.A 1) && f.iv1 == .F && (f.iu1 == .S || f.iu1 == .V) &&
   f.K2 == .fac (.A 1) && f.iv2 == .F && (f.iu2 == .S || f.iu2 == .V))

set_option maxRecDepth 100000 in
theorem armD_forkB3_ok : armD_forks.all armD_forkB3 = true := by decide +kernel

def armD_optReach (o : Option ArmSt) : Bool :=
  match o with
  | some t => armReach.contains t
  | none => false

theorem armD_optReach_getD {o : Option ArmSt} (d : ArmSt) (h : armD_optReach o = true) :
    o.getD d ∈ armReach := by
  cases o with
  | none => exact absurd h (by simp [armD_optReach])
  | some v => simpa [armD_optReach] using h

/-- The state after a plateau prefix of a `D` shape is a reachable state of the path automaton. -/
def armD_prefReach (p : List ArmL) : Bool :=
  match p.getLast? with
  | some l => armD_optReach (arm_next l.1 l.2.1 l.2.2.1 l.2.2.2)
  | none => false

set_option maxRecDepth 100000 in
theorem armD_pref_reach : armD_pref.all armD_prefReach = true := by decide +kernel

/-- The end gadget of a fork `SO(7)[SU(2), SU(2)]` entering through `jA`: index in `fa_cEnd`
and certificate. -/
def armD_gad (iu1 iu2 jA : Rep) : Nat × List Nat × List Nat :=
  let o := if jA == .S then 0 else 9
  if iu1 == .S && iu2 == .S then (o, [0, 1, 2], [0, 1, 2])
  else if iu1 == .S && iu2 == .V then (o + 1, [0, 1, 2], [0, 1, 2])
  else if iu1 == .V && iu2 == .S then (o + 1, [0, 2, 1], [0, 2, 1])
  else (o + 2, [0, 1, 2], [0, 1, 2])

/-- The fork gadgets are end gadgets of the `c = 6` chains. -/
theorem armD_gad_ok : ([Rep.S, Rep.V].all fun iu1 => [Rep.S, Rep.V].all fun iu2 =>
    [Rep.S, Rep.V].all fun jA =>
      aff_skB (armD_gF ⟨.fac (.B 3), iu1, .fac (.A 1), .F, iu2, .fac (.A 1), .F⟩)
        (faCE (armD_gad iu1 iu2 jA).1).1 (armD_gad iu1 iu2 jA).2.1 (armD_gad iu1 iu2 jA).2.2 [] &&
      decide ((armD_gad iu1 iu2 jA).1 < fa_cEnd.length) &&
      ((faCE (armD_gad iu1 iu2 jA).1).2.1 == jA) &&
      ((faCE (armD_gad iu1 iu2 jA).1).2.2 == (jA == .V))) = true := by
  decide +kernel

end N2.HU
