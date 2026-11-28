import N2Classification.Higgsless.Cover.FinIrrFam
import N2Classification.Higgsless.Cover.FinReg

/-!
# Instantiation: a `½□` at a trivalent `USp` node is a placed `D̃₄` star (`fa_`)

`fa_starDt`: in any flavor-free realisation, a node of kind `USp(2n)`, `n ≥ 3`, whose residual
is a leaf `½□` (`tk_leafOK`) and which has three half edges to three distinct nodes carries the
chain data `FirDt s false 0` of the `D̃₄` star `USp(2)[SO(1)⁴]` (three real legs and the
residual leaf).  With `fir_chain_witness` (or `fir_DtPlaced_of`) this excludes such members from
`adeH_finIrrOpen` (`Targets/HiggslessFinIrrFam.lean`, `fa_star_placed`).

`fa_nodeEqs`: for every finite-shape member (regular or not) the skeleton edges are exactly the
pattern edges and every pattern vertex satisfies `residual + faLoad = budget` (the irregular
analogue of the balance in `fin_solOf`), the starting point of `fa_classify`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

section
variable {s : Skeleton} {fs : List Factor} {c : List SHyper}

theorem fa_roleOf_C {n : Nat} (hn : 3 ≤ n) {r : Rep} {ρ : Role}
    (h : roleOf (.fac (.C n)) r = some ρ) : r = .F ∧ ρ = .uspF n := by
  cases r <;> simp [roleOf] at h
  · exact ⟨rfl, h.symm⟩
  all_goals (rcases n with _ | _ | _ | n <;> simp_all <;> omega)

/-- **One leg of a `USp(2n)` node, `n ≥ 3`.** -/
theorem fa_leg (D : RealData s fs c) (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    {i n k : Nat} (hkC : kindAt s i = .fac (.C n)) (hn : 3 ≤ n) (hk : k < s.edges.length)
    (hh : (s.edges.getD k dE).half = true)
    (hinc : (s.edges.getD k dE).a = i ∨ (s.edges.getD k dE).b = i) :
    ade_oend i (s.edges.getD k dE) ≠ i ∧ ade_oend i (s.edges.getD k dE) < s.nodes.length ∧
    kindAt s (ade_oend i (s.edges.getD k dE)) ≠ .so4 ∧ ade_crep i (s.edges.getD k dE) = .F ∧
    ∃ σ, roleOf (kindAt s (ade_oend i (s.edges.getD k dE))) (ade_orep i (s.edges.getD k dE)) =
      some σ ∧ (ade_SD σ).isSome ∧ roleSO σ = true ∧ 3 ≤ roleDim σ := by
  obtain ⟨hab, _, h3, h4⟩ := ade_cedge D hfs hff hk hh hinc
  have hmem : s.edges.getD k dE ∈ s.edges := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem _
  have hends := D.ends _ hmem
  generalize s.edges.getD k dE = E at hab h3 h4 hinc hends
  have hne : ade_oend i E ≠ i := by
    unfold ade_oend; split
    · rename_i h; rw [← h]; exact fun e => hab e.symm
    · rename_i h; exact h
  have hlt : ade_oend i E < s.nodes.length := by
    unfold ade_oend; split
    · exact hends.2
    · exact hends.1
  have hni : kindAt s i ≠ .so4 := by rw [hkC]; intro h; cases h
  have h4' : kindAt s (ade_oend i E) ≠ .so4 := by
    intro h
    have := (h3 hni h).1
    rw [hkC] at this
    injection this with this; injection this with this; omega
  obtain ⟨ρ, σ, r1, r2, _, s2, hso, _, _, d3, _, _⟩ := h4 hni h4'
  rw [hkC] at r1
  obtain ⟨hF, rfl⟩ := fa_roleOf_C hn r1
  have hρ : roleSO (.uspF n) = false := rfl
  rw [hρ] at hso
  exact ⟨hne, hlt, h4', hF, σ, r2, s2, hso, d3 (by rw [hso]; rfl)⟩

end

section Star
variable {s : Skeleton} {fs : List Factor} {c : List SHyper}

/-- The data of a trivalent `USp(2n)` node `i` with three legs `ks` and a leaf residual. -/
structure FaStar (s : Skeleton) where
  i : Nat
  n : Nat
  k : Nat → Nat
  hi : i < s.nodes.length
  hkC : kindAt s i = .fac (.C n)
  hn : 3 ≤ n
  hk : ∀ j < 3, k j < s.edges.length
  hh : ∀ j < 3, (s.edges.getD (k j) dE).half = true
  hinc : ∀ j < 3, (s.edges.getD (k j) dE).a = i ∨ (s.edges.getD (k j) dE).b = i
  hdist : ∀ j < 3, ∀ j' < 3, ade_oend i (s.edges.getD (k j) dE) =
    ade_oend i (s.edges.getD (k j') dE) → j = j'
  hleaf : tk_leafOK (kindAt s i) (s.nodes.getD i dfltNode).residual = true

namespace FaStar
variable (T : FaStar s)

/-- Pattern vertex `v` of `D̃₄`: `0` the centre, `1, 2, 3` the legs, `4` the residual leaf. -/
def nd (v : Nat) : Nat := if v = 0 ∨ 4 ≤ v then T.i else ade_oend T.i (s.edges.getD (T.k (v - 1)) dE)
def ρ (v : Nat) : Role :=
  if v = 0 ∨ 4 ≤ v then .uspF T.n else
    (roleOf (kindAt s (T.nd v)) (ade_orep T.i (s.edges.getD (T.k (v - 1)) dE))).getD (.uspF T.n)

theorem pE0 {e : Nat} (he : e < 4) : pE (dtilde 0) e = (1 + e, 0) := by
  rw [dt_pE_leaf 0 he]; simp

variable {T}
variable (D : RealData s fs c) (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)

include D hfs hff in
theorem leg {j : Nat} (hj : j < 3) :
    T.nd (j + 1) ≠ T.i ∧ T.nd (j + 1) < s.nodes.length ∧ kindAt s (T.nd (j + 1)) ≠ .so4 ∧
    ade_crep T.i (s.edges.getD (T.k j) dE) = .F ∧
    roleOf (kindAt s (T.nd (j + 1))) (ade_orep T.i (s.edges.getD (T.k j) dE)) =
      some (T.ρ (j + 1)) ∧
    (ade_SD (T.ρ (j + 1))).isSome ∧ roleSO (T.ρ (j + 1)) = true ∧ 3 ≤ roleDim (T.ρ (j + 1)) := by
  have hnd : T.nd (j + 1) = ade_oend T.i (s.edges.getD (T.k j) dE) := by
    unfold nd; rw [if_neg (by omega)]; rfl
  obtain ⟨a1, a2, a3, a4, σ, b1, b2, b3, b4⟩ :=
    fa_leg D hfs hff T.hkC T.hn (T.hk j hj) (T.hh j hj) (T.hinc j hj)
  have hρ : T.ρ (j + 1) = σ := by
    unfold ρ; rw [if_neg (by omega), show j + 1 - 1 = j by omega, hnd, b1]; rfl
  rw [hnd, hρ]
  exact ⟨a1, a2, a3, a4, b1, b2, b3, b4⟩

/-- **The `D̃₄` star chain data.** -/
def toDt : FirDt s false 0 where
  nd := T.nd
  virt v := decide (v = 4)
  sk e := T.k e
  fw e := decide ((s.edges.getD (T.k e) dE).a = T.nd (1 + e))
  ρ := T.ρ
  vleaf v hv h := by
    have : v = 4 := by simpa using h
    subst this; decide
  node v hv h := by
    have h4 : v ≠ 4 := by simpa using h
    rcases (show v = 0 ∨ ∃ j, j < 3 ∧ v = j + 1 by
      rcases v with _ | v
      · exact Or.inl rfl
      · exact Or.inr ⟨v, by omega, rfl⟩) with rfl | ⟨j, hj, rfl⟩
    · unfold nd; rw [if_pos (Or.inl rfl), T.hkC]; exact ⟨T.hi, by intro h; cases h⟩
    · obtain ⟨_, l2, l3, _⟩ := leg D hfs hff hj; exact ⟨l2, l3⟩
  ndinj v hv v' hv' h h' heq := by
    have h4 : v ≠ 4 := by simpa using h
    have h4' : v' ≠ 4 := by simpa using h'
    have n0 : T.nd 0 = T.i := by unfold nd; rw [if_pos (Or.inl rfl)]
    rcases (show v = 0 ∨ ∃ j, j < 3 ∧ v = j + 1 by
      rcases v with _ | v
      · exact Or.inl rfl
      · exact Or.inr ⟨v, by omega, rfl⟩) with rfl | ⟨j, hj, rfl⟩ <;>
    rcases (show v' = 0 ∨ ∃ j, j < 3 ∧ v' = j + 1 by
      rcases v' with _ | v'
      · exact Or.inl rfl
      · exact Or.inr ⟨v', by omega, rfl⟩) with rfl | ⟨j', hj', rfl⟩
    · rfl
    · exact absurd (heq.symm.trans n0) (leg D hfs hff hj').1
    · exact absurd (heq.trans n0) (leg D hfs hff hj).1
    · have e1 : T.nd (j + 1) = ade_oend T.i (s.edges.getD (T.k j) dE) := by
        unfold nd; rw [if_neg (by omega)]; rfl
      have e2 : T.nd (j' + 1) = ade_oend T.i (s.edges.getD (T.k j') dE) := by
        unfold nd; rw [if_neg (by omega)]; rfl
      rw [e1, e2] at heq
      rw [T.hdist j hj j' hj' heq]
  sd v hv h := by
    have h4 : v ≠ 4 := by simpa using h
    rcases (show v = 0 ∨ ∃ j, j < 3 ∧ v = j + 1 by
      rcases v with _ | v
      · exact Or.inl rfl
      · exact Or.inr ⟨v, by omega, rfl⟩) with rfl | ⟨j, hj, rfl⟩
    · have : T.ρ 0 = .uspF T.n := by unfold ρ; rw [if_pos (Or.inl rfl)]
      rw [this]
      refine ⟨rfl, rfl, ?_⟩
      show dtD false 0 0 ≤ 2 * T.n
      have := T.hn; simp [dtD]; omega
    · obtain ⟨_, _, _, _, _, l6, l7, l8⟩ := leg D hfs hff hj
      refine ⟨l6, ?_, ?_⟩
      · rw [l7]; unfold dtT; rw [if_neg (by omega)]; split <;> rfl
      · have : dtD false 0 (j + 1) = 1 := by unfold dtD; rw [if_pos ⟨rfl, rfl⟩, if_neg (by omega)]
        omega
  edge e he h1 h2 := by
    rw [pE0 he] at h1 h2 ⊢
    have hj : e < 3 := by
      have : 1 + e ≠ 4 := by simpa using h1
      omega
    obtain ⟨l1, _, _, l4, l5, _⟩ := leg D hfs hff hj
    refine ⟨T.hk e hj, T.hh e hj, ?_⟩
    have n0 : T.nd 0 = T.i := by unfold nd; rw [if_pos (Or.inl rfl)]
    have r0 : T.ρ 0 = .uspF T.n := by unfold ρ; rw [if_pos (Or.inl rfl)]
    have hnd : T.nd (1 + e) = ade_oend T.i (s.edges.getD (T.k e) dE) := by
      unfold nd; rw [if_neg (by omega), show 1 + e - 1 = e by omega]
    rw [show 1 + e = e + 1 by omega] at hnd ⊢
    simp only
    rw [n0, r0]
    have hinc := T.hinc e hj
    generalize hE : s.edges.getD (T.k e) dE = E at hinc l4 l5 hnd
    rw [hnd] at l1 l5 ⊢
    have hC : roleOf (kindAt s T.i) .F = some (.uspF T.n) := by
      rw [T.hkC]; obtain ⟨n, hn⟩ : ∃ m, T.n = m + 3 := ⟨T.n - 3, by have := T.hn; omega⟩
      rw [hn]; rfl
    unfold EdgeOK
    by_cases ha : E.a = T.i
    · have ho : ade_oend T.i E = E.b := by unfold ade_oend; rw [if_pos ha]
      have hfw : decide (E.a = ade_oend T.i E) = false := by
        rw [ho]; simp; intro h; exact l1 (by rw [ho, ← h, ha])
      rw [hfw]; simp only [Bool.false_eq_true, if_false]
      unfold ade_crep at l4; rw [if_pos ha] at l4
      unfold ade_orep at l5; rw [if_pos ha] at l5
      rw [ho] at l5 ⊢
      exact ⟨rfl, ha, l5, by rw [ha, l4]; exact hC⟩
    · have hb : E.b = T.i := by rcases hinc with h | h; exact absurd h ha; exact h
      have ho : ade_oend T.i E = E.a := by unfold ade_oend; rw [if_neg ha]
      have hfw : decide (E.a = ade_oend T.i E) = true := by rw [ho]; simp
      rw [hfw]; simp only [if_true]
      unfold ade_crep at l4; rw [if_neg ha] at l4
      unfold ade_orep at l5; rw [if_neg ha] at l5
      rw [ho] at l5 ⊢
      exact ⟨rfl, hb, l5, by rw [hb, l4]; exact hC⟩
  leaf j hj h := by
    have : j = 3 := by have := of_decide_eq_true h; omega
    subst this
    have n0 : T.nd 0 = T.i := by unfold nd; rw [if_pos (Or.inl rfl)]
    have r0 : T.ρ 0 = .uspF T.n := by unfold ρ; rw [if_pos (Or.inl rfl)]
    simp only [show ¬ (3 < 2) by omega, if_false]
    rw [n0, r0, T.hkC]
    refine ⟨rfl, ?_⟩
    rw [← T.hkC]; exact T.hleaf
  vone j hj j' hj' h h' _ := by
    have := of_decide_eq_true h; have := of_decide_eq_true h'; omega

end FaStar
end Star

/-! ## The node equation on the pattern (any finite-shape member, regular or not) -/

section NodeEq
variable {s : Skeleton} {P : Pattern}

/-- The load at pattern vertex `a`, edge by edge. -/
def faLoad (C : TreeCtx s P) (a : Nat) : Nat :=
  ((List.range P.edges.length).map fun e =>
    if (pE P e).1 = a then ell (C.K a) (C.Rp e a) * dim (C.K (pE P e).2) (C.Rp e (pE P e).2)
    else if (pE P e).2 = a then ell (C.K a) (C.Rp e a) * dim (C.K (pE P e).1) (C.Rp e (pE P e).1)
    else 0).sum

/-- **Node equation**: residual plus the pattern-edge loads is the budget. -/
theorem fa_nodeEq (C : TreeCtx s P) (hb : budgetOK s = true)
    (hsurj : ∀ k < s.edges.length, ∃ e < P.edges.length, C.ks e = k) {a : Nat} (ha : a < P.m) :
    (s.nodes.getD (C.vx a) dfltNode).residual + faLoad C a = budget (C.K a) := by
  have h := ade_budget_eq hb (C.vx_lt ha)
  rw [C.fin_load hsurj] at h
  unfold faLoad TreeCtx.K
  rw [← h, Nat.add_comm]
  congr 1
  apply congrArg
  apply List.map_congr_left
  intro e he
  have he' := List.mem_range.mp he
  by_cases h1 : (pE P e).1 = a
  · rw [if_pos h1, C.fin_contrib he' (Or.inl ⟨h1.symm, rfl⟩)]; rfl
  · rw [if_neg h1]
    by_cases h2 : (pE P e).2 = a
    · rw [if_pos h2, C.fin_contrib he' (Or.inr ⟨h2.symm, rfl⟩)]; rfl
    · rw [if_neg h2, C.fin_contrib0 he' ha h1 h2]

/-- **Node equations of a finite-shape member**: a tree context with all skeleton edges on the
pattern, and the node equation at every pattern vertex. -/
theorem fa_nodeEqs {fs : List Factor} {c : List SHyper} (hb : budgetOK s = true)
    (hf : ffB s = true) (hP : IsFiniteADE P) (hS : EffShape s P) (hR : Realizes s fs c) :
    ∃ C : TreeCtx s P, (∀ k < s.edges.length, ∃ e < P.edges.length, C.ks e = k) ∧
      ∀ a < P.m, (s.nodes.getD (C.vx a) dfltNode).residual + faLoad C a = budget (C.K a) := by
  obtain ⟨vs, hiso⟩ := hS
  obtain ⟨D⟩ := realData_of hR
  have hsimp := tree_simple (P := P) (Or.inl hP)
  obtain ⟨C, -⟩ := treeCtx_of hiso hf hsimp.1 hsimp.2 (fin_rng hP)
  have hsurj := C.fin_surj D.ends hsimp.1 hsimp.2
  exact ⟨C, hsurj, fun a ha => fa_nodeEq C hb hsurj ha⟩

end NodeEq

end N2.HU
