import N2Classification.Catalogue.Search.Enum

/-!
# Branch reduction: the branches below generic vertices (CENSUS §7.2, route step 2)

A kind is **small** if all its clean labels are `≤ 6` (`SU(2…6)`, `USp(4)`, `USp(6)`, `SO(7)`,
`SO(8)`, `G₂`, the virtual `SO(4)`), and **generic** if its labels are `≥ 7` (`SU(N ≥ 7)`,
`USp(2n ≥ 8)`, `SO(N ≥ 9)`); every admissible kind is one of the two. Generic kinds have only
their defining irreps (`F`/`V`): all exotic roles live at labels `≤ 6`.

A **branch** is the rooted subtree below a small child of a generic vertex. Its root label is
`< 7 ≤` the parent label, so the subtree does not see the parent label, and the parent enters
the child's state only through the cost of the edge at the child and (for the clean label of a
`USp(4)` child using its `5`) whether the parent irrep plays `uspF m≥2`. The cost at the child is
`≥ dim` of the parent irrep, and small budgets are `≤ 24`, so only parents of label `≤ 26`
occur.

* `bstates`: the `48` branch states (`bst kc pc rb b`, with duplicates), generated from all
  generic parents of label `≤ 26` and all tree edges to small kinds with cost `≤` budget;
* **`branch_complete`**: every branch below a generic vertex is, up to the order of children,
  one of `enum 16 st` for some `st ∈ bstates`;
* **`branch_counts`** (kernel): the catalogue has `111` branches in all (`decide +kernel`).

Fuel: `br_fuel` shows that `Br` does not depend on the fuel beyond the label bound
(`2 · yp + 1` below the root, `2 · M + 2` at the root).
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

/-! ## Fuel -/

/-- The fuel needed below a state. -/
def fuelB (st : St) : Nat :=
  if st.root then 2 * st.yp + 2 else 2 * st.yp + (if st.strict then 0 else 1)

theorem labOK_spec {st : St} {y : Nat} (h : labOK st y = true) :
    (st.root = true → y = st.yp) ∧ (st.root = false → y ≤ st.yp ∧ (st.strict = true → y < st.yp)) := by
  unfold labOK at h
  cases hr : st.root <;> cases hs : st.strict <;> simp_all

/-- **Fuel independence.** -/
theorem br_fuel : ∀ (f : Nat) (st : St) (t : RT) (g : Nat), Br f st t → fuelB st < g → Br g st t
  | 0, _, _, _, h, _ => h.elim
  | f + 1, ⟨k0, pc, up, yp, root, strict⟩, .node k y res ch, g, h, hg => by
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    obtain ⟨hk, hadm, hy, hlab, hbud, hfill, hcap, hch⟩ := h
    refine ⟨hk, hadm, hy, hlab, hbud, hfill, hcap, fun c hc => ⟨(hch c hc).1, ?_⟩⟩
    refine br_fuel f _ _ g' (hch c hc).2 ?_
    have hl := labOK_spec hlab
    clear hch hcap hfill hbud hy hlab
    unfold fuelB at hg ⊢
    simp only [cst] at hl hg ⊢
    cases root <;> cases strict <;> by_cases e : y = yp <;> simp_all <;> omega

/-! ## Small and generic kinds -/

/-- All labels `≤ 6`. -/
def smallK (k : Kind) : Bool := (labsOf k).all (· ≤ 6)

/-- The state of a branch: child kind, cost of the parent edge at the child, child irrep, and
whether the parent irrep plays `uspF m≥2`. -/
def bst (kc : Kind) (pc : Nat) (rb : Rep) (b : Bool) : St :=
  ⟨kc, pc, [(rb, if b then .fac (.C 4) else .fac (.D 5), .F)], 7, false, false⟩

/-- The generic kinds of label `≤ 26`. -/
def genParents : List Kind := (kindsUpTo 26).filter fun k => 7 ≤ minLabel k

/-- **The branch states.** -/
def bstates : List St := genParents.flatMap fun kp => (kindsUpTo 6).flatMap fun kc =>
  if smallK kc then (edgeOpts kp kc).filterMap fun e =>
    if cost kc e.2.1 kp e.1 e.2.2 ≤ budget kc then
      some (bst kc (cost kc e.2.1 kp e.1 e.2.2) e.2.1 (uspGe2 kp e.1))
    else none
  else []

theorem dim_ge_of_generic {kp : Kind} {ra : Rep} (ha : KAdm kp = true) (hg : 7 ≤ minLabel kp)
    (hd : 0 < dim kp ra) : minLabel kp ≤ dim kp ra := by
  match kp, ha with
  | .fac (.A n), _ =>
    simp only [minLabel] at hg ⊢
    have : n ≠ 1 := by intro e; subst e; simp at hg
    rw [if_neg this] at hg ⊢
    cases ra <;> simp [dim] at hd ⊢ <;> (try split at hd) <;> simp_all <;> omega
  | .fac (.B n), _ =>
    simp only [minLabel] at hg ⊢
    cases ra <;> simp [dim] at hd ⊢ <;> (try split at hd) <;> simp_all <;> omega
  | .fac (.C n), _ =>
    simp only [minLabel] at hg ⊢
    have : n ≠ 2 := by intro e; subst e; simp at hg
    rw [if_neg this] at hg ⊢
    cases ra <;> simp [dim] at hd ⊢ <;> (try split at hd) <;> simp_all <;> omega
  | .fac (.D n), _ =>
    simp only [minLabel] at hg ⊢
    cases ra <;> simp [dim] at hd ⊢ <;> (try split at hd) <;> simp_all <;> omega
  | .fac .G2, _ => simp [minLabel] at hg
  | .so4, _ => simp [minLabel] at hg

theorem small_budget {k : Kind} (ha : KAdm k = true) (hs : smallK k = true) :
    budget k ≤ 24 ∧ minLabel k ≤ 6 := by
  match k, ha with
  | .fac (.A n), _ =>
    by_cases e : n = 1
    · subst e; decide
    · have : labsOf (.fac (.A n)) = [n + 1] := by unfold labsOf; split <;> simp_all [minLabel]
      simp only [smallK, this] at hs
      simp [budget, minLabel, e] at hs ⊢; omega
  | .fac (.B n), _ =>
    simp [smallK, labsOf, minLabel, budget] at hs ⊢; omega
  | .fac (.C n), _ =>
    by_cases e : n = 2
    · subst e; decide
    · have : labsOf (.fac (.C n)) = [2 * n] := by unfold labsOf; split <;> simp_all [minLabel]
      simp only [smallK, this] at hs
      simp [budget, minLabel, e] at hs ⊢; omega
  | .fac (.D n), _ =>
    simp [smallK, labsOf, minLabel, budget] at hs ⊢; omega
  | .fac .G2, _ => decide
  | .so4, _ => decide

theorem small_lt {k : Kind} (hs : smallK k = true) {y : Nat} (hy : y ∈ labsOf k) : y ≤ 6 := by
  unfold smallK at hs
  exact of_decide_eq_true (List.all_eq_true.mp hs y hy)

/-! ## Reduction to the branch states -/

theorem labelOf_cons_eq (k : Kind) {rb : Rep} {kp kp' : Kind} {ra ra' : Rep}
    (h1 : (kp != .so4) = (kp' != .so4)) (h2 : uspGe2 kp ra = uspGe2 kp' ra')
    (u : List (Rep × Kind × Rep)) :
    labelOf k ((rb, kp, ra) :: u) = labelOf k ((rb, kp', ra') :: u) := by
  unfold labelOf
  split <;> simp only [List.any_cons, h1, h2] <;> rfl

/-- Two non-root states with the same kind, parent cost and label behaviour, and parent label
above all labels of the kind, have the same trees. -/
theorem br_congr {st st' : St} (hr : st.root = false) (hr' : st'.root = false) (hk : st.k = st'.k)
    (hpc : st.pc = st'.pc) (hy : ∀ y ∈ labsOf st.k, y < st.yp ∧ y < st'.yp)
    (hl : ∀ u, labelOf st.k (st.up ++ u) = labelOf st.k (st'.up ++ u)) :
    ∀ {f : Nat} {t : RT}, Br f st t → Br f st' t
  | 0, _, h => h.elim
  | f + 1, .node k y res ch, h => by
    obtain ⟨hk0, hadm, hy0, hlab, hbud, hfill, hcap, hch⟩ := h
    subst hk0
    have hym : y ∈ labsOf st.k := hy0 ▸ (labelOf_mem hadm _).1
    obtain ⟨h1, h2⟩ := hy y hym
    have hcst : ∀ kc ra rb h, cst st y st.k kc ra rb h = cst st' y st.k kc ra rb h := by
      intro kc ra rb h
      simp only [cst, hr, hr', Bool.false_or]
      have e1 : (y != st.yp) = true := by simp; omega
      have e2 : (y != st'.yp) = true := by simp; omega
      rw [e1, e2]
    refine ⟨hk, hadm, ?_, ?_, ?_, hfill, ?_, fun c hc => ⟨(hch c hc).1, ?_⟩⟩
    · rw [hy0, hl, hk]
    · unfold labOK; simp only [hr', Bool.false_eq_true, if_false, Bool.and_eq_true,
        decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
      exact ⟨by omega, Or.inr h2⟩
    · rw [← hpc]; exact hbud
    · have e1 : cap st y = 1 := by unfold cap; simp [hr]; omega
      have e2 : cap st' y = 1 := by unfold cap; simp [hr']; omega
      rw [e2, ← e1]; exact hcap
    · rw [← hcst]; exact (hch c hc).2

/-- **Branch completeness.** Below a generic vertex (kind `kp`, label `y`), a small child
reached through a tree edge `(ra, rb, h)` carries a subtree from the explicit catalogue. -/
theorem branch_complete {stp : St} {y : Nat} {kp kc : Kind} {ra rb : Rep} {h : Bool} {f : Nat}
    {t : RT} (hkp : KAdm kp = true) (hgen : 7 ≤ minLabel kp) (hy : minLabel kp ≤ y)
    (hs : smallK kc = true) (he : edgeOK kp kc ra rb h = true)
    (hbr : Br f (cst stp y kp kc ra rb h) t) :
    ∃ st ∈ bstates, ∃ t' ∈ enum 16 st, SimF 16 t t' := by
  have hkc := (edgeOK_adm he).2
  obtain ⟨hb24, hm6⟩ := small_budget hkc hs
  -- the cost at the child is at most the budget
  have hcb : cost kc rb kp ra h ≤ budget kc := by
    match f, t, hbr with
    | f + 1, .node _ _ _ _, hbr =>
      obtain ⟨hk0, -, -, -, hbud, -⟩ := hbr
      simp only [cst] at hk0 hbud; subst hk0; omega
  have hkp_ne : kp ≠ .so4 := by intro e; subst e; simp [minLabel] at hgen
  -- the state is a branch state
  let st := bst kc (cost kc rb kp ra h) rb (uspGe2 kp ra)
  have hmem : st ∈ bstates := by
    have hd := (edgeOK_dim he).1
    have hdim : dim kp ra ≤ cost kc rb kp ra h := by
      unfold cost
      have := ell_pos kc rb
      have : 1 ≤ (if h = true then 1 else 2) := by split <;> omega
      calc dim kp ra = 1 * 1 * dim kp ra := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul ‹_› ‹_›)
    have := dim_ge_of_generic hkp hgen hd
    simp only [bstates, List.mem_flatMap, genParents, List.mem_filter]
    refine ⟨kp, ⟨mem_kindsUpTo hkp (by omega), by simpa using hgen⟩, kc,
      mem_kindsUpTo hkc hm6, ?_⟩
    rw [if_pos hs, List.mem_filterMap]
    exact ⟨(ra, rb, h), mem_edgeOpts he, by simp only [if_pos hcb]; rfl⟩
  have hbr' : Br f st t := by
    refine br_congr (st := cst stp y kp kc ra rb h) (st' := st) rfl rfl rfl rfl ?_ ?_ hbr
    · intro y' hy'
      have := small_lt hs hy'
      simp only [cst, st, bst]; omega
    · intro u
      simp only [cst, st, bst, List.cons_append, List.nil_append]
      apply labelOf_cons_eq
      · have e : (kp != Kind.so4) = true := by simpa using hkp_ne
        rw [e]; generalize uspGe2 kp ra = b; cases b <;> rfl
      · generalize uspGe2 kp ra = b; cases b <;> rfl
  have hbr16 := br_fuel f st t 16 hbr' (by simp [fuelB, st, bst])
  obtain ⟨t', ht', hsim⟩ := enum_complete 16 st t hbr16
  exact ⟨st, hmem, t', ht', hsim⟩

/-- The number of branches of each branch state. -/
def branchCounts : List Nat := bstates.map fun st => (enum 16 st).length

set_option maxRecDepth 100000 in
/-- **The branch catalogue** (kernel): `48` branch states (with repetitions), `111` + repeated
branches; per state as listed. -/
theorem branch_counts : branchCounts = [1, 29, 1, 2, 1, 1, 3, 3, 1, 1, 8, 6, 1, 1, 2, 1, 1, 1, 1,
    2, 1, 1, 6, 1, 1, 1, 1, 2, 14, 1, 1, 1, 1, 1, 1, 1, 1, 1, 6, 1, 1, 1, 2, 1, 1, 1, 1, 1] := by
  decide +kernel

end Search
end Catalogue
end N2
