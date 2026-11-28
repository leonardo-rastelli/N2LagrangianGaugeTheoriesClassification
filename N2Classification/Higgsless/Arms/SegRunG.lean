import N2Classification.Higgsless.Arms.SegRun

/-!
# The path automaton along a segment, general start (`seg_`)

The run `T.run o st0` of `Arms/SegRun.lean`, started at an arbitrary position `o < n` in a state
`st0` with the kind of `av o` and `st0.R = res (av o) + cost of the edge ae o` (at the centre of
a `D` shape: the budget minus the costs of the two leaves).  The meaning of the `D̃` flag after
the first step, `T.Inv (o + 1)`, is supplied by the caller (`hI1`).

* `grun_trans`: every step is an allowed transition;
* `grun_acc`: the state at a degree-one end is accepting;
* `grun_dt`: a `D̃` detected after the first step is placed (Higgs witness);
* `grun_reach`, `grun_good`: the run stays in a closed set of states, and in its good part;
* `grun_dfs`: the run is a walk of the check `armDfs`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

namespace ArmSeg
variable {s : Skeleton} {P : Pattern} {C : TreeCtx s P} {n : Nat} (T : ArmSeg C n)
  {o : Nat} {st0 : ArmSt} (hon : o < n)
  (h0K : st0.K = C.K (T.av o))
  (h0R : st0.R = C.gres (T.av o) + C.Cn (T.ae o) (T.av o))

include h0K in
/-- The state after at least one step. -/
theorem gstate (t : Nat) (ht : o + t < n) :
    (T.run o st0 (t + 1)).R = budget (C.K (T.av (o + t + 1))) -
      C.Cn (T.ae (o + t)) (T.av (o + t + 1)) ∧
    (T.run o st0 (t + 1)).rl = some (C.Rp (T.ae (o + t)) (T.av (o + t + 1))) ∧
    (T.run o st0 (t + 1)).pso4 = aff_isSo4 (C.K (T.av (o + t))) := by
  obtain ⟨-, h2, h3, h4⟩ := arm_next_getD (T.run o st0 t) (C.Rp (T.ae (o + t)) (T.av (o + t)))
    (C.K (T.av (o + t + 1))) (C.Rp (T.ae (o + t)) (T.av (o + t + 1)))
  have h2' : (T.run o st0 (t + 1)).R = _ := h2
  have h3' : (T.run o st0 (t + 1)).rl = _ := h3
  have h4' : (T.run o st0 (t + 1)).pso4 = _ := h4
  rw [T.run_K h0K t] at h2' h4'
  refine ⟨?_, h3', h4'⟩
  rw [C.aff_cn (T.he (o + t) ht) (T.ends' ht)]
  exact h2'

include h0K h0R in
/-- The residual of the current vertex in a transition. -/
theorem gres' {t : Nat} (ht : o + t < n) :
    (T.run o st0 t).R - ell (C.K (T.av (o + t))) (C.Rp (T.ae (o + t)) (T.av (o + t))) *
      dim (C.K (T.av (o + t + 1))) (C.Rp (T.ae (o + t)) (T.av (o + t + 1))) = C.gres (T.av (o + t)) ∧
    ell (C.K (T.av (o + t))) (C.Rp (T.ae (o + t)) (T.av (o + t))) *
      dim (C.K (T.av (o + t + 1))) (C.Rp (T.ae (o + t)) (T.av (o + t + 1))) ≤ (T.run o st0 t).R := by
  rw [← C.aff_cn (T.he (o + t) ht) (T.ends (o + t) ht)]
  rcases t with _ | t
  · show st0.R - C.Cn (T.ae o) (T.av o) = C.gres (T.av o) ∧ C.Cn (T.ae o) (T.av o) ≤ st0.R
    rw [h0R]; exact ⟨by omega, by omega⟩
  · have eq := T.node (o + (t + 1)) (by omega) ht
    rw [show o + (t + 1) - 1 = o + t by omega] at eq
    rw [(T.gstate h0K t (by omega)).1]
    rw [show o + t + 1 = o + (t + 1) by omega]
    omega

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true)
  (hf : ffB s = true) (hR : Realizes s fs c)

include hon h0K h0R D hfs hff hb hf hR in
/-- **Every step of the run is an allowed transition.** -/
theorem grun_trans (hlab : ∀ a, o < a → a ≤ n → aff_lab (C.K (T.av a)) ≤ 21) {t : Nat}
    (ht : o + t < n) :
    ((T.letter o st0 t).2.1, (T.letter o st0 t).2.2.1, (T.letter o st0 t).2.2.2, T.nxt o st0 t) ∈
      arm_trans 21 (T.run o st0 t) := by
  have hn : 0 < n := by omega
  have he := T.he (o + t) ht
  have hE1 := T.ends (o + t) ht
  have hE2 := T.ends' ht
  obtain ⟨hres, hcost⟩ := T.gres' h0K h0R ht
  have hKt := T.run_K h0K (st0 := st0) t
  have hbud : ell (C.K (T.av (o + t + 1))) (C.Rp (T.ae (o + t)) (T.av (o + t + 1))) *
      dim (C.K (T.av (o + t))) (C.Rp (T.ae (o + t)) (T.av (o + t))) ≤
      budget (C.K (T.av (o + t + 1))) := by
    rw [← C.aff_cn he hE2]
    have hv := C.vx_lt (T.lt hn (i := o + t + 1) (by omega))
    have h1 := ade_budget_eq hb hv
    have h2 := C.load_ge (C.vx (T.av (o + t + 1))) [T.ae (o + t)] (by simp) (by simpa using he)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h2
    have : C.Cn (T.ae (o + t)) (T.av (o + t + 1)) ≤ load s (C.vx (T.av (o + t + 1))) := h2
    show C.Cn _ _ ≤ budget (kindAt s _)
    omega
  have heok : aff_eok (C.K (T.av (o + t))) (C.Rp (T.ae (o + t)) (T.av (o + t)))
      (C.K (T.av (o + t + 1))) (C.Rp (T.ae (o + t)) (T.av (o + t + 1))) = true := by
    have := C.aff_eok_pat D hfs hff he
    rcases hE1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2] at this; exact this
    · rw [← h1, ← h2, aff_eok_symm] at this; exact this
  have hv0 := C.vx_lt (T.lt hn (i := o + t) (by omega))
  have hok : arm_ok 21 (T.run o st0 t) (C.Rp (T.ae (o + t)) (T.av (o + t)))
      (C.K (T.av (o + t + 1))) (C.Rp (T.ae (o + t)) (T.av (o + t + 1))) = true := by
    unfold arm_ok
    rw [hKt]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨hlab _ (by omega) (by omega), heok⟩, hcost⟩, hbud⟩, ?_⟩, ?_⟩
    · rw [hres]; exact arm_clResOK hfs hff hb hf hR hv0
    · rw [hres]; exact arm_ff_res hfs hR hff hb _ hv0
  unfold arm_trans letter nxt
  simp only [List.mem_flatMap, List.mem_filterMap]
  refine ⟨C.Rp (T.ae (o + t)) (T.av (o + t)), ?_, C.K (T.av (o + t + 1)), ?_,
    C.Rp (T.ae (o + t)) (T.av (o + t + 1)), ?_, by rw [if_pos hok]⟩
  · rw [hKt]; exact (C.aff_edge_lab D hfs hff he hE1).2.1
  · exact aff_kinds_of (hlab _ (by omega) (by omega)) (C.aff_edge_lab D hfs hff he hE2).1
  · exact (C.aff_edge_lab D hfs hff he hE2).2.1

include hon h0K hfs hff hb hf hR in
/-- The state at a degree-one end is accepting. -/
theorem grun_acc {t : Nat} (ht : o + t = n)
    (hN : C.gres (T.av n) + C.Cn (T.ae (n - 1)) (T.av n) = budget (C.K (T.av n))) :
    arm_acc (T.run o st0 t) = true := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hs := (T.gstate h0K t' (by omega)).1
  rw [show o + t' + 1 = n by omega, show o + t' = n - 1 by omega] at hs
  unfold arm_acc
  rw [T.run_K h0K (t' + 1), hs, ht]
  rw [show budget (C.K (T.av n)) - C.Cn (T.ae (n - 1)) (T.av n) = C.gres (T.av n) by omega]
  have hv := C.vx_lt (T.lt (by omega : 0 < n) (i := n) (Nat.le_refl _))
  simp only [Bool.and_eq_true]
  exact ⟨arm_clResOK hfs hff hb hf hR hv, arm_ff_res hfs hR hff hb _ hv⟩

include h0K h0R in
/-- **The `D̃` flag** after at least one step. -/
theorem grun_flag (hI1 : T.nxt o st0 0 ≠ none → (T.run o st0 1).fl = true → T.Inv (o + 1)) :
    ∀ t, o + t + 1 ≤ n →
    (∀ u, u ≤ t → T.nxt o st0 u ≠ none) → (T.run o st0 (t + 1)).fl = true → T.Inv (o + t + 1) := by
  intro t
  induction t with
  | zero => intro _ hno h; exact hI1 (hno 0 (Nat.le_refl _)) h
  | succ t ih =>
    intro ht hno hfl
    have hn := hno (t + 1) (Nat.le_refl _)
    obtain ⟨u, hu⟩ : ∃ u, T.nxt o st0 (t + 1) = some u := by
      cases h : T.nxt o st0 (t + 1)
      · exact absurd h hn
      · exact ⟨_, rfl⟩
    rw [T.run_of_nxt hu] at hfl
    obtain ⟨hres, -⟩ := T.gres' h0K h0R (t := t + 1) (by omega)
    have hKt := T.run_K h0K (st0 := st0) (t + 1)
    obtain ⟨-, hrl, hps⟩ := T.gstate h0K t (by omega)
    rw [← hKt] at hres
    unfold nxt at hu
    dsimp only [arm_next] at hu
    split at hu
    · exact absurd hu (by simp)
    injection hu with hu
    subst hu
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hfl
    rw [show o + (t + 1) = o + t + 1 by omega] at hKt hres
    rcases hfl with ⟨⟨⟨⟨hfa, hnm⟩, hs4a⟩, hs4b⟩, hd4⟩ | hleaf
    · obtain ⟨x, hxa, hL, h4, h5, h6⟩ := ih (by omega) (fun u hu => hno u (by omega)) hfa
      refine ⟨x, by omega, hL, fun b hb1 hb2 => ?_, fun b hb1 hb2 => ?_, fun b hb1 hb2 => ?_⟩
      · by_cases hba : b = o + t + 1
        · subst hba
          rw [hKt] at hnm
          rw [show o + t + 1 - 1 = o + t by omega]
          simpa [arm_nm, hrl, TreeCtx.grl, ← Nat.add_assoc] using hnm
        · exact h4 b hb1 (by omega)
      · by_cases hba : b = o + t + 1 + 1
        · subst hba; intro h; rw [show o + (t + 1) + 1 = o + t + 1 + 1 by omega, h] at hs4b
          simp [aff_isSo4] at hs4b
        · by_cases hba' : b = o + t + 1
          · subst hba'; intro h; rw [hKt, h] at hs4a; simp [aff_isSo4] at hs4a
          · exact h5 b hb1 (by omega)
      · by_cases hba : b = o + t + 1
        · subst hba; intro h; rw [hKt, h] at hd4; simp [arm_isD4] at hd4
        · exact h6 b hb1 (by omega)
    · unfold arm_leaf at hleaf
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hleaf
      obtain ⟨⟨⟨⟨⟨⟨hC, hF⟩, hok⟩, hnm⟩, -⟩, hp4⟩, hK4⟩ := hleaf
      rw [show o + (t + 1) = o + t + 1 by omega] at hF hok hnm hK4
      rw [hres] at hok
      rw [hKt] at hC hok hnm
      have hsg : C.grl (T.ae (o + t)) (T.av (o + t + 1)) =
          C.grl (T.ae (o + t + 1)) (T.av (o + t + 1)) := by
        simpa [arm_nm, hrl, TreeCtx.grl] using hnm
      have hlr : leafRole (C.K (T.av (o + t + 1))) =
          C.grl (T.ae (o + t + 1)) (T.av (o + t + 1)) := by
        unfold TreeCtx.grl; rw [hF]
        generalize C.K (T.av (o + t + 1)) = K at hC
        rcases K with (m | m | m | m | _ | _ | _ | _ | _) | _ <;> simp [arm_isC] at hC
        rcases m with _ | _ | _ | m <;> rfl
      have hprev : C.K (T.av (o + t)) ≠ .so4 := by
        intro h4; rw [hps, h4] at hp4; simp [aff_isSo4] at hp4
      have hcur : C.K (T.av (o + t + 1)) ≠ .so4 := by
        intro h4; rw [h4] at hC; simp [arm_isC] at hC
      refine ⟨o + t + 1, by omega, ?_, fun b hb1 hb2 => by omega, fun b hb1 hb2 => ?_,
        fun b hb1 hb2 => ?_⟩
      · refine ⟨T.av (o + t), T.ae (o + t), T.av (o + t + 1), 0, true, fun _ => rfl,
          ⟨T.he _ (by omega), ?_, hprev, hsg⟩, (fun h => by cases h), fun _ => ⟨hlr, hok⟩,
          fun i h1 h2 heq => ?_, (fun h => by cases h), fun ρ hρ => ?_⟩
        · exact T.ends (o + t) (by omega)
        · have := T.inj i h2 (o + t) (by omega) heq; omega
        · exact seg_leafRole_usp (by rw [hlr, hρ])
      · rcases (show b = o + t + 1 ∨ b = o + t + 1 + 1 by omega) with h | h
        · subst h; exact hcur
        · subst h; intro h4; rw [h4] at hK4; simp [aff_isSo4] at hK4
      · have : b = o + t + 1 := by omega
        subst this
        intro h4; rw [h4] at hC; simp [arm_isC] at hC

include h0K h0R D hfs hff in
/-- **A `D̃` detected after the first step is a placed `D̃`.** -/
theorem grun_dt (hI1 : T.nxt o st0 0 ≠ none → (T.run o st0 1).fl = true → T.Inv (o + 1))
    (hD : D.ResEq)
    {t : Nat} (ht : o + t + 1 < n)
    (hno : ∀ u, u ≤ t → T.nxt o st0 u ≠ none) (hdt : T.nxt o st0 (t + 1) = none) :
    HasHiggsWitness fs c := by
  have hdt' := hdt
  unfold nxt at hdt'
  dsimp only [arm_next] at hdt'
  split at hdt'
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hfl, hleaf⟩ := hc
    obtain ⟨x, hxa, ⟨pA, eA, pB, eB, vB, l1, l2, l3, l4, l5, l6, l7⟩, hsx, h4x, h8x⟩ :=
      T.grun_flag h0K h0R hI1 t (by omega) hno hfl
    obtain ⟨hres, -⟩ := T.gres' h0K h0R (t := t + 1) (by omega)
    have hKt := T.run_K h0K (st0 := st0) (t + 1)
    obtain ⟨-, hrl, hps⟩ := T.gstate h0K t (by omega)
    rw [← hKt] at hres
    unfold arm_leaf at hleaf
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hleaf
    obtain ⟨⟨⟨⟨⟨⟨hC, hF⟩, hok⟩, hnm⟩, -⟩, hp4⟩, hK4⟩ := hleaf
    rw [show o + (t + 1) = o + t + 1 by omega] at hKt hres hF hok hnm hK4
    rw [hres] at hok
    rw [hKt] at hC hok hnm
    have hsg : C.grl (T.ae (o + t)) (T.av (o + t + 1)) =
        C.grl (T.ae (o + t + 1)) (T.av (o + t + 1)) := by
      simpa [arm_nm, hrl, TreeCtx.grl] using hnm
    have hlr : leafRole (C.K (T.av (o + t + 1))) =
        C.grl (T.ae (o + t + 1)) (T.av (o + t + 1)) := by
      unfold TreeCtx.grl; rw [hF]
      generalize C.K (T.av (o + t + 1)) = K at hC
      rcases K with (m | m | m | m | _ | _ | _ | _ | _) | _ <;> simp [arm_isC] at hC
      rcases m with _ | _ | _ | m <;> rfl
    refine (T.dt D hfs hff (x := x) (y := o + t + 1) hxa ht pA eA pB eB vB l1 l2 l3 l4
      (fun i h1 h2 => l5 i h1 (by omega)) (fun h i h1 h2 => l6 h i h1 (by omega))
      (fun i h1 h2 => ?_) (fun i h1 h2 => ?_) l7 hlr hok).witness' D hfs hff hD (fun v hv => ?_)
    · by_cases hi : i = o + t + 1 + 1
      · subst hi; intro h; rw [h] at hK4; simp [aff_isSo4] at hK4
      · exact h4x i h1 (by omega)
    · by_cases hi : i = o + t + 1
      · subst hi; rw [show o + t + 1 - 1 = o + t by omega]; exact hsg
      · exact hsx i h1 (by omega)
    · show C.K (segDtP T.av x (o + t + 1) pA pB v) ≠ _
      rw [segDtP_path hv]
      by_cases hva : x + v = o + t + 1
      · rw [hva]; intro h4; rw [h4] at hC; simp [arm_isC] at hC
      · exact h8x (x + v) (by omega) (by omega)
  · exact absurd hdt' (by simp)

include hon h0K h0R D hfs hff hb hf hR in
/-- A transition of the run, with its target state. -/
theorem grun_step (hlab : ∀ a, o < a → a ≤ n → aff_lab (C.K (T.av a)) ≤ 21)
    (hno : ∀ t, o + t < n → T.nxt o st0 t ≠ none) {t : Nat} (ht : o + t < n) :
    ((T.letter o st0 t).2.1, (T.letter o st0 t).2.2.1, (T.letter o st0 t).2.2.2,
      some (T.run o st0 (t + 1))) ∈ arm_trans 21 (T.run o st0 t) := by
  obtain ⟨u, hu⟩ : ∃ u, T.nxt o st0 t = some u := by
    cases h : T.nxt o st0 t
    · exact absurd h (hno t ht)
    · exact ⟨_, rfl⟩
  have hmem := T.grun_trans hon h0K h0R D hfs hff hb hf hR hlab ht
  rw [hu] at hmem
  rw [T.run_of_nxt hu]; exact hmem

include hon h0K h0R D hfs hff hb hf hR in
/-- **All run states are good** (closure check `armClosedOn`). -/
theorem grun_good (hlab : ∀ a, o < a → a ≤ n → aff_lab (C.K (T.av a)) ≤ 21)
    (hN : C.gres (T.av n) + C.Cn (T.ae (n - 1)) (T.av n) = budget (C.K (T.av n)))
    (hno : ∀ t, o + t < n → T.nxt o st0 t ≠ none) {reach good : List ArmSt}
    (hcl : armClosed reach good = true) (h0 : st0 ∈ reach) :
    ∀ t, o + t ≤ n → good.contains (T.run o st0 t) = true := by
  unfold armClosed armClosedOn at hcl
  have hcl' := List.all_eq_true.mp hcl
  have step : ∀ t, o + t < n → T.run o st0 t ∈ reach →
      T.run o st0 (t + 1) ∈ reach ∧ (good.contains (T.run o st0 t) = false →
        good.contains (T.run o st0 (t + 1)) = false) := by
    intro t ht hr
    have hmem := T.grun_step hon h0K h0R D hfs hff hb hf hR hlab hno ht
    have hc := hcl' _ hr
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at hc
    obtain ⟨h1, h2⟩ := hc
    refine ⟨?_, fun hg => ?_⟩
    · have := h1 _ hmem
      simpa using this
    · rcases h2 with h | ⟨-, h⟩
      · rw [hg] at h; cases h
      · have := h _ hmem
        simpa using this
  have hreach : ∀ t, o + t ≤ n → T.run o st0 t ∈ reach := by
    intro t
    induction t with
    | zero => intro _; exact h0
    | succ t ih => intro ht; exact (step t (by omega) (ih (by omega))).1
  have hacc := T.grun_acc hon h0K hfs hff hb hf hR (t := n - o) (by omega) hN
  intro t ht
  cases hg : good.contains (T.run o st0 t)
  · exfalso
    have hall : ∀ m, o + t + m ≤ n → good.contains (T.run o st0 (t + m)) = false := by
      intro m
      induction m with
      | zero => intro _; exact hg
      | succ m ih =>
        intro hm
        exact (step (t + m) (by omega) (hreach _ (by omega))).2 (ih (by omega))
    have hl := hall (n - o - t) (by omega)
    rw [show t + (n - o - t) = n - o by omega] at hl
    have hc := hcl' _ (hreach (n - o) (by omega))
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
    rcases hc.2 with h | ⟨h, -⟩
    · rw [hl] at h; exact absurd h (by decide)
    · rw [hacc] at h; exact absurd h (by decide)
  · rfl

/-- The letters of the run before step `t`. -/
def pre (o : Nat) (st0 : ArmSt) (t : Nat) : List ArmL := (List.range t).map (T.letter o st0)

theorem pre_succ (t : Nat) : T.pre o st0 (t + 1) = T.pre o st0 t ++ [T.letter o st0 t] := by
  unfold pre; rw [List.range_succ, List.map_append]; rfl

theorem pre_len (t : Nat) : (T.pre o st0 t).length = t := by simp [pre]

include hon h0K h0R D hfs hff hb hf hR in
/-- **The run is a walk of the check `armDfs`**: it reaches a plateau state through a listed
prefix, or the path skeleton of its word passes `cov`. -/
theorem grun_dfs (hlab : ∀ a, o < a → a ≤ n → aff_lab (C.K (T.av a)) ≤ 21)
    (hN : C.gres (T.av n) + C.Cn (T.ae (n - 1)) (T.av n) = budget (C.K (T.av n)))
    (hno : ∀ t, o + t < n → T.nxt o st0 t ≠ none)
    {good plat : ArmSt → Bool} {pref : List (List ArmL)} {cov : Skeleton → Bool} {F : Nat}
    (hdfs : armDfs good plat pref cov F [] st0 = true)
    (hgood : ∀ t, o + t ≤ n → good (T.run o st0 t) = true) :
    (∃ t, o + t ≤ n ∧ plat (T.run o st0 t) = true ∧ pref.contains (T.pre o st0 t) = true) ∨
      cov (armWSk (T.pre o st0 (n - o)) (T.run o st0 (n - o))) = true := by
  have key : ∀ t, o + t ≤ n → (∃ b, b ≤ t ∧ plat (T.run o st0 b) = true ∧
      pref.contains (T.pre o st0 b) = true) ∨
      (t ≤ F ∧ armDfs good plat pref cov (F - t) (T.pre o st0 t) (T.run o st0 t) = true) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact Or.inr ⟨Nat.zero_le _, by simp only [pre, List.range_zero, List.map_nil, Nat.sub_zero]; exact hdfs⟩
    | succ t ih =>
      intro ht
      rcases ih (by omega) with ⟨b, hb', h1, h2⟩ | ⟨htF, hd⟩
      · exact Or.inl ⟨b, by omega, h1, h2⟩
      · have hmem := T.grun_step hon h0K h0R D hfs hff hb hf hR hlab hno (t := t) (by omega)
        have hg := hgood (t + 1) ht
        have hpre := T.pre_succ (o := o) (st0 := st0) t
        have hlt : (T.run o st0 t, (T.letter o st0 t).2.1, (T.letter o st0 t).2.2.1,
            (T.letter o st0 t).2.2.2) = T.letter o st0 t := rfl
        rcases hF : F - t with _ | f
        · rw [hF] at hd
          simp only [armDfs, Bool.and_eq_true, List.all_eq_true] at hd
          have := hd.2 _ hmem
          simp only [hg, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
          refine Or.inl ⟨t + 1, Nat.le_refl _, this.1, ?_⟩
          rw [hpre, ← hlt]; exact this.2
        · rw [hF] at hd
          simp only [armDfs, Bool.and_eq_true, List.all_eq_true] at hd
          have := hd.2 _ hmem
          simp only [hg, Bool.not_true, Bool.false_or] at this
          by_cases hp : plat (T.run o st0 (t + 1)) = true
          · rw [if_pos hp] at this
            exact Or.inl ⟨t + 1, Nat.le_refl _, hp, by rw [hpre, ← hlt]; exact this⟩
          · rw [if_neg hp] at this
            refine Or.inr ⟨by omega, ?_⟩
            rw [show F - (t + 1) = f by omega, hpre, ← hlt]
            exact this
  rcases key (n - o) (by omega) with ⟨b, hb', h1, h2⟩ | ⟨-, hd⟩
  · exact Or.inl ⟨b, by omega, h1, h2⟩
  · right
    have hacc := T.grun_acc hon h0K hfs hff hb hf hR (t := n - o) (by omega) hN
    rcases hF : F - (n - o) with _ | f <;> rw [hF] at hd <;>
      simp only [armDfs, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hd <;>
      rcases hd.1 with (h | h) | h <;> first | exact h | (rw [hacc] at h; exact absurd h (by decide)) |
        (have := T.pre_len (o := o) (st0 := st0) (n - o); rw [List.isEmpty_iff] at h
         rw [h] at this; simp at this; omega)

end ArmSeg

end N2.HU
