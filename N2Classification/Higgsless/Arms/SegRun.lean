import N2Classification.Higgsless.Arms.SegDt
import N2Classification.Higgsless.Arms.Walk

/-!
# The path automaton along a segment, from an interior vertex (`seg_`)

`T.run o st0 t` is the state of the path automaton (`Arms/Auto.lean`) at position `o + t` of a
segment `T`, started at the interior position `o ≥ 1` in the state `st0` (kind of `av o`, budget
left after the edge `ae (o − 1)`, its irrep, the `so4` flag of `av (o − 1)`, and a `D̃` flag whose
meaning `T.Inv o 0` is supplied by the caller: a left end `x < o`, `LEnd`, with a single-role
`so4`-free stretch up to `o`).

* `run_step`, `run_trans`: every step is an allowed transition (labels `≤ 21` after `o`);
* `run_acc`: the state at a degree-one end `n` is accepting;
* `run_dt`: a detected `D̃` is a placed `D̃` (`ArmSeg.dt`), a Higgs witness.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- **All accepting walks** of the path automaton from `st` (fuel `F`), with their letters. -/
def armTWalks : Nat → List ArmL → ArmSt → List (List ArmL × ArmSt)
  | 0, _, _ => []
  | f + 1, pre, st => (if arm_acc st then [(pre, st)] else []) ++
    (arm_trans 21 st).flatMap fun tr => match tr.2.2.2 with
      | none => []
      | some t => armTWalks f (pre ++ [(st, tr.1, tr.2.1, tr.2.2.1)]) t

namespace ArmSeg
variable {s : Skeleton} {P : Pattern} {C : TreeCtx s P} {n : Nat} (T : ArmSeg C n)

/-- **A left end of a `D̃`** at position `x`: a real leaf `pA` and a second leaf, real (`pB`) or
a leaf `½□` (the hypotheses of `ArmSeg.dt` on the left end). -/
def LEnd (x : Nat) : Prop :=
  ∃ pA eA pB eB, ∃ vB : Bool, (vB = true → pB = T.av x) ∧
    (eA < P.edges.length ∧ C.Ends eA pA (T.av x) ∧ C.K pA ≠ .so4 ∧
      C.grl eA (T.av x) = C.grl (T.ae x) (T.av x)) ∧
    (vB = false → eB < P.edges.length ∧ C.Ends eB pB (T.av x) ∧ C.K pB ≠ .so4 ∧
      C.grl eB (T.av x) = C.grl (T.ae x) (T.av x) ∧ pA ≠ pB) ∧
    (vB = true → leafRole (C.K (T.av x)) = C.grl (T.ae x) (T.av x) ∧
      clLeafOK (C.K (T.av x)) (C.gres (T.av x)) = true) ∧
    (∀ i, x ≤ i → i ≤ n → T.av i ≠ pA) ∧ (vB = false → ∀ i, x ≤ i → i ≤ n → T.av i ≠ pB) ∧
    (∀ ρ, C.grl (T.ae x) (T.av x) = some ρ → roleSO ρ = false)

/-- **The meaning of the `D̃` flag** at position `a`. -/
def Inv (a : Nat) : Prop :=
  ∃ x, x < a ∧ T.LEnd x ∧
    (∀ b, x < b → b < a → C.grl (T.ae (b - 1)) (T.av b) = C.grl (T.ae b) (T.av b)) ∧
    (∀ b, x ≤ b → b ≤ a → C.K (T.av b) ≠ .so4) ∧
    (∀ b, x ≤ b → b < a → C.K (T.av b) ≠ .fac (.D 4))

/-- **The run of the automaton** from position `o`. -/
def run (o : Nat) (st0 : ArmSt) : Nat → ArmSt
  | 0 => st0
  | t + 1 => (arm_next (run o st0 t) (C.Rp (T.ae (o + t)) (T.av (o + t))) (C.K (T.av (o + t + 1)))
      (C.Rp (T.ae (o + t)) (T.av (o + t + 1)))).getD
      ⟨C.K (T.av (o + t + 1)), budget (C.K (T.av (o + t + 1))) -
        ell (C.K (T.av (o + t + 1))) (C.Rp (T.ae (o + t)) (T.av (o + t + 1))) *
        dim (run o st0 t).K (C.Rp (T.ae (o + t)) (T.av (o + t))),
        some (C.Rp (T.ae (o + t)) (T.av (o + t + 1))), aff_isSo4 (run o st0 t).K, true⟩

/-- The letter of the run at step `t`. -/
def letter (o : Nat) (st0 : ArmSt) (t : Nat) : ArmL :=
  (T.run o st0 t, C.Rp (T.ae (o + t)) (T.av (o + t)), C.K (T.av (o + t + 1)),
    C.Rp (T.ae (o + t)) (T.av (o + t + 1)))

/-- The transition of the run at step `t`. -/
def nxt (o : Nat) (st0 : ArmSt) (t : Nat) : Option ArmSt :=
  arm_next (T.run o st0 t) (C.Rp (T.ae (o + t)) (T.av (o + t))) (C.K (T.av (o + t + 1)))
    (C.Rp (T.ae (o + t)) (T.av (o + t + 1)))

theorem run_of_nxt {o : Nat} {st0 : ArmSt} {t : Nat} {u : ArmSt} (h : T.nxt o st0 t = some u) :
    T.run o st0 (t + 1) = u := by
  show (arm_next _ _ _ _).getD _ = u
  unfold nxt at h; rw [h]; rfl

variable {o : Nat} {st0 : ArmSt} (ho : 0 < o)
  (h0K : st0.K = C.K (T.av o))
  (h0R : st0.R = budget (C.K (T.av o)) - C.Cn (T.ae (o - 1)) (T.av o))
  (h0rl : st0.rl = some (C.Rp (T.ae (o - 1)) (T.av o)))
  (h0p : st0.pso4 = aff_isSo4 (C.K (T.av (o - 1))))

include h0K in
theorem run_K : ∀ t, (T.run o st0 t).K = C.K (T.av (o + t))
  | 0 => h0K
  | t + 1 => (arm_next_getD (T.run o st0 t) _ _ _).1

include ho h0K h0R h0rl h0p in
/-- The state at position `o + t`. -/
theorem run_state (t : Nat) (ht : o + t ≤ n) :
    (T.run o st0 t).R = budget (C.K (T.av (o + t))) - C.Cn (T.ae (o + t - 1)) (T.av (o + t)) ∧
    (T.run o st0 t).rl = some (C.Rp (T.ae (o + t - 1)) (T.av (o + t))) ∧
    (T.run o st0 t).pso4 = aff_isSo4 (C.K (T.av (o + t - 1))) := by
  rcases t with _ | t
  · exact ⟨h0R, h0rl, h0p⟩
  · obtain ⟨-, h2, h3, h4⟩ := arm_next_getD (T.run o st0 t) (C.Rp (T.ae (o + t)) (T.av (o + t)))
      (C.K (T.av (o + t + 1))) (C.Rp (T.ae (o + t)) (T.av (o + t + 1)))
    have h2' : (T.run o st0 (t + 1)).R = _ := h2
    have h3' : (T.run o st0 (t + 1)).rl = _ := h3
    have h4' : (T.run o st0 (t + 1)).pso4 = _ := h4
    rw [T.run_K h0K t] at h2' h4'
    rw [show o + (t + 1) - 1 = o + t by omega, show o + (t + 1) = o + t + 1 by omega]
    refine ⟨?_, h3', h4'⟩
    rw [C.aff_cn (T.he (o + t) (by omega)) (T.ends' (by omega))]
    exact h2'

include ho h0K h0R h0rl h0p in
/-- The residual of the current vertex in a transition. -/
theorem run_res {t : Nat} (ht : o + t < n) :
    (T.run o st0 t).R - ell (C.K (T.av (o + t))) (C.Rp (T.ae (o + t)) (T.av (o + t))) *
      dim (C.K (T.av (o + t + 1))) (C.Rp (T.ae (o + t)) (T.av (o + t + 1))) = C.gres (T.av (o + t)) ∧
    ell (C.K (T.av (o + t))) (C.Rp (T.ae (o + t)) (T.av (o + t))) *
      dim (C.K (T.av (o + t + 1))) (C.Rp (T.ae (o + t)) (T.av (o + t + 1))) ≤ (T.run o st0 t).R := by
  have eq := T.node (o + t) (by omega) ht
  rw [(T.run_state ho h0K h0R h0rl h0p t (by omega)).1,
    ← C.aff_cn (T.he (o + t) ht) (T.ends (o + t) ht)]
  omega

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true)
  (hf : ffB s = true) (hR : Realizes s fs c)

include ho h0K h0R h0rl h0p D hfs hff hb hf hR in
/-- **Every step of the run is an allowed transition.** -/
theorem run_trans (hlab : ∀ a, o < a → a ≤ n → aff_lab (C.K (T.av a)) ≤ 21) {t : Nat}
    (ht : o + t < n) :
    ((T.letter o st0 t).2.1, (T.letter o st0 t).2.2.1, (T.letter o st0 t).2.2.2, T.nxt o st0 t) ∈
      arm_trans 21 (T.run o st0 t) := by
  have hn : 0 < n := by omega
  have he := T.he (o + t) ht
  have hE1 := T.ends (o + t) ht
  have hE2 := T.ends' ht
  obtain ⟨hres, hcost⟩ := T.run_res ho h0K h0R h0rl h0p ht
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

include ho h0K h0R h0rl h0p hfs hff hb hf hR in
/-- The state at a degree-one end is accepting. -/
theorem run_acc {t : Nat} (ht : o + t = n)
    (hN : C.gres (T.av n) + C.Cn (T.ae (n - 1)) (T.av n) = budget (C.K (T.av n))) :
    arm_acc (T.run o st0 t) = true := by
  unfold arm_acc
  rw [T.run_K h0K t, (T.run_state ho h0K h0R h0rl h0p t (by omega)).1, ht]
  rw [show budget (C.K (T.av n)) - C.Cn (T.ae (n - 1)) (T.av n) = C.gres (T.av n) by omega]
  have hv := C.vx_lt (T.lt (by omega : 0 < n) (i := n) (Nat.le_refl _))
  simp only [Bool.and_eq_true]
  exact ⟨arm_clResOK hfs hff hb hf hR hv, arm_ff_res hfs hR hff hb _ hv⟩

include ho h0K h0R h0rl h0p in
/-- **The `D̃` flag.** -/
theorem run_flag (hI0 : st0.fl = true → T.Inv o) : ∀ t, o + t ≤ n →
    (∀ u, u < t → T.nxt o st0 u ≠ none) → (T.run o st0 t).fl = true → T.Inv (o + t) := by
  intro t
  induction t with
  | zero => intro _ _ h; exact hI0 h
  | succ t ih =>
    intro ht hno hfl
    have hn := hno t (Nat.lt_succ_self _)
    obtain ⟨u, hu⟩ : ∃ u, T.nxt o st0 t = some u := by
      cases h : T.nxt o st0 t
      · exact absurd h hn
      · exact ⟨_, rfl⟩
    rw [T.run_of_nxt hu] at hfl
    obtain ⟨hres, -⟩ := T.run_res ho h0K h0R h0rl h0p (t := t) (by omega)
    have hKt := T.run_K h0K (st0 := st0) t
    obtain ⟨-, hrl, hps⟩ := T.run_state ho h0K h0R h0rl h0p t (by omega)
    rw [← hKt] at hres
    unfold nxt at hu
    dsimp only [arm_next] at hu
    split at hu
    · exact absurd hu (by simp)
    injection hu with hu
    subst hu
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hfl
    rcases hfl with ⟨⟨⟨⟨hfa, hnm⟩, hs4a⟩, hs4b⟩, hd4⟩ | hleaf
    · obtain ⟨x, hxa, hL, h4, h5, h6⟩ := ih (by omega) (fun u hu => hno u (by omega)) hfa
      refine ⟨x, by omega, hL, fun b hb1 hb2 => ?_, fun b hb1 hb2 => ?_, fun b hb1 hb2 => ?_⟩
      · by_cases hba : b = o + t
        · subst hba
          rw [hKt] at hnm
          simpa [arm_nm, hrl, TreeCtx.grl] using hnm
        · exact h4 b hb1 (by omega)
      · by_cases hba : b = o + t + 1
        · subst hba; intro h; rw [h] at hs4b; simp [aff_isSo4] at hs4b
        · by_cases hba' : b = o + t
          · subst hba'; intro h; rw [hKt, h] at hs4a; simp [aff_isSo4] at hs4a
          · exact h5 b hb1 (by omega)
      · by_cases hba : b = o + t
        · subst hba; intro h; rw [hKt, h] at hd4; simp [arm_isD4] at hd4
        · exact h6 b hb1 (by omega)
    · unfold arm_leaf at hleaf
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hleaf
      obtain ⟨⟨⟨⟨⟨⟨hC, hF⟩, hok⟩, hnm⟩, -⟩, hp4⟩, hK4⟩ := hleaf
      rw [hres] at hok
      rw [hKt] at hC hok hnm
      have hsg : C.grl (T.ae (o + t - 1)) (T.av (o + t)) = C.grl (T.ae (o + t)) (T.av (o + t)) := by
        simpa [arm_nm, hrl, TreeCtx.grl] using hnm
      have hlr : leafRole (C.K (T.av (o + t))) = C.grl (T.ae (o + t)) (T.av (o + t)) := by
        unfold TreeCtx.grl; rw [hF]
        generalize C.K (T.av (o + t)) = K at hC
        rcases K with (m | m | m | m | _ | _ | _ | _ | _) | _ <;> simp [arm_isC] at hC
        rcases m with _ | _ | _ | m <;> rfl
      have hprev : C.K (T.av (o + t - 1)) ≠ .so4 := by
        intro h4; rw [hps, h4] at hp4; simp [aff_isSo4] at hp4
      have hcur : C.K (T.av (o + t)) ≠ .so4 := by
        intro h4; rw [h4] at hC; simp [arm_isC] at hC
      refine ⟨o + t, by omega, ?_, fun b hb1 hb2 => by omega, fun b hb1 hb2 => ?_,
        fun b hb1 hb2 => ?_⟩
      · refine ⟨T.av (o + t - 1), T.ae (o + t - 1), T.av (o + t), 0, true, fun _ => rfl,
          ⟨T.he _ (by omega), ?_, hprev, hsg⟩, (fun h => by cases h), fun _ => ⟨hlr, hok⟩,
          fun i h1 h2 heq => ?_, (fun h => by cases h), fun ρ hρ => ?_⟩
        · exact C.gen_ends_symm (T.endsL (by omega) (by omega))
        · have := T.inj i h2 (o + t - 1) (by omega) heq; omega
        · exact seg_leafRole_usp (by rw [hlr, hρ])
      · rcases (show b = o + t ∨ b = o + t + 1 by omega) with h | h
        · subst h; exact hcur
        · subst h; intro h4; rw [h4] at hK4; simp [aff_isSo4] at hK4
      · have : b = o + t := by omega
        subst this
        intro h4; rw [h4] at hC; simp [arm_isC] at hC

include ho h0K h0R h0rl h0p D hfs hff in
/-- **A detected `D̃` is a placed `D̃`.** -/
theorem run_dt (hI0 : st0.fl = true → T.Inv o) (hD : D.ResEq) {t : Nat}
    (ht : o + t < n) (hno : ∀ u, u < t → T.nxt o st0 u ≠ none) (hdt : T.nxt o st0 t = none) :
    HasHiggsWitness fs c := by
  have hdt' := hdt
  unfold nxt at hdt'
  dsimp only [arm_next] at hdt'
  split at hdt'
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hfl, hleaf⟩ := hc
    obtain ⟨x, hxa, ⟨pA, eA, pB, eB, vB, l1, l2, l3, l4, l5, l6, l7⟩, hsx, h4x, h8x⟩ :=
      T.run_flag ho h0K h0R h0rl h0p hI0 t (by omega) hno hfl
    obtain ⟨hres, -⟩ := T.run_res ho h0K h0R h0rl h0p (t := t) ht
    have hKt := T.run_K h0K (st0 := st0) t
    obtain ⟨-, hrl, hps⟩ := T.run_state ho h0K h0R h0rl h0p t (by omega)
    rw [← hKt] at hres
    unfold arm_leaf at hleaf
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hleaf
    obtain ⟨⟨⟨⟨⟨⟨hC, hF⟩, hok⟩, hnm⟩, -⟩, hp4⟩, hK4⟩ := hleaf
    rw [hres] at hok
    rw [hKt] at hC hok hnm
    have hsg : C.grl (T.ae (o + t - 1)) (T.av (o + t)) = C.grl (T.ae (o + t)) (T.av (o + t)) := by
      simpa [arm_nm, hrl, TreeCtx.grl] using hnm
    have hlr : leafRole (C.K (T.av (o + t))) = C.grl (T.ae (o + t)) (T.av (o + t)) := by
      unfold TreeCtx.grl; rw [hF]
      generalize C.K (T.av (o + t)) = K at hC
      rcases K with (m | m | m | m | _ | _ | _ | _ | _) | _ <;> simp [arm_isC] at hC
      rcases m with _ | _ | _ | m <;> rfl
    refine (T.dt D hfs hff (x := x) (y := o + t) hxa ht pA eA pB eB vB l1 l2 l3 l4
      (fun i h1 h2 => l5 i h1 (by omega)) (fun h i h1 h2 => l6 h i h1 (by omega))
      (fun i h1 h2 => ?_) (fun i h1 h2 => ?_) l7 hlr hok).witness' D hfs hff hD (fun v hv => ?_)
    · by_cases hi : i = o + t + 1
      · subst hi; intro h; rw [h] at hK4; simp [aff_isSo4] at hK4
      · exact h4x i h1 (by omega)
    · by_cases hi : i = o + t
      · subst hi; exact hsg
      · exact hsx i h1 (by omega)
    · show C.K (segDtP T.av x (o + t) pA pB v) ≠ _
      rw [segDtP_path hv]
      by_cases hva : x + v = o + t
      · rw [hva]; intro h4; rw [h4] at hC; simp [arm_isC] at hC
      · exact h8x (x + v) (by omega) (by omega)
  · exact absurd hdt' (by simp)

include ho h0K h0R h0rl h0p D hfs hff hb hf hR in
/-- **The run is an accepting walk** (if no `D̃` is detected). -/
theorem run_walk (hlab : ∀ a, o < a → a ≤ n → aff_lab (C.K (T.av a)) ≤ 21)
    (hN : C.gres (T.av n) + C.Cn (T.ae (n - 1)) (T.av n) = budget (C.K (T.av n)))
    (hno : ∀ t, o + t < n → T.nxt o st0 t ≠ none) :
    ∀ d t, o + t + d = n → ∀ F pre, d < F →
      (pre ++ (List.range d).map (fun u => T.letter o st0 (t + u)), T.run o st0 (t + d)) ∈
        armTWalks F pre (T.run o st0 t) := by
  intro d
  induction d with
  | zero =>
    intro t ht F pre hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have hacc := T.run_acc ho h0K h0R h0rl h0p hfs hff hb hf hR (t := t) (by omega) hN
    simp only [armTWalks, List.range_zero, List.map_nil, List.append_nil, Nat.add_zero, hacc,
      if_true, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inl trivial)
  | succ d ih =>
    intro t ht F pre hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have hmem := T.run_trans ho h0K h0R h0rl h0p D hfs hff hb hf hR hlab (t := t) (by omega)
    obtain ⟨u, hu⟩ : ∃ u, T.nxt o st0 t = some u := by
      cases h : T.nxt o st0 t
      · exact absurd h (hno t (by omega))
      · exact ⟨_, rfl⟩
    have hrun := T.run_of_nxt hu
    have key := ih (t + 1) (by omega) F' (pre ++ [T.letter o st0 t]) (by omega)
    have hl : pre ++ (List.range (d + 1)).map (fun u => T.letter o st0 (t + u)) =
        pre ++ [T.letter o st0 t] ++ (List.range d).map (fun u => T.letter o st0 (t + 1 + u)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.append_assoc]
      congr 2
      apply List.map_congr_left
      intro x _
      show T.letter o st0 (t + (x + 1)) = _
      rw [show t + (x + 1) = t + 1 + x by omega]
    rw [hl, show t + (d + 1) = t + 1 + d by omega]
    simp only [armTWalks, List.mem_append, List.mem_flatMap]
    refine Or.inr ⟨_, hmem, ?_⟩
    simp only [hu]
    rw [← hrun]
    exact key

end ArmSeg

end N2.HU
