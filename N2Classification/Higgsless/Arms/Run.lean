import N2Classification.Higgsless.Arms.Auto
import N2Classification.Higgsless.Arms.Large

/-!
# The automaton along an `A` path (`arm_`)

`C.armRun a`: the state of the path automaton (`Arms/Auto.lean`) at vertex `a` of a path
member.  **`arm_run`**: with all labels `≤ 21`, either the automaton detects a `D̃` (then
`arm_pathDt` gives a Higgs witness), or the run is a walk of the automaton: it starts in
`arm_start 21`, every step is an allowed transition, and it ends in an accepting state.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- The residual test `clResOK` holds at every node of a flavor-free member. -/
theorem arm_clResOK {s : Skeleton} {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hb : budgetOK s = true) (hf : ffB s = true) (hR : Realizes s fs c)
    {i : Nat} (hi : i < s.nodes.length) :
    clResOK (kindAt s i) (s.nodes.getD i dfltNode).residual = true := by
  have hr := ade_resok hf hi
  have hL := cl_res_large hfs hR hff hb hi
  unfold clResOK
  rw [hr, Bool.true_and]
  generalize kindAt s i = K at hL
  rcases K with (n | n | n | n | _ | _ | _ | _ | _) | _ <;> simp only [] <;> (try rfl)
  · by_cases hn : n < 11
    · simp [hn]
    · have := hL.2 n (by omega) (Or.inl rfl); simp only [hn, decide_false, Bool.false_or, this]; rfl
  · by_cases hn : n < 11
    · simp [hn]
    · have := hL.1 n (by omega) rfl; simp only [hn, decide_false, Bool.false_or]
      exact decide_eq_true this
  · by_cases hn : n < 11
    · simp [hn]
    · have := hL.2 n (by omega) (Or.inr rfl); simp only [hn, decide_false, Bool.false_or, this]; rfl

theorem arm_next_getD (st : ArmSt) (iu : Rep) (K' : Kind) (iv : Rep) :
    let t := (arm_next st iu K' iv).getD
      ⟨K', budget K' - ell K' iv * dim st.K iu, some iv, aff_isSo4 st.K, true⟩
    t.K = K' ∧ t.R = budget K' - ell K' iv * dim st.K iu ∧ t.rl = some iv ∧
      t.pso4 = aff_isSo4 st.K := by
  unfold arm_next; dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

namespace TreeCtx
variable {s : Skeleton} {k : Nat} (C : TreeCtx s (path k))

/-- **The run of the automaton.** -/
def armRun : Nat → ArmSt
  | 0 => ⟨C.K 0, budget (C.K 0), none, false, false⟩
  | a + 1 => (arm_next (armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1))).getD
      ⟨C.K (a + 1), budget (C.K (a + 1)) - ell (C.K (a + 1)) (C.Rp a (a + 1)) *
        dim (armRun a).K (C.Rp a a), some (C.Rp a (a + 1)), aff_isSo4 (armRun a).K, true⟩

theorem armRun_K : ∀ a, (C.armRun a).K = C.K a
  | 0 => rfl
  | a + 1 => (arm_next_getD (C.armRun a) _ _ _).1

theorem armRun_succ (a : Nat) :
    (C.armRun (a + 1)).R = budget (C.K (a + 1)) - ell (C.K (a + 1)) (C.Rp a (a + 1)) *
      dim (C.K a) (C.Rp a a) ∧ (C.armRun (a + 1)).rl = some (C.Rp a (a + 1)) ∧
    (C.armRun (a + 1)).pso4 = aff_isSo4 (C.K a) := by
  obtain ⟨-, h2, h3, h4⟩ := arm_next_getD (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1))
  exact ⟨h2.trans (by rw [C.armRun_K a]), h3, h4.trans (by rw [C.armRun_K a])⟩

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true)
  (hsurj : ∀ j < s.edges.length, ∃ e < (path k).edges.length, C.ks e = j)
include D hfs hff hb hsurj

/-- The state's budget is the budget minus the left cost. -/
theorem armRun_R {a : Nat} (ha : a < k) : (C.armRun a).R = budget (C.K a) - C.cL a := by
  rcases a with _ | a
  · unfold cL; rw [if_neg (by omega)]; rfl
  · rw [(C.armRun_succ a).1]
    unfold cL; rw [if_pos (by omega), show a + 1 - 1 = a by omega,
      C.aff_cn (e := a) (by rw [arm_path_len]; omega) (C.arm_ends' (by omega))]

/-- The residual of the current vertex in a transition. -/
theorem armRun_res {a : Nat} (ha : a + 1 < k) :
    (C.armRun a).R - ell (C.K a) (C.Rp a a) * dim (C.K (a + 1)) (C.Rp a (a + 1)) = C.res a ∧
    ell (C.K a) (C.Rp a a) * dim (C.K (a + 1)) (C.Rp a (a + 1)) ≤ (C.armRun a).R := by
  have eq := C.arm_nodeEq hb hsurj (a := a) (by omega)
  have hc : C.cR a = ell (C.K a) (C.Rp a a) * dim (C.K (a + 1)) (C.Rp a (a + 1)) := by
    unfold cR; rw [if_pos ha, C.aff_cn (e := a) (by rw [arm_path_len]; omega) (C.arm_ends (by omega))]
  rw [C.armRun_R D hfs hff hb hsurj (by omega), ← hc]
  omega

variable (hf : ffB s = true) (hR : Realizes s fs c)
include hf hR

/-- **Every step of the run is an allowed transition.** -/
theorem armRun_step (hlab : ∀ a < k, aff_lab (C.K a) ≤ 21) {a : Nat} (ha : a + 1 < k) :
    arm_ok 21 (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1)) = true ∧
    arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1)) ∈ arm_step 21 (C.armRun a) := by
  have he : a < (path k).edges.length := by rw [arm_path_len]; omega
  have hE1 := C.arm_ends (e := a) (by omega)
  have hE2 := C.arm_ends' (e := a) (by omega)
  obtain ⟨hres, hcost⟩ := C.armRun_res D hfs hff hb hsurj ha
  have eq1 := C.arm_nodeEq hb hsurj (a := a + 1) ha
  have hcl : C.cL (a + 1) = ell (C.K (a + 1)) (C.Rp a (a + 1)) * dim (C.K a) (C.Rp a a) := by
    unfold cL; rw [if_pos (by omega), show a + 1 - 1 = a by omega, C.aff_cn he hE2]
  have hok : arm_ok 21 (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1)) = true := by
    unfold arm_ok
    rw [C.armRun_K a]
    have heok := C.aff_eok_pat D hfs hff he
    rw [arm_path_pE (by omega)] at heok
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨hlab _ ha, heok⟩, hcost⟩, by omega⟩, ?_⟩, ?_⟩
    · rw [hres]; exact arm_clResOK hfs hff hb hf hR (C.vx_lt (by rw [arm_path_m]; omega))
    · rw [hres]; exact arm_ff_res hfs hR hff hb _ (C.vx_lt (by rw [arm_path_m]; omega))
  refine ⟨hok, ?_⟩
  unfold arm_step
  simp only [List.mem_flatMap, List.mem_filterMap]
  refine ⟨C.Rp a a, ?_, C.K (a + 1), ?_, C.Rp a (a + 1), ?_, by rw [if_pos hok]⟩
  · rw [C.armRun_K a]; exact (C.aff_edge_lab D hfs hff he hE1).2.1
  · exact aff_kinds_of (hlab _ ha) (C.aff_edge_lab D hfs hff he hE2).1
  · exact (C.aff_edge_lab D hfs hff he hE2).2.1

/-- The first state. -/
theorem armRun_start (hlab : ∀ a < k, aff_lab (C.K a) ≤ 21) (hk : 2 ≤ k) :
    C.armRun 0 ∈ arm_start 21 := by
  have he : 0 < (path k).edges.length := by rw [arm_path_len]; omega
  unfold arm_start
  exact List.mem_map.mpr ⟨C.K 0, aff_kinds_of (hlab 0 (by omega))
    (C.aff_edge_lab D hfs hff he (C.arm_ends (by omega))).1, rfl⟩

/-- The last state is accepting. -/
theorem armRun_acc (hk : 2 ≤ k) : arm_acc (C.armRun (k - 1)) = true := by
  unfold arm_acc
  rw [C.armRun_K, C.armRun_R D hfs hff hb hsurj (by omega)]
  have eq := C.arm_nodeEq hb hsurj (a := k - 1) (by omega)
  unfold cR at eq; rw [if_neg (by omega)] at eq
  rw [show budget (C.K (k - 1)) - C.cL (k - 1) = C.res (k - 1) by omega]
  simp only [Bool.and_eq_true]
  exact ⟨arm_clResOK hfs hff hb hf hR (C.vx_lt (by rw [arm_path_m]; omega)),
    arm_ff_res hfs hR hff hb _ (C.vx_lt (by rw [arm_path_m]; omega))⟩

/-- **The `D̃` flag.** -/
theorem armRun_flag (hlab : ∀ a < k, aff_lab (C.K a) ≤ 21) : ∀ a < k,
    (∀ b, b + 1 ≤ a → arm_next (C.armRun b) (C.Rp b b) (C.K (b + 1)) (C.Rp b (b + 1)) ≠ none) →
    (C.armRun a).fl = true →
    ∃ x, 0 < x ∧ x < a ∧ arm_isC (C.K x) = true ∧ C.Rp x x = .F ∧
      clLeafOK (C.K x) (C.res x) = true ∧ (∀ b, x ≤ b → b < a → C.rl (b - 1) b = C.rl b b) ∧
      (∀ b, x ≤ b + 1 → b ≤ a → C.K b ≠ .so4) ∧
      (∀ b, x ≤ b → b < a → C.K b ≠ .fac (.D 4)) := by
  intro a
  induction a with
  | zero => intro _ _ h; simp [armRun] at h
  | succ a ih =>
    intro ha hno hfl
    have hn := hno a (Nat.le_refl _)
    obtain ⟨t, ht⟩ : ∃ t, arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1)) = some t := by
      cases h : arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1))
      · exact absurd h hn
      · exact ⟨_, rfl⟩
    have hrun : C.armRun (a + 1) = t := by
      show (arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1))).getD _ = t
      rw [ht]; rfl
    rw [hrun] at hfl
    obtain ⟨hres, -⟩ := C.armRun_res D hfs hff hb hsurj (a := a) ha
    rw [← C.armRun_K a] at hres
    dsimp only [arm_next] at ht
    split at ht
    · exact absurd ht (by simp)
    injection ht with ht
    subst ht
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hfl
    have hKa := C.armRun_K a
    rcases hfl with ⟨⟨⟨⟨hfa, hnm⟩, hs4a⟩, hs4b⟩, hd4⟩ | hleaf
    · obtain ⟨x, h0, hxa, h1, h2, h3, h4, h5, h6⟩ := ih (by omega) (fun b hb => hno b (by omega)) hfa
      refine ⟨x, h0, by omega, h1, h2, h3, fun b hb1 hb2 => ?_, fun b hb1 hb2 => ?_,
        fun b hb1 hb2 => ?_⟩
      · by_cases hba : b = a
        · subst hba
          have hrl : (C.armRun b).rl = some (C.Rp (b - 1) b) := by
            rcases b with _ | b
            · omega
            · exact (C.armRun_succ b).2.1
          rw [hKa] at hnm
          simpa [arm_nm, hrl, rl] using hnm
        · exact h4 b hb1 (by omega)
      · by_cases hba : b = a + 1
        · subst hba; intro h; rw [h] at hs4b; simp [aff_isSo4] at hs4b
        · by_cases hba' : b = a
          · subst hba'; intro h; rw [hKa, h] at hs4a; simp [aff_isSo4] at hs4a
          · exact h5 b hb1 (by omega)
      · by_cases hba : b = a
        · subst hba; intro h; rw [hKa, h] at hd4; simp [arm_isD4] at hd4
        · exact h6 b hb1 (by omega)
    · unfold arm_leaf at hleaf
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hleaf
      obtain ⟨⟨⟨⟨⟨⟨hC, hF⟩, hok⟩, hnm⟩, hsome⟩, hp4⟩, hK4⟩ := hleaf
      have ha0 : 0 < a := by
        rcases a with _ | a
        · simp [armRun] at hsome
        · omega
      have hrl : (C.armRun a).rl = some (C.Rp (a - 1) a) := by
        rcases a with _ | a
        · omega
        · exact (C.armRun_succ a).2.1
      have hps : (C.armRun a).pso4 = aff_isSo4 (C.K (a - 1)) := by
        rcases a with _ | a
        · omega
        · exact (C.armRun_succ a).2.2
      rw [hres] at hok
      rw [hKa] at hC hok hnm
      refine ⟨a, ha0, by omega, hC, hF, hok, fun b hb1 hb2 => ?_, fun b hb1 hb2 => ?_,
        fun b hb1 hb2 => ?_⟩
      · have : b = a := by omega
        subst this
        simpa [arm_nm, hrl, rl] using hnm
      · intro h4
        rcases (show b + 1 = a ∨ b = a ∨ b = a + 1 by omega) with h | h | h
        · rw [hps, show a - 1 = b by omega, h4] at hp4; simp [aff_isSo4] at hp4
        · subst h; rw [h4] at hC; simp [arm_isC] at hC
        · subst h; rw [h4] at hK4; simp [aff_isSo4] at hK4
      · have : b = a := by omega
        subst this
        intro h4; rw [h4] at hC; simp [arm_isC] at hC

/-- **A detected `D̃` is a placed `D̃`.** -/
theorem armRun_dt (hlab : ∀ a < k, aff_lab (C.K a) ≤ 21) (hD : D.ResEq)
    {a : Nat} (ha : a + 1 < k)
    (hno : ∀ b, b + 1 ≤ a → arm_next (C.armRun b) (C.Rp b b) (C.K (b + 1)) (C.Rp b (b + 1)) ≠ none)
    (hdt : arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1)) = none) :
    HasHiggsWitness fs c := by
  have hdt' := hdt
  dsimp only [arm_next] at hdt'
  split at hdt'
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hfl, hleaf⟩ := hc
    obtain ⟨x, hx0, hxa, hCx, hFx, hokx, hsx, h4x, h8x⟩ :=
      C.armRun_flag D hfs hff hb hsurj hf hR hlab a (by omega) hno hfl
    obtain ⟨hres, -⟩ := C.armRun_res D hfs hff hb hsurj (a := a) ha
    rw [← C.armRun_K a] at hres
    have hKa := C.armRun_K a
    unfold arm_leaf at hleaf
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hleaf
    obtain ⟨⟨⟨⟨⟨⟨hC, hF⟩, hok⟩, hnm⟩, hsome⟩, hp4⟩, hK4⟩ := hleaf
    have hrl : (C.armRun a).rl = some (C.Rp (a - 1) a) := by
      rcases a with _ | a
      · omega
      · exact (C.armRun_succ a).2.1
    rw [hres] at hok
    rw [hKa] at hC hok hnm
    have hnm' : C.rl (a - 1) a = C.rl a a := by simpa [arm_nm, hrl, rl] using hnm
    have hlr : ∀ y, arm_isC (C.K y) = true → C.Rp y y = .F → leafRole (C.K y) = C.rl y y := by
      intro y h1 h2
      unfold rl; rw [h2]
      generalize C.K y = K at h1
      rcases K with (n | n | n | n | _ | _ | _ | _ | _) | _ <;> simp [arm_isC] at h1
      rcases n with _ | _ | _ | m <;> rfl
    refine (C.arm_pathDt D hfs hff (x := x) (y := a) hx0 hxa ha (fun b hb1 hb2 => ?_)
      (fun b hb1 hb2 => ?_) (hlr x hCx hFx) (by rw [hnm']; exact hlr a hC hF) hokx hok).witness'
      D hfs hff hD (fun v hv => ?_)
    · by_cases hb : b = a + 1
      · subst hb; intro h; rw [h] at hK4; simp [aff_isSo4] at hK4
      · exact h4x b hb1 (by omega)
    · by_cases hb : b = a
      · subst hb; exact hnm'
      · exact hsx b hb1 (by omega)
    · show C.K (armDtP x a v) ≠ _
      rw [armDtP_path hv]
      by_cases hva : x + v = a
      · rw [hva]; intro h4; rw [h4] at hC; simp [arm_isC] at hC
      · exact h8x (x + v) (by omega) (by omega)
  · exact absurd hdt' (by simp)

end TreeCtx

end N2.HU
