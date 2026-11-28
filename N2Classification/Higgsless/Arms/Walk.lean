import N2Classification.Higgsless.Arms.Sk
import N2Classification.Higgsless.Classify.ETgt

/-!
# Walks of the path automaton (`arm_`)

* `arm_trans`: the allowed transitions with their labels;
* `armWSk pre st`: the canonical skeleton of a walk (`armSk` of its kinds, residuals, irreps);
* `armDfs`: a depth-first check over the walks that stay in a set of `good` states and avoid the
  `plat` states: at every accepting state the skeleton passes `cov`; a transition into a `plat`
  state must extend a listed prefix (`pref`);
* `armDfs_run`: the run of a path member is such a walk (`TreeCtx.armRun`), so either it reaches
  a listed plateau prefix, or its canonical skeleton passes `cov`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- The allowed transitions with their labels. -/
def arm_trans (B : Nat) (st : ArmSt) : List (Rep × Kind × Rep × Option ArmSt) :=
  (aff_reps st.K).flatMap fun iu => (aff_kinds B).flatMap fun K' =>
    (aff_reps K').filterMap fun iv =>
      if arm_ok B st iu K' iv then some (iu, K', iv, arm_next st iu K' iv) else none

/-- A letter of a walk: the state and the labels of the next transition. -/
abbrev ArmL := ArmSt × Rep × Kind × Rep

def armLd : ArmL := (⟨.so4, 0, none, false, false⟩, .F, .so4, .F)

/-- The canonical skeleton of the walk `pre` ending in `st`. -/
def armWSk (pre : List ArmL) (st : ArmSt) : Skeleton :=
  armSk (pre.length + 1)
    (fun a => if a < pre.length then (pre.getD a armLd).1.K else st.K)
    (fun a => if a < pre.length then
        (pre.getD a armLd).1.R - ell (pre.getD a armLd).1.K (pre.getD a armLd).2.1 *
          dim (pre.getD a armLd).2.2.1 (pre.getD a armLd).2.2.2 else st.R)
    (fun e => ((pre.getD e armLd).2.1, (pre.getD e armLd).2.2.2))

/-- **The walk check.** -/
def armDfs (good plat : ArmSt → Bool) (pref : List (List ArmL)) (cov : Skeleton → Bool) :
    Nat → List ArmL → ArmSt → Bool
  | 0, pre, st => (!arm_acc st || pre.isEmpty || cov (armWSk pre st)) && (arm_trans 21 st).all fun tr =>
      match tr.2.2.2 with
      | none => true
      | some t => !good t || (plat t && pref.contains (pre ++ [(st, tr.1, tr.2.1, tr.2.2.1)]))
  | f + 1, pre, st => (!arm_acc st || pre.isEmpty || cov (armWSk pre st)) && (arm_trans 21 st).all fun tr =>
      match tr.2.2.2 with
      | none => true
      | some t => !good t || (if plat t then pref.contains (pre ++ [(st, tr.1, tr.2.1, tr.2.2.1)])
          else armDfs good plat pref cov f (pre ++ [(st, tr.1, tr.2.1, tr.2.2.1)]) t)

/-- The closure check: transitions from reachable states stay reachable, and non-good states
are not accepting and lead only to non-good states. -/
def armClosedOn (chk reach good : List ArmSt) : Bool :=
  chk.all fun st => (arm_trans 21 st).all (fun tr => tr.2.2.2.all (reach.contains ·)) &&
    (good.contains st || (!arm_acc st && (arm_trans 21 st).all (fun tr =>
      tr.2.2.2.all (fun t => !good.contains t))))

def armClosed (reach good : List ArmSt) : Bool := armClosedOn reach reach good

theorem armClosedOn_split (l reach good : List ArmSt) (n : Nat)
    (h1 : armClosedOn (l.take n) reach good = true)
    (h2 : armClosedOn (l.drop n) reach good = true) : armClosedOn l reach good = true := by
  have e : armClosedOn l reach good = armClosedOn (l.take n ++ l.drop n) reach good := by
    rw [List.take_append_drop]
  rw [e]
  unfold armClosedOn at h1 h2 ⊢
  rw [List.all_append, h1, h2]; rfl

namespace TreeCtx
variable {s : Skeleton} {k : Nat} (C : TreeCtx s (path k))

/-- The run as a list of letters (vertices `0 … a − 1`). -/
def armPre (a : Nat) : List ArmL :=
  (List.range a).map fun b => (C.armRun b, C.Rp b b, C.K (b + 1), C.Rp b (b + 1))

theorem armPre_succ (a : Nat) :
    C.armPre (a + 1) = C.armPre a ++ [(C.armRun a, C.Rp a a, C.K (a + 1), C.Rp a (a + 1))] := by
  unfold armPre; rw [List.range_succ, List.map_append]; rfl

theorem armPre_len (a : Nat) : (C.armPre a).length = a := by simp [armPre]

theorem armPre_get {a b : Nat} (hb : b < a) :
    (C.armPre a).getD b armLd = (C.armRun b, C.Rp b b, C.K (b + 1), C.Rp b (b + 1)) := by
  unfold armPre
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]; rfl

theorem armRun_of_next {a : Nat} {t : ArmSt}
    (h : arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1)) = some t) :
    C.armRun (a + 1) = t := by
  show (arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1))).getD _ = t
  rw [h]; rfl

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true)
  (hsurj : ∀ j < s.edges.length, ∃ e < (path k).edges.length, C.ks e = j)
  (hf : ffB s = true) (hR : Realizes s fs c)
include D hfs hff hb hsurj hf hR

/-- The run's transition is an allowed transition. -/
theorem armRun_trans (hlab : ∀ a < k, aff_lab (C.K a) ≤ 21) {a : Nat} (ha : a + 1 < k) :
    (C.Rp a a, C.K (a + 1), C.Rp a (a + 1),
      arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1))) ∈ arm_trans 21 (C.armRun a) := by
  have he : a < (path k).edges.length := by rw [arm_path_len]; omega
  obtain ⟨hok, -⟩ := C.armRun_step D hfs hff hb hsurj hf hR hlab ha
  unfold arm_trans
  simp only [List.mem_flatMap, List.mem_filterMap]
  refine ⟨C.Rp a a, ?_, C.K (a + 1), ?_, C.Rp a (a + 1), ?_, by rw [if_pos hok]⟩
  · rw [C.armRun_K a]; exact (C.aff_edge_lab D hfs hff he (C.arm_ends (by omega))).2.1
  · exact aff_kinds_of (hlab _ ha) (C.aff_edge_lab D hfs hff he (C.arm_ends' (by omega))).1
  · exact (C.aff_edge_lab D hfs hff he (C.arm_ends' (by omega))).2.1

/-- **The canonical skeleton of the run.** -/
theorem armWSk_run (hk : 2 ≤ k) :
    armWSk (C.armPre (k - 1)) (C.armRun (k - 1)) = armSk k C.K C.res C.armR := by
  unfold armWSk
  rw [C.armPre_len, show k - 1 + 1 = k by omega]
  unfold armSk
  congr 1
  · apply List.map_congr_left
    intro a ha
    have ha' := List.mem_range.mp ha
    dsimp only
    by_cases h : a < k - 1
    · rw [if_pos h, if_pos h, C.armPre_get h]
      simp only
      rw [C.armRun_K a, (C.armRun_res D hfs hff hb hsurj (a := a) (by omega)).1]
    · rw [if_neg h, if_neg h, show a = k - 1 by omega, C.armRun_K, C.armRun_R D hfs hff hb hsurj (by omega)]
      have eq := C.arm_nodeEq hb hsurj (a := k - 1) (by omega)
      unfold cR at eq; rw [if_neg (by omega)] at eq
      congr 1; omega
  · apply List.map_congr_left
    intro e he
    have he' := List.mem_range.mp he
    dsimp only
    simp only [if_pos he', C.armPre_get he', armR, C.armRun_K]

/-- **The run is a walk of the check.** -/
theorem armDfs_run (hlab : ∀ a < k, aff_lab (C.K a) ≤ 21) (hk : 2 ≤ k)
    {good plat : ArmSt → Bool} {pref : List (List ArmL)} {cov : Skeleton → Bool} {F : Nat}
    (hdfs : armDfs good plat pref cov F [] (C.armRun 0) = true)
    (hnodt : ∀ a, a + 1 < k →
      arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1)) ≠ none)
    (hgood : ∀ a < k, good (C.armRun a) = true) :
    (∃ a, a < k ∧ plat (C.armRun a) = true ∧ pref.contains (C.armPre a) = true) ∨
      cov (armSk k C.K C.res C.armR) = true := by
  have key : ∀ a, a < k → (∃ b, b ≤ a ∧ plat (C.armRun b) = true ∧
      pref.contains (C.armPre b) = true) ∨
      (a ≤ F ∧ armDfs good plat pref cov (F - a) (C.armPre a) (C.armRun a) = true) := by
    intro a
    induction a with
    | zero => intro _; exact Or.inr ⟨Nat.zero_le _, by simpa [armPre] using hdfs⟩
    | succ a ih =>
      intro ha
      rcases ih (by omega) with ⟨b, hb, h1, h2⟩ | ⟨haF, hd⟩
      · exact Or.inl ⟨b, by omega, h1, h2⟩
      · obtain ⟨t, ht⟩ : ∃ t, arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1)) =
            some t := by
          cases h : arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1))
          · exact absurd h (hnodt a ha)
          · exact ⟨_, rfl⟩
        have hrun := C.armRun_of_next ht
        have hmem := C.armRun_trans D hfs hff hb hsurj hf hR hlab ha
        rw [ht] at hmem
        have hg := hgood (a + 1) ha
        rw [hrun] at hg
        have hpre := C.armPre_succ a
        rcases hF : F - a with _ | f
        · rw [hF] at hd
          simp only [armDfs, Bool.and_eq_true, List.all_eq_true] at hd
          have := hd.2 _ hmem
          simp only [hg, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
          refine Or.inl ⟨a + 1, Nat.le_refl _, by rw [hrun]; exact this.1, ?_⟩
          rw [hpre]; exact this.2
        · rw [hF] at hd
          simp only [armDfs, Bool.and_eq_true, List.all_eq_true] at hd
          have := hd.2 _ hmem
          simp only [hg, Bool.not_true, Bool.false_or] at this
          by_cases hp : plat t = true
          · rw [if_pos hp] at this
            exact Or.inl ⟨a + 1, Nat.le_refl _, by rw [hrun]; exact hp, by rw [hpre]; exact this⟩
          · rw [if_neg hp] at this
            refine Or.inr ⟨by omega, ?_⟩
            rw [show F - (a + 1) = f by omega, hpre, hrun]
            exact this
  rcases key (k - 1) (by omega) with ⟨b, hb, h1, h2⟩ | ⟨-, hd⟩
  · exact Or.inl ⟨b, by omega, h1, h2⟩
  · right
    have hacc := C.armRun_acc D hfs hff hb hsurj hf hR hk
    rw [← C.armWSk_run D hfs hff hb hsurj hf hR hk]
    rcases hF : F - (k - 1) with _ | f <;> rw [hF] at hd <;>
      simp only [armDfs, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hd <;>
      rcases hd.1 with (h | h) | h <;> first | exact h | (rw [hacc] at h; exact absurd h (by decide)) |
        (have := C.armPre_len (k - 1); rw [List.isEmpty_iff] at h; rw [h] at this; simp at this; omega)

/-- **All run states are good** (closure check). -/
theorem armRun_good (hlab : ∀ a < k, aff_lab (C.K a) ≤ 21) (hk : 2 ≤ k) {reach good : List ArmSt}
    (hcl : armClosed reach good = true) (h0 : C.armRun 0 ∈ reach)
    (hnodt : ∀ a, a + 1 < k →
      arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1)) ≠ none) :
    ∀ a < k, good.contains (C.armRun a) = true := by
  unfold armClosed armClosedOn at hcl
  have hcl' := List.all_eq_true.mp hcl
  have step : ∀ a, a + 1 < k → C.armRun a ∈ reach →
      C.armRun (a + 1) ∈ reach ∧ (good.contains (C.armRun a) = false →
        good.contains (C.armRun (a + 1)) = false) := by
    intro a ha hr
    obtain ⟨t, ht⟩ : ∃ t, arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1)) =
        some t := by
      cases h : arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1))
      · exact absurd h (hnodt a ha)
      · exact ⟨_, rfl⟩
    have hrun := C.armRun_of_next ht
    have hmem := C.armRun_trans D hfs hff hb hsurj hf hR hlab ha
    rw [ht] at hmem
    have hc := hcl' _ hr
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at hc
    obtain ⟨h1, h2⟩ := hc
    refine ⟨?_, fun hg => ?_⟩
    · have := h1 _ hmem
      rw [hrun]; simpa using this
    · rcases h2 with h | ⟨-, h⟩
      · rw [hg] at h; cases h
      · have := h _ hmem
        simp only [Option.all_some, Bool.not_eq_true'] at this
        rw [hrun]; exact this
  have hreach : ∀ a < k, C.armRun a ∈ reach := by
    intro a
    induction a with
    | zero => intro _; exact h0
    | succ a ih => intro ha; exact (step a ha (ih (by omega))).1
  have hacc := C.armRun_acc D hfs hff hb hsurj hf hR hk
  intro a ha
  cases hg : good.contains (C.armRun a)
  · exfalso
    have hall : ∀ m, a + m < k → good.contains (C.armRun (a + m)) = false := by
      intro m
      induction m with
      | zero => intro _; exact hg
      | succ m ih => intro hm; exact (step (a + m) (by omega) (hreach _ (by omega))).2 (ih (by omega))
    have hl := hall (k - 1 - a) (by omega)
    rw [show a + (k - 1 - a) = k - 1 by omega] at hl
    have hc := hcl' _ (hreach (k - 1) (by omega))
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
    rcases hc.2 with h | ⟨h, -⟩
    · rw [hl] at h; exact absurd h (by decide)
    · rw [hacc] at h; exact absurd h (by decide)
  · rfl

end TreeCtx

end N2.HU
