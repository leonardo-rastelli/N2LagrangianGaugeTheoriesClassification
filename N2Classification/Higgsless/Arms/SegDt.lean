import N2Classification.Higgsless.Arms.Seg

/-!
# A placed `D̃` along a segment (`seg_`)

`ArmSeg.dt`: on a segment `T` of a tree context, a single-role, `so4`-free stretch `[x, y]`
(`x < y < n`) whose right end `av y` carries a leaf `½□` (the second leaf there is `av (y + 1)`)
and whose left end `av x` has a real leaf `pA` (pattern edge `eA`) and a second leaf that is
either real (`pB`, `eB`) or a leaf `½□` (`vB`), is a placed `D̃_{y − x}` (`ArmDt`).

Instances: two interior `½□` vertices of an arm (`pA = av (x − 1)`, virtual `B`: the path case
`arm_pathDt`), and the centre of a `D` shape with its two leaves (`pA, pB` real).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

theorem seg_some_getD {α : Type} {o : Option α} {d : α} (h : ∃ a, o = some a) :
    o = some (o.getD d) := by
  obtain ⟨a, rfl⟩ := h; rfl

theorem seg_leafRole_usp {K : Kind} {ρ : Role} (h : leafRole K = some ρ) : roleSO ρ = false := by
  unfold leafRole at h
  split at h <;> simp at h <;> (subst h; rfl)

/-- The pattern vertex of `D̃` vertex `v`. -/
def segDtP (av : Nat → Nat) (x y pA pB v : Nat) : Nat :=
  if v ≤ y - x then av (x + v) else if v = y - x + 1 then pA else if v = y - x + 2 then pB
    else if v = y - x + 3 then av (y + 1) else av y

/-- The pattern edge of `D̃` edge `e`. -/
def segDtE (ae : Nat → Nat) (x y eA eB e : Nat) : Nat :=
  if e = 0 then eA else if e = 1 then eB else if e < 4 then ae y else ae (x + (e - 4))

theorem segDtP_path {av : Nat → Nat} {x y pA pB v : Nat} (h : v ≤ y - x) :
    segDtP av x y pA pB v = av (x + v) := by
  unfold segDtP; rw [if_pos h]
theorem segDtP_1 (av : Nat → Nat) (x y pA pB : Nat) : segDtP av x y pA pB (y - x + 1) = pA := by
  unfold segDtP; rw [if_neg (by omega), if_pos rfl]
theorem segDtP_2 (av : Nat → Nat) (x y pA pB : Nat) : segDtP av x y pA pB (y - x + 2) = pB := by
  unfold segDtP; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
theorem segDtP_3 (av : Nat → Nat) (x y pA pB : Nat) :
    segDtP av x y pA pB (y - x + 3) = av (y + 1) := by
  unfold segDtP; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
theorem segDtP_4 (av : Nat → Nat) (x y pA pB : Nat) : segDtP av x y pA pB (y - x + 4) = av y := by
  unfold segDtP; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

namespace ArmSeg
variable {s : Skeleton} {P : Pattern} {C : TreeCtx s P} {n : Nat} (T : ArmSeg C n)

/-- The role of `D̃` vertex `v`. -/
def dtR (x y pA eA pB eB v : Nat) : Role :=
  (if v ≤ y - x then C.grl (T.ae (x + v)) (T.av (x + v)) else if v = y - x + 1 then C.grl eA pA
    else if v = y - x + 2 then C.grl eB pB
    else if v = y - x + 3 then C.grl (T.ae y) (T.av (y + 1)) else none).getD (.uspF 1)

theorem dtR_path {x y pA eA pB eB v : Nat} (h : v ≤ y - x) :
    T.dtR x y pA eA pB eB v = (C.grl (T.ae (x + v)) (T.av (x + v))).getD (.uspF 1) := by
  unfold dtR; rw [if_pos h]
theorem dtR_1 (x y pA eA pB eB : Nat) :
    T.dtR x y pA eA pB eB (y - x + 1) = (C.grl eA pA).getD (.uspF 1) := by
  unfold dtR; rw [if_neg (by omega), if_pos rfl]
theorem dtR_2 (x y pA eA pB eB : Nat) :
    T.dtR x y pA eA pB eB (y - x + 2) = (C.grl eB pB).getD (.uspF 1) := by
  unfold dtR; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
theorem dtR_3 (x y pA eA pB eB : Nat) :
    T.dtR x y pA eA pB eB (y - x + 3) = (C.grl (T.ae y) (T.av (y + 1))).getD (.uspF 1) := by
  unfold dtR; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
include D hfs hff

/-- Types alternate along a single-role stretch. -/
theorem alt {x y : Nat} (hy : y < n)
    (hs4 : ∀ i, x ≤ i → i ≤ y + 1 → C.K (T.av i) ≠ .so4)
    (hsingle : ∀ i, x < i → i ≤ y → C.grl (T.ae (i - 1)) (T.av i) = C.grl (T.ae i) (T.av i))
    (ht0 : ∀ ρ, C.grl (T.ae x) (T.av x) = some ρ → roleSO ρ = false) :
    ∀ t, x + t ≤ y → ∃ ρ, C.grl (T.ae (x + t)) (T.av (x + t)) = some ρ ∧
      (roleSO ρ = true ↔ t % 2 = 1) := by
  intro t
  induction t with
  | zero =>
    intro ht
    obtain ⟨ρ, σ, r1, -, -⟩ := C.gen_role_some D hfs hff (T.he x (by omega)) (T.ends x (by omega))
      (hs4 x (Nat.le_refl _) (by omega)) (hs4 (x + 1) (by omega) (by omega))
    exact ⟨ρ, r1, by rw [ht0 ρ r1]; simp⟩
  | succ t ih =>
    intro ht
    obtain ⟨ρ, hρ, hpar⟩ := ih (by omega)
    obtain ⟨ρ', σ, r1, r2, so⟩ := C.gen_role_some D hfs hff (T.he (x + t) (by omega))
      (T.ends (x + t) (by omega)) (hs4 _ (by omega) (by omega)) (hs4 _ (by omega) (by omega))
    rw [hρ] at r1; injection r1 with r1; subst r1
    have hsg := hsingle (x + t + 1) (by omega) (by omega)
    rw [show x + t + 1 - 1 = x + t by omega, r2] at hsg
    refine ⟨σ, hsg.symm, ?_⟩
    rw [so]
    cases h : roleSO ρ
    · rw [h] at hpar
      have : ¬ (t % 2 = 1) := fun h' => by have := hpar.mpr h'; cases this
      simp only [Bool.not_false, true_iff]; omega
    · have := hpar.mp h
      simp only [Bool.not_true, Bool.false_eq_true, false_iff]; omega

/-- **A placed `D̃` along a segment.** -/
def dt {x y : Nat} (hxy : x < y) (hy : y < n) (pA eA pB eB : Nat) (vB : Bool)
    (hvB : vB = true → pB = T.av x)
    (hA : eA < P.edges.length ∧ C.Ends eA pA (T.av x) ∧ C.K pA ≠ .so4 ∧
      C.grl eA (T.av x) = C.grl (T.ae x) (T.av x))
    (hB : vB = false → eB < P.edges.length ∧ C.Ends eB pB (T.av x) ∧ C.K pB ≠ .so4 ∧
      C.grl eB (T.av x) = C.grl (T.ae x) (T.av x) ∧ pA ≠ pB)
    (hBv : vB = true → leafRole (C.K (T.av x)) = C.grl (T.ae x) (T.av x) ∧
      clLeafOK (C.K (T.av x)) (C.gres (T.av x)) = true)
    (hAout : ∀ i, x ≤ i → i ≤ y + 1 → T.av i ≠ pA)
    (hBout : vB = false → ∀ i, x ≤ i → i ≤ y + 1 → T.av i ≠ pB)
    (hs4 : ∀ i, x ≤ i → i ≤ y + 1 → C.K (T.av i) ≠ .so4)
    (hsingle : ∀ i, x < i → i ≤ y → C.grl (T.ae (i - 1)) (T.av i) = C.grl (T.ae i) (T.av i))
    (ht0 : ∀ ρ, C.grl (T.ae x) (T.av x) = some ρ → roleSO ρ = false)
    (hly : leafRole (C.K (T.av y)) = C.grl (T.ae y) (T.av y))
    (hoky : clLeafOK (C.K (T.av y)) (C.gres (T.av y)) = true) : ArmDt C (y - x) :=
  have hn : 0 < n := by omega
  have hsome : ∀ i, x ≤ i → i ≤ y →
      (∃ ρ, C.grl (T.ae i) (T.av i) = some ρ) ∧ (∃ σ, C.grl (T.ae i) (T.av (i + 1)) = some σ) :=
    fun i h1 h2 => by
      obtain ⟨ρ, σ, r1, r2, -⟩ := C.gen_role_some D hfs hff (T.he i (by omega)) (T.ends i (by omega))
        (hs4 i h1 (by omega)) (hs4 (i + 1) (by omega) (by omega))
      exact ⟨⟨ρ, r1⟩, ⟨σ, r2⟩⟩
  have hrr : ∀ i, x ≤ i → i ≤ y →
      C.grl (T.ae i) (T.av i) = some ((C.grl (T.ae i) (T.av i)).getD (.uspF 1)) :=
    fun i h1 h2 => seg_some_getD (hsome i h1 h2).1
  have hAr : (∃ ρ, C.grl eA pA = some ρ) := by
    obtain ⟨ρ, σ, r1, -, -⟩ := C.gen_role_some D hfs hff hA.1 hA.2.1 hA.2.2.1
      (hs4 x (Nat.le_refl _) (by omega))
    exact ⟨ρ, r1⟩
  have hBr : vB = false → (∃ ρ, C.grl eB pB = some ρ) := fun h => by
    obtain ⟨h1, h2, h3, -⟩ := hB h
    obtain ⟨ρ, σ, r1, -, -⟩ := C.gen_role_some D hfs hff h1 h2 h3 (hs4 x (Nat.le_refl _) (by omega))
    exact ⟨ρ, r1⟩
  have hvirt : ∀ v, ((decide (v = y - x + 2) && vB) || decide (v = y - x + 4)) = false →
      v ≠ y - x + 4 ∧ (v = y - x + 2 → vB = false) := fun v h => by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    refine ⟨h.2, fun hv => ?_⟩
    rcases h.1 with h' | h'
    · exact absurd hv h'
    · exact h'
  have key : ∀ v v', v < v' → v' < y - x + 5 →
      ((decide (v = y - x + 2) && vB) || decide (v = y - x + 4)) = false →
      ((decide (v' = y - x + 2) && vB) || decide (v' = y - x + 4)) = false →
      segDtP T.av x y pA pB v ≠ segDtP T.av x y pA pB v' := fun v v' hlt hv' h h' heq => by
    obtain ⟨a1, a2⟩ := hvirt v h
    obtain ⟨b1, b2⟩ := hvirt v' h'
    by_cases c : v ≤ y - x
    · rw [segDtP_path c] at heq
      by_cases c' : v' ≤ y - x
      · rw [segDtP_path c'] at heq
        have := T.inj (x + v) (by omega) (x + v') (by omega) heq; omega
      · rcases (show v' = y - x + 1 ∨ v' = y - x + 2 ∨ v' = y - x + 3 by omega) with e | e | e
        · rw [e, segDtP_1] at heq; exact hAout (x + v) (by omega) (by omega) heq
        · rw [e, segDtP_2] at heq; exact hBout (b2 e) (x + v) (by omega) (by omega) heq
        · rw [e, segDtP_3] at heq
          have := T.inj (x + v) (by omega) (y + 1) (by omega) heq; omega
    · rcases (show v = y - x + 1 ∨ v = y - x + 2 by omega) with e | e
      · rcases (show v' = y - x + 2 ∨ v' = y - x + 3 by omega) with e' | e'
        · rw [e, e', segDtP_1, segDtP_2] at heq; exact (hB (b2 e')).2.2.2.2 heq
        · rw [e, e', segDtP_1, segDtP_3] at heq
          exact hAout (y + 1) (by omega) (Nat.le_refl _) heq.symm
      · have e' : v' = y - x + 3 := by omega
        rw [e, e', segDtP_2, segDtP_3] at heq
        exact hBout (a2 e) (y + 1) (by omega) (Nat.le_refl _) heq.symm
  { p := segDtP T.av x y pA pB
    pe := segDtE T.ae x y eA eB
    virt := fun v => (decide (v = y - x + 2) && vB) || decide (v = y - x + 4)
    ρ := T.dtR x y pA eA pB eB
    hM := by
      obtain ⟨ρ, hρ, hpar⟩ := T.alt D hfs hff hy hs4 hsingle ht0 (y - x) (by omega)
      rw [show x + (y - x) = y by omega] at hρ
      have ty : roleSO ρ = false := seg_leafRole_usp (by rw [hly, hρ])
      rw [ty] at hpar
      have : ¬ ((y - x) % 2 = 1) := fun h' => by have := hpar.mpr h'; cases this
      omega
    vv := fun v _ h => by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · exact Or.inl h.1
      · exact Or.inr h
    v1 := fun h => by omega
    vp := fun h => by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      have hv : vB = true := by
        rcases h with h | h
        · exact h.2
        · omega
      rw [segDtP_2, segDtP_path (Nat.zero_le _), Nat.add_zero]; exact hvB hv
    vp' := fun _ => by rw [segDtP_4, segDtP_path (Nat.le_refl _)]; congr 1; omega
    hp := fun v hv => by
      unfold segDtP
      split
      · exact T.lt hn (by omega)
      · split
        · exact (TreeCtx.Ends.lt C hA.1 hA.2.1).1
        · split
          · cases hvb : vB
            · exact (TreeCtx.Ends.lt C (hB hvb).1 (hB hvb).2.1).1
            · rw [hvB hvb]; exact T.lt hn (by omega)
          · split
            · exact T.lt hn (by omega)
            · exact T.lt hn (by omega)
    inj := fun v hv v' hv' h h' heq => by
      rcases Nat.lt_trichotomy v v' with hlt | he | hgt
      · exact absurd heq (key v v' hlt hv' h h')
      · exact he
      · exact absurd heq.symm (key v' v hgt hv h' h)
    so4 := fun v hv h => by
      obtain ⟨a1, a2⟩ := hvirt v h
      by_cases c : v ≤ y - x
      · rw [segDtP_path c]; exact hs4 _ (by omega) (by omega)
      · rcases (show v = y - x + 1 ∨ v = y - x + 2 ∨ v = y - x + 3 by omega) with e | e | e
        · rw [e, segDtP_1]; exact hA.2.2.1
        · rw [e, segDtP_2]; exact (hB (a2 e)).2.2.1
        · rw [e, segDtP_3]; exact hs4 _ (by omega) (Nat.le_refl _)
    he := fun e he h1 h2 => by
      rcases fir_dt_ends (y - x) he with ⟨he4, hpE⟩ | ⟨he4, hpE⟩
      · rw [hpE] at h1 h2 ⊢
        obtain ⟨a1, a2⟩ := hvirt _ h1
        rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega) with rfl | rfl | rfl | rfl
        · simp only [Nat.add_zero, show (0 : Nat) < 2 by decide, if_true]
          rw [segDtP_1, segDtP_path (Nat.zero_le _), T.dtR_1, T.dtR_path (Nat.zero_le _),
            Nat.add_zero]
          have hE : segDtE T.ae x y eA eB 0 = eA := by unfold segDtE; rw [if_pos rfl]
          rw [hE]
          refine ⟨hA.1, hA.2.1, seg_some_getD hAr, ?_⟩
          show C.grl eA (T.av x) = _
          rw [hA.2.2.2]; exact hrr x (Nat.le_refl _) (by omega)
        · simp only [show (1 : Nat) < 2 by decide, if_true]
          rw [show y - x + 1 + 1 = y - x + 2 by omega] at a2 ⊢
          have hvb := a2 rfl
          obtain ⟨b1, b2, b3, b4, b5⟩ := hB hvb
          rw [segDtP_2, segDtP_path (Nat.zero_le _), T.dtR_2, T.dtR_path (Nat.zero_le _),
            Nat.add_zero]
          have hE : segDtE T.ae x y eA eB 1 = eB := by
            unfold segDtE; rw [if_neg (by decide), if_pos rfl]
          rw [hE]
          refine ⟨b1, b2, seg_some_getD (hBr hvb), ?_⟩
          show C.grl eB (T.av x) = _
          rw [b4]; exact hrr x (Nat.le_refl _) (by omega)
        · simp only [show ¬ ((2 : Nat) < 2) by decide, if_false]
          rw [show y - x + 1 + 2 = y - x + 3 by omega]
          rw [segDtP_3, segDtP_path (Nat.le_refl _), T.dtR_3, T.dtR_path (Nat.le_refl _),
            show x + (y - x) = y by omega]
          have hE : segDtE T.ae x y eA eB 2 = T.ae y := by
            unfold segDtE; rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
          rw [hE]
          exact ⟨T.he y hy, T.ends' hy, seg_some_getD (hsome y (by omega) (Nat.le_refl _)).2,
            hrr y (by omega) (Nat.le_refl _)⟩
        · exact absurd (show y - x + 1 + 3 = y - x + 4 by omega) a1
      · rw [hpE] at h1 h2 ⊢
        simp only
        rw [segDtP_path (by omega), segDtP_path (by omega), T.dtR_path (by omega),
          T.dtR_path (by omega)]
        have hE : segDtE T.ae x y eA eB e = T.ae (x + (e - 4)) := by
          unfold segDtE; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [hE, show x + (e - 3) = x + (e - 4) + 1 by omega]
        refine ⟨T.he _ (by omega), T.ends _ (by omega), hrr _ (by omega) (by omega), ?_⟩
        have hsg := hsingle (x + (e - 4) + 1) (by omega) (by omega)
        rw [show x + (e - 4) + 1 - 1 = x + (e - 4) by omega] at hsg
        show C.grl (T.ae (x + (e - 4))) (T.av (x + (e - 4) + 1)) = _
        rw [hsg]; exact hrr _ (by omega) (by omega)
    t0 := by
      rw [T.dtR_path (Nat.zero_le _), Nat.add_zero]
      exact ht0 _ (hrr x (Nat.le_refl _) (by omega))
    lf0 := fun h => by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      have hv : vB = true := by
        rcases h with h | h
        · exact h.2
        · omega
      rw [T.dtR_path (Nat.zero_le _), segDtP_path (Nat.zero_le _), Nat.add_zero]
      exact ⟨by rw [(hBv hv).1]; exact hrr x (Nat.le_refl _) (by omega), (hBv hv).2⟩
    lfM := fun _ => by
      rw [T.dtR_path (Nat.le_refl _), segDtP_path (Nat.le_refl _), show x + (y - x) = y by omega]
      exact ⟨by rw [hly]; exact hrr y (by omega) (Nat.le_refl _), hoky⟩ }

end ArmSeg

end N2.HU
