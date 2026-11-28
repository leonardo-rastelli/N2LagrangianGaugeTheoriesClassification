import N2Classification.Higgsless.Arms.Dt
import N2Classification.Higgsless.Cover.FinIrrStar

/-!
# Tree contexts on a path `A_k` (`arm_`)

For `C : TreeCtx s (path k)`, pattern edge `e < k − 1` joins `e` and `e + 1`.

* `arm_nodeEq`: `res a + (left cost) + (right cost) = budget (K a)`;
* `arm_pathDt`: two interior vertices `x < y` whose residual is a leaf `½□` (`clLeafOK`, role
  `leafRole`), with one role on both edges at every vertex of `[x, y]`, no `so4` on
  `[x − 1, y + 1]`, give a placed `D̃_{y−x}` (`ArmDt`), hence a Higgs witness.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

theorem arm_path_len (k : Nat) : (path k).edges.length = k - 1 := by
  simp [path, chainEdges]

theorem arm_path_m (k : Nat) : (path k).m = k := rfl

theorem arm_path_pE {k e : Nat} (he : e < k - 1) : pE (path k) e = (e, e + 1) := by
  simp [pE, path, chainEdges, List.getD_eq_getElem?_getD, he]

/-- Sum of a function supported on `{a, a − 1}` over `range n`. -/
theorem arm_sum2 (a X Y : Nat) : ∀ n,
    ((List.range n).map fun e => if e = a then X else if e + 1 = a then Y else 0).sum =
      (if a < n then X else 0) + (if 0 < a ∧ a ≤ n then Y else 0)
  | 0 => by simp only [List.range_zero, List.map_nil, List.sum_nil]; (repeat' split) <;> omega
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, arm_sum2 a X Y n]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    (repeat' split) <;> omega

/-- The path vertex of `D̃` vertex `v` for the ends `x < y`. -/
def armDtP (x y v : Nat) : Nat :=
  if v ≤ y - x then x + v else if v = y - x + 1 then x - 1 else if v = y - x + 2 then x
    else if v = y - x + 3 then y + 1 else y

/-- The path edge of `D̃` edge `e`. -/
def armDtE (x y e : Nat) : Nat := if e < 2 then x - 1 else if e < 4 then y else x + (e - 4)

theorem armDtP_path {x y v : Nat} (h : v ≤ y - x) : armDtP x y v = x + v := by
  unfold armDtP; rw [if_pos h]
theorem armDtP_1 (x y : Nat) : armDtP x y (y - x + 1) = x - 1 := by
  unfold armDtP; rw [if_neg (by omega), if_pos rfl]
theorem armDtP_2 (x y : Nat) : armDtP x y (y - x + 2) = x := by
  unfold armDtP; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
theorem armDtP_3 (x y : Nat) : armDtP x y (y - x + 3) = y + 1 := by
  unfold armDtP; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
theorem armDtP_4 (x y : Nat) : armDtP x y (y - x + 4) = y := by
  unfold armDtP; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem armDtP_lt {x y v : Nat} (hxy : x < y) (hv : v < y - x + 5) : armDtP x y v ≤ y + 1 := by
  unfold armDtP; (repeat' split) <;> omega

namespace TreeCtx
variable {s : Skeleton} {k : Nat} (C : TreeCtx s (path k))

theorem arm_ends {e : Nat} (he : e < k - 1) : C.Ends e e (e + 1) :=
  Or.inl ⟨by rw [arm_path_pE he], by rw [arm_path_pE he]⟩

theorem arm_ends' {e : Nat} (he : e < k - 1) : C.Ends e (e + 1) e :=
  Or.inr ⟨by rw [arm_path_pE he], by rw [arm_path_pE he]⟩

/-- The residual at pattern vertex `a`. -/
def res (a : Nat) : Nat := (s.nodes.getD (C.vx a) dfltNode).residual

/-- The cost at `a` of its left edge (`0` at the first vertex). -/
def cL (a : Nat) : Nat := if 0 < a then C.Cn (a - 1) a else 0
/-- The cost at `a` of its right edge (`0` at the last vertex). -/
def cR (a : Nat) : Nat := if a + 1 < k then C.Cn a a else 0

theorem arm_faLoad {a : Nat} (ha : a < k) : faLoad C a = C.cL a + C.cR a := by
  unfold faLoad
  have hlen := arm_path_len k
  rw [hlen]
  have : ∀ e ∈ List.range (k - 1),
      (if (pE (path k) e).1 = a then ell (C.K a) (C.Rp e a) * dim (C.K (pE (path k) e).2)
          (C.Rp e (pE (path k) e).2)
        else if (pE (path k) e).2 = a then ell (C.K a) (C.Rp e a) * dim (C.K (pE (path k) e).1)
          (C.Rp e (pE (path k) e).1)
        else 0) =
      (if e = a then C.Cn a a else if e + 1 = a then C.Cn (a - 1) a else 0) := by
    intro e he
    have he' := List.mem_range.mp he
    rw [arm_path_pE he']
    simp only
    by_cases h1 : e = a
    · subst h1; rw [if_pos rfl, if_pos rfl, C.aff_cn (by rw [arm_path_len]; exact he') (C.arm_ends he')]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : e + 1 = a
      · subst h2
        rw [if_pos rfl, if_pos rfl, show e + 1 - 1 = e by omega,
          C.aff_cn (by rw [arm_path_len]; exact he') (C.arm_ends' he')]
      · rw [if_neg h2, if_neg h2]
  rw [List.map_congr_left this, arm_sum2]
  unfold cL cR
  (repeat' split) <;> omega

/-- **Node equation on a path.** -/
theorem arm_nodeEq (hb : budgetOK s = true)
    (hsurj : ∀ j < s.edges.length, ∃ e < (path k).edges.length, C.ks e = j) {a : Nat}
    (ha : a < k) : C.res a + C.cL a + C.cR a = budget (C.K a) := by
  have := fa_nodeEq C hb hsurj (a := a) ha
  rw [C.arm_faLoad ha] at this
  unfold res; omega

/-! ## `D̃` from two interior leaf vertices -/

/-- The role at pattern vertex `a` on edge `e`. -/
def rl (e a : Nat) : Option Role := roleOf (C.K a) (C.Rp e a)

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
include D hfs hff

theorem arm_role_some {e a b : Nat} (he : e < k - 1) (h : C.Ends e a b) (ha : C.K a ≠ .so4)
    (hb : C.K b ≠ .so4) :
    ∃ ρ σ, C.rl e a = some ρ ∧ C.rl e b = some σ ∧ roleSO σ = !roleSO ρ := by
  have he' : e < (path k).edges.length := by rw [arm_path_len]; exact he
  obtain ⟨-, -, F3⟩ := C.view D hfs hff he' h
  obtain ⟨ρ, σ, r1, r2, -, -, so, -⟩ := F3 ha hb
  exact ⟨ρ, σ, r1, r2, so⟩

/-- Types alternate along a single-role stretch. -/
theorem arm_alt {x y : Nat} (hy : y < k)
    (hs4 : ∀ a, x ≤ a → a ≤ y → C.K a ≠ .so4)
    (hsingle : ∀ a, x < a → a < y → C.rl (a - 1) a = C.rl a a) {ρ0 : Role}
    (h0 : C.rl x x = some ρ0) (hxy : x < y) :
    ∀ i, x + i < y → ∃ ρ, C.rl (x + i) (x + i + 1) = some ρ ∧
      roleSO ρ = (if i % 2 = 0 then !roleSO ρ0 else roleSO ρ0) := by
  intro i
  induction i with
  | zero =>
    intro hi
    obtain ⟨ρ, σ, r1, r2, so⟩ := C.arm_role_some D hfs hff (e := x) (by omega) (C.arm_ends (by omega))
      (hs4 x (Nat.le_refl _) (by omega)) (hs4 (x + 1) (by omega) (by omega))
    rw [h0] at r1; injection r1 with r1; subst r1
    exact ⟨σ, r2, by simp [so]⟩
  | succ i ih =>
    intro hi
    obtain ⟨ρ, hρ, ht⟩ := ih (by omega)
    have hsg := hsingle (x + i + 1) (by omega) (by omega)
    rw [show x + i + 1 - 1 = x + i by omega] at hsg
    obtain ⟨ρ', σ, r1, r2, so⟩ := C.arm_role_some D hfs hff (e := x + (i + 1)) (by omega)
      (C.arm_ends (by omega)) (hs4 _ (by omega) (by omega)) (hs4 _ (by omega) (by omega))
    rw [show x + (i + 1) = x + i + 1 by omega] at r1 r2 ⊢
    rw [← hsg, hρ] at r1; injection r1 with r1; subst r1
    refine ⟨σ, r2, ?_⟩
    rw [so, ht]
    by_cases h2 : i % 2 = 0
    · rw [if_pos h2, if_neg (by omega)]; simp
    · rw [if_neg h2, if_pos (by omega)]

omit D hfs hff in
theorem arm_leafRole_usp {K : Kind} {ρ : Role} (h : leafRole K = some ρ) : roleSO ρ = false := by
  unfold leafRole at h
  split at h <;> simp at h <;> (subst h; rfl)

omit D hfs hff in
theorem arm_some_getD {α : Type} {o : Option α} {d : α} (h : ∃ a, o = some a) : o = some (o.getD d) := by
  obtain ⟨a, rfl⟩ := h; rfl

omit D hfs hff in
/-- The role of `D̃` vertex `v`. -/
def armDtR (x y v : Nat) : Role :=
  (if v ≤ y - x then C.rl (x + v) (x + v) else if v = y - x + 1 then C.rl (x - 1) (x - 1)
    else if v = y - x + 3 then C.rl y (y + 1) else C.rl x x).getD (.uspF 1)

omit D hfs hff in
theorem armDtR_path {x y v : Nat} (h : v ≤ y - x) :
    C.armDtR x y v = (C.rl (x + v) (x + v)).getD (.uspF 1) := by
  unfold armDtR; rw [if_pos h]
omit D hfs hff in
theorem armDtR_1 (x y : Nat) : C.armDtR x y (y - x + 1) = (C.rl (x - 1) (x - 1)).getD (.uspF 1) := by
  unfold armDtR; rw [if_neg (by omega), if_pos rfl]
omit D hfs hff in
theorem armDtR_3 (x y : Nat) : C.armDtR x y (y - x + 3) = (C.rl y (y + 1)).getD (.uspF 1) := by
  unfold armDtR; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

/-- **Two interior leaf vertices give a placed `D̃`.** -/
def arm_pathDt {x y : Nat} (hx : 0 < x) (hxy : x < y) (hy : y + 1 < k)
    (hs4 : ∀ a, x ≤ a + 1 → a ≤ y + 1 → C.K a ≠ .so4)
    (hsingle : ∀ a, x ≤ a → a ≤ y → C.rl (a - 1) a = C.rl a a)
    (hlx : leafRole (C.K x) = C.rl x x) (hly : leafRole (C.K y) = C.rl (y - 1) y)
    (hokx : clLeafOK (C.K x) (C.res x) = true) (hoky : clLeafOK (C.K y) (C.res y) = true) :
    ArmDt C (y - x) :=
  have hsome : ∀ e', e' < k - 1 → x ≤ e' + 1 → e' ≤ y →
      (∃ ρ, C.rl e' e' = some ρ) ∧ (∃ σ, C.rl e' (e' + 1) = some σ) := fun e' h a b => by
    obtain ⟨ρ, σ, r1, r2, -⟩ := C.arm_role_some D hfs hff (e := e') h (C.arm_ends h)
      (hs4 e' (by omega) (by omega)) (hs4 (e' + 1) (by omega) (by omega))
    exact ⟨⟨ρ, r1⟩, ⟨σ, r2⟩⟩
  have hrr : ∀ a, x ≤ a → a ≤ y → C.rl a a = some ((C.rl a a).getD (.uspF 1)) := fun a h1 h2 =>
    arm_some_getD (hsome a (by omega) (by omega) (by omega)).1
  have hrl : ∀ a, x ≤ a → a ≤ y → C.rl (a - 1) a = some ((C.rl a a).getD (.uspF 1)) := fun a h1 h2 =>
    by rw [hsingle a h1 h2]; exact hrr a h1 h2
  { p := armDtP x y
    pe := armDtE x y
    virt := fun v => decide (v = y - x + 2) || decide (v = y - x + 4)
    ρ := C.armDtR x y
    hM := by
      have h0 := hrr x (Nat.le_refl _) (by omega)
      have t0 : roleSO ((C.rl x x).getD (.uspF 1)) = false := arm_leafRole_usp (by rw [hlx]; exact h0)
      obtain ⟨ρ, hρ, ht⟩ := C.arm_alt D hfs hff (x := x) (y := y) (by omega)
        (fun a h1 h2 => hs4 a (by omega) (by omega)) (fun a h1 h2 => hsingle a (by omega) (by omega))
        h0 hxy (y - x - 1) (by omega)
      rw [show x + (y - x - 1) = y - 1 by omega, show y - 1 + 1 = y by omega] at hρ
      have ty : roleSO ρ = false := arm_leafRole_usp (by rw [hly, hρ])
      rw [t0, ty] at ht
      by_cases h : (y - x - 1) % 2 = 0
      · rw [if_pos h] at ht; simp at ht
      · omega
    vv := fun v _ h => by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h; exact h
    v1 := fun h => by omega
    vp := fun _ => by rw [armDtP_2, armDtP_path (by omega)]; omega
    vp' := fun _ => by rw [armDtP_4, armDtP_path (Nat.le_refl _)]; omega
    hp := fun v hv => by
      rw [arm_path_m]; have := armDtP_lt (v := v) hxy hv; omega
    inj := fun v hv v' hv' h h' heq => by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h h'
      revert heq; unfold armDtP; (repeat' split) <;> omega
    so4 := fun v hv h => by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      apply hs4
      all_goals (unfold armDtP; (repeat' split) <;> omega)
    he := fun e he h1 h2 => by
      have hlen := arm_path_len k
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1 h2
      rcases fir_dt_ends (y - x) he with ⟨he4, hpE⟩ | ⟨he4, hpE⟩
      · rw [hpE] at h1 h2 ⊢
        have : e = 0 ∨ e = 2 := by
          rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega) with h | h | h | h
          · exact Or.inl h
          · exact absurd (by omega) h1.1
          · exact Or.inr h
          · exact absurd (by omega) h1.2
        rcases this with rfl | rfl
        · rw [if_pos (show (0 : Nat) < 2 by decide), Nat.add_zero, armDtP_1, armDtP_path (Nat.zero_le _),
            C.armDtR_1, C.armDtR_path (Nat.zero_le _), Nat.add_zero]
          have hE : armDtE x y 0 = x - 1 := by unfold armDtE; rw [if_pos (by decide)]
          rw [hE, hlen]
          refine ⟨by omega, ?_, ?_, ?_⟩
          · have := C.arm_ends (e := x - 1) (by omega)
            rwa [show x - 1 + 1 = x by omega] at this
          · exact arm_some_getD (hsome (x - 1) (by omega) (by omega) (by omega)).1
          · exact hrl x (Nat.le_refl _) (by omega)
        · rw [if_neg (show ¬ ((2 : Nat) < 2) by decide), armDtP_3, armDtP_path (Nat.le_refl _),
            C.armDtR_3, C.armDtR_path (Nat.le_refl _), show x + (y - x) = y by omega]
          have hE : armDtE x y 2 = y := by unfold armDtE; rw [if_neg (by decide), if_pos (by decide)]
          rw [hE, hlen]
          refine ⟨by omega, C.arm_ends' (by omega), ?_, hrr y (by omega) (Nat.le_refl _)⟩
          exact arm_some_getD (hsome y (by omega) (by omega) (Nat.le_refl _)).2
      · rw [hpE] at h1 h2 ⊢
        rw [armDtP_path (by omega), armDtP_path (by omega), C.armDtR_path (by omega),
          C.armDtR_path (by omega)]
        have hE : armDtE x y e = x + (e - 4) := by
          unfold armDtE; rw [if_neg (by omega), if_neg (by omega)]
        rw [hE, hlen]
        refine ⟨by omega, ?_, hrr _ (by omega) (by omega), ?_⟩
        · have := C.arm_ends (e := x + (e - 4)) (by omega)
          rwa [show x + (e - 4) + 1 = x + (e - 3) by omega] at this
        · have := hrl (x + (e - 3)) (by omega) (by omega)
          rwa [show x + (e - 3) - 1 = x + (e - 4) by omega] at this
    t0 := by
      rw [C.armDtR_path (Nat.zero_le _), Nat.add_zero]
      exact arm_leafRole_usp (by rw [hlx]; exact hrr x (Nat.le_refl _) (by omega))
    lf0 := fun _ => by
      rw [C.armDtR_path (Nat.zero_le _), armDtP_path (Nat.zero_le _), Nat.add_zero]
      exact ⟨by rw [hlx]; exact hrr x (Nat.le_refl _) (by omega), hokx⟩
    lfM := fun _ => by
      rw [C.armDtR_path (Nat.le_refl _), armDtP_path (Nat.le_refl _), show x + (y - x) = y by omega]
      exact ⟨by rw [hly]; exact hrl y (by omega) (Nat.le_refl _), hoky⟩ }

end TreeCtx

end N2.HU
