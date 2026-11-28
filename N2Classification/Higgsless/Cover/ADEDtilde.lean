import N2Classification.Higgsless.Cover.ADETree

/-!
# The shapes `D̃_{M+4}`, `M ≥ 1`: local analysis (`ade_`)

`C : TreeCtx s (dtilde M)`, `M ≥ 1`: path `0 … M`, leaves `M+1, M+2` on `0`, `M+3, M+4` on `M`;
pattern edges `0 … 3` (leaves) and `4 + i = (i, i+1)` (path).  From the node equations
(`budgetOK`) and flavor-freeness:

* `dt_no_adj`: no `SU(2)` acts through its adjoint (an `SO(3)` would be a leaf on an `SU(2)` end
  of three edges, load `≥ 9 > 8`);
* `dt_no_so4`: no `so4` node (on the path: load `≥ 16`; as a leaf, the `USp(4)` end would act as
  `SO(5)` on an `SU(2)` path node of load `≥ 10`);
* `dt_A1_path`: no `SU(2)` on the path (two `SO` neighbours of dimension `≥ 5`);
* `dt_C2_single`: every `USp(4)` acts through one irrep (`4` or `5`) on its pattern edges.

Mixed `SO(7)` nodes (spinor and vector edges) are excluded by hypothesis (`ade_MixB3`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-! ## Roles: classification by dimension -/

theorem ade_role_cls {k : Kind} {r : Rep} {ρ : Role} (h : roleOf k r = some ρ)
    (hs : (ade_SD ρ).isSome) (hadm : ∀ g, k = .fac g → g.Adm) :
    (roleSO ρ = true → (k = .fac (.A 1) ∧ r = .adj ∧ ρ = .soV 3) ∨ 5 ≤ roleDim ρ) ∧
    (roleSO ρ = false → (k = .fac (.A 1) ∧ r = .F ∧ ρ = .suF 2) ∨ 4 ≤ roleDim ρ) := by
  rcases ade_roleOf_inv h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ |
    ⟨n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨fun _ => Or.inl ⟨rfl, rfl, rfl⟩, fun h => by simp [roleSO, ade_SD, cov_roleSD] at h⟩
  · exact ⟨fun _ => Or.inr (by simp [roleDim, ade_SD, cov_roleSD]),
      fun h => by simp [roleSO, ade_SD, cov_roleSD] at h⟩
  · by_cases h2 : n + 1 = 2
    · have : n = 1 := by omega
      subst this
      exact ⟨fun h => by simp [roleSO, ade_SD] at h, fun _ => Or.inl ⟨rfl, rfl, rfl⟩⟩
    · have : ade_SD (.suF (n + 1)) = none := by
        unfold ade_SD; split
        · rename_i h; simp at h; omega
        · rfl
      rw [this] at hs; simp at hs
  · exact ⟨fun _ => Or.inr (by simp [roleDim, ade_SD, cov_roleSD]),
      fun h => by simp [roleSO, ade_SD, cov_roleSD] at h⟩
  · have := hadm _ rfl; simp [Factor.Adm] at this
    exact ⟨fun h => by simp [roleSO, ade_SD, cov_roleSD] at h,
      fun _ => Or.inr (by simp [roleDim, ade_SD, cov_roleSD]; omega)⟩
  · exact ⟨fun _ => Or.inr (by simp [roleDim, ade_SD, cov_roleSD]),
      fun h => by simp [roleSO, ade_SD, cov_roleSD] at h⟩
  · have := hadm _ rfl; simp [Factor.Adm] at this
    exact ⟨fun _ => Or.inr (by simp [roleDim, ade_SD, cov_roleSD]; omega),
      fun h => by simp [roleSO, ade_SD, cov_roleSD] at h⟩
  · have := hadm _ rfl; simp [Factor.Adm] at this
    exact ⟨fun _ => Or.inr (by simp [roleDim, ade_SD, cov_roleSD]; omega),
      fun h => by simp [roleSO, ade_SD, cov_roleSD] at h⟩
  · exact ⟨fun _ => Or.inr (by simp [roleDim, ade_SD, cov_roleSD]),
      fun h => by simp [roleSO, ade_SD, cov_roleSD] at h⟩

/-! ## The edge view -/

namespace TreeCtx
variable {s : Skeleton} {P : Pattern} (C : TreeCtx s P)
  {fs : List Factor} {c : List SHyper}

/-- `a, b` are the two ends of pattern edge `e`. -/
def Ends (_C : TreeCtx s P) (e a b : Nat) : Prop :=
  (a = (pE P e).1 ∧ b = (pE P e).2) ∨ (a = (pE P e).2 ∧ b = (pE P e).1)

theorem Ends.lt {e a b : Nat} (he : e < P.edges.length) (h : C.Ends e a b) : a < P.m ∧ b < P.m := by
  have := C.rng e he
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem Ends.ne {e a b : Nat} (he : e < P.edges.length) (h : C.Ends e a b) : a ≠ b := by
  have := C.ne12 e he
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem Ends.inc {e a b : Nat} (he : e < P.edges.length) (h : C.Ends e a b) :
    (C.sE e).a = C.vx a ∨ (C.sE e).b = C.vx a := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact C.sE_inc1 he
  · exact C.sE_inc2 he

theorem Ends.oend {e a b : Nat} (he : e < P.edges.length) (h : C.Ends e a b) :
    ade_oend (C.vx a) (C.sE e) = C.vx b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact C.oend1 he
  · exact C.oend2 he

theorem Ends.orep {e a b : Nat} (he : e < P.edges.length) (h : C.Ends e a b) :
    ade_orep (C.vx a) (C.sE e) = ade_crep (C.vx b) (C.sE e) := by
  have hne : C.vx a ≠ C.vx b := fun h' => Ends.ne C he h (C.vx_inj (Ends.lt C he h).1 (Ends.lt C he h).2 h')
  have hj : ((C.sE e).a = C.vx a ∧ (C.sE e).b = C.vx b) ∨ ((C.sE e).a = C.vx b ∧ (C.sE e).b = C.vx a) := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact C.sE_ends he
    · rcases C.sE_ends he with h | h
      · exact Or.inr h
      · exact Or.inl h
  exact ((ade_swap (Ne.symm hne) hj).1).symm

/-- The contribution of pattern edge `e` at its end `a`. -/
def Cn (e a : Nat) : Nat := ade_contrib s (C.vx a) (C.sE e)
/-- The irrep at the end `a` of pattern edge `e`. -/
def Rp (e a : Nat) : Rep := ade_crep (C.vx a) (C.sE e)
/-- The kind at pattern vertex `a`. -/
def K (a : Nat) : Kind := kindAt s (C.vx a)

/-- **The view of an edge from one end.** -/
theorem view (D : RealData s fs c) (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) {e a b : Nat}
    (he : e < P.edges.length) (h : C.Ends e a b) :
    (C.K a = .so4 → 8 ≤ C.Cn e a) ∧
    (C.K a ≠ .so4 → C.K b = .so4 → C.K a = .fac (.C 2) ∧ C.Rp e a = .F ∧ C.Cn e a = 4) ∧
    (C.K a ≠ .so4 → C.K b ≠ .so4 → ∃ ρ σ, roleOf (C.K a) (C.Rp e a) = some ρ ∧
        roleOf (C.K b) (C.Rp e b) = some σ ∧
        (ade_SD ρ).isSome ∧ (ade_SD σ).isSome ∧ roleSO σ = !roleSO ρ ∧
        C.Cn e a = ell (C.K a) (C.Rp e a) * roleDim σ ∧
        2 ≤ roleDim σ ∧ 2 ≤ roleDim ρ ∧
        ((roleSO ρ = true → (C.K a = .fac (.A 1) ∧ C.Rp e a = .adj ∧ ρ = .soV 3) ∨ 5 ≤ roleDim ρ) ∧
         (roleSO ρ = false → (C.K a = .fac (.A 1) ∧ C.Rp e a = .F ∧ ρ = .suF 2) ∨ 4 ≤ roleDim ρ)) ∧
        ((roleSO σ = true → (C.K b = .fac (.A 1) ∧ C.Rp e b = .adj ∧ σ = .soV 3) ∨ 5 ≤ roleDim σ) ∧
         (roleSO σ = false → (C.K b = .fac (.A 1) ∧ C.Rp e b = .F ∧ σ = .suF 2) ∨ 4 ≤ roleDim σ))) := by
  obtain ⟨-, F2, F3, F4⟩ := ade_cedge D hfs hff (C.ks_lt e he) (C.sE_half he) (Ends.inc C he h)
  have ho : ade_oend (C.vx a) (s.edges.getD (C.ks e) dE) = C.vx b := Ends.oend C he h
  have hr : ade_orep (C.vx a) (s.edges.getD (C.ks e) dE) = ade_crep (C.vx b) (s.edges.getD (C.ks e) dE) :=
    Ends.orep C he h
  rw [ho] at F3 F4; rw [hr] at F4
  have hl := Ends.lt C he h
  refine ⟨F2, F3, fun ha hb => ?_⟩
  obtain ⟨ρ, σ, r1, r2, s1, s2, so, ct, d1, -, d2, -⟩ := F4 ha hb
  have adm : ∀ x, x < P.m → ∀ g, kindAt s (C.vx x) = .fac g → g.Adm :=
    fun x hx g hg => ade_kind_adm D hfs (C.vx_lt hx) hg
  exact ⟨ρ, σ, r1, r2, s1, s2, so, ct, d1, d2, ade_role_cls r1 s1 (adm a hl.1),
    ade_role_cls r2 s2 (adm b hl.2)⟩

/-- **Load lower bound** at a pattern vertex. -/
theorem load_le_budget (hb : budgetOK s = true) {a : Nat} (ha : a < P.m) :
    load s (C.vx a) ≤ budget (C.K a) := by
  have := ade_budget_eq hb (C.vx_lt ha); unfold K; omega

end TreeCtx

/-! ## `D̃_{M+4}` -/

open TreeCtx

theorem dt_len (M : Nat) : (dtilde M).edges.length = M + 4 := by
  simp [dtilde, chainEdges]

theorem dt_m (M : Nat) : (dtilde M).m = M + 5 := rfl

theorem dt_pE_leaf (M : Nat) {j : Nat} (hj : j < 4) :
    pE (dtilde M) j = (M + 1 + j, if j < 2 then 0 else M) := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [pE, dtilde]

theorem dt_pE_path (M : Nat) {i : Nat} (hi : i < M) : pE (dtilde M) (4 + i) = (i, i + 1) := by
  rw [show 4 + i = i + 1 + 1 + 1 + 1 by omega]
  simp [pE, dtilde, chainEdges, List.getD_eq_getElem?_getD, hi]

/-- The end vertex of leaf edge `j`. -/
def dtEnd (M j : Nat) : Nat := if j < 2 then 0 else M

theorem dt_ends {M e a b : Nat} (he : e < M + 4)
    (h : (a = (pE (dtilde M) e).1 ∧ b = (pE (dtilde M) e).2) ∨
      (a = (pE (dtilde M) e).2 ∧ b = (pE (dtilde M) e).1)) :
    (e < 4 ∧ ((a = M + 1 + e ∧ b = dtEnd M e) ∨ (a = dtEnd M e ∧ b = M + 1 + e))) ∨
    (4 ≤ e ∧ ((a = e - 4 ∧ b = e - 3) ∨ (a = e - 3 ∧ b = e - 4))) := by
  by_cases h4 : e < 4
  · rw [dt_pE_leaf M h4] at h
    exact Or.inl ⟨h4, by unfold dtEnd; exact h⟩
  · obtain ⟨i, rfl⟩ : ∃ i, e = 4 + i := ⟨e - 4, by omega⟩
    rw [dt_pE_path M (by omega)] at h
    right; refine ⟨by omega, ?_⟩
    simp only at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; omega
    · right; omega

section Dt
variable {s : Skeleton} {M : Nat} (C : TreeCtx s (dtilde M))
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)

theorem dt_E_leaf {j : Nat} (hj : j < 4) : C.Ends j (M + 1 + j) (dtEnd M j) := by
  unfold TreeCtx.Ends; rw [dt_pE_leaf M hj]; left; unfold dtEnd; exact ⟨rfl, rfl⟩

theorem dt_E_leaf' {j : Nat} (hj : j < 4) : C.Ends j (dtEnd M j) (M + 1 + j) := by
  unfold TreeCtx.Ends; rw [dt_pE_leaf M hj]; right; unfold dtEnd; exact ⟨rfl, rfl⟩

theorem dt_E_fwd {i : Nat} (hi : i < M) : C.Ends (4 + i) i (i + 1) := by
  unfold TreeCtx.Ends; rw [dt_pE_path M hi]; left; exact ⟨rfl, rfl⟩

theorem dt_E_bwd {i : Nat} (hi : i < M) : C.Ends (4 + i) (i + 1) i := by
  unfold TreeCtx.Ends; rw [dt_pE_path M hi]; right; exact ⟨rfl, rfl⟩

theorem dt_lt {e : Nat} (he : e < M + 4) : e < (dtilde M).edges.length := by rw [dt_len]; exact he

/-- Which edges are at a vertex. -/
theorem dt_inc {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b) :
    (a = 0 ∧ (e = 0 ∨ e = 1 ∨ e = 4)) ∨ (a = M ∧ (e = 2 ∨ e = 3 ∨ e = M + 3)) ∨
    (0 < a ∧ a < M ∧ (e = a + 3 ∨ e = a + 4)) ∨ (M < a ∧ e = a - M - 1 ∧ b = dtEnd M e ∧ e < 4) := by
  rw [dt_len] at he
  rcases dt_ends he h with ⟨h4, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨h4, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · right; right; right; exact ⟨by omega, by omega, rfl, h4⟩
  · unfold dtEnd; split
    · left; omega
    · right; left; omega
  · by_cases h0 : e - 4 = 0
    · left; omega
    · by_cases hM : e - 4 = M
      · omega
      · right; right; left; omega
  · by_cases hM : e - 3 = M
    · right; left; omega
    · right; right; left; omega

theorem dt_load0 (hM : 1 ≤ M) :
    C.Cn 0 0 + C.Cn 1 0 + C.Cn 4 0 ≤ load s (C.vx 0) := by
  have := C.load_ge (C.vx 0) [0, 1, 4] (by simp) (by intro e he; simp at he; rw [dt_len]; omega)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  unfold TreeCtx.Cn; omega

theorem dt_loadM (hM : 1 ≤ M) :
    C.Cn 2 M + C.Cn 3 M + C.Cn (M + 3) M ≤ load s (C.vx M) := by
  have := C.load_ge (C.vx M) [2, 3, M + 3] (by simp; omega) (by intro e he; simp at he; rw [dt_len]; omega)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  unfold TreeCtx.Cn; omega

theorem dt_loadMid {a : Nat} (h0 : 0 < a) (haM : a < M) :
    C.Cn (a + 3) a + C.Cn (a + 4) a ≤ load s (C.vx a) := by
  have := C.load_ge (C.vx a) [a + 3, a + 4] (by simp) (by intro e he; simp at he; rw [dt_len]; omega)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  unfold TreeCtx.Cn; omega

/-- The ends of the edges at the path vertices. -/
theorem dt_E0 (hM : 1 ≤ M) : C.Ends 0 0 (M + 1) ∧ C.Ends 1 0 (M + 2) ∧ C.Ends 4 0 1 :=
  ⟨dt_E_leaf' C (j := 0) (by omega), dt_E_leaf' C (j := 1) (by omega), dt_E_fwd C (i := 0) hM⟩

theorem dt_EM (hM : 1 ≤ M) : C.Ends 2 M (M + 3) ∧ C.Ends 3 M (M + 4) ∧ C.Ends (M + 3) M (M - 1) := by
  refine ⟨dt_E_leaf' C (j := 2) (by omega), dt_E_leaf' C (j := 3) (by omega), ?_⟩
  have := dt_E_bwd C (i := M - 1) (by omega)
  rwa [show 4 + (M - 1) = M + 3 by omega, show M - 1 + 1 = M by omega] at this

theorem dt_EMid {a : Nat} (h0 : 0 < a) (haM : a < M) :
    C.Ends (a + 3) a (a - 1) ∧ C.Ends (a + 4) a (a + 1) := by
  constructor
  · have := dt_E_bwd C (i := a - 1) (by omega)
    rwa [show 4 + (a - 1) = a + 3 by omega, show a - 1 + 1 = a by omega] at this
  · have := dt_E_fwd C (i := a) haM
    rwa [show 4 + a = a + 4 by omega] at this

end Dt

section DtClaims
variable {s : Skeleton} {M : Nat} (C : TreeCtx s (dtilde M))
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true) (hM : 1 ≤ M)
include D hfs hff

omit D hfs hff in
theorem roleSO_suF2 : roleSO (.suF 2) = false := by simp [roleSO, ade_SD]
omit D hfs hff in
theorem roleSO_soV (N : Nat) : roleSO (.soV N) = true := by simp [roleSO, ade_SD, cov_roleSD]
omit D hfs hff in
theorem roleSO_uspF (n : Nat) : roleSO (.uspF n) = false := by simp [roleSO, ade_SD, cov_roleSD]
omit D hfs hff in
theorem roleDim_soV (N : Nat) : roleDim (.soV N) = N := by simp [roleDim, ade_SD, cov_roleSD]
omit D hfs hff in
theorem roleDim_suF2 : roleDim (.suF 2) = 2 := by simp [roleDim, ade_SD]

/-- `SU(2)` contributions. -/
theorem dt_A1_ge3 {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b)
    (hA : C.K a = .fac (.A 1)) : 3 ≤ C.Cn e a ∧ (C.Rp e a = .adj → 8 ≤ C.Cn e a) := by
  obtain ⟨-, F2, F3⟩ := C.view D hfs hff he h
  have ha : C.K a ≠ .so4 := by rw [hA]; simp
  by_cases hb4 : C.K b = .so4
  · have := (F2 ha hb4).1; rw [hA] at this; cases this
  · obtain ⟨ρ, σ, r1, -, -, -, so, ct, d1, -, -, cσ⟩ := F3 ha hb4
    rw [hA] at r1 ct
    rcases ade_A1_roles r1 with ⟨hr, rfl⟩ | ⟨hr, rfl⟩
    · rw [roleSO_suF2] at so
      rw [hr] at ct
      have : 3 ≤ roleDim σ := by
        rcases cσ.1 so with ⟨-, -, rfl⟩ | h5
        · simp [roleDim_soV]
        · omega
      refine ⟨by rw [ct]; simp [ell]; omega, fun h' => by rw [hr] at h'; cases h'⟩
    · rw [hr] at ct
      refine ⟨by rw [ct]; simp [ell]; omega, fun _ => by rw [ct]; simp [ell]; omega⟩

include hb hM in
/-- **No `SU(2)` acts through its adjoint.** -/
theorem dt_no_adj {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b)
    (hA : C.K a = .fac (.A 1)) : C.Rp e a ≠ .adj := by
  intro hadj
  have h8 := (dt_A1_ge3 C D hfs hff he h hA).2 hadj
  have hbud := C.load_le_budget hb (Ends.lt C he h).1
  rw [hA] at hbud; simp only [budget] at hbud
  have g3 := fun {e' b'} (he' : e' < (dtilde M).edges.length) (h' : C.Ends e' a b') =>
    (dt_A1_ge3 C D hfs hff he' h' hA).1
  have L := fun {x : Nat} (hx : x < M + 4) => dt_lt (M := M) hx
  rcases dt_inc C he h with ⟨rfl, he'⟩ | ⟨rfl, he'⟩ | ⟨h0, haM, he'⟩ | ⟨hMa, rfl, hb', h4⟩
  · have l := dt_load0 C hM
    obtain ⟨E0, E1, E4⟩ := dt_E0 C hM
    have := g3 (L (by omega)) E0; have := g3 (L (by omega)) E1; have := g3 (L (by omega)) E4
    rcases he' with rfl | rfl | rfl <;> omega
  · have l := dt_loadM C hM
    obtain ⟨E2, E3, E5⟩ := dt_EM C hM
    have := g3 (L (by omega)) E2; have := g3 (L (by omega)) E3; have := g3 (L (by omega)) E5
    rcases he' with rfl | rfl | rfl <;> omega
  · have l := dt_loadMid C h0 haM
    obtain ⟨E1, E2⟩ := dt_EMid C h0 haM
    have := g3 (L (by omega)) E1; have := g3 (L (by omega)) E2
    rcases he' with rfl | rfl <;> omega
  · -- a leaf: its end is an `SU(2)` acting on the `2`
    obtain ⟨-, F2, F3⟩ := C.view D hfs hff he h
    have ha : C.K a ≠ .so4 := by rw [hA]; simp
    have hb4 : C.K b ≠ .so4 := fun h4' => by have := (F2 ha h4').1; rw [hA] at this; cases this
    obtain ⟨ρ, σ, r1, r2, -, -, so, ct, d1, -, -, cσ⟩ := F3 ha hb4
    rw [hA, hadj] at r1 ct
    simp only [roleOf, Option.some.injEq] at r1; subst r1
    rw [roleSO_soV] at so
    have hl : C.Cn (a - M - 1) a ≤ load s (C.vx a) := by
      have := C.load_ge (C.vx a) [a - M - 1] (by simp) (by intro x hx; simp at hx; subst hx; exact he)
      simpa [TreeCtx.Cn] using this
    rcases cσ.2 so with ⟨hB, hBr, rfl⟩ | h4'
    · -- the end `b` is an `SU(2)` with three edges of contribution `≥ 3`
      have g3b := fun {e' b'} (he' : e' < (dtilde M).edges.length) (h' : C.Ends e' b b') =>
        (dt_A1_ge3 C D hfs hff he' h' hB).1
      have hbudb := C.load_le_budget hb (Ends.lt C he h).2
      rw [hB] at hbudb; simp only [budget] at hbudb
      unfold dtEnd at hb'
      split at hb'
      · subst hb'
        have l := dt_load0 C hM
        obtain ⟨E0, E1, E4⟩ := dt_E0 C hM
        have := g3b (L (by omega)) E0; have := g3b (L (by omega)) E1
        have := g3b (L (by omega)) E4
        omega
      · subst hb'
        have l := dt_loadM C hM
        obtain ⟨E2, E3, E5⟩ := dt_EM C hM
        have := g3b (L (by omega)) E2; have := g3b (L (by omega)) E3
        have := g3b (L (by omega)) E5
        omega
    · rw [ct] at hl; simp [ell] at hl; omega

include hb hM in
/-- `SU(2)` contributions, no adjoint anywhere. -/
theorem dt_A1_ge5 {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b)
    (hA : C.K a = .fac (.A 1)) : 5 ≤ C.Cn e a := by
  obtain ⟨-, F2, F3⟩ := C.view D hfs hff he h
  have ha : C.K a ≠ .so4 := by rw [hA]; simp
  have hb4 : C.K b ≠ .so4 := fun h4' => by have := (F2 ha h4').1; rw [hA] at this; cases this
  obtain ⟨ρ, σ, r1, r2, -, -, so, ct, d1, -, -, cσ⟩ := F3 ha hb4
  have hna := dt_no_adj C D hfs hff hb hM he h hA
  rw [hA] at r1 ct
  rcases ade_A1_roles r1 with ⟨hr, rfl⟩ | ⟨hr, -⟩
  · rw [roleSO_suF2] at so
    rcases cσ.1 so with ⟨hB, hBr, rfl⟩ | h5
    · have hE : C.Ends e b a := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      exact absurd hBr (dt_no_adj C D hfs hff hb hM he hE hB)
    · rw [ct, hr]; simp [ell]; omega
  · exact absurd hr hna

include hb hM in
/-- **No `SU(2)` on the path.** -/
theorem dt_A1_path {a : Nat} (ha : a ≤ M) : C.K a ≠ .fac (.A 1) := by
  intro hA
  have hbud := C.load_le_budget hb (a := a) (by rw [dt_m]; omega)
  rw [hA] at hbud; simp only [budget] at hbud
  have g := fun {e' b'} (he' : e' < (dtilde M).edges.length) (h' : C.Ends e' a b') =>
    dt_A1_ge5 C D hfs hff hb hM he' h' hA
  have L := fun {x : Nat} (hx : x < M + 4) => dt_lt (M := M) hx
  by_cases h0 : a = 0
  · subst h0
    have l := dt_load0 C hM
    obtain ⟨E0, E1, E4⟩ := dt_E0 C hM
    have := g (L (by omega)) E0; have := g (L (by omega)) E1; have := g (L (by omega)) E4
    omega
  · by_cases hMa : a = M
    · subst hMa
      have l := dt_loadM C hM
      obtain ⟨E2, E3, E5⟩ := dt_EM C hM
      have := g (L (by omega)) E2; have := g (L (by omega)) E3; have := g (L (by omega)) E5
      omega
    · have l := dt_loadMid C (a := a) (by omega) (by omega)
      obtain ⟨E1, E2⟩ := dt_EMid C (a := a) (by omega) (by omega)
      have := g (L (by omega)) E1; have := g (L (by omega)) E2
      omega

include hb hM in
/-- `USp(4)` contributions. -/
theorem dt_C2_ge {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b)
    (hC : C.K a = .fac (.C 2)) : 4 ≤ C.Cn e a ∧
    (C.K b ≠ .so4 → C.Rp e a = .F → 5 ≤ C.Cn e a) ∧
    (C.K b ≠ .so4 → C.K b ≠ .fac (.A 1) → 5 ≤ C.Cn e a) ∧
    (C.Rp e a = .F ∨ C.Rp e a = .L2) := by
  obtain ⟨-, F2, F3⟩ := C.view D hfs hff he h
  have ha : C.K a ≠ .so4 := by rw [hC]; simp
  by_cases hb4 : C.K b = .so4
  · obtain ⟨-, hr, hc⟩ := F2 ha hb4
    exact ⟨by omega, fun h' => absurd hb4 h', fun h' => absurd hb4 h', Or.inl hr⟩
  · obtain ⟨ρ, σ, r1, r2, -, -, so, ct, d1, -, -, cσ⟩ := F3 ha hb4
    have hE : C.Ends e b a := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    rw [hC] at r1 ct
    rcases ade_C2_roles r1 with ⟨hr, rfl⟩ | ⟨hr, rfl⟩
    · rw [roleSO_uspF] at so
      rw [hr] at ct
      have h5 : 5 ≤ roleDim σ := by
        rcases cσ.1 so with ⟨hB, hBr, rfl⟩ | h5
        · exact absurd hBr (dt_no_adj C D hfs hff hb hM he hE hB)
        · exact h5
      have : 5 ≤ C.Cn e a := by rw [ct]; simp [ell]; omega
      exact ⟨by omega, fun _ _ => this, fun _ _ => this, Or.inl hr⟩
    · rw [roleSO_soV] at so
      rw [hr] at ct
      refine ⟨by rw [ct]; simp [ell]; omega, (fun _ h' => by rw [hr] at h'; cases h'),
        (fun _ hA => ?_), Or.inr hr⟩
      rcases cσ.2 so with ⟨hB, -, -⟩ | h4
      · exact absurd hB hA
      · rw [ct]; simp [ell]; omega

include hb hM in
/-- **No `so4` node.** -/
theorem dt_no_so4 {a : Nat} (ha : a < M + 5) : C.K a ≠ .so4 := by
  have L := fun {x : Nat} (hx : x < M + 4) => dt_lt (M := M) hx
  -- path vertices
  have hpath : ∀ a ≤ M, C.K a ≠ .so4 := by
    intro a ha h4
    have hbud := C.load_le_budget hb (a := a) (by rw [dt_m]; omega)
    rw [h4] at hbud; simp only [budget] at hbud
    have g := fun {e' b'} (he' : e' < (dtilde M).edges.length) (h' : C.Ends e' a b') =>
      (C.view D hfs hff he' h').1 h4
    by_cases h0 : a = 0
    · subst h0
      have l := dt_load0 C hM
      obtain ⟨E0, E1, -⟩ := dt_E0 C hM
      have := g (L (by omega)) E0; have := g (L (by omega)) E1
      omega
    · by_cases hMa : a = M
      · subst hMa
        have l := dt_loadM C hM
        obtain ⟨E2, E3, -⟩ := dt_EM C hM
        have := g (L (by omega)) E2; have := g (L (by omega)) E3
        omega
      · have l := dt_loadMid C (a := a) (by omega) (by omega)
        obtain ⟨E1, E2⟩ := dt_EMid C (a := a) (by omega) (by omega)
        have := g (L (by omega)) E1; have := g (L (by omega)) E2
        omega
  by_cases hp : a ≤ M
  · exact hpath a hp
  intro h4
  -- a leaf `a = M + 1 + j` on the end `y`
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < 4 ∧ a = M + 1 + j := ⟨a - M - 1, by omega, by omega⟩
  have E := dt_E_leaf' C hj
  have hyM : dtEnd M j ≤ M := by unfold dtEnd; split <;> omega
  have hy4 := hpath _ hyM
  obtain ⟨hC, -, hc4⟩ := (C.view D hfs hff (L (by omega)) E).2.1 hy4 h4
  have hbud := C.load_le_budget hb (a := dtEnd M j) (by rw [dt_m]; omega)
  rw [hC] at hbud; simp only [budget] at hbud
  by_cases hj2 : j < 2
  · have hy : dtEnd M j = 0 := by unfold dtEnd; rw [if_pos hj2]
    rw [hy] at hbud hc4 hC
    have g := fun {e' b'} (he' : e' < (dtilde M).edges.length) (h' : C.Ends e' 0 b') =>
      dt_C2_ge C D hfs hff hb hM he' h' hC
    have l := dt_load0 C hM
    obtain ⟨E0, E1, E4⟩ := dt_E0 C hM
    have a0 := (g (L (x := 0) (by omega)) E0).1; have a1 := (g (L (x := 1) (by omega)) E1).1
    have a4 := (g (L (x := 4) (by omega)) E4).2.2.1 (hpath 1 hM) (dt_A1_path C D hfs hff hb hM hM)
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> omega
  · have hy : dtEnd M j = M := by unfold dtEnd; rw [if_neg hj2]
    rw [hy] at hbud hc4 hC
    have g := fun {e' b'} (he' : e' < (dtilde M).edges.length) (h' : C.Ends e' M b') =>
      dt_C2_ge C D hfs hff hb hM he' h' hC
    have l := dt_loadM C hM
    obtain ⟨E2, E3, E5⟩ := dt_EM C hM
    have a2 := (g (L (x := 2) (by omega)) E2).1; have a3 := (g (L (x := 3) (by omega)) E3).1
    have a5 := (g (L (x := M + 3) (by omega)) E5).2.2.1 (hpath (M - 1) (by omega))
      (dt_A1_path C D hfs hff hb hM (by omega))
    have : j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl <;> omega

include hb hM in
/-- **`USp(4)` acts through a single irrep.** -/
theorem dt_C2_single {e a b e' b' : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b)
    (he' : e' < (dtilde M).edges.length) (h' : C.Ends e' a b') (hC : C.K a = .fac (.C 2)) :
    C.Rp e a = C.Rp e' a := by
  have L := fun {x : Nat} (hx : x < M + 4) => dt_lt (M := M) hx
  have hbud := C.load_le_budget hb (Ends.lt C he h).1
  rw [hC] at hbud; simp only [budget] at hbud
  have g := fun {e'' b''} (he'' : e'' < (dtilde M).edges.length) (h'' : C.Ends e'' a b'') =>
    dt_C2_ge C D hfs hff hb hM he'' h'' hC
  have n4 := fun {x} (hx : x < M + 5) => dt_no_so4 C D hfs hff hb hM (a := x) hx
  -- at an end, no `F` edge
  have hend : ∀ {e'' b''}, e'' < (dtilde M).edges.length → C.Ends e'' a b'' → (a = 0 ∨ a = M) →
      C.Rp e'' a = .L2 := by
    intro e'' b'' he'' h'' hend
    have hl := Ends.lt C he'' h''
    rw [dt_m] at hl
    rcases (g he'' h'').2.2.2 with hF | hL
    · exfalso
      have h5 := (g he'' h'').2.1 (n4 hl.2) hF
      rcases dt_inc C he'' h'' with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨h0, haM, -⟩ | ⟨hMa, -, -, -⟩
      · have l := dt_load0 C hM
        obtain ⟨E0, E1, E4⟩ := dt_E0 C hM
        have := (g (L (by omega)) E0).1; have := (g (L (by omega)) E1).1
        have := (g (L (by omega)) E4).1
        rcases hx with rfl | rfl | rfl <;> omega
      · have l := dt_loadM C hM
        obtain ⟨E2, E3, E5⟩ := dt_EM C hM
        have := (g (L (by omega)) E2).1; have := (g (L (by omega)) E3).1
        have := (g (L (by omega)) E5).1
        rcases hx with rfl | rfl | rfl <;> omega
      · omega
      · omega
    · exact hL
  rcases dt_inc C he h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨h0, haM, hx⟩ | ⟨hMa, rfl, -, -⟩
  · rw [hend he h (Or.inl rfl), hend he' h' (Or.inl rfl)]
  · rw [hend he h (Or.inr rfl), hend he' h' (Or.inr rfl)]
  · -- interior: both edges go to path vertices
    obtain ⟨E1, E2⟩ := dt_EMid C h0 haM
    have l := dt_loadMid C h0 haM
    have key : C.Rp (a + 3) a = C.Rp (a + 4) a := by
      have b1 := g (L (by omega)) E1; have b2 := g (L (by omega)) E2
      have p1 := dt_A1_path C D hfs hff hb hM (a := a - 1) (by omega)
      have p2 := dt_A1_path C D hfs hff hb hM (a := a + 1) (by omega)
      have q1 := n4 (x := a - 1) (by omega); have q2 := n4 (x := a + 1) (by omega)
      have c1 := b1.2.2.1 q1 p1; have c2 := b2.2.2.1 q2 p2
      -- an `L2` edge to a non-`SU(2)` contributes `≥ 8`
      have L8 : ∀ {x y : Nat}, x < (dtilde M).edges.length → C.Ends x a y → C.K y ≠ .so4 →
          C.K y ≠ .fac (.A 1) → C.Rp x a = .L2 → 8 ≤ C.Cn x a := by
        intro x y hx hxy hy4 hyA hL
        obtain ⟨-, -, F3⟩ := C.view D hfs hff hx hxy
        obtain ⟨ρ, σ, r1, -, -, -, so, ct, -, -, -, cσ⟩ := F3 (by rw [hC]; simp) hy4
        rw [hC, hL] at r1 ct
        simp only [roleOf, Option.some.injEq] at r1; subst r1
        rw [roleSO_soV] at so
        rcases cσ.2 so with ⟨hB, -, -⟩ | h4
        · exact absurd hB hyA
        · rw [ct]; simp [ell]; omega
      rcases b1.2.2.2 with r1 | r1 <;> rcases b2.2.2.2 with r2 | r2
      · rw [r1, r2]
      · have := L8 (L (by omega)) E2 q2 p2 r2; omega
      · have := L8 (L (by omega)) E1 q1 p1 r1; omega
      · rw [r1, r2]
    rcases dt_inc C he h with ⟨h0', -⟩ | ⟨hM', -⟩ | ⟨-, -, hx1⟩ | ⟨hMa, -, -, -⟩
    · omega
    · omega
    · rcases dt_inc C he' h' with ⟨h0', -⟩ | ⟨hM', -⟩ | ⟨-, -, hx2⟩ | ⟨hMa, -, -, -⟩
      · omega
      · omega
      · rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> first | rfl | rw [key] | rw [key]
      · omega
    · omega
  · rcases dt_inc C he' h' with ⟨h0', -⟩ | ⟨hM', -⟩ | ⟨-, hx2, -⟩ | ⟨-, rfl, -, -⟩
    · omega
    · omega
    · omega
    · rfl

include hb hM in
/-- The role at a vertex, with its classification. -/
theorem dt_role {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b) :
    ∃ ρ, roleOf (C.K a) (C.Rp e a) = some ρ ∧ (ade_SD ρ).isSome ∧ 2 ≤ roleDim ρ ∧
      (roleSO ρ = true → 5 ≤ roleDim ρ) ∧ (roleSO ρ = false → a ≤ M → 4 ≤ roleDim ρ) := by
  have hl := Ends.lt C he h
  rw [dt_m] at hl
  obtain ⟨-, -, F3⟩ := C.view D hfs hff he h
  obtain ⟨ρ, σ, r1, -, s1, -, -, -, -, d2, cρ, -⟩ :=
    F3 (dt_no_so4 C D hfs hff hb hM hl.1) (dt_no_so4 C D hfs hff hb hM hl.2)
  refine ⟨ρ, r1, s1, d2, fun hso => ?_, fun hso hp => ?_⟩
  · rcases cρ.1 hso with ⟨hA, hr, -⟩ | h5
    · exact absurd hr (dt_no_adj C D hfs hff hb hM he h hA)
    · exact h5
  · rcases cρ.2 hso with ⟨hA, -, -⟩ | h4
    · exact absurd hA (dt_A1_path C D hfs hff hb hM hp)
    · exact h4

end DtClaims

/-- **No mixed `SO(7)`**: every `SO(7)` node acts through one irrep (`7` or `8_s`) on all its
edges. -/
def ade_NoMixB3 (s : Skeleton) : Prop :=
  ∀ x k k', k < s.edges.length → k' < s.edges.length →
    ((s.edges.getD k dE).a = x ∨ (s.edges.getD k dE).b = x) →
    ((s.edges.getD k' dE).a = x ∨ (s.edges.getD k' dE).b = x) → kindAt s x = .fac (.B 3) →
    ade_crep x (s.edges.getD k dE) = ade_crep x (s.edges.getD k' dE)

/-- The first edge at a vertex. -/
def dtFe (M a : Nat) : Nat := if a = 0 then 0 else if a = M then 2 else if a < M then a + 3 else a - M - 1

theorem dt_fe {s : Skeleton} {M : Nat} (C : TreeCtx s (dtilde M)) (hM : 1 ≤ M) {a : Nat}
    (ha : a < M + 5) :
    dtFe M a < (dtilde M).edges.length ∧ ∃ b, C.Ends (dtFe M a) a b := by
  rw [dt_len]
  unfold dtFe
  by_cases h0 : a = 0
  · subst h0; simp only [if_true]; exact ⟨by omega, _, (dt_E0 C hM).1⟩
  · rw [if_neg h0]
    by_cases hMa : a = M
    · subst hMa; simp only [if_true]; exact ⟨by omega, _, (dt_EM C hM).1⟩
    · rw [if_neg hMa]
      by_cases hl : a < M
      · rw [if_pos hl]; exact ⟨by omega, _, (dt_EMid C (by omega) hl).1⟩
      · rw [if_neg hl]
        have := dt_E_leaf C (M := M) (j := a - M - 1) (by omega)
        rw [show M + 1 + (a - M - 1) = a by omega] at this
        exact ⟨by omega, _, this⟩

/-- The role of a vertex. -/
def dtRho {s : Skeleton} {M : Nat} (C : TreeCtx s (dtilde M)) (a : Nat) : Role :=
  (roleOf (C.K a) (C.Rp (dtFe M a) a)).getD .g2F

section DtMain
variable {s : Skeleton} {M : Nat} (C : TreeCtx s (dtilde M))
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true) (hM : 1 ≤ M)
include D hfs hff hb hM

theorem dt_single (hB3 : ade_NoMixB3 s) {e a b e' b' : Nat} (he : e < (dtilde M).edges.length)
    (h : C.Ends e a b) (he' : e' < (dtilde M).edges.length) (h' : C.Ends e' a b') :
    roleOf (C.K a) (C.Rp e a) = roleOf (C.K a) (C.Rp e' a) := by
  obtain ⟨ρ, r, s1, -⟩ := dt_role C D hfs hff hb hM he h
  obtain ⟨ρ', r', s1', -⟩ := dt_role C D hfs hff hb hM he' h'
  by_cases hA : C.K a = .fac (.A 1)
  · have f1 : C.Rp e a = .F := by
      have := r; rw [hA] at this
      rcases ade_A1_roles this with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · exact absurd h1 (dt_no_adj C D hfs hff hb hM he h hA)
    have f2 : C.Rp e' a = .F := by
      have := r'; rw [hA] at this
      rcases ade_A1_roles this with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · exact absurd h1 (dt_no_adj C D hfs hff hb hM he' h' hA)
    rw [f1, f2]
  by_cases hC : C.K a = .fac (.C 2)
  · rw [dt_C2_single C D hfs hff hb hM he h he' h' hC]
  by_cases hB : C.K a = .fac (.B 3)
  · have := hB3 _ _ _ (C.ks_lt e he) (C.ks_lt e' he') (Ends.inc C he h) (Ends.inc C he' h') hB
    unfold TreeCtx.Rp TreeCtx.sE; rw [this]
  · rw [r, r', ade_role_det r s1 hA hC hB, ade_role_det r' s1' hA hC hB]

theorem dt_rho (hB3 : ade_NoMixB3 s) {e a b : Nat} (he : e < (dtilde M).edges.length)
    (h : C.Ends e a b) : roleOf (C.K a) (C.Rp e a) = some (dtRho C a) ∧
      (ade_SD (dtRho C a)).isSome ∧ 2 ≤ roleDim (dtRho C a) ∧
      (roleSO (dtRho C a) = true → 5 ≤ roleDim (dtRho C a)) ∧
      (roleSO (dtRho C a) = false → a ≤ M → 4 ≤ roleDim (dtRho C a)) := by
  have hl := Ends.lt C he h
  rw [dt_m] at hl
  obtain ⟨hfe, b', hb'⟩ := dt_fe C hM hl.1
  have hs := dt_single C D hfs hff hb hM hB3 he h hfe hb'
  obtain ⟨ρ, r, rest⟩ := dt_role C D hfs hff hb hM hfe hb'
  have : dtRho C a = ρ := by unfold dtRho; rw [r]; rfl
  rw [this, hs]
  exact ⟨r, rest⟩

theorem dt_roles (hB3 : ade_NoMixB3 s) : C.Roles (dtRho C) := by
  intro e he
  refine ⟨(dt_rho C D hfs hff hb hM hB3 he (Or.inl ⟨rfl, rfl⟩)).1,
    (dt_rho C D hfs hff hb hM hB3 he (Or.inr ⟨rfl, rfl⟩)).1⟩

end DtMain

/-- Canonical types of `D̃_{M+4}`: `b0` at vertex `0`, alternating along the path. -/
def dtT (b0 : Bool) (M a : Nat) : Bool :=
  if a ≤ M then (if a % 2 = 0 then b0 else !b0)
  else if a ≤ M + 2 then !b0 else (if M % 2 = 0 then !b0 else b0)

theorem dtT_path {b0 : Bool} {M a : Nat} (h : a ≤ M) :
    dtT b0 M a = if a % 2 = 0 then b0 else !b0 := by unfold dtT; rw [if_pos h]
theorem dtT_l0 {b0 : Bool} {M a : Nat} (h1 : M < a) (h2 : a ≤ M + 2) : dtT b0 M a = !b0 := by
  unfold dtT; rw [if_neg (by omega), if_pos h2]
theorem dtT_lM {b0 : Bool} {M a : Nat} (h1 : M + 2 < a) :
    dtT b0 M a = if M % 2 = 0 then !b0 else b0 := by
  unfold dtT; rw [if_neg (by omega), if_neg (by omega)]

/-- Dimensions: `δ` if both ends are `USp`, `2δ` otherwise. -/
def dtD (b0 : Bool) (M a : Nat) : Nat :=
  if b0 = false ∧ M % 2 = 0 then (if a ≤ M then 2 else 1) else (if a ≤ M then 4 else 2)

theorem dtD_even (b0 : Bool) (M v : Nat) (h : dtT b0 M v = false) : dtD b0 M v % 2 = 0 := by
  unfold dtD
  split
  · rename_i hc
    obtain ⟨hb, hM⟩ := hc
    subst hb
    by_cases hv : v ≤ M
    · rw [if_pos hv]
    · exfalso; unfold dtT at h; rw [if_neg hv] at h
      split at h <;> (try split at h) <;> simp_all
  · split <;> rfl

/-- **The witnesses of the `D̃` chains** (all `M ≥ 1`, all end types), on the canonical
numbering. -/
def ade_DtW : Prop :=
  ∀ b0 M, 1 ≤ M → Nonempty (Witness GI (patQ (dtilde M) (dtT b0 M) (dtD b0 M)))

/-- **`D̃_{M+4}`, `M ≥ 1`: a Higgs witness** for every `D4Uniform` realisation without a mixed
`SO(7)` node. -/
theorem ade_dtilde_witness (hW : ade_DtW) {s : Skeleton} {M : Nat} {fs : List Factor}
    {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hU : D4Uniform fs c)
    (hb : budgetOK s = true) (hf : ffB s = true) (hS : EffShape s (dtilde M)) (hM : 1 ≤ M)
    (hR : Realizes s fs c) (hB3 : ade_NoMixB3 s) : HasHiggsWitness fs c := by
  obtain ⟨D⟩ := realData_of hR
  obtain ⟨vs, hiso⟩ := hS
  obtain ⟨C, -⟩ := treeCtx_of hiso hf (tree_simple (Or.inr (Or.inl ⟨M, rfl⟩))).1
    (tree_simple (Or.inr (Or.inl ⟨M, rfl⟩))).2 (by
      intro e he
      rw [dt_m]
      simp only [dtilde, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (rfl | rfl | rfl | rfl) | h
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · unfold chainEdges at h
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        simp at hi; exact ⟨by omega, by omega⟩)
  generalize hb0 : roleSO (dtRho C 0) = b0
  -- types along the path and at the leaves
  have hpath : ∀ i ≤ M, roleSO (dtRho C i) = dtT b0 M i := by
    intro i hi
    induction i with
    | zero => rw [dtT_path (by omega)]; simp [hb0]
    | succ i ih =>
      have a := C.alt D hfs hff (dt_roles C D hfs hff hb hM hB3)
        (fun x hx => dt_no_so4 C D hfs hff hb hM hx) (dt_lt (M := M) (e := 4 + i) (by omega))
      rw [dt_pE_path M (by omega)] at a
      simp only at a
      rw [ih (by omega), dtT_path (by omega)] at a
      rw [dtT_path hi]
      revert a
      generalize roleSO (dtRho C (i + 1)) = x
      by_cases hp : i % 2 = 0
      · rw [if_pos hp, if_neg (by omega)]
        cases b0 <;> cases x <;> decide
      · rw [if_neg hp, if_pos (by omega)]
        cases b0 <;> cases x <;> decide
  have hleaf : ∀ j < 4, roleSO (dtRho C (M + 1 + j)) = dtT b0 M (M + 1 + j) := by
    intro j hj
    have a := C.alt D hfs hff (dt_roles C D hfs hff hb hM hB3)
      (fun x hx => dt_no_so4 C D hfs hff hb hM hx) (dt_lt (M := M) (e := j) (by omega))
    rw [dt_pE_leaf M hj] at a
    simp only at a
    by_cases hj2 : j < 2
    · have h0 : (if j < 2 then 0 else M) = 0 := if_pos hj2
      rw [h0] at a
      rw [a, hpath 0 (by omega), dtT_path (by omega), dtT_l0 (by omega) (by omega)]
      simp
    · have h0 : (if j < 2 then 0 else M) = M := if_neg hj2
      rw [h0] at a
      rw [a, hpath M (Nat.le_refl M), dtT_path (Nat.le_refl M), dtT_lM (by omega)]
      by_cases hM2 : M % 2 = 0
      · rw [if_pos hM2, if_pos hM2]
      · rw [if_neg hM2, if_neg hM2]; simp
  have htype : ∀ a < M + 5, roleSO (dtRho C a) = dtT b0 M a := by
    intro a ha
    by_cases hp : a ≤ M
    · exact hpath a hp
    · have := hleaf (a - M - 1) (by omega)
      rwa [show M + 1 + (a - M - 1) = a by omega] at this
  obtain ⟨W⟩ := hW b0 M hM
  refine C.witness D hfs hff hU (dtT b0 M) (dtD b0 M) (dtRho C) (dt_roles C D hfs hff hb hM hB3)
    (fun a ha => dt_no_so4 C D hfs hff hb hM ha) (fun a ha => ?_) (fun a ha => ?_)
    (dtD_even b0 M) W
  · obtain ⟨hfe, b', hb'⟩ := dt_fe C hM ha
    obtain ⟨-, s1, d2, d5, d4⟩ := dt_rho C D hfs hff hb hM hB3 hfe hb'
    refine ⟨s1, htype a ha, ?_⟩
    unfold dtD
    split
    · split <;> omega
    · by_cases hp : a ≤ M
      · rw [if_pos hp]
        cases hso : roleSO (dtRho C a)
        · exact d4 hso hp
        · have := d5 hso; omega
      · rw [if_neg hp]; exact d2
  · obtain ⟨hfe, b', hb'⟩ := dt_fe C hM ha
    refine ⟨dtFe M a, hfe, ?_⟩
    rcases hb' with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1.symm
    · exact Or.inr h1.symm

end N2.HU
