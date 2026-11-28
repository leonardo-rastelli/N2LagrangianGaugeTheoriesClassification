import N2Classification.Higgsless.Arms.Path
import N2Classification.Higgsless.Classify.Large

/-!
# Large labels on an `A` path (`arm_`)

**`arm_large`**: on a flavor-free member whose effective graph is a path `A_k`, every clean label
is `≤ 21`, or there is a placed `D̃` (a Higgs witness).

Proof.  In the label scale `z(σ) = dim σ − 2[σ of SO type]` the node equation at a vertex of label
`Y ≥ 22` (a `USp(2n)`, `n ≥ 11`, residual `≤ 1`, or an `SO(N)`, residual `0`, `cl_res_large`)
reads `z_left + z_right = 2Y − res`: along an edge `e` put `d e = z(right end) − z(left end)`;
then `d (a−1) − d a = res a` at an interior large vertex (`arm_conc`).  On a maximal interval of
large vertices the slope enters `≥ 1` (a neighbour of label `≤ 21` has `z ≤ 21`, `arm_z_le`) and
leaves `≤ −1` (at an end of the path the slope is `≥ 22`), so the interior residuals add up to
`≥ 2`: two interior large `USp` vertices `x < y` with a `½□`, joined by a regular stretch, i.e.
a placed `D̃_{y−x}` (`arm_pathDt`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- A role in the label scale: `dim − 2` for `SO`-type roles, `dim` for `USp`-type. -/
def arm_z (σ : Role) : Int := (roleDim σ : Int) - (if roleSO σ then 2 else 0)

theorem arm_z_le {K : Kind} {r : Rep} {σ : Role} (h : roleOf K r = some σ)
    (hadm : ∀ g, K = .fac g → g.Adm) (hl : aff_lab K ≤ 21) : arm_z σ ≤ 21 := by
  unfold arm_z
  rcases ade_roleOf_inv h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ |
    ⟨n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · decide
  · decide
  · by_cases h2 : n = 1
    · subst h2; decide
    · have : ade_SD (.suF (n + 1)) = none := by
        unfold ade_SD; split
        · rename_i h; simp at h; omega
        · rfl
      simp [roleDim, roleSO, this]
  · decide
  · simp only [aff_lab] at hl
    simp [roleSO, roleDim, ade_SD, cov_roleSD] <;> omega
  · decide
  · have := hadm _ rfl; simp [Factor.Adm] at this
    simp only [aff_lab] at hl
    simp [roleSO, roleDim, ade_SD, cov_roleSD] <;> omega
  · have := hadm _ rfl; simp [Factor.Adm] at this
    simp only [aff_lab] at hl
    simp [roleSO, roleDim, ade_SD, cov_roleSD] <;> omega
  · decide

/-- **Roles at a large label.** -/
theorem arm_large_role {K : Kind} {r : Rep} {σ : Role} (h : roleOf K r = some σ)
    (hs : (ade_SD σ).isSome) (hadm : ∀ g, K = .fac g → g.Adm) (hl : 22 ≤ aff_lab K) :
    arm_z σ = aff_lab K ∧
    ((∃ n, 11 ≤ n ∧ K = .fac (.C n) ∧ r = .F ∧ ell K r = 1 ∧ roleSO σ = false ∧
        budget K = 2 * aff_lab K + 4) ∨
     (∃ n, 11 ≤ n ∧ (K = .fac (.B n) ∨ K = .fac (.D n)) ∧ r = .V ∧ ell K r = 2 ∧
        roleSO σ = true ∧ budget K = 4 * aff_lab K)) := by
  rcases ade_roleOf_inv h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ |
    ⟨n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals ((try simp only [aff_lab] at hl) <;> (try omega))
  · by_cases h2 : n = 1
    · subst h2; omega
    · have : ade_SD (.suF (n + 1)) = none := by
        unfold ade_SD; split
        · rename_i h; simp at h; omega
        · rfl
      rw [this] at hs; simp at hs
  · refine ⟨?_, Or.inl ⟨n, by omega, rfl, rfl, rfl, rfl, ?_⟩⟩
    · simp [arm_z, roleSO, roleDim, ade_SD, cov_roleSD, aff_lab]
    · simp only [budget, aff_lab]; omega
  · refine ⟨?_, Or.inr ⟨n, by omega, Or.inl rfl, rfl, rfl, rfl, ?_⟩⟩
    · simp [arm_z, roleSO, roleDim, ade_SD, cov_roleSD, aff_lab] <;> omega
    · simp only [budget, aff_lab]; omega
  · refine ⟨?_, Or.inr ⟨n, by omega, Or.inr rfl, rfl, rfl, rfl, ?_⟩⟩
    · simp [arm_z, roleSO, roleDim, ade_SD, cov_roleSD, aff_lab] <;> omega
    · simp only [budget, aff_lab]; omega

/-- Telescoping. -/
theorem arm_tele (d : Nat → Int) (r : Nat → Nat) (lo : Nat) (hlo : 1 ≤ lo) : ∀ m,
    (∀ a, lo ≤ a → a < lo + m → d (a - 1) - d a = r a) →
    d (lo - 1) - d (lo + m - 1) = (((List.range m).map fun t => r (lo + t)).sum : Nat)
  | 0, _ => by simp
  | m + 1, h => by
    have ih := arm_tele d r lo hlo m (fun a h1 h2 => h a h1 (by omega))
    have h1 := h (lo + m) (by omega) (by omega)
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    push_cast
    rw [show lo + (m + 1) - 1 = lo + m by omega]
    rw [show lo + m - 1 = lo + m - 1 from rfl] at ih h1
    omega

theorem arm_one (f : Nat → Nat) (lo : Nat) : ∀ m,
    1 ≤ ((List.range m).map fun t => f (lo + t)).sum → ∃ t, t < m ∧ 0 < f (lo + t)
  | 0, h => by simp at h
  | m + 1, h => by
    rw [List.range_succ, List.map_append, List.sum_append] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
    by_cases h0 : 0 < f (lo + m)
    · exact ⟨m, by omega, h0⟩
    · obtain ⟨t, ht, hf⟩ := arm_one f lo m (by omega)
      exact ⟨t, by omega, hf⟩

/-- Two indices with value `1` in a `0/1` sequence of sum `≥ 2`. -/
theorem arm_two (f : Nat → Nat) (lo : Nat) : ∀ m, (∀ t < m, f (lo + t) ≤ 1) →
    2 ≤ ((List.range m).map fun t => f (lo + t)).sum →
    ∃ t1 t2, t1 < t2 ∧ t2 < m ∧ f (lo + t1) = 1 ∧ f (lo + t2) = 1
  | 0, _, h => by simp at h
  | m + 1, hb, h => by
    rw [List.range_succ, List.map_append, List.sum_append] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
    have hm := hb m (by omega)
    by_cases h2 : 2 ≤ ((List.range m).map fun t => f (lo + t)).sum
    · obtain ⟨t1, t2, a, b, c, d⟩ := arm_two f lo m (fun t ht => hb t (by omega)) h2
      exact ⟨t1, t2, a, by omega, c, d⟩
    · have hfm : f (lo + m) = 1 := by omega
      obtain ⟨t1, ht1, hf1⟩ := arm_one f lo m (by omega)
      exact ⟨t1, m, ht1, by omega, by have := hb t1 (by omega); omega, hfm⟩

/-- Extending a property to the left. -/
theorem arm_extL (P : Nat → Prop) : ∀ a0, P a0 →
    ∃ i, i ≤ a0 ∧ (∀ b, i ≤ b → b ≤ a0 → P b) ∧ (i = 0 ∨ ¬ P (i - 1))
  | 0, h => ⟨0, Nat.le_refl _, fun b h1 h2 => by rw [show b = 0 by omega]; exact h, Or.inl rfl⟩
  | a + 1, h => by
    by_cases ha : P a
    · obtain ⟨i, hi, hall, hend⟩ := arm_extL P a ha
      refine ⟨i, by omega, fun b h1 h2 => ?_, hend⟩
      by_cases hb : b = a + 1
      · rw [hb]; exact h
      · exact hall b h1 (by omega)
    · exact ⟨a + 1, Nat.le_refl _, fun b h1 h2 => by rw [show b = a + 1 by omega]; exact h,
        Or.inr (by simpa using ha)⟩

/-- Extending a property to the right, up to `k − 1`. -/
theorem arm_extR (P : Nat → Prop) (k : Nat) : ∀ m a0, a0 + m + 1 = k → P a0 →
    ∃ j, a0 ≤ j ∧ j < k ∧ (∀ b, a0 ≤ b → b ≤ j → P b) ∧ (j + 1 = k ∨ ¬ P (j + 1))
  | 0, a0, hk, h => ⟨a0, Nat.le_refl _, by omega,
      fun b h1 h2 => by rw [show b = a0 by omega]; exact h, Or.inl (by omega)⟩
  | m + 1, a0, hk, h => by
    by_cases ha : P (a0 + 1)
    · obtain ⟨j, hj1, hj2, hall, hend⟩ := arm_extR P k m (a0 + 1) (by omega) ha
      refine ⟨j, by omega, hj2, fun b h1 h2 => ?_, hend⟩
      by_cases hb : b = a0
      · rw [hb]; exact h
      · exact hall b (by omega) h2
    · exact ⟨a0, Nat.le_refl _, by omega, fun b h1 h2 => by rw [show b = a0 by omega]; exact h,
        Or.inr ha⟩

namespace TreeCtx
variable {s : Skeleton} {k : Nat} (C : TreeCtx s (path k))

/-- The label-scale value of the role of `a` on edge `e`. -/
def zz (e a : Nat) : Int := arm_z ((C.rl e a).getD (.uspF 1))

/-- The slope on edge `e`. -/
def dd (e : Nat) : Int := C.zz e (e + 1) - C.zz e e

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
include D hfs hff

theorem arm_adm {a : Nat} (ha : a < k) : ∀ g, C.K a = .fac g → g.Adm :=
  fun g hg => ade_kind_adm D hfs (C.vx_lt (by rw [arm_path_m]; exact ha)) hg

/-- **An edge at a large vertex.** -/
theorem arm_edge_large {e a b : Nat} (he : e < k - 1) (h : C.Ends e a b)
    (hY : 22 ≤ aff_lab (C.K a)) :
    C.K b ≠ .so4 ∧ C.zz e a = aff_lab (C.K a) ∧ (∃ σ, C.rl e b = some σ) ∧
    C.rl e a = roleOf (C.K a) (if aff_sp (C.K a) then .F else .V) ∧
    ((aff_sp (C.K a) = true ∧ (C.Cn e a : Int) = C.zz e b + 2 ∧
        budget (C.K a) = 2 * aff_lab (C.K a) + 4 ∧ leafRole (C.K a) = C.rl e a ∧
        ∀ r, r ≤ 1 → clLeafOK (C.K a) r = true ∨ r = 0) ∨
     (aff_sp (C.K a) = false ∧ (C.Cn e a : Int) = 2 * C.zz e b ∧
        budget (C.K a) = 4 * aff_lab (C.K a))) := by
  have he' : e < (path k).edges.length := by rw [arm_path_len]; exact he
  have hl := Ends.lt C he' h
  obtain ⟨-, F2, F3⟩ := C.view D hfs hff he' h
  have ha4 : C.K a ≠ .so4 := fun h4 => by rw [h4] at hY; simp [aff_lab] at hY
  have hb4 : C.K b ≠ .so4 := by
    intro h4
    obtain ⟨hk, -, -⟩ := F2 ha4 h4
    rw [hk] at hY; simp [aff_lab] at hY
  obtain ⟨ρ, σ, r1, r2, s1, s2, so, ct, -⟩ := F3 ha4 hb4
  obtain ⟨z1, hk⟩ := arm_large_role r1 s1 (C.arm_adm D hfs hff (a := a) (by
    rw [arm_path_m] at hl; exact hl.1)) hY
  have hzz : C.zz e a = aff_lab (C.K a) := by unfold zz rl; rw [r1]; exact z1
  have hzb : C.zz e b = arm_z σ := by unfold zz rl; rw [r2]; rfl
  refine ⟨hb4, hzz, ⟨σ, r2⟩, ?_, ?_⟩
  · rcases hk with ⟨n, hn, hK, hr, -⟩ | ⟨n, hn, hK, hr, -⟩
    · unfold rl; rw [hr, hK]; rfl
    · unfold rl; rw [hr]; rcases hK with hK | hK <;> rw [hK] <;> rfl
  rcases hk with ⟨n, hn, hK, hr, hell, hso, hbud⟩ | ⟨n, hn, hK, hr, hell, hso, hbud⟩
  · refine Or.inl ⟨by rw [hK]; rfl, ?_, hbud, ?_, ?_⟩
    · have : roleSO σ = true := by rw [so, hso]; rfl
      rw [ct, hell, Nat.one_mul, hzb]
      unfold arm_z; rw [this]; simp
    · unfold rl; rw [hK, hr]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      rfl
    · intro r hr
      rcases (show r = 0 ∨ r = 1 by omega) with h0 | h1
      · exact Or.inr h0
      · left; subst h1; rw [hK]; simp [clLeafOK, hn]
  · refine Or.inr ⟨by rcases hK with hK | hK <;> rw [hK] <;> rfl, ?_, hbud⟩
    rw [ct, hell, hzb]
    have : roleSO σ = false := by rw [so, hso]; rfl
    unfold arm_z; rw [this]; simp

/-- Residuals at a large vertex. -/
theorem arm_res_large (hb : budgetOK s = true) (hR : Realizes s fs c) {e a b : Nat}
    (he : e < k - 1) (h : C.Ends e a b) (hY : 22 ≤ aff_lab (C.K a)) :
    (aff_sp (C.K a) = true → C.res a ≤ 1) ∧ (aff_sp (C.K a) = false → C.res a = 0) := by
  have he' : e < (path k).edges.length := by rw [arm_path_len]; exact he
  have hl := Ends.lt C he' h
  have hval := (C.aff_edge_lab D hfs hff he' h).1
  have hres := cl_res_large hfs hR hff hb (C.vx_lt hl.1)
  rcases cl_large_kind hval hY with ⟨n, hn, hk⟩ | ⟨n, hn, hk⟩
  · exact ⟨fun _ => hres.1 n hn hk, fun h' => by rw [hk] at h'; simp [aff_sp] at h'⟩
  · refine ⟨fun h' => by rcases hk with hk | hk <;> rw [hk] at h' <;> simp [aff_sp] at h', fun _ => ?_⟩
    exact hres.2 n hn hk

variable (hb : budgetOK s = true) (hR : Realizes s fs c)
  (hsurj : ∀ j < s.edges.length, ∃ e < (path k).edges.length, C.ks e = j)
include hb hR hsurj

/-- **Concavity** at an interior large vertex. -/
theorem arm_conc {a : Nat} (h0 : 0 < a) (h1 : a + 1 < k) (hY : 22 ≤ aff_lab (C.K a)) :
    C.dd (a - 1) - C.dd a = (C.res a : Int) := by
  have eq := C.arm_nodeEq hb hsurj (a := a) (by omega)
  unfold cL cR at eq
  rw [if_pos h0, if_pos h1] at eq
  have E1 : C.Ends (a - 1) a (a - 1) := by
    have := C.arm_ends' (e := a - 1) (by omega); rwa [show a - 1 + 1 = a by omega] at this
  have E2 : C.Ends a a (a + 1) := C.arm_ends (by omega)
  obtain ⟨-, z1, -, -, b1⟩ := C.arm_edge_large D hfs hff (e := a - 1) (by omega) E1 hY
  obtain ⟨-, z2, -, -, b2⟩ := C.arm_edge_large D hfs hff (e := a) (by omega) E2 hY
  obtain ⟨r1, r2⟩ := C.arm_res_large D hfs hff hb hR (e := a) (by omega) E2 hY
  unfold dd
  rw [show a - 1 + 1 = a by omega, z1, z2]
  rcases b1 with ⟨s1, c1, bu, -⟩ | ⟨s1, c1, bu⟩ <;> rcases b2 with ⟨s2, c2, -, -⟩ | ⟨s2, c2, -⟩
  · rw [bu] at eq; omega
  · rw [s1] at s2; simp at s2
  · rw [s1] at s2; simp at s2
  · rw [bu] at eq; have := r2 s1; omega

theorem arm_end0 (hk : 2 ≤ k) (hY : 22 ≤ aff_lab (C.K 0)) : 22 ≤ C.dd 0 := by
  have eq := C.arm_nodeEq hb hsurj (a := 0) (by omega)
  unfold cL cR at eq
  rw [if_neg (by omega), if_pos (by omega)] at eq
  have E2 : C.Ends 0 0 1 := C.arm_ends (by omega)
  obtain ⟨-, z2, -, -, b2⟩ := C.arm_edge_large D hfs hff (e := 0) (by omega) E2 hY
  obtain ⟨r1, r2⟩ := C.arm_res_large D hfs hff hb hR (e := 0) (by omega) E2 hY
  unfold dd; simp only [Nat.zero_add]; rw [z2]
  rcases b2 with ⟨s2, c2, bu, -⟩ | ⟨s2, c2, bu⟩
  · rw [bu] at eq; have := r1 s2; omega
  · rw [bu] at eq; have := r2 s2; omega

theorem arm_endK (hk : 2 ≤ k) (hY : 22 ≤ aff_lab (C.K (k - 1))) : C.dd (k - 2) ≤ -22 := by
  have eq := C.arm_nodeEq hb hsurj (a := k - 1) (by omega)
  unfold cL cR at eq
  rw [if_pos (by omega), if_neg (by omega), show k - 1 - 1 = k - 2 by omega] at eq
  have E1 : C.Ends (k - 2) (k - 1) (k - 2) := by
    have := C.arm_ends' (e := k - 2) (by omega); rwa [show k - 2 + 1 = k - 1 by omega] at this
  obtain ⟨-, z1, -, -, b1⟩ := C.arm_edge_large D hfs hff (e := k - 2) (by omega) E1 hY
  obtain ⟨r1, r2⟩ := C.arm_res_large D hfs hff hb hR (e := k - 2) (by omega) E1 hY
  unfold dd; rw [show k - 2 + 1 = k - 1 by omega, z1]
  rcases b1 with ⟨s1, c1, bu, -⟩ | ⟨s1, c1, bu⟩
  · rw [bu] at eq; have := r1 s1; omega
  · rw [bu] at eq; have := r2 s1; omega

omit hb hR hsurj in
theorem arm_bdyL {a : Nat} (h0 : 0 < a) (ha : a < k) (hY : 22 ≤ aff_lab (C.K a))
    (hs : aff_lab (C.K (a - 1)) ≤ 21) : 1 ≤ C.dd (a - 1) := by
  have E1 : C.Ends (a - 1) a (a - 1) := by
    have := C.arm_ends' (e := a - 1) (by omega); rwa [show a - 1 + 1 = a by omega] at this
  obtain ⟨-, z1, ⟨σ, hσ⟩, -⟩ := C.arm_edge_large D hfs hff (e := a - 1) (by omega) E1 hY
  have hz := arm_z_le hσ (C.arm_adm D hfs hff (a := a - 1) (by omega)) hs
  unfold dd; rw [show a - 1 + 1 = a by omega, z1]
  unfold zz; rw [hσ]; simp only [Option.getD_some]; omega

omit hb hR hsurj in
theorem arm_bdyR {a : Nat} (ha : a + 1 < k) (hY : 22 ≤ aff_lab (C.K a))
    (hs : aff_lab (C.K (a + 1)) ≤ 21) : C.dd a ≤ -1 := by
  obtain ⟨-, z2, ⟨σ, hσ⟩, -⟩ := C.arm_edge_large D hfs hff (e := a) (by omega) (C.arm_ends (by omega)) hY
  have hz := arm_z_le hσ (C.arm_adm D hfs hff (a := a + 1) (by omega)) hs
  unfold dd; rw [z2]
  unfold zz; rw [hσ]; simp only [Option.getD_some]; omega

/-- **Large labels on a path give a placed `D̃`.** -/
theorem arm_large (hD : D.ResEq) (hk : 2 ≤ k) :
    (∀ a < k, aff_lab (C.K a) ≤ 21) ∨ HasHiggsWitness fs c := by
  classical
  by_cases hall : ∀ a < k, aff_lab (C.K a) ≤ 21
  · exact Or.inl hall
  right
  obtain ⟨a0, ha0, hl0⟩ : ∃ a0, a0 < k ∧ 22 ≤ aff_lab (C.K a0) :=
    Classical.byContradiction fun hc => hall fun a ha =>
      Nat.le_of_not_lt fun h => hc ⟨a, ha, by omega⟩
  -- the maximal interval `[i0, j0]` of large vertices around `a0`
  obtain ⟨i0, hi0a, hli, hleft0⟩ := arm_extL (fun b => 22 ≤ aff_lab (C.K b)) a0 hl0
  obtain ⟨j0, hj0a, hj0k, hlj, hright0⟩ :=
    arm_extR (fun b => 22 ≤ aff_lab (C.K b)) k (k - 1 - a0) a0 (by omega) hl0
  have hlarge : ∀ b, i0 ≤ b → b ≤ j0 → 22 ≤ aff_lab (C.K b) := by
    intro b h1 h2
    by_cases hb' : b ≤ a0
    · exact hli b h1 hb'
    · exact hlj b (by omega) h2
  have hleft : i0 = 0 ∨ (0 < i0 ∧ aff_lab (C.K (i0 - 1)) ≤ 21) := by
    rcases hleft0 with h | h
    · exact Or.inl h
    · rcases Nat.eq_zero_or_pos i0 with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', by have := Nat.lt_of_not_le h; omega⟩
  have hright : j0 + 1 = k ∨ (j0 + 1 < k ∧ aff_lab (C.K (j0 + 1)) ≤ 21) := by
    rcases hright0 with h | h
    · exact Or.inl h
    · by_cases h' : j0 + 1 < k
      · exact Or.inr ⟨h', by have := Nat.lt_of_not_le h; omega⟩
      · exact Or.inl (by omega)
  generalize hu : j0 - a0 = u0
  have hju : j0 = a0 + u0 := by omega
  subst hju
  -- the interior range `[lo, hi]`
  obtain ⟨lo, hlo, hdL⟩ : ∃ lo, ((lo = i0 ∧ 1 ≤ i0) ∨ (i0 = 0 ∧ lo = 1)) ∧
      1 ≤ C.dd (lo - 1) := by
    rcases hleft with h | ⟨h0, h⟩
    · refine ⟨1, Or.inr ⟨h, rfl⟩, ?_⟩
      have := C.arm_end0 D hfs hff hb hR hsurj hk (hlarge 0 (by omega) (by omega))
      show 1 ≤ C.dd 0; omega
    · exact ⟨i0, Or.inl ⟨rfl, h0⟩, C.arm_bdyL D hfs hff h0 (by omega)
        (hlarge i0 (Nat.le_refl _) (by omega)) h⟩
  obtain ⟨hi, hhi, hdR⟩ : ∃ hi, (hi = a0 + u0 ∧ a0 + u0 + 1 < k ∨
      (a0 + u0 + 1 = k ∧ hi = k - 2)) ∧ C.dd hi ≤ -1 := by
    rcases hright with h | ⟨h1, h2⟩
    · refine ⟨k - 2, Or.inr ⟨h, rfl⟩, ?_⟩
      have := C.arm_endK D hfs hff hb hR hsurj hk (hlarge (k - 1) (by omega) (by omega)); omega
    · exact ⟨a0 + u0, Or.inl ⟨rfl, h1⟩, C.arm_bdyR D hfs hff h1 (hlarge _ (by omega) (Nat.le_refl _)) h2⟩
  have hlohi : lo ≤ hi + 1 := by
    rcases hlo with ⟨h, _⟩ | ⟨_, h⟩ <;> rcases hhi with ⟨h', _⟩ | ⟨_, h'⟩ <;> omega
  have hint : ∀ a, lo ≤ a → a ≤ hi → 0 < a ∧ a + 1 < k ∧ 22 ≤ aff_lab (C.K a) := by
    intro a h1 h2
    refine ⟨by rcases hlo with ⟨h, h'⟩ | ⟨_, h⟩ <;> omega,
      by rcases hhi with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega,
      hlarge a (by rcases hlo with ⟨h, _⟩ | ⟨_, h⟩ <;> omega)
        (by rcases hhi with ⟨h, _⟩ | ⟨_, h⟩ <;> omega)⟩
  -- telescoping
  have htel := arm_tele C.dd C.res lo (by rcases hlo with ⟨h, h'⟩ | ⟨_, h⟩ <;> omega) (hi + 1 - lo)
    (fun a h1 h2 => by
      obtain ⟨p1, p2, p3⟩ := hint a h1 (by omega)
      exact C.arm_conc D hfs hff hb hR hsurj p1 p2 p3)
  rw [show lo + (hi + 1 - lo) - 1 = hi by omega] at htel
  have hres1 : ∀ t < hi + 1 - lo, C.res (lo + t) ≤ 1 := by
    intro t ht
    obtain ⟨p1, p2, p3⟩ := hint (lo + t) (by omega) (by omega)
    obtain ⟨r1, r2⟩ := C.arm_res_large D hfs hff hb hR (e := lo + t) (by omega)
      (C.arm_ends (by omega)) p3
    cases hsp : aff_sp (C.K (lo + t))
    · have := r2 hsp; omega
    · exact r1 hsp
  obtain ⟨t1, t2, ht12, ht2, hx1, hy1⟩ := arm_two C.res lo (hi + 1 - lo) hres1 (by omega)
  -- the two leaf vertices
  have hX := hint (lo + t1) (by omega) (by omega)
  have hYy := hint (lo + t2) (by omega) (by omega)
  generalize hxx : lo + t1 = x at hX hx1
  generalize hyy : lo + t2 = y at hYy hy1
  have hxy : x < y := by omega
  have hall : ∀ a, x ≤ a → a ≤ y → 22 ≤ aff_lab (C.K a) := fun a h1 h2 =>
    hlarge a (by rcases hlo with ⟨h, _⟩ | ⟨_, h⟩ <;> omega)
      (by rcases hhi with ⟨h, _⟩ | ⟨_, h⟩ <;> omega)
  have Ex : C.Ends (x - 1) x (x - 1) := by
    have := C.arm_ends' (e := x - 1) (by omega); rwa [show x - 1 + 1 = x by omega] at this
  have Ey : C.Ends y y (y + 1) := C.arm_ends (by omega)
  obtain ⟨nx, -, -, -, bx⟩ := C.arm_edge_large D hfs hff (e := x) (by omega) (C.arm_ends (by omega)) hX.2.2
  obtain ⟨ny, -, -, -, by'⟩ := C.arm_edge_large D hfs hff (e := y - 1) (by omega) (by
    have := C.arm_ends' (e := y - 1) (by omega); rwa [show y - 1 + 1 = y by omega] at this) hYy.2.2
  have rx := C.arm_res_large D hfs hff hb hR (e := x) (by omega) (C.arm_ends (by omega)) hX.2.2
  have ry := C.arm_res_large D hfs hff hb hR (e := y) (by omega) Ey hYy.2.2
  obtain ⟨-, -, hlx, hokx⟩ : aff_sp (C.K x) = true ∧ True ∧ leafRole (C.K x) = C.rl x x ∧
      clLeafOK (C.K x) (C.res x) = true := by
    rcases bx with ⟨s1, -, -, l1, o1⟩ | ⟨s1, -, -⟩
    · refine ⟨s1, trivial, l1, ?_⟩
      rcases o1 (C.res x) (by omega) with h | h
      · exact h
      · omega
    · have := rx.2 s1; omega
  obtain ⟨-, hly, hoky⟩ : aff_sp (C.K y) = true ∧ leafRole (C.K y) = C.rl (y - 1) y ∧
      clLeafOK (C.K y) (C.res y) = true := by
    rcases by' with ⟨s1, -, -, l1, o1⟩ | ⟨s1, -, -⟩
    · refine ⟨s1, l1, ?_⟩
      rcases o1 (C.res y) (by omega) with h | h
      · exact h
      · omega
    · have := ry.2 s1; omega
  have hs4 : ∀ a, x ≤ a + 1 → a ≤ y + 1 → C.K a ≠ .so4 := by
    intro a h1 h2
    by_cases ha1 : a + 1 = x
    · rw [show a = x - 1 by omega]
      exact (C.arm_edge_large D hfs hff (e := x - 1) (by omega) Ex hX.2.2).1
    · by_cases ha2 : a = y + 1
      · subst ha2; exact (C.arm_edge_large D hfs hff (e := y) (by omega) Ey hYy.2.2).1
      · intro h4; have := hall a (by omega) (by omega); rw [h4] at this; simp [aff_lab] at this
  have hsingle : ∀ a, x ≤ a → a ≤ y → C.rl (a - 1) a = C.rl a a := by
    intro a h1 h2
    have E1 : C.Ends (a - 1) a (a - 1) := by
      have := C.arm_ends' (e := a - 1) (by omega); rwa [show a - 1 + 1 = a by omega] at this
    have hya := hall a h1 h2
    rw [(C.arm_edge_large D hfs hff (e := a - 1) (by omega) E1 hya).2.2.2.1,
      (C.arm_edge_large D hfs hff (e := a) (by omega) (C.arm_ends (by omega)) hya).2.2.2.1]
  refine (C.arm_pathDt D hfs hff (by omega) hxy (by omega) hs4 hsingle hlx hly hokx hoky).witness'
    D hfs hff hD (fun v hv => ?_)
  show C.K (armDtP x y v) ≠ _
  rw [armDtP_path hv]
  intro h4; have := hall (x + v) (by omega) (by omega); rw [h4] at this; simp [aff_lab] at this

end TreeCtx

end N2.HU
