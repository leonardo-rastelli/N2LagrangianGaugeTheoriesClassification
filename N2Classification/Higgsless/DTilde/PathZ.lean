import N2Classification.Higgsless.DTilde.PathEmbed
import N2Classification.Higgsless.Affine.Bridge

/-!
# Clean labels along a `D̃` chain: exact concavity (`dpa_`)

`C : TreeCtx s (dtilde M)`, `M ≥ 1`, a flavor-free realisation.  The **clean label** of a
pattern vertex `a` is `dpaZ C a = budget/4` at an `SO`-type vertex and the role dimension `2n` at
a `USp`-type vertex (type of the role at the first edge, `dtRho`).  Then, on every pattern edge
`a – b` (`dpa_edge`):

* the types alternate;
* at an `SO`-type end `a` the cost is exactly `2 Z_b`;
* at a `USp`-type end `a` the cost is `≥ Z_b + 2`, and `≥ Z_b + 3` if `b` is an `SO(7)` acting
  through `8_s`;

and the budget is `4 Z_a` (`SO`) or `2 Z_a + 4` (`USp`) (`dpa_bud`).  Hence the labels are
**concave along the path**, with end conditions `Z_1 + 4 ≤ 2 Z_0` and `Z_{M-1} + 4 ≤ 2 Z_M`.
`dpa_onto`: every skeleton edge is a pattern edge (so the loads are the pattern sums).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-! ## The role table -/

theorem dpa_tab {k : Kind} {r : Rep} {ρ : Role} (h : roleOf k r = some ρ)
    (hs : (ade_SD ρ).isSome) (hadm : ∀ g, k = .fac g → g.Adm) (hna : ¬ (k = .fac (.A 1) ∧ r = .adj)) :
    (roleSO ρ = true → ell k r = 2 ∧ budget k = 4 * (budget k / 4) ∧ budget k / 4 + 2 ≤ roleDim ρ ∧
      3 ≤ budget k / 4 ∧ (k = .fac (.B 3) → r = .S → budget k / 4 + 3 ≤ roleDim ρ)) ∧
    (roleSO ρ = false → r = .F ∧ ell k r = 1 ∧ budget k = 2 * roleDim ρ + 4 ∧ 2 ≤ roleDim ρ ∧
      roleDim ρ % 2 = 0 ∧ (roleDim ρ = 2 → k = .fac (.A 1)) ∧
      (∀ ρ', ∀ r', roleOf k r' = some ρ' → (ade_SD ρ').isSome → roleSO ρ' = false → ρ' = ρ)) := by
  rcases ade_roleOf_inv h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ |
    ⟨n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact absurd ⟨rfl, rfl⟩ hna
  · refine ⟨fun _ => ?_, fun h => by simp [roleSO, ade_SD, cov_roleSD] at h⟩
    simp [ell, budget, roleDim, ade_SD, cov_roleSD]
  · by_cases h2 : n = 1
    · subst h2
      refine ⟨fun h => by simp [roleSO, ade_SD] at h, fun _ => ?_⟩
      refine ⟨rfl, rfl, by simp [budget, roleDim, ade_SD], by simp [roleDim, ade_SD],
        by simp [roleDim, ade_SD], fun _ => rfl, fun ρ' r' h' hs' hso' => ?_⟩
      rcases ade_A1_roles h' with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · rfl
      · simp [roleSO, ade_SD, cov_roleSD] at hso'
    · have : ade_SD (.suF (n + 1)) = none := by
        unfold ade_SD; split
        · rename_i h; simp at h; omega
        · rfl
      rw [this] at hs; simp at hs
  · refine ⟨fun _ => ?_, fun h => by simp [roleSO, ade_SD, cov_roleSD] at h⟩
    simp [ell, budget, roleDim, ade_SD, cov_roleSD]
  · have := hadm _ rfl; simp [Factor.Adm] at this
    refine ⟨fun h => by simp [roleSO, ade_SD, cov_roleSD] at h, fun _ => ?_⟩
    refine ⟨rfl, rfl, by simp [budget, roleDim, ade_SD, cov_roleSD]; omega,
      by simp [roleDim, ade_SD, cov_roleSD]; omega, by simp [roleDim, ade_SD, cov_roleSD],
      fun h => by simp [roleDim, ade_SD, cov_roleSD] at h; omega, fun ρ' r' h' hs' hso' => ?_⟩
    rcases ade_roleOf_inv h' with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨_, h1, -⟩ | ⟨h1, -, rfl⟩ | ⟨_, h1, -, rfl⟩ |
      ⟨h1, -⟩ | ⟨_, h1, -⟩ | ⟨_, h1, -⟩ | ⟨h1, -⟩ <;> simp_all [roleSO, ade_SD, cov_roleSD]
  · refine ⟨fun _ => ?_, fun h => by simp [roleSO, ade_SD, cov_roleSD] at h⟩
    simp [ell, budget, roleDim, ade_SD, cov_roleSD]
  · have := hadm _ rfl; simp [Factor.Adm] at this
    refine ⟨fun _ => ?_, fun h => by simp [roleSO, ade_SD, cov_roleSD] at h⟩
    refine ⟨rfl, ?_, ?_, ?_, fun _ hr => absurd hr (by decide)⟩ <;>
      simp [budget, roleDim, ade_SD, cov_roleSD] <;> omega
  · have := hadm _ rfl; simp [Factor.Adm] at this
    refine ⟨fun _ => ?_, fun h => by simp [roleSO, ade_SD, cov_roleSD] at h⟩
    refine ⟨rfl, ?_, ?_, ?_, fun h _ => ?_⟩ <;> simp [budget, roleDim, ade_SD, cov_roleSD] <;> try omega
    simp at h
  · refine ⟨fun _ => ?_, fun h => by simp [roleSO, ade_SD, cov_roleSD] at h⟩
    simp [ell, budget, roleDim, ade_SD, cov_roleSD]


/-! ## Pure concavity facts -/

theorem dpa_desc (Z : Nat → Nat) (M p : Nat)
    (hint : ∀ a, 0 < a → a < M → Z (a - 1) + Z (a + 1) ≤ 2 * Z a) (hp : p < M)
    (h : Z (p + 1) + 1 ≤ Z p) : ∀ j, p ≤ j → j < M → Z (j + 1) + 1 ≤ Z j ∧ Z j + (j - p) ≤ Z p := by
  intro j hj hjM
  induction j with
  | zero =>
    have : p = 0 := by omega
    subst this; exact ⟨h, by omega⟩
  | succ j ih =>
    by_cases hpj : p = j + 1
    · subst hpj; exact ⟨h, by omega⟩
    · obtain ⟨h1, h2⟩ := ih (by omega) (by omega)
      have := hint (j + 1) (by omega) hjM
      simp only [Nat.add_sub_cancel] at this
      refine ⟨by omega, by omega⟩

theorem dpa_asc (Z : Nat → Nat) (M p : Nat)
    (hint : ∀ a, 0 < a → a < M → Z (a - 1) + Z (a + 1) ≤ 2 * Z a) (hp : p < M)
    (h : Z p + 1 ≤ Z (p + 1)) : ∀ i, i ≤ p → Z (p - i) + 1 ≤ Z (p - i + 1) ∧ Z (p - i) + i ≤ Z p := by
  intro i hi
  induction i with
  | zero => exact ⟨h, by simp⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have := hint (p - i) (by omega) (by omega)
    rw [show p - i - 1 = p - (i + 1) by omega] at this
    rw [show p - (i + 1) + 1 = p - i by omega]
    refine ⟨by omega, by omega⟩

/-- Reflection of the path. -/
theorem dpa_int_refl {Z : Nat → Nat} {M : Nat}
    (hint : ∀ a, 0 < a → a < M → Z (a - 1) + Z (a + 1) ≤ 2 * Z a) :
    ∀ a, 0 < a → a < M → Z (M - (a - 1)) + Z (M - (a + 1)) ≤ 2 * Z (M - a) := by
  intro a h0 hM
  have := hint (M - a) (by omega) (by omega)
  rw [show M - a - 1 = M - (a + 1) by omega, show M - a + 1 = M - (a - 1) by omega] at this
  omega

/-- **No interior mixed `SO(7)`**, in labels: a vertex of label `5` between a label `≤ 4` (before)
and a label `≥ 6` (after) is impossible on a concave path with the end condition at `0`. -/
theorem dpa_noInt (Z : Nat → Nat) (M x : Nat)
    (hint : ∀ a, 0 < a → a < M → Z (a - 1) + Z (a + 1) ≤ 2 * Z a) (h0 : Z 1 + 4 ≤ 2 * Z 0)
    (hx0 : 0 < x) (hxM : x < M) (hx : Z x = 5) (hw : Z (x - 1) ≤ 4) : False := by
  have := dpa_asc Z M (x - 1) hint (by omega) (by rw [show x - 1 + 1 = x by omega]; omega)
    (x - 1) (Nat.le_refl _)
  rw [Nat.sub_self, Nat.zero_add] at this
  omega

/-- **Beyond the plateau start**: labels `6, 6` at `1, 2` force `6` at `3` (if `3 ≤ M`), given the
end condition at `M` and parity of the label at `3` when `M = 3`. -/
theorem dpa_two (Z : Nat → Nat) (M : Nat)
    (hint : ∀ a, 0 < a → a < M → Z (a - 1) + Z (a + 1) ≤ 2 * Z a) (hM : Z (M - 1) + 4 ≤ 2 * Z M)
    (h3 : 3 ≤ M) (h1 : Z 1 = 6) (h2 : Z 2 ≤ 6) (hpar : M = 3 → Z 3 ≤ 5 → Z 3 ≤ 4) :
    Z 2 = 6 ∧ Z 3 = 6 := by
  have z2 : Z 2 = 6 := by
    refine Classical.byContradiction fun hne => ?_
    have := dpa_desc Z M 1 hint (by omega) (by show Z 2 + 1 ≤ Z 1; omega) (M - 1) (by omega) (by omega)
    rw [show M - 1 + 1 = M by omega] at this
    omega
  refine ⟨z2, ?_⟩
  have hc : Z 1 + Z 3 ≤ 2 * Z 2 := hint 2 (by omega) (by omega)
  refine Classical.byContradiction fun hne => ?_
  by_cases hM3 : M = 3
  · subst hM3
    have := hpar rfl (by omega)
    change Z 2 + 4 ≤ 2 * Z 3 at hM; omega
  · have := dpa_desc Z M 2 hint (by omega) (by show Z 3 + 1 ≤ Z 2; omega) (M - 1) (by omega) (by omega)
    rw [show M - 1 + 1 = M by omega] at this
    omega

/-! ## Clean labels on a realised `D̃` skeleton -/

/-- The clean label of a pattern vertex. -/
noncomputable def dpaZ {s : Skeleton} {M : Nat} (C : TreeCtx s (dtilde M)) (a : Nat) : Nat :=
  if roleSO (dtRho C a) then budget (C.K a) / 4 else roleDim (dtRho C a)

section DpaZ
open TreeCtx
variable {s : Skeleton} {M : Nat} (C : TreeCtx s (dtilde M))
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true) (hM : 1 ≤ M)
include D hfs hff hb hM

omit hff hb hM in
theorem dpa_adm {a : Nat} (ha : a < M + 5) : ∀ g, C.K a = .fac g → g.Adm :=
  fun g hg => ade_kind_adm D hfs (C.vx_lt (by rw [dt_m]; exact ha)) hg

/-- The role at an edge has the type of the vertex role (and equals it if `USp`). -/
theorem dpa_rso {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b) :
    ∃ ρ, roleOf (C.K a) (C.Rp e a) = some ρ ∧ (ade_SD ρ).isSome ∧
      roleSO ρ = roleSO (dtRho C a) ∧ (roleSO ρ = false → ρ = dtRho C a) := by
  have hl := Ends.lt C he h
  rw [dt_m] at hl
  obtain ⟨ρ, r, s1, -⟩ := dt_role C D hfs hff hb hM he h
  obtain ⟨hfe, b', hb'⟩ := dt_fe C hM hl.1
  obtain ⟨ρ0, r0, s0, -⟩ := dt_role C D hfs hff hb hM hfe hb'
  have h0 : dtRho C a = ρ0 := by unfold dtRho; rw [r0]; rfl
  rw [h0]
  refine ⟨ρ, r, s1, ?_⟩
  by_cases hB : C.K a = .fac (.B 3)
  · rw [hB] at r r0
    have t1 : roleSO ρ = true := by
      rcases ade_B3_roles r with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [roleSO, ade_SD, cov_roleSD]
    have t2 : roleSO ρ0 = true := by
      rcases ade_B3_roles r0 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [roleSO, ade_SD, cov_roleSD]
    exact ⟨by rw [t1, t2], fun h => by rw [t1] at h; cases h⟩
  have : ρ = ρ0 := by
    by_cases hA : C.K a = .fac (.A 1)
    · have f1 : C.Rp e a = .F := by
        have := r; rw [hA] at this
        rcases ade_A1_roles this with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact h1
        · exact absurd h1 (dt_no_adj C D hfs hff hb hM he h hA)
      have f2 : C.Rp (dtFe M a) a = .F := by
        have := r0; rw [hA] at this
        rcases ade_A1_roles this with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact h1
        · exact absurd h1 (dt_no_adj C D hfs hff hb hM hfe hb' hA)
      rw [f1] at r; rw [f2] at r0; rw [r] at r0; exact Option.some.inj r0
    by_cases hC : C.K a = .fac (.C 2)
    · rw [dt_C2_single C D hfs hff hb hM he h hfe hb' hC] at r
      rw [r] at r0; exact Option.some.inj r0
    · rw [ade_role_det r s1 hA hC hB, ade_role_det r0 s0 hA hC hB]
  subst this
  exact ⟨rfl, fun _ => rfl⟩

/-- **The edge lemma.** -/
theorem dpa_edge {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b) :
    roleSO (dtRho C b) = !roleSO (dtRho C a) ∧
    (roleSO (dtRho C a) = true → C.Cn e a = 2 * dpaZ C b) ∧
    (roleSO (dtRho C a) = false → dpaZ C b + 2 ≤ C.Cn e a ∧
      (C.K b = .fac (.B 3) → C.Rp e b = .S → dpaZ C b + 3 ≤ C.Cn e a)) := by
  have hl := Ends.lt C he h
  rw [dt_m] at hl
  have hba : C.Ends e b a := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  obtain ⟨-, -, F3⟩ := C.view D hfs hff he h
  obtain ⟨ρ, σ, r1, r2, s1, s2, so, ct, -⟩ :=
    F3 (dt_no_so4 C D hfs hff hb hM hl.1) (dt_no_so4 C D hfs hff hb hM hl.2)
  obtain ⟨ρa, ra, -, ta, ua⟩ := dpa_rso C D hfs hff hb hM he h
  obtain ⟨ρb, rb, -, tb, ub⟩ := dpa_rso C D hfs hff hb hM he hba
  rw [r1] at ra; obtain rfl := Option.some.inj ra
  rw [r2] at rb; obtain rfl := Option.some.inj rb
  have hna : ¬ (C.K a = .fac (.A 1) ∧ C.Rp e a = .adj) :=
    fun ⟨hA, hr⟩ => dt_no_adj C D hfs hff hb hM he h hA hr
  have hnb : ¬ (C.K b = .fac (.A 1) ∧ C.Rp e b = .adj) :=
    fun ⟨hA, hr⟩ => dt_no_adj C D hfs hff hb hM he hba hA hr
  have Ta := dpa_tab r1 s1 (dpa_adm C D hfs hl.1) hna
  have Tb := dpa_tab r2 s2 (dpa_adm C D hfs hl.2) hnb
  refine ⟨by rw [← tb, ← ta, so], fun hso => ?_, fun hso => ?_⟩
  · rw [← ta] at hso
    have hσ : roleSO σ = false := by rw [so, hso]; rfl
    rw [ct, (Ta.1 hso).1]
    unfold dpaZ
    rw [← tb, hσ, ub hσ]; rfl
  · rw [← ta] at hso
    have hσ : roleSO σ = true := by rw [so, hso]; rfl
    rw [ct, (Ta.2 hso).2.1, Nat.one_mul]
    unfold dpaZ
    rw [← tb, hσ]
    simp only [if_true]
    obtain ⟨-, -, t3, -, t5⟩ := Tb.1 hσ
    exact ⟨t3, t5⟩

/-- **Budgets in clean labels.** -/
theorem dpa_bud {a : Nat} (ha : a < M + 5) :
    (roleSO (dtRho C a) = true → budget (C.K a) = 4 * dpaZ C a ∧ 3 ≤ dpaZ C a) ∧
    (roleSO (dtRho C a) = false → budget (C.K a) = 2 * dpaZ C a + 4 ∧ 2 ≤ dpaZ C a ∧
      dpaZ C a % 2 = 0 ∧ (dpaZ C a = 2 → C.K a = .fac (.A 1)) ∧
      ∃ n, roleDim (dtRho C a) = 2 * n ∧ (C.K a = .fac (.C n) ∨ (n = 1 ∧ C.K a = .fac (.A 1)))) := by
  obtain ⟨hfe, b', hb'⟩ := dt_fe C hM ha
  obtain ⟨ρ, r, s1, t, u⟩ := dpa_rso C D hfs hff hb hM hfe hb'
  have hna : ¬ (C.K a = .fac (.A 1) ∧ C.Rp (dtFe M a) a = .adj) :=
    fun ⟨hA, hr⟩ => dt_no_adj C D hfs hff hb hM hfe hb' hA hr
  have T := dpa_tab r s1 (dpa_adm C D hfs ha) hna
  refine ⟨fun hso => ?_, fun hso => ?_⟩
  · rw [← t] at hso
    obtain ⟨-, t2, -, t4, -⟩ := T.1 hso
    unfold dpaZ; rw [← t, hso]; exact ⟨t2, t4⟩
  · rw [← t] at hso
    obtain ⟨-, -, t3, t4, t5, t6, -⟩ := T.2 hso
    have hρ := u hso
    unfold dpaZ; rw [← t, hso]; simp only [Bool.false_eq_true, if_false]; rw [← hρ]
    refine ⟨t3, t4, t5, t6, ?_⟩
    rcases ade_roleOf_inv r with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨n, hk, -, rfl⟩ | ⟨-, -, rfl⟩ |
      ⟨n, hk, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨n, -, -, rfl⟩ | ⟨n, -, -, rfl⟩ | ⟨-, -, rfl⟩
    all_goals first | (simp [roleSO, ade_SD, cov_roleSD] at hso) | skip
    · have : n = 1 := by
        refine Classical.byContradiction fun hne => ?_
        have : ade_SD (.suF (n + 1)) = none := by
          unfold ade_SD; split
          · rename_i h; simp at h; omega
          · rfl
        rw [this] at s1; simp at s1
      subst this
      exact ⟨1, by simp [roleDim, ade_SD], Or.inr ⟨rfl, hk⟩⟩
    · exact ⟨n, by simp [roleDim, ade_SD, cov_roleSD], Or.inl hk⟩

end DpaZ

/-! ## Every skeleton edge is a pattern edge; exact loads -/

section DpaLoad
open TreeCtx
variable {s : Skeleton} {M : Nat} (C : TreeCtx s (dtilde M))
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
include D

omit D in
theorem dpa_hex {a b : Nat} (h : 1 ≤ (dtilde M).adj a b) :
    ∃ e < (dtilde M).edges.length, pE (dtilde M) e = (a, b) ∨ pE (dtilde M) e = (b, a) := by
  rw [Graph.dtilde_adj] at h
  split at h
  · rename_i hD
    rw [dt_len]
    unfold Graph.DAdj at hD
    rcases hD with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨4 + a, by omega, Or.inl ?_⟩
      rw [dt_pE_path M (by omega), h1]
    · refine ⟨4 + b, by omega, Or.inr ?_⟩
      rw [dt_pE_path M (by omega), h1]
    · refine ⟨a - M - 1, by omega, Or.inl ?_⟩
      rw [dt_pE_leaf M (by omega), if_pos (by omega), h2]; congr 1; omega
    · refine ⟨b - M - 1, by omega, Or.inr ?_⟩
      rw [dt_pE_leaf M (by omega), if_pos (by omega), h2]; congr 1; omega
    · refine ⟨a - M - 1, by omega, Or.inl ?_⟩
      rw [dt_pE_leaf M (by omega), if_neg (by omega), h2]; congr 1; omega
    · refine ⟨b - M - 1, by omega, Or.inr ?_⟩
      rw [dt_pE_leaf M (by omega), if_neg (by omega), h2]; congr 1; omega
  · omega

omit D in
theorem dpa_adj1 (a b : Nat) : (dtilde M).adj a b ≤ 1 := by
  rw [Graph.dtilde_adj]; split <;> omega

/-- **Every skeleton edge is the image of a pattern edge.** -/
theorem dpa_onto : ∀ k < s.edges.length, ∃ e < (dtilde M).edges.length, C.ks e = k := by
  have hends : ∀ k < s.edges.length,
      (s.edges.getD k dE).a < s.nodes.length ∧ (s.edges.getD k dE).b < s.nodes.length := by
    intro k hk; apply D.ends
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem _
  intro k hk
  obtain ⟨a, ha, hxa⟩ := C.aff_vx_surj (hends k hk).1
  obtain ⟨b, hb, hxb⟩ := C.aff_vx_surj (hends k hk).2
  have hj : ade_joins s k (C.vx a) (C.vx b) := Or.inl ⟨hxa.symm, hxb.symm⟩
  have hadj : effAdj s (C.vx a) (C.vx b) = (dtilde M).adj a b := C.iso.2.2.2.2 a b ha hb
  have h1' := ade_effAdj_one hk hj
  rw [hadj] at h1'
  obtain ⟨e, he, hpe⟩ := dpa_hex (M := M) h1'
  refine ⟨e, he, Classical.byContradiction fun hne => ?_⟩
  have hj' : ade_joins s (C.ks e) (C.vx a) (C.vx b) := by
    have := C.ks_j e he
    unfold vx at *
    rcases hpe with h | h <;> rw [h] at this
    · exact this
    · rcases this with ⟨x, y⟩ | ⟨x, y⟩
      · exact Or.inr ⟨x, y⟩
      · exact Or.inl ⟨x, y⟩
  have := ade_effAdj_two (C.ks_lt e he) hk hne hj' hj
  have := dpa_adj1 (M := M) a b
  omega

/-- A skeleton edge at a pattern vertex is a pattern edge at it. -/
theorem dpa_inc {a : Nat} (ha : a < M + 5) {k : Nat} (hk : k < s.edges.length)
    (hi : (s.edges.getD k dE).a = C.vx a ∨ (s.edges.getD k dE).b = C.vx a) :
    ∃ e < (dtilde M).edges.length, C.ks e = k ∧ ∃ b, C.Ends e a b := by
  obtain ⟨e, he, rfl⟩ := dpa_onto C D k hk
  refine ⟨e, he, rfl, ?_⟩
  have hr := C.rng e he
  have ha' : a < (dtilde M).m := by rw [dt_m]; exact ha
  have hx : C.vx a = C.vx (pE (dtilde M) e).1 ∨ C.vx a = C.vx (pE (dtilde M) e).2 := by
    have := C.sE_ends he
    unfold sE at this
    rcases hi with h | h <;> rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (h.symm.trans h1)
    · exact Or.inr (h.symm.trans h1)
    · exact Or.inr (h.symm.trans h2)
    · exact Or.inl (h.symm.trans h2)
  rcases hx with h | h
  · exact ⟨_, Or.inl ⟨C.vx_inj ha' hr.1 h, rfl⟩⟩
  · exact ⟨_, Or.inr ⟨C.vx_inj ha' hr.2 h, rfl⟩⟩

/-- **Exact load** from a complete list of pattern edges at a vertex. -/
theorem dpa_load {a : Nat} (ha : a < M + 5) (es : List Nat) (hnd : es.Nodup)
    (hlt : ∀ e ∈ es, e < M + 4)
    (hall : ∀ e < (dtilde M).edges.length, ∀ b, C.Ends e a b → e ∈ es) :
    load s (C.vx a) = (es.map fun e => C.Cn e a).sum := by
  rw [ade_load_exact s (C.vx a) (es.map C.ks)]
  · rw [List.map_map]; rfl
  · exact ade_nodup_map hnd (fun e he e' he' h =>
      C.ks_inj e (dt_lt (hlt e he)) e' (dt_lt (hlt e' he')) h)
  · intro k hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    exact C.ks_lt e (dt_lt (hlt e he))
  · intro k hk hinc
    obtain ⟨e, he, rfl, b, hE⟩ := dpa_inc C D ha hk hinc
    exact List.mem_map.mpr ⟨e, hall e he b hE, rfl⟩

theorem dpa_load0 (hM : 1 ≤ M) : load s (C.vx 0) = C.Cn 0 0 + C.Cn 1 0 + C.Cn 4 0 := by
  rw [dpa_load C D (a := 0) (by omega) [0, 1, 4] (by simp) (by intro e he; simp at he; omega)]
  · simp; omega
  · intro e he b h
    rcases dt_inc C he h with ⟨-, h⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
    · simp; omega
    · omega
    · omega
    · omega

theorem dpa_loadM (hM : 1 ≤ M) :
    load s (C.vx M) = C.Cn 2 M + C.Cn 3 M + C.Cn (M + 3) M := by
  rw [dpa_load C D (a := M) (by omega) [2, 3, M + 3] (by simp; omega) (by intro e he; simp at he; omega)]
  · simp; omega
  · intro e he b h
    rcases dt_inc C he h with ⟨h0, -⟩ | ⟨-, h⟩ | ⟨-, h0, -⟩ | ⟨h0, -⟩
    · omega
    · simp; omega
    · omega
    · omega

theorem dpa_loadMid {a : Nat} (h0 : 0 < a) (haM : a < M) :
    load s (C.vx a) = C.Cn (a + 3) a + C.Cn (a + 4) a := by
  rw [dpa_load C D (a := a) (by omega) [a + 3, a + 4] (by simp) (by intro e he; simp at he; omega)]
  · simp
  · intro e he b h
    rcases dt_inc C he h with ⟨h0', -⟩ | ⟨h0', -⟩ | ⟨-, -, h⟩ | ⟨h0', -⟩
    · omega
    · omega
    · simp; omega
    · omega

theorem dpa_loadLeaf {j : Nat} (hj : j < 4) : load s (C.vx (M + 1 + j)) = C.Cn j (M + 1 + j) := by
  rw [dpa_load C D (a := M + 1 + j) (by omega) [j] (by simp) (by intro e he; simp at he; omega)]
  · simp
  · intro e he b h
    rcases dt_inc C he h with ⟨h0', -⟩ | ⟨h0', -⟩ | ⟨-, h0', -⟩ | ⟨-, h, -⟩
    · omega
    · omega
    · omega
    · simp; omega

end DpaLoad

/-! ## The vertex inequalities in clean labels -/

section DpaVtx
open TreeCtx
variable {s : Skeleton} {M : Nat} (C : TreeCtx s (dtilde M))
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true) (hM : 1 ≤ M)
include D hfs hff hb hM

omit D hfs hff hb hM in
/-- An `SO(7)` vertex is `SO`-type of label `5`. -/
theorem dpa_B3 {a : Nat} (hB : C.K a = .fac (.B 3)) : roleSO (dtRho C a) = true ∧ dpaZ C a = 5 := by
  have t : roleSO (dtRho C a) = true := by
    unfold dtRho; rw [hB]
    cases C.Rp (dtFe M a) a <;> simp [roleOf, roleSO, ade_SD, cov_roleSD]
  refine ⟨t, ?_⟩
  unfold dpaZ; rw [t, hB]; rfl

/-- `USp`-type path vertices have label `≥ 4`. -/
theorem dpa_pathUSp {a : Nat} (ha : a ≤ M) (hT : roleSO (dtRho C a) = false) : 4 ≤ dpaZ C a := by
  obtain ⟨-, h2, hev, hA, -⟩ := (dpa_bud C D hfs hff hb hM (a := a) (by omega)).2 hT
  have := dt_A1_path C D hfs hff hb hM ha
  by_cases h : dpaZ C a = 2
  · exact absurd (hA h) this
  · omega

/-- Interior vertices: concavity, strict next to an `SO(7)` acting through `8_s`. -/
theorem dpa_int {a : Nat} (h0 : 0 < a) (haM : a < M) :
    dpaZ C (a - 1) + dpaZ C (a + 1) ≤ 2 * dpaZ C a ∧
    (roleSO (dtRho C a) = false →
      ((C.K (a - 1) = .fac (.B 3) ∧ C.Rp (a + 3) (a - 1) = .S) ∨
       (C.K (a + 1) = .fac (.B 3) ∧ C.Rp (a + 4) (a + 1) = .S)) →
      dpaZ C (a - 1) + dpaZ C (a + 1) + 1 ≤ 2 * dpaZ C a) := by
  obtain ⟨E1, E2⟩ := dt_EMid C h0 haM
  have l1 := dt_lt (M := M) (e := a + 3) (by omega)
  have l2 := dt_lt (M := M) (e := a + 4) (by omega)
  have hl := dpa_loadMid C D h0 haM
  have hbud := C.load_le_budget hb (a := a) (by rw [dt_m]; omega)
  have B := dpa_bud C D hfs hff hb hM (a := a) (by omega)
  have G1 := dpa_edge C D hfs hff hb hM l1 E1
  have G2 := dpa_edge C D hfs hff hb hM l2 E2
  have hba1 : C.Ends (a + 3) (a - 1) a := by
    rcases E1 with ⟨x, y⟩ | ⟨x, y⟩
    · exact Or.inr ⟨y, x⟩
    · exact Or.inl ⟨y, x⟩
  have hba2 : C.Ends (a + 4) (a + 1) a := by
    rcases E2 with ⟨x, y⟩ | ⟨x, y⟩
    · exact Or.inr ⟨y, x⟩
    · exact Or.inl ⟨y, x⟩
  have rp1 : C.Rp (a + 3) (a - 1) = C.Rp (a + 3) (a - 1) := rfl
  cases hT : roleSO (dtRho C a)
  · obtain ⟨hb1, hb2, -⟩ := B.2 hT
    obtain ⟨c1, c1S⟩ := G1.2.2 hT
    obtain ⟨c2, c2S⟩ := G2.2.2 hT
    refine ⟨by omega, fun _ hS => ?_⟩
    rcases hS with ⟨hK, hR⟩ | ⟨hK, hR⟩
    · have := c1S hK hR; omega
    · have := c2S hK hR; omega
  · obtain ⟨hb1, -⟩ := B.1 hT
    have c1 := G1.2.1 hT
    have c2 := G2.2.1 hT
    exact ⟨by omega, fun h => by cases h⟩

/-- The fork `0`: `Z₁ + 4 ≤ 2 Z₀` (`+ 8` at a `USp` fork). -/
theorem dpa_f0 : dpaZ C 1 + 4 ≤ 2 * dpaZ C 0 ∧
    (roleSO (dtRho C 0) = false → dpaZ C 1 + 8 ≤ 2 * dpaZ C 0) := by
  obtain ⟨E0, E1, E4⟩ := dt_E0 C hM
  have hl := dt_load0 C hM
  have hbud := C.load_le_budget hb (a := 0) (by rw [dt_m]; omega)
  have B := dpa_bud C D hfs hff hb hM (a := 0) (by omega)
  have G0 := dpa_edge C D hfs hff hb hM (dt_lt (M := M) (e := 0) (by omega)) E0
  have G1 := dpa_edge C D hfs hff hb hM (dt_lt (M := M) (e := 1) (by omega)) E1
  have G4 := dpa_edge C D hfs hff hb hM (dt_lt (M := M) (e := 4) (by omega)) E4
  have BL1 := dpa_bud C D hfs hff hb hM (a := M + 1) (by omega)
  have BL2 := dpa_bud C D hfs hff hb hM (a := M + 2) (by omega)
  cases hT : roleSO (dtRho C 0)
  · obtain ⟨hb1, -⟩ := B.2 hT
    have t1 : roleSO (dtRho C (M + 1)) = true := by rw [G0.1, hT]; rfl
    have t2 : roleSO (dtRho C (M + 2)) = true := by rw [G1.1, hT]; rfl
    have z1 := (BL1.1 t1).2; have z2 := (BL2.1 t2).2
    have c0 := (G0.2.2 hT).1; have c1 := (G1.2.2 hT).1; have c4 := (G4.2.2 hT).1
    exact ⟨by omega, fun _ => by omega⟩
  · obtain ⟨hb1, -⟩ := B.1 hT
    have t1 : roleSO (dtRho C (M + 1)) = false := by rw [G0.1, hT]; rfl
    have t2 : roleSO (dtRho C (M + 2)) = false := by rw [G1.1, hT]; rfl
    have z1 := (BL1.2 t1).2.1; have z2 := (BL2.2 t2).2.1
    have c0 := G0.2.1 hT; have c1 := G1.2.1 hT; have c4 := G4.2.1 hT
    exact ⟨by omega, fun h => by cases h⟩

/-- The fork `M`. -/
theorem dpa_fM : dpaZ C (M - 1) + 4 ≤ 2 * dpaZ C M ∧
    (roleSO (dtRho C M) = false → dpaZ C (M - 1) + 8 ≤ 2 * dpaZ C M) := by
  obtain ⟨E2, E3, E5⟩ := dt_EM C hM
  have hl := dt_loadM C hM
  have hbud := C.load_le_budget hb (a := M) (by rw [dt_m]; omega)
  have B := dpa_bud C D hfs hff hb hM (a := M) (by omega)
  have G2 := dpa_edge C D hfs hff hb hM (dt_lt (M := M) (e := 2) (by omega)) E2
  have G3 := dpa_edge C D hfs hff hb hM (dt_lt (M := M) (e := 3) (by omega)) E3
  have G5 := dpa_edge C D hfs hff hb hM (dt_lt (M := M) (e := M + 3) (by omega)) E5
  have BL1 := dpa_bud C D hfs hff hb hM (a := M + 3) (by omega)
  have BL2 := dpa_bud C D hfs hff hb hM (a := M + 4) (by omega)
  cases hT : roleSO (dtRho C M)
  · obtain ⟨hb1, -⟩ := B.2 hT
    have t1 : roleSO (dtRho C (M + 3)) = true := by rw [G2.1, hT]; rfl
    have t2 : roleSO (dtRho C (M + 4)) = true := by rw [G3.1, hT]; rfl
    have z1 := (BL1.1 t1).2; have z2 := (BL2.1 t2).2
    have c0 := (G2.2.2 hT).1; have c1 := (G3.2.2 hT).1; have c4 := (G5.2.2 hT).1
    exact ⟨by omega, fun _ => by omega⟩
  · obtain ⟨hb1, -⟩ := B.1 hT
    have t1 : roleSO (dtRho C (M + 3)) = false := by rw [G2.1, hT]; rfl
    have t2 : roleSO (dtRho C (M + 4)) = false := by rw [G3.1, hT]; rfl
    have z1 := (BL1.2 t1).2.1; have z2 := (BL2.2 t2).2.1
    have c0 := G2.2.1 hT; have c1 := G3.2.1 hT; have c4 := G5.2.1 hT
    exact ⟨by omega, fun h => by cases h⟩

theorem dpa_intAll : ∀ a, 0 < a → a < M → dpaZ C (a - 1) + dpaZ C (a + 1) ≤ 2 * dpaZ C a :=
  fun _ h0 hM' => (dpa_int C D hfs hff hb hM h0 hM').1

end DpaVtx

end N2.HU
