import N2Classification.Higgsless.Arms.DPath
import N2Classification.Higgsless.Arms.SegLarge

/-!
# Large labels on a `D` shape (`armD_`)

**`armD_large`**: on a flavor-free member whose effective graph is `D_k = tri 1 1 r`, either every
clean label is `≤ 21`, or there is a placed `D̃` (Higgs witness), or the member starts with the
regular cap of the family (v) (`DCap j`, with all labels `≤ 21` beyond the cap): a `USp(2j + 22)` centre without local matter, two
`SO(j + 13)` leaves, and along the arm the slope-`(−2)` chain `SO(2j + 22), USp(2j + 18), …` down
to label `22` at arm position `j`, the next vertex having label `≤ 21` and label-scale value `20`.

Proof (label scale `z = dim − 2[SO]`, slopes `dd` along the arm, `Arms/Seg.lean`).
* Centre of label `≤ 21`: the leaves are small (`armD_leafSmall`), and a large label on the arm
  gives two interior `½□` (`ArmSeg.large_wit`).
* `SO` centre of label `Y ≥ 22`: its leaves are `USp` with `2z ≤ Y − 1` (`armD_leaf`), so the arm
  starts with slope `≥ 1` and again has two interior `½□`.
* `USp` centre of label `Y ≥ 22`: its leaves are `SO(Y/2 + 2)` without local matter
  (`armD_leaf`), so the arm starts with slope `−2 − res`.  A `½□` at the centre is a placed `D̃₄`
  star (`armD_star`); a `½□` at a large interior arm vertex is a placed `D̃` with the two leaves
  of the centre (`ArmSeg.wit_of_end`).  Otherwise the slope stays `−2`, which is impossible at a
  large end of the arm (slope `≤ −22`): the large interval ends at label `22`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- No flavor-free local matter at `SO(N)`, `15 ≤ N ≤ 21` (residuals `1 … 40`). -/
theorem armD_ffSO : ((List.range 4).all fun t => (List.range 40).all fun r =>
    !armFF (.fac (.B (t + 7))) (r + 1) && !armFF (.fac (.D (t + 7))) (r + 1)) = true := by
  decide +kernel

/-- At most a `½□` at `USp(2n)`, `5 ≤ n ≤ 10` (residuals `2 … 20`). -/
theorem armD_ffSp : ((List.range 6).all fun t => (List.range 19).all fun r =>
    !armFF (.fac (.C (t + 5))) (r + 2)) = true := by
  decide +kernel

section Res
variable {s : Skeleton} {fs : List Factor} {c : List SHyper}

theorem armD_resSO (hfs : ∀ f ∈ fs, f.Adm) (hR : Realizes s fs c) (hff : FlavorFree fs c)
    (hb : budgetOK s = true) {i : Nat} (hi : i < s.nodes.length) {n : Nat}
    (hk : kindAt s i = .fac (.B n) ∨ kindAt s i = .fac (.D n)) (h7 : 7 ≤ n)
    (hle : n ≤ 10 → (s.nodes.getD i dfltNode).residual ≤ 40) : (s.nodes.getD i dfltNode).residual = 0 := by
  by_cases h11 : 11 ≤ n
  · exact (cl_res_large hfs hR hff hb hi).2 n h11 hk
  · have hff' := arm_ff_res hfs hR hff hb i hi
    have hle := hle (by omega)
    generalize (s.nodes.getD i dfltNode).residual = ρ at hle hff' ⊢
    rcases Nat.eq_zero_or_pos ρ with h0 | h0
    · exact h0
    · exfalso
      have h1 := List.all_eq_true.mp armD_ffSO (n - 7) (List.mem_range.mpr (by omega))
      have h2 := List.all_eq_true.mp h1 (ρ - 1) (List.mem_range.mpr (by omega))
      rw [show n - 7 + 7 = n by omega, show ρ - 1 + 1 = ρ by omega] at h2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
      rcases hk with hk | hk <;> rw [hk] at hff'
      · rw [h2.1] at hff'; cases hff'
      · rw [h2.2] at hff'; cases hff'

theorem armD_resSp (hfs : ∀ f ∈ fs, f.Adm) (hR : Realizes s fs c) (hff : FlavorFree fs c)
    (hb : budgetOK s = true) {i : Nat} (hi : i < s.nodes.length) {n : Nat}
    (hk : kindAt s i = .fac (.C n)) (h5 : 5 ≤ n)
    (hle : n ≤ 10 → (s.nodes.getD i dfltNode).residual ≤ 20) : (s.nodes.getD i dfltNode).residual ≤ 1 := by
  by_cases h11 : 11 ≤ n
  · exact (cl_res_large hfs hR hff hb hi).1 n h11 hk
  · have hff' := arm_ff_res hfs hR hff hb i hi
    have hle := hle (by omega)
    generalize (s.nodes.getD i dfltNode).residual = ρ at hle hff' ⊢
    by_cases h0 : ρ ≤ 1
    · exact h0
    · exfalso
      have h1 := List.all_eq_true.mp armD_ffSp (n - 5) (List.mem_range.mpr (by omega))
      have h2 := List.all_eq_true.mp h1 (ρ - 2) (List.mem_range.mpr (by omega))
      rw [show n - 5 + 5 = n by omega, show ρ - 2 + 2 = ρ by omega] at h2
      simp only [Bool.not_eq_true'] at h2
      rw [hk, h2] at hff'; cases hff'

end Res

namespace TreeCtx
variable {s : Skeleton} {r : Nat} (C : TreeCtx s (tri 1 1 r))

/-- **The regular cap of (v)** on a `D` shape, large down to arm position `j`. -/
def DCap (j : Nat) : Prop :=
  j < r ∧ C.K 0 = .fac (.C (j + 11)) ∧ C.gres 0 = 0 ∧
  (∀ l, l = 1 ∨ l = 2 → C.gres l = 0 ∧ C.Rp (l - 1) l = .V ∧ C.Rp (l - 1) 0 = .F ∧
      aff_sp (C.K l) = false ∧ aff_lab (C.K l) = j + 11 ∧ AffValid (C.K l)) ∧
  (∀ i, i ≤ j → aff_lab (C.K (dV i)) + 2 * i = 2 * j + 22 ∧
      (aff_sp (C.K (dV i)) = true ↔ i % 2 = 0) ∧ AffValid (C.K (dV i)) ∧
      C.Rp (i + 2) (dV i) = (if i % 2 = 0 then .F else .V) ∧
      (0 < i → C.gres (dV i) = 0 ∧ C.Rp (i + 1) (dV i) = (if i % 2 = 0 then .F else .V))) ∧
  (∀ a, j < a → a ≤ r → aff_lab (C.K (dV a)) ≤ 21) ∧
  ∃ σ, C.grl (j + 2) (dV (j + 1)) = some σ ∧ arm_z σ = 20 ∧ (roleSO σ = true ↔ j % 2 = 0)

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true) (hR : Realizes s fs c)
  (hsurj : ∀ j < s.edges.length, ∃ e < (tri 1 1 r).edges.length, C.ks e = j)
include D hfs hff hb hR hsurj

/-- A leaf of a centre of label `≤ 21` has label `≤ 21`. -/
theorem armD_leafSmall (hr : 1 ≤ r) {l : Nat} (hl : l = 1 ∨ l = 2)
    (h0 : aff_lab (C.K 0) ≤ 21) : aff_lab (C.K l) ≤ 21 := by
  apply Nat.le_of_not_lt
  intro hY
  have he : l - 1 < (tri 1 1 r).edges.length := by rw [armD_len hr]; omega
  have hE' := C.gen_ends_symm (C.armD_endsL hr hl)
  obtain ⟨-, -, ⟨σ, hσ, -⟩, -, -, bb⟩ := C.gen_edge_large D hfs hff he hE' (by omega)
  have hz := arm_z_le hσ (C.gen_adm D hfs (a := 0) (by rw [armD_m]; omega)) h0
  have hzz : C.gzz (l - 1) 0 = arm_z σ := by unfold gzz; rw [hσ]; rfl
  have eq := C.armD_nodeL hb hsurj hr hl
  obtain ⟨r1, r2⟩ := C.gen_res_large D hfs hff hb hR he hE' (by omega)
  rcases bb with ⟨s1, c1, bu, -⟩ | ⟨s1, c1, bu⟩
  · rw [bu] at eq; have := r1 s1; omega
  · rw [bu] at eq; have := r2 s1; omega

/-- **The leaves of a large centre.** -/
theorem armD_leaf (hr : 1 ≤ r) {l : Nat} (hl : l = 1 ∨ l = 2) (hY : 22 ≤ aff_lab (C.K 0)) :
    C.K l ≠ .so4 ∧
    (aff_sp (C.K 0) = true → 2 * C.gzz (l - 1) l = aff_lab (C.K 0) ∧ C.gres l = 0 ∧
        C.Rp (l - 1) l = .V ∧ aff_sp (C.K l) = false ∧ C.gzz (l - 1) l = aff_lab (C.K l) ∧
        AffValid (C.K l)) ∧
    (aff_sp (C.K 0) = false → 2 * C.gzz (l - 1) l + 1 ≤ aff_lab (C.K 0)) := by
  have he : l - 1 < (tri 1 1 r).edges.length := by rw [armD_len hr]; omega
  have hE := C.armD_endsL hr hl
  have hE' := C.gen_ends_symm hE
  have hlt : l < (tri 1 1 r).m := by rw [armD_m]; omega
  obtain ⟨hl4, z0, ⟨σ, hσ, hσso⟩, -, -, -⟩ := C.gen_edge_large D hfs hff he hE hY
  obtain ⟨ρ0, hρ0, hρ0so⟩ := C.gen_role_large D hfs hff he hE hY
  have h04 : C.K 0 ≠ .so4 := fun h4 => by rw [h4] at hY; simp [aff_lab] at hY
  obtain ⟨-, -, F3⟩ := C.view D hfs hff he hE'
  obtain ⟨ρ', σ', r1, r2, s1, s2, so, ct, -⟩ := F3 hl4 h04
  have e1 : σ = ρ' := by
    have : C.grl (l - 1) l = some ρ' := r1
    rw [hσ] at this; injection this
  have e2 : ρ0 = σ' := by
    have : C.grl (l - 1) 0 = some σ' := r2
    rw [hρ0] at this; injection this
  subst e1 e2
  have eq := C.armD_nodeL hb hsurj hr hl
  have hz0' : arm_z ρ0 = aff_lab (C.K 0) := by
    have := z0; unfold gzz at this; rw [hρ0] at this; exact this
  have hzl : C.gzz (l - 1) l = arm_z σ := by unfold gzz; rw [hσ]; rfl
  have adm := C.gen_adm D hfs hlt
  have valid : AffValid (C.K l) := (C.aff_edge_lab D hfs hff he hE').1
  have hvl : C.vx l < s.nodes.length := C.vx_lt hlt
  rw [ct] at eq
  rw [hzl]
  refine ⟨hl4, fun hsp => ?_, fun hsp => ?_⟩
  · -- `USp` centre: the role of the centre has dimension `Y`
    have hd : (roleDim ρ0 : Int) = aff_lab (C.K 0) := by
      rw [hsp] at hρ0so; unfold arm_z at hz0'; rw [hρ0so] at hz0'; simpa using hz0'
    have hso' : roleSO σ = true := by rw [hσso, hsp]
    rcases ade_roleOf_inv r1 with ⟨hk, hr', rfl⟩ | ⟨hk, hr', rfl⟩ | ⟨n, hk, hr', rfl⟩ |
      ⟨hk, hr', rfl⟩ | ⟨n, hk, hr', rfl⟩ | ⟨hk, hr', rfl⟩ | ⟨n, hk, hr', rfl⟩ |
      ⟨n, hk, hr', rfl⟩ | ⟨hk, hr', rfl⟩
    · rw [hk, hr'] at eq; simp only [ell, budget] at eq; omega
    · rw [hk, hr'] at eq; simp only [ell, budget] at eq; omega
    · exfalso
      by_cases h2 : n = 1
      · subst h2; simp [roleSO, ade_SD] at hso'
      · have : ade_SD (.suF (n + 1)) = none := by
          unfold ade_SD; split
          · rename_i h; simp at h; omega
          · rfl
        rw [this] at s1; simp at s1
    · rw [hk, hr'] at eq; simp only [ell, budget] at eq; omega
    · simp [roleSO, ade_SD, cov_roleSD] at hso'
    · rw [hk, hr'] at eq; simp only [ell, budget] at eq; omega
    · have hadm := adm _ hk; simp [Factor.Adm] at hadm
      have hz : arm_z (.soV (2 * n + 1)) = ((2 * n - 1 : Nat) : Int) := by
        simp [arm_z, roleSO, roleDim, ade_SD, cov_roleSD]; omega
      rw [hk, hr'] at eq; simp only [ell, budget] at eq
      have hres : C.gres l = 0 := by
        by_cases h6 : n ≤ 6
        · omega
        · exact armD_resSO hfs hR hff hb hvl (Or.inl hk) (by omega) (fun _ => by unfold gres at eq; omega)
      rw [hz, hk]
      refine ⟨?_, hres, hr', rfl, by simp [aff_lab], by rw [← hk]; exact valid⟩
      omega
    · have hadm := adm _ hk; simp [Factor.Adm] at hadm
      have hz : arm_z (.soV (2 * n)) = ((2 * n - 2 : Nat) : Int) := by
        simp [arm_z, roleSO, roleDim, ade_SD, cov_roleSD]; omega
      rw [hk, hr'] at eq; simp only [ell, budget] at eq
      have hres : C.gres l = 0 := by
        by_cases h6 : n ≤ 6
        · omega
        · exact armD_resSO hfs hR hff hb hvl (Or.inr hk) (by omega) (fun _ => by unfold gres at eq; omega)
      rw [hz, hk]
      refine ⟨?_, hres, hr', rfl, by simp [aff_lab], by rw [← hk]; exact valid⟩
      omega
    · rw [hk, hr'] at eq; simp only [ell, budget] at eq; omega
  · -- `SO` centre: the role of the centre has dimension `Y + 2`
    have hd : (roleDim ρ0 : Int) = aff_lab (C.K 0) + 2 := by
      rw [hsp] at hρ0so; unfold arm_z at hz0'; rw [hρ0so] at hz0'
      simp at hz0'; omega
    have hso' : roleSO σ = false := by rw [hσso, hsp]
    rcases ade_roleOf_inv r1 with ⟨hk, hr', rfl⟩ | ⟨hk, hr', rfl⟩ | ⟨n, hk, hr', rfl⟩ |
      ⟨hk, hr', rfl⟩ | ⟨n, hk, hr', rfl⟩ | ⟨hk, hr', rfl⟩ | ⟨n, hk, hr', rfl⟩ |
      ⟨n, hk, hr', rfl⟩ | ⟨hk, hr', rfl⟩
    · simp [roleSO, ade_SD, cov_roleSD] at hso'
    · simp [roleSO, ade_SD, cov_roleSD] at hso'
    · exfalso
      by_cases h2 : n = 1
      · subst h2; rw [hk, hr'] at eq; simp only [ell, budget] at eq; omega
      · have : ade_SD (.suF (n + 1)) = none := by
          unfold ade_SD; split
          · rename_i h; simp at h; omega
          · rfl
        rw [this] at s1; simp at s1
    · simp [roleSO, ade_SD, cov_roleSD] at hso'
    · have hz : arm_z (.uspF n) = ((2 * n : Nat) : Int) := by
        simp [arm_z, roleSO, roleDim, ade_SD, cov_roleSD]
      rw [hk, hr'] at eq; simp only [ell, budget] at eq
      have hres : C.gres l ≤ 1 := by
        by_cases h4 : n ≤ 4
        · omega
        · exact armD_resSp hfs hR hff hb hvl hk (by omega) (fun _ => by unfold gres at eq; omega)
      rw [hz]; omega
    · simp [roleSO, ade_SD, cov_roleSD] at hso'
    · simp [roleSO, ade_SD, cov_roleSD] at hso'
    · simp [roleSO, ade_SD, cov_roleSD] at hso'
    · simp [roleSO, ade_SD, cov_roleSD] at hso'

/-- **A large `USp` centre with a `½□`** is a placed `D̃₄` star. -/
def armD_star (hr : 1 ≤ r) (hY : 22 ≤ aff_lab (C.K 0)) (hsp : aff_sp (C.K 0) = true)
    (hres : C.gres 0 = 1) : ArmDt C 0 :=
  have hlen : ∀ e, e < 3 → e < (tri 1 1 r).edges.length := fun e he => by
    rw [armD_len hr]; omega
  have hG : ∀ e, e < 3 → C.K (e + 1) ≠ .so4 ∧ (∃ σ, C.grl e (e + 1) = some σ) ∧
      C.grl e 0 = roleOf (C.K 0) .F ∧ leafRole (C.K 0) = roleOf (C.K 0) .F ∧
      clLeafOK (C.K 0) (C.gres 0) = true := fun e he => by
    obtain ⟨h4, -, ⟨σ, hσ, -⟩, -, hrl, bb⟩ :=
      C.gen_edge_large D hfs hff (hlen e he) (C.armD_ends0 hr he) hY
    rw [hsp] at hrl
    rcases bb with ⟨-, -, -, l1, o1⟩ | ⟨s1, -, -⟩
    · refine ⟨h4, ⟨σ, hσ⟩, hrl, by rw [l1, hrl]; rfl, ?_⟩
      rcases o1 (C.gres 0) (by omega) with h | h
      · exact h
      · omega
    · rw [hsp] at s1; cases s1
  have h0s : C.grl 0 0 = some ((C.grl 0 0).getD (.uspF 1)) := by
    obtain ⟨ρ, hρ, -⟩ := C.gen_role_large D hfs hff (hlen 0 (by omega))
      (C.armD_ends0 hr (by omega)) hY
    exact seg_some_getD ⟨ρ, hρ⟩
  have hc : ∀ e, e < 3 → C.grl e 0 = some ((C.grl 0 0).getD (.uspF 1)) := fun e he => by
    rw [(hG e he).2.2.1, ← (hG 0 (by omega)).2.2.1]; exact h0s
  { p := fun v => if v = 1 then 1 else if v = 3 then 2 else if v = 4 then 3 else 0
    pe := fun e => if e = 0 then 0 else if e = 2 then 1 else 2
    virt := fun v => decide (v = 2)
    ρ := fun v => (if v = 1 then C.grl 0 1 else if v = 3 then C.grl 1 2
      else if v = 4 then C.grl 2 3 else C.grl 0 0).getD (.uspF 1)
    hM := rfl
    vv := fun v _ h => by simp only [decide_eq_true_eq] at h; exact Or.inl (by omega)
    v1 := fun _ _ => by decide
    vp := fun _ => rfl
    vp' := fun h => absurd h (by decide)
    hp := fun v hv => by rw [armD_m]; (repeat' split) <;> omega
    inj := fun v hv v' hv' h h' heq => by
      simp only [decide_eq_false_iff_not] at h h'
      revert heq; (repeat' split) <;> omega
    so4 := fun v hv h => by
      simp only [decide_eq_false_iff_not] at h
      have h04 : C.K 0 ≠ .so4 := fun h4 => by rw [h4] at hY; simp [aff_lab] at hY
      rcases (show v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 4 by omega) with rfl | rfl | rfl | rfl
      · exact h04
      · exact (hG 0 (by omega)).1
      · exact (hG 1 (by omega)).1
      · exact (hG 2 (by omega)).1
    he := fun e he h1 h2 => by
      rcases fir_dt_ends 0 he with ⟨he4, hpE⟩ | ⟨he4, -⟩
      · rw [hpE] at h1 h2 ⊢
        rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega) with rfl | rfl | rfl | rfl
        · exact ⟨hlen 0 (by decide), C.gen_ends_symm (C.armD_ends0 hr (e := 0) (by decide)),
            seg_some_getD (hG 0 (by decide)).2.1, hc 0 (by decide)⟩
        · exact absurd h1 (by decide)
        · exact ⟨hlen 1 (by decide), C.gen_ends_symm (C.armD_ends0 hr (e := 1) (by decide)),
            seg_some_getD (hG 1 (by decide)).2.1, hc 1 (by decide)⟩
        · exact ⟨hlen 2 (by decide), C.gen_ends_symm (C.armD_ends0 hr (e := 2) (by decide)),
            seg_some_getD (hG 2 (by decide)).2.1, hc 2 (by decide)⟩
      · omega
    t0 := seg_leafRole_usp (by
      show leafRole (C.K 0) = some ((C.grl 0 0).getD (.uspF 1))
      rw [(hG 0 (by omega)).2.2.2.1, ← (hG 0 (by omega)).2.2.1]; exact h0s)
    lf0 := fun _ => ⟨by
      show leafRole (C.K 0) = some ((C.grl 0 0).getD (.uspF 1))
      rw [(hG 0 (by omega)).2.2.2.1, ← (hG 0 (by omega)).2.2.1]; exact h0s,
      (hG 0 (by omega)).2.2.2.2⟩
    lfM := fun h => absurd h (by decide) }

/-- **Large labels on a `D` shape**: all labels are `≤ 21`, or there is a Higgs witness, or the
member starts with the regular cap of (v). -/
theorem armD_large (hr : 1 ≤ r) (hD : D.ResEq) :
    (∀ a < r + 3, aff_lab (C.K a) ≤ 21) ∨ HasHiggsWitness fs c ∨ ∃ j, C.DCap j := by
  classical
  by_cases hall : ∀ a < r + 3, aff_lab (C.K a) ≤ 21
  · exact Or.inl hall
  right
  have hN : C.gres ((C.armD_seg hb hsurj hr).av r) +
      C.Cn ((C.armD_seg hb hsurj hr).ae (r - 1)) ((C.armD_seg hb hsurj hr).av r) =
      budget (C.K ((C.armD_seg hb hsurj hr).av r)) := by
    show C.gres (dV r) + C.Cn (r - 1 + 2) (dV r) = budget (C.K (dV r))
    rw [show r - 1 + 2 = r + 1 by omega]; exact C.armD_nodeN hb hsurj hr
  have hav0 : ∀ i, (C.armD_seg hb hsurj hr).av i = dV i := fun i => rfl
  have hae0 : ∀ i, (C.armD_seg hb hsurj hr).ae i = i + 2 := fun i => rfl
  generalize C.armD_seg hb hsurj hr = T at hN hav0 hae0
  have hav : ∀ i, T.av i = dV i := hav0
  have hae : ∀ i, T.ae i = i + 2 := hae0
  have hlen : ∀ e, e < 3 → e < (tri 1 1 r).edges.length := fun e he => by
    rw [armD_len hr]; omega
  by_cases h0s : aff_lab (C.K 0) ≤ 21
  · left
    obtain ⟨a0, ha0, hl0⟩ : ∃ a0, a0 < r + 3 ∧ 22 ≤ aff_lab (C.K a0) :=
      Classical.byContradiction fun hc => hall fun a ha =>
        Nat.le_of_not_lt fun h => hc ⟨a, ha, by omega⟩
    have h3 : 3 ≤ a0 := by
      rcases (show a0 = 0 ∨ a0 = 1 ∨ a0 = 2 ∨ 3 ≤ a0 by omega) with h | h | h | h
      · subst h; omega
      · have := C.armD_leafSmall D hfs hff hb hR hsurj hr (l := 1) (Or.inl rfl) (by omega)
        subst h; omega
      · have := C.armD_leafSmall D hfs hff hb hR hsurj hr (l := 2) (Or.inr rfl) (by omega)
        subst h; omega
      · exact h
    refine T.large_wit D hfs hff hb hR hD hr hN (p := 0) (a0 := a0 - 2) (by omega) ?_
      (by omega) ?_
    · rw [hav]; show aff_lab (C.K 0) ≤ 21; omega
    · rw [hav, dV_pos (by omega), show a0 - 2 + 2 = a0 by omega]; exact hl0
  have h0 : 22 ≤ aff_lab (C.K 0) := by omega
  obtain ⟨j, hi, -, hj2, hallL, hcase⟩ := T.right_slope D hfs hff hb hR hr hN (a0 := 0)
    (Nat.zero_le _) (by rw [hav]; exact h0)
  have hahi : hi < r ∧ hi ≤ j := by rcases hcase with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;> omega
  have eq0 := C.armD_node0 hb hsurj hr
  have L1 := C.armD_leaf D hfs hff hb hR hsurj hr (l := 1) (Or.inl rfl) h0
  have L2 := C.armD_leaf D hfs hff hb hR hsurj hr (l := 2) (Or.inr rfl) h0
  simp only [Nat.reduceSub] at L1 L2
  have G0 := C.gen_edge_large D hfs hff (hlen 0 (by omega)) (C.armD_ends0 hr (e := 0) (by omega)) h0
  have G1 := C.gen_edge_large D hfs hff (hlen 1 (by omega)) (C.armD_ends0 hr (e := 1) (by omega)) h0
  have G2 := C.gen_edge_large D hfs hff (hlen 2 (by omega)) (C.armD_ends0 hr (e := 2) (by omega)) h0
  simp only [Nat.reduceAdd] at G0 G1 G2
  obtain ⟨-, -, -, rp00, -, b00⟩ := G0
  obtain ⟨-, -, -, rp01, -, b01⟩ := G1
  obtain ⟨-, z02, -, -, -, b02⟩ := G2
  obtain ⟨r1, r2⟩ := C.gen_res_large D hfs hff hb hR (hlen 2 (by omega))
    (C.armD_ends0 hr (e := 2) (by omega)) h0
  have hdd0 : T.dd 0 = C.gzz 2 3 - C.gzz 2 0 := by
    unfold ArmSeg.dd; rw [hav, hav, hae]; rfl
  cases hsp : aff_sp (C.K 0)
  · -- `SO` centre
    left
    have hd0 : 1 ≤ T.dd 0 := by
      have a1 := L1.2.2 hsp
      have a2 := L2.2.2 hsp
      have c0 : (C.Cn 0 0 : Int) = 2 * C.gzz 0 1 ∧ budget (C.K 0) = 4 * aff_lab (C.K 0) := by
        rcases b00 with ⟨s', -⟩ | ⟨-, c0, bu⟩
        · rw [hsp] at s'; cases s'
        · exact ⟨c0, bu⟩
      have c1 : (C.Cn 1 0 : Int) = 2 * C.gzz 1 2 := by
        rcases b01 with ⟨s', -⟩ | ⟨-, c0, -⟩
        · rw [hsp] at s'; cases s'
        · exact c0
      have c2 : (C.Cn 2 0 : Int) = 2 * C.gzz 2 3 := by
        rcases b02 with ⟨s', -⟩ | ⟨-, c0, -⟩
        · rw [hsp] at s'; cases s'
        · exact c0
      have := r2 hsp
      rw [hdd0, z02]; rw [c0.2] at eq0; omega
    exact T.wit_of_slopes D hfs hff hb hR hD (lo := 1) (hi := hi) (by omega) (by omega)
      (by omega) (fun a h1 h2 => hallL a (by omega) (by omega))
      (by show 2 ≤ T.dd 0 - T.dd hi; rcases hcase with ⟨-, -, d⟩ | ⟨-, -, -, d⟩ <;> omega)
  · -- `USp` centre
    have a1 := L1.2.1 hsp
    have a2 := L2.2.1 hsp
    have c0 : (C.Cn 0 0 : Int) = C.gzz 0 1 + 2 ∧ budget (C.K 0) = 2 * aff_lab (C.K 0) + 4 := by
      rcases b00 with ⟨-, c0, bu, -⟩ | ⟨s', -⟩
      · exact ⟨c0, bu⟩
      · rw [hsp] at s'; cases s'
    have c1 : (C.Cn 1 0 : Int) = C.gzz 1 2 + 2 := by
      rcases b01 with ⟨-, c0, -⟩ | ⟨s', -⟩
      · exact c0
      · rw [hsp] at s'; cases s'
    have c2 : (C.Cn 2 0 : Int) = C.gzz 2 3 + 2 := by
      rcases b02 with ⟨-, c0, -⟩ | ⟨s', -⟩
      · exact c0
      · rw [hsp] at s'; cases s'
    have hr0 := r1 hsp
    have hd0 : T.dd 0 = -2 - C.gres 0 := by
      rw [hdd0, z02]; rw [c0.2] at eq0; omega
    by_cases hpos : 0 < C.gres 0
    · left
      refine (C.armD_star D hfs hff hr h0 hsp (by omega)).witness' D hfs hff hD (fun v hv => ?_)
      have hv0 : v = 0 := by omega
      subst hv0
      show C.K 0 ≠ _
      intro h4; rw [h4] at h0; simp [aff_lab] at h0
    have hres : C.gres 0 = 0 := by omega
    have hdm2 : T.dd 0 = -2 := by omega
    by_cases hex : ∃ a, 1 ≤ a ∧ a ≤ hi ∧ C.gres (dV a) ≠ 0
    · left
      obtain ⟨a, ha1, ha2, hres'⟩ := hex
      have hra : C.gres (T.av a) = 1 := by
        have := (T.res_le D hfs hff hb hR (i := a) (by omega)
          (hallL a (Nat.zero_le _) (by omega))).1
        rw [hav] at this ⊢; omega
      refine T.wit_of_end D hfs hff hb hR hD (x := 0) (y := a) (by omega) (by omega)
        (fun b h1 h2 => hallL b h1 (by omega)) (by rw [hav]; exact hsp) hra 1 0 2 1 false
        (fun h => by cases h) ⟨hlen 0 (by omega), ?_, L1.1⟩
        (fun _ => ⟨hlen 1 (by omega), ?_, L2.1, by decide⟩) (fun h => by cases h)
        (fun i _ _ => by rw [hav]; unfold dV; split <;> omega)
        (fun _ i _ _ => by rw [hav]; unfold dV; split <;> omega)
      · rw [hav]; exact C.gen_ends_symm (C.armD_ends0 hr (e := 0) (by omega))
      · rw [hav]; exact C.gen_ends_symm (C.armD_ends0 hr (e := 1) (by omega))
    have hz : ∀ a, 1 ≤ a → a ≤ hi → C.gres (dV a) = 0 := fun a h1 h2 =>
      Classical.byContradiction fun h => hex ⟨a, h1, h2, h⟩
    have hsl : ∀ a, a ≤ hi → T.dd a = -2 := by
      intro a
      induction a with
      | zero => intro _; exact hdm2
      | succ a ih =>
        intro ha
        have := T.conc D hfs hff hb hR (i := a + 1) (by omega) (by omega)
          (hallL (a + 1) (Nat.zero_le _) (by omega))
        rw [show a + 1 - 1 = a by omega, ih (by omega), hav, hz (a + 1) (by omega) ha] at this
        omega
    rcases hcase with ⟨e1, e2, d⟩ | ⟨e1, e2, hsm, d⟩
    · left; exfalso; have := hsl hi (Nat.le_refl _); omega
    subst e2
    by_cases hbig : ∃ a, hi < a ∧ a ≤ r ∧ 22 ≤ aff_lab (C.K (dV a))
    · left
      obtain ⟨a, ha1, ha2, ha3⟩ := hbig
      exact T.large_wit D hfs hff hb hR hD hr hN (p := hi + 1) (a0 := a) (by omega) hsm ha2
        (by rw [hav]; exact ha3)
    have htl : ∀ a, hi < a → a ≤ r → aff_lab (C.K (dV a)) ≤ 21 := fun a h1 h2 =>
      Nat.le_of_not_lt fun h => hbig ⟨a, h1, h2, by omega⟩
    right
    -- the cap
    have valid0 : AffValid (C.K 0) :=
      (C.aff_edge_lab D hfs hff (hlen 0 (by omega)) (C.armD_ends0 hr (e := 0) (by omega))).1
    obtain ⟨n0, hn0, hK0⟩ : ∃ n0, 11 ≤ n0 ∧ C.K 0 = .fac (.C n0) := by
      rcases cl_large_kind valid0 h0 with h | ⟨n, -, h | h⟩
      · exact h
      · rw [h] at hsp; cases hsp
      · rw [h] at hsp; cases hsp
    have hY0 : aff_lab (C.K 0) = 2 * n0 := by rw [hK0]; rfl
    have hLg : ∀ i, i ≤ hi → 22 ≤ aff_lab (C.K (dV i)) := fun i h => by
      have := hallL i (Nat.zero_le _) h; rwa [hav] at this
    have gE : ∀ i, i ≤ hi → _ := fun i (h : i ≤ hi) =>
      C.gen_edge_large D hfs hff (T.he i (by omega)) (T.ends i (by omega))
        (hallL i (Nat.zero_le _) h)
    have gE' : ∀ i, i + 1 ≤ hi → _ := fun i (h : i + 1 ≤ hi) =>
      C.gen_edge_large D hfs hff (T.he i (by omega)) (T.ends' (by omega))
        (hallL (i + 1) (Nat.zero_le _) h)
    have hlabI : ∀ i, i ≤ hi → (aff_lab (C.K (dV i)) : Int) = aff_lab (C.K 0) - 2 * i := by
      intro i
      induction i with
      | zero => intro _; simp [dV]
      | succ i ih =>
        intro h
        have s1 := hsl i (by omega)
        unfold ArmSeg.dd at s1
        rw [(gE i (by omega)).2.1, (gE' i h).2.1, hav, hav] at s1
        have := ih (by omega)
        omega
    obtain ⟨hK4, -, ⟨σ, hσ, hσso⟩, -, -, -⟩ := gE hi (Nat.le_refl _)
    have sj := hsl hi (Nat.le_refl _)
    unfold ArmSeg.dd at sj
    rw [(gE hi (Nat.le_refl _)).2.1] at sj
    have hzσ : C.gzz (T.ae hi) (T.av (hi + 1)) = arm_z σ := by unfold gzz; rw [hσ]; rfl
    have hsm' : aff_lab (C.K (dV (hi + 1))) ≤ 21 := by rw [← hav]; exact hsm
    have hzle := arm_z_le hσ (C.gen_adm D hfs (T.lt hr (i := hi + 1) (by omega))) hsm
    have hlj := hlabI hi (Nat.le_refl _)
    have hLj := hLg hi (Nat.le_refl _)
    rw [hzσ, hav] at sj
    have hn0j : n0 = hi + 11 := by omega
    have hz20 : arm_z σ = 20 := by omega
    have spI : ∀ i, i ≤ hi → (aff_sp (C.K (dV i)) = true ↔ i % 2 = 0) := by
      intro i
      induction i with
      | zero => intro _; show aff_sp (C.K 0) = true ↔ _; rw [hsp]; simp
      | succ i ih =>
        intro h
        obtain ⟨-, -, ⟨σ1, hσ1, hso1⟩, -⟩ := gE i (by omega)
        obtain ⟨ρ1, hρ1, hso2⟩ := C.gen_role_large D hfs hff (T.he i (by omega))
          (T.ends' (by omega)) (hallL (i + 1) (Nat.zero_le _) h)
        rw [hσ1] at hρ1; injection hρ1 with hρ1; subst hρ1
        rw [hso1, hav, hav] at hso2
        have ih' := ih (by omega)
        cases h1 : aff_sp (C.K (dV (i + 1))) <;> rw [h1] at hso2 <;>
          simp only [Bool.not_false, Bool.not_true] at hso2
        · have := ih'.mp hso2
          constructor
          · intro h'; cases h'
          · intro h'; omega
        · have : ¬ (i % 2 = 0) := fun h' => by have := ih'.mpr h'; rw [hso2] at this; cases this
          constructor
          · intro _; omega
          · intro _; rfl
    have rpF : C.Rp 0 0 = .F ∧ C.Rp 1 0 = .F := by
      rw [rp00, rp01, hsp]; exact ⟨rfl, rfl⟩
    refine ⟨hi, e1, by rw [hK0, hn0j], hres, ?_, ?_, htl, σ, ?_, hz20, ?_⟩
    · intro l hl
      rcases hl with rfl | rfl
      · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := a1
        exact ⟨b2, b3, rpF.1, b4, by omega, b6⟩
      · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := a2
        exact ⟨b2, b3, rpF.2, b4, by omega, b6⟩
    · intro i hi'
      have hl := hlabI i hi'
      have hs := spI i hi'
      have hrp : ∀ rr : Rep, rr = (if aff_sp (C.K (dV i)) then .F else .V) →
          rr = (if i % 2 = 0 then Rep.F else Rep.V) := by
        intro rr h
        by_cases h2 : i % 2 = 0
        · rw [if_pos h2, h, hs.mpr h2]; rfl
        · rw [if_neg h2, h]
          cases h1 : aff_sp (C.K (dV i))
          · rfl
          · exact absurd (hs.mp h1) h2
      refine ⟨by omega, hs, ?_, ?_, fun h0' => ⟨hz i (by omega) hi', ?_⟩⟩
      · have := (C.aff_edge_lab D hfs hff (T.he i (by omega)) (T.ends i (by omega))).1
        rwa [hav] at this
      · have := (gE i hi').2.2.2.1
        rw [hav, hae] at this
        exact hrp _ this
      · have := (C.gen_edge_large D hfs hff (T.he (i - 1) (by omega)) (T.endsL h0' (by omega))
          (hallL i (Nat.zero_le _) hi')).2.2.2.1
        rw [hav, hae, show i - 1 + 2 = i + 1 by omega] at this
        exact hrp _ this
    · rw [← hae, ← hav]; exact hσ
    · rw [hσso, hav]; exact spI hi (Nat.le_refl _)

end TreeCtx

end N2.HU
