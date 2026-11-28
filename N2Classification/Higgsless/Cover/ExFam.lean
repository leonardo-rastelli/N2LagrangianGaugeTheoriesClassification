import N2Classification.Higgsless.Cover.ExPlace
import N2Classification.Higgsless.Cover.ExMatch

/-!
# The families with exotic local matter: `fa_skV1`, `fa_skV2`, `fa_skW` (`ex_`, branch `ub-exotic`)

* **`V1`, `V2`** (`… USp(12) – SO(12) + ½S + ½C`, resp. `… USp(12) – SO(12) + ½S[USp(4)]` or `½C`,
  `m = 4k`, `k ≥ 3`): the residual of `SO(12)` (`16`, resp. `8`) is filled by local `½32_s` /
  `½32_c` only (`ex_locOK`, `ex_local`); with one of them (chirality `χ`) the certificate
  `exV χ` (`k = 3`) / `exVA χ (k − 3)` (`k ≥ 4`, `Witness/ExLocal.lean`) is placed on the skeleton
  (`ex_place_loc`).  The `USp(4)` of `V2` and the second spinor of `V1` are set to zero.
* **`W`** (`… SO(10) – USp(6) + ½□ + ½14′`, `m = 4k + 2`, `k ≥ 2`): the residual `6` of `USp(6)` is
  `½6 + ½14′` (`ex_local` with the excluded `x = 6`), and `exW` / `exWA (k − 2)` is placed.

Pattern numbering of `V` (as `pm_spinCQ`, `Cover/FbSpinC.lean`, whose edges it shares): `0`
centre, `1, 2` legs, `3` `SO(12)`, `4 + u` the chain from the tip `USp(12)` (`u = 0`) to `SO(4k)`;
relabelled into `ub-finA`'s numbering by `fbV4τ`, `fbV4σ` (`Cover/FbFam.lean`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-! ## Roles of the special nodes -/

theorem ex_role_so12 {f : Factor} {w : List Nat} (h : Role.soV 12 ∈ roles f w) :
    f = .D 6 ∧ irrepOf f w = some (vecM 12) := by
  cases f with
  | A n =>
    simp only [roles, List.mem_append] at h
    rcases h with (((h | h) | h) | h) | h <;> split at h <;> simp at h
  | B n =>
    simp only [roles, List.mem_append] at h
    rcases h with ((h | h) | h) | h <;> split at h <;> simp at h; omega
  | C n =>
    simp only [roles, List.mem_append] at h
    rcases h with h | h <;> split at h <;> simp at h
  | D n =>
    simp only [roles, List.mem_append] at h
    rcases h with h | h <;> split at h <;> simp at h
    · obtain rfl : n = 6 := by omega
      subst ‹w = ω 6 0›
      exact ⟨rfl, by unfold irrepOf; rw [cov_omega_ne_zero 6 (by omega)]; simp⟩
  | G2 => simp only [roles] at h; split at h <;> simp at h
  | _ => simp [roles] at h

theorem ex_role_usp6 {f : Factor} {w : List Nat} (h : Role.uspF 3 ∈ roles f w) :
    f = .C 3 ∧ irrepOf f w = some (spM 3) := by
  cases f with
  | A n =>
    simp only [roles, List.mem_append] at h
    rcases h with (((h | h) | h) | h) | h <;> split at h <;> simp at h
  | B n =>
    simp only [roles, List.mem_append] at h
    rcases h with ((h | h) | h) | h <;> split at h <;> simp at h
  | C n =>
    simp only [roles, List.mem_append] at h
    rcases h with h | h <;> split at h <;> simp at h
    obtain rfl : n = 3 := by omega
    subst ‹w = ω 3 0›
    exact ⟨rfl, by unfold irrepOf; rw [cov_omega_ne_zero 3 (by omega)]; simp⟩
  | D n =>
    simp only [roles, List.mem_append] at h
    rcases h with h | h <;> split at h <;> simp at h
  | G2 => simp only [roles] at h; split at h <;> simp at h
  | _ => simp [roles] at h

/-! ## `V`: pattern facts (`k = j + 3`, `j ≥ 1`) -/

/-- Kinds of the pattern `exVAQ j`. -/
def exV_K (j v : Nat) : Kind :=
  if v = 0 then .fac (.C (6 + 2 * j)) else if v ≤ 2 then .fac (.D (4 + j))
  else if v = 3 then .fac (.D 6) else if (v - 4) % 2 = 0 then .fac (.C (v + 2)) else .fac (.D (v + 3))
/-- Irreps on the pattern edges. -/
def exV_R (v : Nat) : Rep := if v = 0 ∨ (4 ≤ v ∧ (v - 4) % 2 = 0) then .F else .V
/-- Roles. -/
def exV_ρ (j v : Nat) : Role :=
  if v = 0 then .uspF (6 + 2 * j) else if v ≤ 2 then .soV (8 + 2 * j)
  else if v = 3 then .soV 12 else if (v - 4) % 2 = 0 then .uspF (v + 2) else .soV (2 * v + 6)

theorem exV_edges (j : Nat) : (exVAQ j).edges = (pm_spinCQ j).edges := rfl
theorem exV_eso (j e : Nat) : (exVAQ j).eso e = (pm_spinCQ j).eso e := by
  unfold OSQ.eso; rw [exV_edges]
theorem exV_esp (j e : Nat) : (exVAQ j).esp e = (pm_spinCQ j).esp e := by
  unfold OSQ.esp; rw [exV_edges]
theorem exV_ne (j : Nat) : (exVAQ j).ne = 3 + 2 * j := by
  unfold OSQ.ne; rw [exV_edges]; exact fbc_ne j

theorem exV_ends (j : Nat) {e : Nat} (he : e < (exVAQ j).ne) :
    (e = 0 ∧ (exVAQ j).eso e = 1 ∧ (exVAQ j).esp e = 0) ∨
    (e = 1 ∧ (exVAQ j).eso e = 2 ∧ (exVAQ j).esp e = 0) ∨
    (e = 2 ∧ (exVAQ j).eso e = 3 ∧ (exVAQ j).esp e = 4) ∨
    (3 ≤ e ∧ (e - 3) % 2 = 0 ∧ (exVAQ j).eso e = e + 2 ∧ (exVAQ j).esp e = e + 1) ∨
    (3 ≤ e ∧ (e - 3) % 2 = 1 ∧ (exVAQ j).eso e = e + 1 ∧
      (exVAQ j).esp e = if e - 3 + 1 = 2 * j then 0 else e + 2) := by
  rw [exV_eso, exV_esp]
  exact fbc_ends j (by rw [fbc_ne]; rw [exV_ne] at he; exact he)

theorem exV_so_lt (j : Nat) {v : Nat} (h : v < 4) : (exVAQ j).so v = exVQ.so v := by
  show (insQ exVQ 2 4 j).so v = _
  simp only [insQ, h, if_true]

theorem exV_so_ge (j : Nat) {v : Nat} (h : ¬ v < 4) : (exVAQ j).so v = ((v - 4) % 2 == 1) := by
  show (insQ exVQ 2 4 j).so v = _
  simp only [insQ, h, if_false]

theorem exV_c0 (j : Nat) : exV_K j 0 = .fac (.C (6 + 2 * j)) ∧ exV_R 0 = .F ∧
    exV_ρ j 0 = .uspF (6 + 2 * j) ∧ (exVAQ j).so 0 = false ∧ (exVAQ j).dim 0 = 12 + 4 * j :=
  ⟨rfl, rfl, rfl, by rw [exV_so_lt j (by omega)]; rfl, rfl⟩

theorem exV_c12 (j : Nat) {v : Nat} (h1 : 1 ≤ v) (h2 : v ≤ 2) : exV_K j v = .fac (.D (4 + j)) ∧
    exV_R v = .V ∧ exV_ρ j v = .soV (8 + 2 * j) ∧ (exVAQ j).so v = true ∧
    (exVAQ j).dim v = 8 + 2 * j := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [exV_K, show v ≠ 0 by omega, h2]
  · simp [exV_R, show v ≠ 0 by omega, show ¬ 4 ≤ v by omega]
  · simp [exV_ρ, show v ≠ 0 by omega, h2]
  · rw [exV_so_lt j (by omega)]
    rcases (show v = 1 ∨ v = 2 by omega) with rfl | rfl <;> rfl
  · show exVD j v = _
    simp [exVD, show v ≠ 0 by omega]; omega

theorem exV_c3 (j : Nat) : exV_K j 3 = .fac (.D 6) ∧ exV_R 3 = .V ∧ exV_ρ j 3 = .soV 12 ∧
    (exVAQ j).so 3 = true ∧ (exVAQ j).dim 3 = 12 :=
  ⟨rfl, rfl, rfl, by rw [exV_so_lt j (by omega)]; rfl, rfl⟩

theorem exV_cU (j : Nat) {v : Nat} (h1 : 4 ≤ v) (hp : (v - 4) % 2 = 0) :
    exV_K j v = .fac (.C (v + 2)) ∧ exV_R v = .F ∧ exV_ρ j v = .uspF (v + 2) ∧
    (exVAQ j).so v = false ∧ (exVAQ j).dim v = 2 * (v + 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [exV_K, show v ≠ 0 by omega, show ¬ v ≤ 2 by omega, show v ≠ 3 by omega, hp]
  · simp [exV_R, h1, hp]
  · simp [exV_ρ, show v ≠ 0 by omega, show ¬ v ≤ 2 by omega, show v ≠ 3 by omega, hp]
  · rw [exV_so_ge j (by omega), hp]; rfl
  · show exVD j v = _
    simp [exVD, show v ≠ 0 by omega, show v ≠ 1 by omega, show v ≠ 2 by omega,
      show v ≠ 3 by omega, hp]; omega

theorem exV_cO (j : Nat) {v : Nat} (h1 : 4 ≤ v) (hp : (v - 4) % 2 = 1) :
    exV_K j v = .fac (.D (v + 3)) ∧ exV_R v = .V ∧ exV_ρ j v = .soV (2 * v + 6) ∧
    (exVAQ j).so v = true ∧ (exVAQ j).dim v = 2 * v + 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [exV_K, show v ≠ 0 by omega, show ¬ v ≤ 2 by omega, show v ≠ 3 by omega, hp]
  · simp [exV_R, show v ≠ 0 by omega, hp]
  · simp [exV_ρ, show v ≠ 0 by omega, show ¬ v ≤ 2 by omega, show v ≠ 3 by omega, hp]
  · rw [exV_so_ge j (by omega), hp]; rfl
  · show exVD j v = _
    simp [exVD, show v ≠ 0 by omega, show v ≠ 1 by omega, show v ≠ 2 by omega,
      show v ≠ 3 by omega, hp]; omega

/-- **Pattern facts** of `exVAQ j`, `j ≥ 1`. -/
theorem exV_facts (j : Nat) (hj : 1 ≤ j) :
    FbFacts (exVAQ j) (2 * j + 4) (exV_K j) exV_R (exV_ρ j) fbc_rep where
  wf := exVAQ_wf j
  bnd e he := by
    have := exV_ne j
    rcases exV_ends j he with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, _, h1, h2⟩ |
      ⟨_, _, h1, h2⟩ <;> rw [h1, h2] <;> try omega
    split <;> omega
  kind v _ := by
    rcases fbc_cases v with rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [(exV_c0 j).1]; simp
    · rw [(exV_c12 j h1 h2).1]; simp
    · rw [(exV_c3 j).1]; simp
    · rw [(exV_cU j h1 h2).1]; simp
    · rw [(exV_cO j h1 h2).1]; simp
  role v _ := by
    refine ⟨exV_ρ j v, ?_, ?_⟩
    · rcases fbc_cases v with rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨a, b, c, -⟩ := exV_c0 j; rw [a, b, c]; exact fb_roleOf_CF _
      · obtain ⟨a, b, c, -⟩ := exV_c12 j h1 h2; rw [a, b, c]
        simp only [roleOf, Option.some.injEq, Role.soV.injEq]; omega
      · obtain ⟨a, b, c, -⟩ := exV_c3 j; rw [a, b, c]; rfl
      · obtain ⟨a, b, c, -⟩ := exV_cU j h1 h2; rw [a, b, c]; exact fb_roleOf_CF _
      · obtain ⟨a, b, c, -⟩ := exV_cO j h1 h2; rw [a, b, c]
        simp only [roleOf, Option.some.injEq, Role.soV.injEq]; omega
    · rcases fbc_cases v with rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [(exV_c0 j).2.2.1]; rfl
      · rw [(exV_c12 j h1 h2).2.2.1]; rfl
      · rw [(exV_c3 j).2.2.1]; rfl
      · rw [(exV_cU j h1 h2).2.2.1]; rfl
      · rw [(exV_cO j h1 h2).2.2.1]; rfl
  sd v _ := by
    rcases fbc_cases v with rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨-, -, c, d, e⟩ := exV_c0 j; rw [c, d, e]
      simp only [cov_roleSD, Option.some.injEq, Prod.mk.injEq, true_and]; omega
    · obtain ⟨-, -, c, d, e⟩ := exV_c12 j h1 h2; rw [c, d, e]; rfl
    · obtain ⟨-, -, c, d, e⟩ := exV_c3 j; rw [c, d, e]; rfl
    · obtain ⟨-, -, c, d, e⟩ := exV_cU j h1 h2; rw [c, d, e]; rfl
    · obtain ⟨-, -, c, d, e⟩ := exV_cO j h1 h2; rw [c, d, e]; rfl
  rep v hv := by
    have hne := exV_ne j
    unfold fbc_rep
    by_cases h1 : v ≤ 1
    · simp only [h1, if_true]
      refine ⟨by omega, ?_⟩
      rcases exV_ends j (e := 0) (by omega) with ⟨_, a, b⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        try omega
    by_cases h2 : v = 2
    · subst h2
      simp only [show ¬ (2 ≤ 1) by omega, if_false, if_true]
      refine ⟨by omega, ?_⟩
      rcases exV_ends j (e := 1) (by omega) with ⟨h, _⟩ | ⟨_, a, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        try omega
    by_cases h3 : v = 3
    · subst h3
      simp only [show ¬ (3 ≤ 1) by omega, show (3 : Nat) ≠ 2 by omega, if_false, if_true]
      refine ⟨by omega, ?_⟩
      rcases exV_ends j (e := 2) (by omega) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, a, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        try omega
    · simp only [h1, h2, h3, if_false]
      refine ⟨by omega, ?_⟩
      rcases exV_ends j (e := v - 1) (by omega) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, a, b⟩ |
        ⟨_, _, a, b⟩ <;> try omega
  single4 v _ h4 := by
    exfalso
    rcases fbc_cases v with rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [(exV_c0 j).1] at h4; simp at h4
    · rw [(exV_c12 j h1 h2).1] at h4; simp at h4; omega
    · rw [(exV_c3 j).1] at h4; simp at h4
    · rw [(exV_cU j h1 h2).1] at h4; simp at h4
    · rw [(exV_cO j h1 h2).1] at h4; simp at h4; omega

/-! ## `V`: the skeleta (`k = j + 3`, `j ≥ 1`) -/

/-- `fa_skV1`, `fa_skV2` with the gadget `g` (root `SO(12)`). -/
def exVSk (j : Nat) (g : Skeleton) : Skeleton :=
  faAtt (faDBase (4 * (j + 3)) (2 * (j + 3) + 2) (2 * (j + 3) - 6)) g
    (faBf 12 (2 * (j + 3) - 3) (faTip (2 * (j + 3) - 6)))

theorem exV1_sk (j : Nat) : fa_skV1 (j + 3) = exVSk j ⟨[faSo 12 16], []⟩ := rfl
theorem exV2_sk (j : Nat) : fa_skV2 (j + 3) = exVSk j ⟨[faSo 12 8, faSp 4 0], [faBf 12 0 1]⟩ := rfl

theorem exB_nlen (j : Nat) :
    (faDBase (4 * (j + 3)) (2 * (j + 3) + 2) (2 * (j + 3) - 6)).nodes.length = 2 * j + 3 := by
  rw [fb_base_nlen]; omega

theorem exB_elen (j : Nat) :
    (faDBase (4 * (j + 3)) (2 * (j + 3) + 2) (2 * (j + 3) - 6)).edges.length = 2 * j + 2 := by
  rw [fb_base_elen]; omega

theorem exB_node (j : Nat) {i : Nat} (hi : i < 2 * j + 3) :
    (faDBase (4 * (j + 3)) (2 * (j + 3) + 2) (2 * (j + 3) - 6)).nodes.getD i dfltNode =
      if i = 0 then faSp (4 * (j + 3)) 0 else if i ≤ 2 then faSo (2 * (j + 3) + 2) 0
      else if (i - 3) % 2 = 0 then faSo (4 * (j + 3) - 2 * (i - 3)) 0
      else faSp (4 * (j + 3) - 2 * (i - 3) - 2) 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | h3
  · rw [fb_base_n0]; simp
  · rw [fb_base_n1]; simp
  · rw [fb_base_n2]; simp
  · obtain ⟨u, rfl⟩ : ∃ u, i = 3 + u := ⟨i - 3, by omega⟩
    rw [fb_base_nch _ _ _ (by omega)]
    simp only [show 3 + u ≠ 0 by omega, show ¬ (3 + u ≤ 2) by omega, if_false,
      show 3 + u - 3 = u by omega]

theorem exB_edge (j : Nat) {u : Nat} (hu : u < 2 * j) :
    (faDBase (4 * (j + 3)) (2 * (j + 3) + 2) (2 * (j + 3) - 6)).edges.getD (2 + u) dE =
      if u % 2 = 0 then ⟨3 + u, if u = 0 then 0 else 2 + u, .V, .F, true⟩
      else ⟨2 + u, 3 + u, .V, .F, true⟩ := by
  rw [fb_base_ech _ _ _ (by omega)]
  split
  · rw [fb_faBf (by omega)]
    congr 1; split <;> omega
  · rw [fb_faBf (by omega)]
    simp only [show u ≠ 0 by omega, if_false]
    congr 1; omega

section
variable (j : Nat) (hj : 1 ≤ j) (g : Skeleton) (r : Nat) (hg : g.nodes.getD 0 dfltNode = faSo 12 r)
include hj hg

theorem exV_kind {v : Nat} (hv : v < 2 * j + 4) :
    kindAt (exVSk j g) (fbV4τ j v) = exV_K j v := by
  change ((exVSk j g).nodes.getD (fbV4τ j v) dfltNode).k = _
  unfold exVSk
  rcases fbc_cases v with rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [show fbV4τ j 0 = 0 from rfl, fb_att_n_lt _ _ _ (by rw [exB_nlen j]; omega),
      exB_node j (by omega)]
    rw [(exV_c0 j).1]; simp [faSp]; omega
  · rw [show fbV4τ j v = v by simp [fbV4τ, h2], fb_att_n_lt _ _ _ (by rw [exB_nlen j]; omega),
      exB_node j (by omega), (exV_c12 j h1 h2).1]
    simp only [show v ≠ 0 by omega, h2, if_false, if_true, faSo]
    rw [fb_soK_D (by omega) (by omega)]; congr 2; omega
  · rw [show fbV4τ j 3 = (faDBase (4 * (j + 3)) (2 * (j + 3) + 2) (2 * (j + 3) - 6)).nodes.length + 0
      by rw [exB_nlen j]; rfl, fb_att_n_g, hg, (exV_c3 j).1]
    simp only [faSo]; rw [fb_soK_D (by omega) (by omega)]
  · rw [fbV4τ_ge (by omega),
      fb_att_n_lt _ _ _ (by rw [exB_nlen j]; omega), exB_node j (by omega),
      (exV_cU j h1 h2).1]
    simp only [show 2 * j + 6 - v ≠ 0 by omega, show ¬ (2 * j + 6 - v ≤ 2) by omega, if_false,
      show (2 * j + 6 - v - 3) % 2 ≠ 0 by omega, faSp]
    congr 2; omega
  · rw [fbV4τ_ge (by omega),
      fb_att_n_lt _ _ _ (by rw [exB_nlen j]; omega), exB_node j (by omega),
      (exV_cO j h1 h2).1]
    simp only [show 2 * j + 6 - v ≠ 0 by omega, show ¬ (2 * j + 6 - v ≤ 2) by omega, if_false,
      show (2 * j + 6 - v - 3) % 2 = 0 by omega, if_true, faSo]
    rw [fb_soK_D (by omega) (by omega)]; congr 2; omega

theorem exV_edge {e : Nat} (he : e < (exVAQ j).ne) :
    (exVSk j g).edges.getD (fbV4σ j e) dE =
      fb_edge (fbV4τ j) exV_R ((exVAQ j).edges.getD e (0, 0)) := by
  have hne := exV_ne j
  have hEl := exB_elen j
  show _ = fb_edge (fbV4τ j) exV_R ((exVAQ j).eso e, (exVAQ j).esp e)
  unfold exVSk
  rcases exV_ends j he with ⟨rfl, a, b'⟩ | ⟨rfl, a, b'⟩ | ⟨rfl, a, b'⟩ | ⟨h3, hp, a, b'⟩ |
    ⟨h3, hp, a, b'⟩ <;> rw [a, b']
  · rw [show fbV4σ j 0 = 0 from rfl, fb_att_e_lt _ _ _ (by omega), fb_base_e0, fb_faBf (by omega)]
    rfl
  · rw [show fbV4σ j 1 = 1 from rfl, fb_att_e_lt _ _ _ (by omega), fb_base_e1, fb_faBf (by omega)]
    rfl
  · rw [show fbV4σ j 2 = (faDBase (4 * (j + 3)) (2 * (j + 3) + 2) (2 * (j + 3) - 6)).edges.length
      by rw [exB_elen j]; rfl, fb_att_e_att, fb_faBf (by omega)]
    simp only [fb_edge, faTip, show 2 * (j + 3) - 6 ≠ 0 by omega, if_false]
    rw [show fbV4τ j 3 = 2 * j + 3 by simp [fbV4τ], show fbV4τ j 4 = 2 * j + 2 by
      rw [fbV4τ_ge (by omega)]; omega, show exV_R 3 = .V from rfl, show exV_R 4 = .F from rfl]
    congr 1 <;> omega
  · rw [fbV4σ_ge (by omega), show 2 * j + 4 - e = 2 + (2 * j + 2 - e) by omega,
      fb_att_e_lt _ _ _ (by rw [fb_base_elen]; omega), exB_edge j (by omega),
      if_neg (by omega)]
    simp only [fb_edge]
    rw [fbV4τ_ge (by omega), fbV4τ_ge (by omega), (exV_cO j (v := e + 2) (by omega) (by omega)).2.1,
      (exV_cU j (v := e + 1) (by omega) (by omega)).2.1]
    congr 1 <;> omega
  · rw [fbV4σ_ge (by omega), show 2 * j + 4 - e = 2 + (2 * j + 2 - e) by omega,
      fb_att_e_lt _ _ _ (by rw [fb_base_elen]; omega), exB_edge j (by omega),
      if_pos (by omega)]
    simp only [fb_edge]
    rw [fbV4τ_ge (by omega), (exV_cO j (v := e + 1) (by omega) (by omega)).2.1]
    by_cases hl : e - 3 + 1 = 2 * j
    · rw [if_pos hl, if_pos (show 2 * j + 2 - e = 0 by omega)]
      show _ = Edge.mk _ (fbV4τ j 0) _ (exV_R 0) _
      rw [show fbV4τ j 0 = 0 from rfl, show exV_R 0 = .F from rfl]
      congr 1; omega
    · rw [if_neg hl, if_neg (show 2 * j + 2 - e ≠ 0 by omega), fbV4τ_ge (by omega),
        (exV_cU j (v := e + 2) (by omega) (by omega)).2.1]
      congr 1 <;> omega

theorem exV_shape (hgl : 0 < g.nodes.length) :
    FbShape (exVSk j g) (exVAQ j) (2 * j + 4) (exV_K j) exV_R (fbV4τ j) (fbV4σ j) where
  nlen v hv := by
    unfold exVSk; rw [fb_att_nlen, exB_nlen j]; simp [fbV4τ]; split <;> (try split) <;> omega
  elen e he := by
    rw [exV_ne] at he
    unfold exVSk; rw [fb_att_elen, exB_elen j]; simp [fbV4σ]; split <;> (try split) <;> omega
  kind v hv := exV_kind j hj g r hg hv
  edge e he := exV_edge j hj g r hg he
  inj e he e' he' h := by
    rw [exV_ne] at he he'
    unfold fbV4σ at h; split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega

end

/-! ## `V` at `k = 3` -/

def exV0_rep (v : Nat) : Nat := if v = 0 then 0 else v - 1

theorem exV0_facts : FbFacts exVQ 4 (exV_K 0) exV_R (exV_ρ 0) exV0_rep where
  wf := exVQ_wf
  bnd := by decide
  kind := by decide
  role := by decide
  sd := by decide
  rep := by decide
  single4 := by
    intro v hv h4 e he e' he' h1 h2
    have hne : exVQ.ne = 3 := rfl
    rw [hne] at he he'
    have k1 : ∀ e < 3, (1 = exVQ.eso e ∨ 1 = exVQ.esp e) → e = 0 := by decide
    have k2 : ∀ e < 3, (2 = exVQ.eso e ∨ 2 = exVQ.esp e) → e = 1 := by decide
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl
    · simp [exV_K] at h4
    · rw [k1 e he h1, k1 e' he' h2]
    · rw [k2 e he h1, k2 e' he' h2]
    · simp [exV_K] at h4

theorem exV0_shape1 : FbShape (fa_skV1 3) exVQ 4 (exV_K 0) exV_R id id := by
  constructor <;> decide

theorem exV0_shape2 : FbShape (fa_skV2 3) exVQ 4 (exV_K 0) exV_R id id := by
  constructor <;> decide

/-! ## `V`: the witness -/

/-- The two `SO(12)` spinors. -/
def exSpin12 : List (List Nat) := [[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0]]

theorem exVM_irrep (χ : Bool) :
    irrepOf (.D 6) (if χ then [0, 0, 0, 0, 1, 0] else [0, 0, 0, 0, 0, 1]) = some (exVM χ) := by
  cases χ <;> rfl

/-- **A `V`-type pattern with the `SO(12)` at pattern node `3` and a `½32` in its residual.** -/
theorem ex_V_finish {s : Skeleton} {Γ : OSQ} {n : Nat} {K : Nat → Kind} {R : Nat → Rep}
    {τ σ : Nat → Nat} {ρ : Nat → Role} {rep : Nat → Nat}
    (S : FbShape s Γ n K R τ σ) (F : FbFacts Γ n K R ρ rep) (h3 : 3 < n)
    (hρ3 : ρ 3 = .soV 12) (hso : Γ.so 3 = true) (hd : Γ.dim 3 = 12)
    (W : ∀ χ, LocWitness Γ 3 (exΛ χ))
    (hok : ex_locOK (kindAt s (τ 3)) (s.nodes.getD (τ 3) dfltNode).residual exSpin12 none = true)
    (hpc : 2 * (s.nodes.getD (τ 3) dfltNode).residual ≤ budget (kindAt s (τ 3)))
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes s fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  obtain ⟨h, hm, hl, hw⟩ := ex_local hfs hff D hD (S.nlen 3 h3) hok (Or.inl hpc)
  have hw' : ∃ χ : Bool, wAt h (D.φ (τ 3)) = if χ then [0, 0, 0, 0, 1, 0] else [0, 0, 0, 0, 0, 1] := by
    simp only [exSpin12, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw
    · exact ⟨false, hw⟩
    · exact ⟨true, hw⟩
  obtain ⟨χ, hχ⟩ := hw'
  refine ex_place_loc S F hfs hff D (W χ) h3 (f0 := .D 6) (Mn := vecM 12)
    (fun f w hr => ex_role_so12 (hρ3 ▸ hr)) hm hl (Ml := exVM χ) (by rw [hχ]; exact exVM_irrep χ)
    (by cases χ <;> rfl) exVy ?_
  intro A hA
  rw [hso, hd, if_pos rfl]
  exact exV_match χ A hA

theorem exV_res (j : Nat) (g : Skeleton) (r : Nat) (hg : g.nodes.getD 0 dfltNode = faSo 12 r) :
    (exVSk j g).nodes.getD (fbV4τ j 3) dfltNode = faSo 12 r := by
  unfold exVSk
  rw [show fbV4τ j 3 = (faDBase (4 * (j + 3)) (2 * (j + 3) + 2) (2 * (j + 3) - 6)).nodes.length + 0
    by rw [exB_nlen j]; rfl, fb_att_n_g, hg]

/-- **`fa_skV1 k`, `k ≥ 3`: Higgs witness** (`SO(12) + ½S + ½C`). -/
theorem ex_V1_wit {k : Nat} (hk : 3 ≤ k) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (fa_skV1 k) fs c) :
    HasHiggsWitness fs c := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ex_V_finish exV0_shape1 exV0_facts (by decide) rfl rfl rfl exV (by decide) (by decide) hfs hff hR
  · rw [exV1_sk] at hR
    have S := exV_shape j hj ⟨[faSo 12 16], []⟩ 16 rfl (by decide)
    refine ex_V_finish S (exV_facts j hj) (by omega) (exV_c3 j).2.2.1 (exV_c3 j).2.2.2.1
      (exV_c3 j).2.2.2.2 (fun χ => exVA χ j hj) ?_ ?_ hfs hff hR
    · rw [S.kind 3 (by omega), (exV_c3 j).1, exV_res j _ 16 rfl]; decide
    · rw [S.kind 3 (by omega), (exV_c3 j).1, exV_res j _ 16 rfl]; decide

/-- **`fa_skV2 k`, `k ≥ 3`: Higgs witness** (`SO(12) + ½S[USp(4)]` or `½C`). -/
theorem ex_V2_wit {k : Nat} (hk : 3 ≤ k) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (fa_skV2 k) fs c) :
    HasHiggsWitness fs c := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ex_V_finish exV0_shape2 exV0_facts (by decide) rfl rfl rfl exV (by decide) (by decide) hfs hff hR
  · rw [exV2_sk] at hR
    have S := exV_shape j hj ⟨[faSo 12 8, faSp 4 0], [faBf 12 0 1]⟩ 8 rfl (by decide)
    refine ex_V_finish S (exV_facts j hj) (by omega) (exV_c3 j).2.2.1 (exV_c3 j).2.2.2.1
      (exV_c3 j).2.2.2.2 (fun χ => exVA χ j hj) ?_ ?_ hfs hff hR
    · rw [S.kind 3 (by omega), (exV_c3 j).1, exV_res j _ 8 rfl]; decide
    · rw [S.kind 3 (by omega), (exV_c3 j).1, exV_res j _ 8 rfl]; decide

/-! ## `W`: pattern facts (`k = j + 2`, `j ≥ 1`) -/

/-- Kinds of `exWAQ j`: centre `USp(10+4j)`, legs `SO(7+2j)`, `SO(10)`, `USp(6)`, the chain
`USp(2v)` / `SO(2v+2)` (`v ≥ 5`). -/
def exW_K (j v : Nat) : Kind :=
  if v = 0 then .fac (.C (5 + 2 * j)) else if v ≤ 2 then .fac (.B (3 + j))
  else if v = 3 then .fac (.D 5) else if v = 4 then .fac (.C 3)
  else if (v - 5) % 2 = 0 then .fac (.C v) else .fac (.D (v + 1))
def exW_R (v : Nat) : Rep := if v = 0 ∨ v = 4 ∨ (5 ≤ v ∧ (v - 5) % 2 = 0) then .F else .V
def exW_ρ (j v : Nat) : Role :=
  if v = 0 then .uspF (5 + 2 * j) else if v ≤ 2 then .soV (7 + 2 * j)
  else if v = 3 then .soV 10 else if v = 4 then .uspF 3
  else if (v - 5) % 2 = 0 then .uspF v else .soV (2 * v + 2)
def exW_rep (v : Nat) : Nat :=
  if v ≤ 1 then 0 else if v = 2 then 1 else if v ≤ 4 then 3 else 4 + 2 * ((v - 5) / 2)

theorem exW_ne (j : Nat) : (exWAQ j).ne = 4 + 2 * j := by
  show (insQ exWQ 2 5 j).ne = _; rw [insQ_ne]; rfl

theorem exW_ends (j : Nat) {e : Nat} (he : e < (exWAQ j).ne) :
    (e = 0 ∧ (exWAQ j).eso e = 1 ∧ (exWAQ j).esp e = 0) ∨
    (e = 1 ∧ (exWAQ j).eso e = 2 ∧ (exWAQ j).esp e = 0) ∨
    (e = 2 ∧ (exWAQ j).eso e = 3 ∧ (exWAQ j).esp e = 5) ∨
    (e = 3 ∧ (exWAQ j).eso e = 3 ∧ (exWAQ j).esp e = 4) ∨
    (4 ≤ e ∧ (e - 4) % 2 = 0 ∧ (exWAQ j).eso e = e + 2 ∧ (exWAQ j).esp e = e + 1) ∨
    (4 ≤ e ∧ (e - 4) % 2 = 1 ∧ (exWAQ j).eso e = e + 1 ∧
      (exWAQ j).esp e = if e - 4 + 1 = 2 * j then 0 else e + 2) := by
  have heso : ∀ e, (exWAQ j).eso e = (insQ exWQ 2 5 j).eso e := fun _ => rfl
  have hesp : ∀ e, (exWAQ j).esp e = (insQ exWQ 2 5 j).esp e := fun _ => rfl
  rw [exW_ne] at he
  rw [heso, hesp]
  have h4 : exWQ.ne = 4 := rfl
  by_cases hlt : e < 4
  · have hlt' : e < exWQ.ne := by rw [h4]; exact hlt
    rw [insQ_eso_old _ _ _ _ hlt']
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega) with rfl | rfl | rfl | rfl
    · left; rw [insQ_esp_old _ _ _ _ hlt' (by decide)]; decide
    · right; left; rw [insQ_esp_old _ _ _ _ hlt' (by decide)]; decide
    · right; right; left; rw [insQ_esp_e0 _ _ _ _ hlt']; decide
    · right; right; right; left; rw [insQ_esp_old _ _ _ _ hlt' (by decide)]; decide
  · obtain ⟨i, rfl⟩ : ∃ i, e = 4 + i := ⟨e - 4, by omega⟩
    have hi : i < 2 * j := by omega
    rw [show 4 + i = exWQ.ne + i by rw [h4], insQ_eso_new _ _ _ _ hi, insQ_esp_new _ _ _ _ hi]
    have hu : exWQ.esp 2 = 0 := rfl
    rw [hu]
    simp only [insEdge, h4]
    by_cases hp : i % 2 = 0
    · right; right; right; right; left
      simp only [hp, if_true]; refine ⟨by omega, by omega, by omega, by omega⟩
    · right; right; right; right; right
      simp only [hp, if_false]
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [show 4 + i - 4 = i by omega]
      split <;> omega

theorem exW_so_lt (j : Nat) {v : Nat} (h : v < 5) : (exWAQ j).so v = exWQ.so v := by
  show (insQ exWQ 2 5 j).so v = _
  simp only [insQ, h, if_true]

theorem exW_so_ge (j : Nat) {v : Nat} (h : ¬ v < 5) : (exWAQ j).so v = ((v - 5) % 2 == 1) := by
  show (insQ exWQ 2 5 j).so v = _
  simp only [insQ, h, if_false]

theorem exW_cases (v : Nat) : v = 0 ∨ (1 ≤ v ∧ v ≤ 2) ∨ v = 3 ∨ v = 4 ∨
    (5 ≤ v ∧ (v - 5) % 2 = 0) ∨ (5 ≤ v ∧ (v - 5) % 2 = 1) := by omega

/-- Kind, irrep, role, type and rank at a pattern node. -/
def exW_data (j v : Nat) : Kind × Rep × Role × Bool × Nat :=
  (exW_K j v, exW_R v, exW_ρ j v, (exWAQ j).so v, (exWAQ j).dim v)

theorem exW_c0 (j : Nat) : exW_data j 0 = (.fac (.C (5 + 2 * j)), .F, .uspF (5 + 2 * j), false,
    10 + 4 * j) := by
  simp only [exW_data, Prod.mk.injEq]
  exact ⟨rfl, rfl, rfl, by rw [exW_so_lt j (by omega)]; rfl, rfl⟩

theorem exW_c12 (j : Nat) {v : Nat} (h1 : 1 ≤ v) (h2 : v ≤ 2) :
    exW_data j v = (.fac (.B (3 + j)), .V, .soV (7 + 2 * j), true, 7 + 2 * j) := by
  simp only [exW_data, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [exW_K, show v ≠ 0 by omega, h2]
  · simp [exW_R, show v ≠ 0 by omega, show v ≠ 4 by omega, show ¬ 5 ≤ v by omega]
  · simp [exW_ρ, show v ≠ 0 by omega, h2]
  · rw [exW_so_lt j (by omega)]
    rcases (show v = 1 ∨ v = 2 by omega) with rfl | rfl <;> rfl
  · show exWD j v = _
    simp [exWD, show v ≠ 0 by omega]; omega

theorem exW_c3 (j : Nat) : exW_data j 3 = (.fac (.D 5), .V, .soV 10, true, 10) := by
  simp only [exW_data, Prod.mk.injEq]
  exact ⟨rfl, rfl, rfl, by rw [exW_so_lt j (by omega)]; rfl, rfl⟩

theorem exW_c4 (j : Nat) : exW_data j 4 = (.fac (.C 3), .F, .uspF 3, false, 6) := by
  simp only [exW_data, Prod.mk.injEq]
  exact ⟨rfl, rfl, rfl, by rw [exW_so_lt j (by omega)]; rfl, rfl⟩

theorem exW_cU (j : Nat) {v : Nat} (h1 : 5 ≤ v) (hp : (v - 5) % 2 = 0) :
    exW_data j v = (.fac (.C v), .F, .uspF v, false, 2 * v) := by
  simp only [exW_data, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [exW_K, show v ≠ 0 by omega, show ¬ v ≤ 2 by omega, show v ≠ 3 by omega,
      show v ≠ 4 by omega, hp]
  · simp [exW_R, h1, hp]
  · simp [exW_ρ, show v ≠ 0 by omega, show ¬ v ≤ 2 by omega, show v ≠ 3 by omega,
      show v ≠ 4 by omega, hp]
  · rw [exW_so_ge j (by omega), hp]; rfl
  · show exWD j v = _
    simp [exWD, show v ≠ 0 by omega, show v ≠ 1 by omega, show v ≠ 2 by omega,
      show v ≠ 3 by omega, show v ≠ 4 by omega, hp]; omega

theorem exW_cO (j : Nat) {v : Nat} (h1 : 5 ≤ v) (hp : (v - 5) % 2 = 1) :
    exW_data j v = (.fac (.D (v + 1)), .V, .soV (2 * v + 2), true, 2 * v + 2) := by
  simp only [exW_data, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [exW_K, show v ≠ 0 by omega, show ¬ v ≤ 2 by omega, show v ≠ 3 by omega,
      show v ≠ 4 by omega, hp]
  · simp [exW_R, show v ≠ 0 by omega, show v ≠ 4 by omega, hp]
  · simp [exW_ρ, show v ≠ 0 by omega, show ¬ v ≤ 2 by omega, show v ≠ 3 by omega,
      show v ≠ 4 by omega, hp]
  · rw [exW_so_ge j (by omega), hp]; rfl
  · show exWD j v = _
    simp [exWD, show v ≠ 0 by omega, show v ≠ 1 by omega, show v ≠ 2 by omega,
      show v ≠ 3 by omega, show v ≠ 4 by omega, hp]; omega

theorem exW_dataE {j v : Nat} {K : Kind} {R : Rep} {ρ : Role} {so : Bool} {d : Nat}
    (h : exW_data j v = (K, R, ρ, so, d)) :
    exW_K j v = K ∧ exW_R v = R ∧ exW_ρ j v = ρ ∧ (exWAQ j).so v = so ∧ (exWAQ j).dim v = d := by
  simp only [exW_data, Prod.mk.injEq] at h; exact h

/-- **Pattern facts** of `exWAQ j`, `j ≥ 1`. -/
theorem exW_facts (j : Nat) (hj : 1 ≤ j) :
    FbFacts (exWAQ j) (2 * j + 5) (exW_K j) exW_R (exW_ρ j) exW_rep where
  wf := exWAQ_wf j
  bnd e he := by
    have := exW_ne j
    rcases exW_ends j he with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ |
      ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ <;> rw [h1, h2] <;> try omega
    split <;> omega
  kind v _ := by
    rcases exW_cases v with rfl | ⟨h1, h2⟩ | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [(exW_dataE (exW_c0 j)).1]; simp
    · rw [(exW_dataE (exW_c12 j h1 h2)).1]; simp
    · rw [(exW_dataE (exW_c3 j)).1]; simp
    · rw [(exW_dataE (exW_c4 j)).1]; simp
    · rw [(exW_dataE (exW_cU j h1 h2)).1]; simp
    · rw [(exW_dataE (exW_cO j h1 h2)).1]; simp
  role v _ := by
    refine ⟨exW_ρ j v, ?_, ?_⟩
    · rcases exW_cases v with rfl | ⟨h1, h2⟩ | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨a, b, c, -⟩ := exW_dataE (exW_c0 j); rw [a, b, c]; exact fb_roleOf_CF _
      · obtain ⟨a, b, c, -⟩ := exW_dataE (exW_c12 j h1 h2); rw [a, b, c]
        rcases j with _ | j
        · omega
        · simp only [roleOf, Option.some.injEq, Role.soV.injEq]; omega
      · obtain ⟨a, b, c, -⟩ := exW_dataE (exW_c3 j); rw [a, b, c]; rfl
      · obtain ⟨a, b, c, -⟩ := exW_dataE (exW_c4 j); rw [a, b, c]; rfl
      · obtain ⟨a, b, c, -⟩ := exW_dataE (exW_cU j h1 h2); rw [a, b, c]; exact fb_roleOf_CF _
      · obtain ⟨a, b, c, -⟩ := exW_dataE (exW_cO j h1 h2); rw [a, b, c]
        simp only [roleOf, Option.some.injEq, Role.soV.injEq]; omega
    · rcases exW_cases v with rfl | ⟨h1, h2⟩ | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [(exW_dataE (exW_c0 j)).2.2.1]; rfl
      · rw [(exW_dataE (exW_c12 j h1 h2)).2.2.1]; rfl
      · rw [(exW_dataE (exW_c3 j)).2.2.1]; rfl
      · rw [(exW_dataE (exW_c4 j)).2.2.1]; rfl
      · rw [(exW_dataE (exW_cU j h1 h2)).2.2.1]; rfl
      · rw [(exW_dataE (exW_cO j h1 h2)).2.2.1]; rfl
  sd v _ := by
    rcases exW_cases v with rfl | ⟨h1, h2⟩ | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨-, -, c, d, e⟩ := exW_dataE (exW_c0 j); rw [c, d, e]
      simp only [cov_roleSD, Option.some.injEq, Prod.mk.injEq, true_and]; omega
    · obtain ⟨-, -, c, d, e⟩ := exW_dataE (exW_c12 j h1 h2); rw [c, d, e]; rfl
    · obtain ⟨-, -, c, d, e⟩ := exW_dataE (exW_c3 j); rw [c, d, e]; rfl
    · obtain ⟨-, -, c, d, e⟩ := exW_dataE (exW_c4 j); rw [c, d, e]; rfl
    · obtain ⟨-, -, c, d, e⟩ := exW_dataE (exW_cU j h1 h2); rw [c, d, e]; rfl
    · obtain ⟨-, -, c, d, e⟩ := exW_dataE (exW_cO j h1 h2); rw [c, d, e]; rfl
  rep v hv := by
    have hne := exW_ne j
    unfold exW_rep
    by_cases h1 : v ≤ 1
    · simp only [h1, if_true]
      refine ⟨by omega, ?_⟩
      rcases exW_ends j (e := 0) (by omega) with ⟨_, a, b⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ <;> try omega
    by_cases h2 : v = 2
    · subst h2
      simp only [show ¬ (2 ≤ 1) by omega, if_false, if_true]
      refine ⟨by omega, ?_⟩
      rcases exW_ends j (e := 1) (by omega) with ⟨h, _⟩ | ⟨_, a, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ <;> try omega
    by_cases h34 : v ≤ 4
    · simp only [h1, h2, h34, if_false, if_true]
      refine ⟨by omega, ?_⟩
      rcases exW_ends j (e := 3) (by omega) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, a, b⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ <;> omega
    · simp only [h1, h2, h34, if_false]
      refine ⟨by omega, ?_⟩
      rcases exW_ends j (e := 4 + 2 * ((v - 5) / 2)) (by omega) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨_, _, a, b⟩ | ⟨_, hp, a, b⟩ <;> omega
  single4 v _ h4 := by
    exfalso
    rcases exW_cases v with rfl | ⟨h1, h2⟩ | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [(exW_dataE (exW_c0 j)).1] at h4; simp at h4
    · rw [(exW_dataE (exW_c12 j h1 h2)).1] at h4; simp at h4
    · rw [(exW_dataE (exW_c3 j)).1] at h4; simp at h4
    · rw [(exW_dataE (exW_c4 j)).1] at h4; simp at h4
    · rw [(exW_dataE (exW_cU j h1 h2)).1] at h4; simp at h4
    · rw [(exW_dataE (exW_cO j h1 h2)).1] at h4; simp at h4; omega

/-! ## `W`: the skeleta (`k = j + 2`, `j ≥ 1`) -/

/-- Relabelling of `exWAQ j` into `fa_skW (j + 2)`. -/
def exWτ (j v : Nat) : Nat :=
  if v ≤ 2 then v else if v = 3 then 2 * j + 3 else if v = 4 then 2 * j + 4 else 2 * j + 7 - v
def exWσ (j e : Nat) : Nat :=
  if e ≤ 1 then e else if e = 2 then 2 * j + 2 else if e = 3 then 2 * j + 3 else 2 * j + 5 - e

theorem exWτ_ge {j v : Nat} (h : 5 ≤ v) : exWτ j v = 2 * j + 7 - v := by
  simp [exWτ, show ¬ v ≤ 2 by omega, show v ≠ 3 by omega, show v ≠ 4 by omega]

theorem exWσ_ge {j e : Nat} (h : 4 ≤ e) : exWσ j e = 2 * j + 5 - e := by
  simp [exWσ, show ¬ e ≤ 1 by omega, show e ≠ 2 by omega, show e ≠ 3 by omega]

theorem exWB_nlen (j : Nat) :
    (faDBase (4 * (j + 2) + 2) (2 * (j + 2) + 3) (2 * (j + 2) - 3)).nodes.length = 2 * j + 4 := by
  rw [fb_base_nlen]; omega

theorem exWB_elen (j : Nat) :
    (faDBase (4 * (j + 2) + 2) (2 * (j + 2) + 3) (2 * (j + 2) - 3)).edges.length = 2 * j + 3 := by
  rw [fb_base_elen]; omega

theorem exWB_node (j : Nat) {i : Nat} (hi : i < 2 * j + 4) :
    (faDBase (4 * (j + 2) + 2) (2 * (j + 2) + 3) (2 * (j + 2) - 3)).nodes.getD i dfltNode =
      if i = 0 then faSp (4 * (j + 2) + 2) 0 else if i ≤ 2 then faSo (2 * (j + 2) + 3) 0
      else if (i - 3) % 2 = 0 then faSo (4 * (j + 2) + 2 - 2 * (i - 3)) 0
      else faSp (4 * (j + 2) + 2 - 2 * (i - 3) - 2) 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | h3
  · rw [fb_base_n0]; simp
  · rw [fb_base_n1]; simp
  · rw [fb_base_n2]; simp
  · obtain ⟨u, rfl⟩ : ∃ u, i = 3 + u := ⟨i - 3, by omega⟩
    rw [fb_base_nch _ _ _ (by omega)]
    simp only [show 3 + u ≠ 0 by omega, show ¬ (3 + u ≤ 2) by omega, if_false,
      show 3 + u - 3 = u by omega]

theorem exWB_edge (j : Nat) {u : Nat} (hu : u < 2 * j + 1) :
    (faDBase (4 * (j + 2) + 2) (2 * (j + 2) + 3) (2 * (j + 2) - 3)).edges.getD (2 + u) dE =
      if u % 2 = 0 then ⟨3 + u, if u = 0 then 0 else 2 + u, .V, .F, true⟩
      else ⟨2 + u, 3 + u, .V, .F, true⟩ := by
  rw [fb_base_ech _ _ _ (by omega)]
  split
  · rw [fb_faBf (by omega)]
    congr 1; split <;> omega
  · rw [fb_faBf (by omega)]
    simp only [show u ≠ 0 by omega, if_false]
    congr 1; omega

theorem fb_soK_B {N : Nat} (h : 7 ≤ N) (ho : N % 2 = 1) : faSoK N = .fac (.B (N / 2)) := by
  unfold faSoK
  simp [show N ≠ 3 by omega, show N ≠ 4 by omega, show N ≠ 5 by omega, show N ≠ 6 by omega, ho]

theorem exW_kind (j : Nat) (hj : 1 ≤ j) {v : Nat} (hv : v < 2 * j + 5) :
    kindAt (fa_skW (j + 2)) (exWτ j v) = exW_K j v := by
  change ((fa_skW (j + 2)).nodes.getD (exWτ j v) dfltNode).k = _
  unfold fa_skW
  rcases exW_cases v with rfl | ⟨h1, h2⟩ | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [show exWτ j 0 = 0 from rfl, fb_att_n_lt _ _ _ (by rw [exWB_nlen j]; omega),
      exWB_node j (by omega), (exW_dataE (exW_c0 j)).1]
    simp [faSp]; omega
  · rw [show exWτ j v = v by simp [exWτ, h2], fb_att_n_lt _ _ _ (by rw [exWB_nlen j]; omega),
      exWB_node j (by omega), (exW_dataE (exW_c12 j h1 h2)).1]
    simp only [show v ≠ 0 by omega, h2, if_false, if_true, faSo]
    rw [fb_soK_B (by omega) (by omega)]; congr 2; omega
  · rw [show exWτ j 3 = 2 * j + 3 by simp [exWτ], fb_att_n_lt _ _ _ (by rw [exWB_nlen j]; omega),
      exWB_node j (by omega), (exW_dataE (exW_c3 j)).1]
    simp only [show 2 * j + 3 ≠ 0 by omega, show ¬ (2 * j + 3 ≤ 2) by omega, if_false,
      show (2 * j + 3 - 3) % 2 = 0 by omega, if_true, faSo]
    rw [fb_soK_D (by omega) (by omega)]; congr 2; omega
  · rw [show exWτ j 4 = (faDBase (4 * (j + 2) + 2) (2 * (j + 2) + 3) (2 * (j + 2) - 3)).nodes.length + 0
      by rw [exWB_nlen j]; simp [exWτ], fb_att_n_g, (exW_dataE (exW_c4 j)).1]; rfl
  · rw [exWτ_ge (by omega),
      fb_att_n_lt _ _ _ (by rw [exWB_nlen j]; omega), exWB_node j (by omega),
      (exW_dataE (exW_cU j h1 h2)).1]
    simp only [show 2 * j + 7 - v ≠ 0 by omega, show ¬ (2 * j + 7 - v ≤ 2) by omega, if_false,
      show (2 * j + 7 - v - 3) % 2 ≠ 0 by omega, faSp]
    congr 2; omega
  · rw [exWτ_ge (by omega),
      fb_att_n_lt _ _ _ (by rw [exWB_nlen j]; omega), exWB_node j (by omega),
      (exW_dataE (exW_cO j h1 h2)).1]
    simp only [show 2 * j + 7 - v ≠ 0 by omega, show ¬ (2 * j + 7 - v ≤ 2) by omega, if_false,
      show (2 * j + 7 - v - 3) % 2 = 0 by omega, if_true, faSo]
    rw [fb_soK_D (by omega) (by omega)]; congr 2; omega

theorem exW_edge (j : Nat) (hj : 1 ≤ j) {e : Nat} (he : e < (exWAQ j).ne) :
    (fa_skW (j + 2)).edges.getD (exWσ j e) dE =
      fb_edge (exWτ j) exW_R ((exWAQ j).edges.getD e (0, 0)) := by
  have hne := exW_ne j
  have hEl := exWB_elen j
  show _ = fb_edge (exWτ j) exW_R ((exWAQ j).eso e, (exWAQ j).esp e)
  unfold fa_skW
  rcases exW_ends j he with ⟨rfl, a, b'⟩ | ⟨rfl, a, b'⟩ | ⟨rfl, a, b'⟩ | ⟨rfl, a, b'⟩ |
    ⟨h3, hp, a, b'⟩ | ⟨h3, hp, a, b'⟩ <;> rw [a, b']
  · rw [show exWσ j 0 = 0 from rfl, fb_att_e_lt _ _ _ (by omega), fb_base_e0, fb_faBf (by omega)]
    rfl
  · rw [show exWσ j 1 = 1 from rfl, fb_att_e_lt _ _ _ (by omega), fb_base_e1, fb_faBf (by omega)]
    rfl
  · rw [show exWσ j 2 = 2 + 2 * j by simp [exWσ]; omega,
      fb_att_e_lt _ _ _ (by omega), exWB_edge j (by omega), if_pos (by omega),
      if_neg (by omega)]
    simp only [fb_edge]
    rw [show exWτ j 3 = 2 * j + 3 by simp [exWτ], exWτ_ge (by omega),
      show exW_R 3 = .V from rfl, show exW_R 5 = .F from rfl]
    congr 1 <;> omega
  · rw [show exWσ j 3 = (faDBase (4 * (j + 2) + 2) (2 * (j + 2) + 3) (2 * (j + 2) - 3)).edges.length
      by rw [exWB_elen j]; simp [exWσ], fb_att_e_att, fb_faBf (by omega)]
    simp only [fb_edge, faTip, show 2 * (j + 2) - 3 ≠ 0 by omega, if_false]
    rw [show exWτ j 3 = 2 * j + 3 by simp [exWτ], show exWτ j 4 = 2 * j + 4 by simp [exWτ],
      show exW_R 3 = .V from rfl, show exW_R 4 = .F from rfl]
    congr 1 <;> omega
  · rw [exWσ_ge (by omega), show 2 * j + 5 - e = 2 + (2 * j + 3 - e) by omega,
      fb_att_e_lt _ _ _ (by rw [fb_base_elen]; omega), exWB_edge j (by omega),
      if_neg (by omega)]
    simp only [fb_edge]
    rw [exWτ_ge (by omega), exWτ_ge (by omega), (exW_dataE (exW_cO j (v := e + 2) (by omega) (by omega))).2.1,
      (exW_dataE (exW_cU j (v := e + 1) (by omega) (by omega))).2.1]
    congr 1 <;> omega
  · rw [exWσ_ge (by omega), show 2 * j + 5 - e = 2 + (2 * j + 3 - e) by omega,
      fb_att_e_lt _ _ _ (by rw [fb_base_elen]; omega), exWB_edge j (by omega),
      if_pos (by omega)]
    simp only [fb_edge]
    rw [exWτ_ge (by omega), (exW_dataE (exW_cO j (v := e + 1) (by omega) (by omega))).2.1]
    by_cases hl : e - 4 + 1 = 2 * j
    · rw [if_pos hl, if_pos (show 2 * j + 3 - e = 0 by omega)]
      show _ = Edge.mk _ (exWτ j 0) _ (exW_R 0) _
      rw [show exWτ j 0 = 0 from rfl, show exW_R 0 = .F from rfl]
      congr 1; omega
    · rw [if_neg hl, if_neg (show 2 * j + 3 - e ≠ 0 by omega), exWτ_ge (by omega),
        (exW_dataE (exW_cU j (v := e + 2) (by omega) (by omega))).2.1]
      congr 1 <;> omega

theorem exW_shape (j : Nat) (hj : 1 ≤ j) :
    FbShape (fa_skW (j + 2)) (exWAQ j) (2 * j + 5) (exW_K j) exW_R (exWτ j) (exWσ j) where
  nlen v hv := by
    unfold fa_skW; rw [fb_att_nlen, exWB_nlen j]; simp [exWτ]
    split <;> (try split) <;> (try split) <;> omega
  elen e he := by
    rw [exW_ne] at he
    unfold fa_skW; rw [fb_att_elen, exWB_elen j]; simp [exWσ]
    split <;> (try split) <;> (try split) <;> omega
  kind v hv := exW_kind j hj hv
  edge e he := exW_edge j hj he
  inj e he e' he' h := by
    rw [exW_ne] at he he'
    unfold exWσ at h
    split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
      (try split at h) <;> omega

/-! ## `W` at `k = 2` -/

def exW0_rep (v : Nat) : Nat := if v ≤ 1 then 0 else if v = 2 then 1 else 3

theorem exW0_facts : FbFacts exWQ 5 (exW_K 0) exW_R (exW_ρ 0) exW0_rep where
  wf := exWQ_wf
  bnd := by decide
  kind := by decide
  role := by decide
  sd := by decide
  rep := by decide
  single4 v hv h4 := by
    exfalso
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
      simp [exW_K] at h4

theorem exW0_shape : FbShape (fa_skW 2) exWQ 5 (exW_K 0) exW_R id id := by
  constructor <;> decide

/-! ## `W`: the witness -/

/-- **A `W`-type pattern with the `USp(6)` at pattern node `4` and `½6 + ½14′` in its residual.** -/
theorem ex_W_finish {s : Skeleton} {Γ : OSQ} {n : Nat} {K : Nat → Kind} {R : Nat → Rep}
    {τ σ : Nat → Nat} {ρ : Nat → Role} {rep : Nat → Nat}
    (S : FbShape s Γ n K R τ σ) (F : FbFacts Γ n K R ρ rep) (h4 : 4 < n)
    (hρ4 : ρ 4 = .uspF 3) (hso : Γ.so 4 = false) (hd : Γ.dim 4 = 6)
    (W : LocWitness Γ 4 exΛW)
    (hok : ex_locOK (kindAt s (τ 4)) (s.nodes.getD (τ 4) dfltNode).residual [[0, 0, 1]]
      (some [1, 0, 0]) = true)
    (hpc : 2 * (s.nodes.getD (τ 4) dfltNode).residual ≤ budget (kindAt s (τ 4)))
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes s fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  obtain ⟨h, hm, hl, hw⟩ := ex_local hfs hff D hD (S.nlen 4 h4) hok (Or.inl hpc)
  have hw' : wAt h (D.φ (τ 4)) = [0, 0, 1] := by
    simpa using hw
  refine ex_place_loc S F hfs hff D W h4 (f0 := .C 3) (Mn := spM 3)
    (fun f w hr => ex_role_usp6 (hρ4 ▸ hr)) hm hl (Ml := lam3M) (by rw [hw']; rfl)
    rfl exWy ?_
  intro A hA
  rw [hso, hd, if_neg (by decide)]
  exact exW_match A hA

/-- **`fa_skW k`, `k ≥ 2`: Higgs witness** (`SO(10)[USp(6) + ½□ + ½14′]`). -/
theorem ex_W_wit {k : Nat} (hk : 2 ≤ k) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (fa_skW k) fs c) :
    HasHiggsWitness fs c := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ex_W_finish exW0_shape exW0_facts (by decide) rfl rfl rfl exW (by decide) (by decide) hfs hff hR
  · have S := exW_shape j hj
    have c4 := exW_dataE (exW_c4 j)
    refine ex_W_finish S (exW_facts j hj) (by omega) c4.2.2.1 c4.2.2.2.1 c4.2.2.2.2
      (exWA j hj) ?_ ?_ hfs hff hR
    all_goals
      rw [S.kind 4 (by omega), c4.1]
      have : (fa_skW (j + 2)).nodes.getD (exWτ j 4) dfltNode = faSp 6 6 := by
        unfold fa_skW
        rw [show exWτ j 4 = (faDBase (4 * (j + 2) + 2) (2 * (j + 2) + 3) (2 * (j + 2) - 3)).nodes.length + 0
          by rw [exWB_nlen j]; simp [exWτ], fb_att_n_g]; rfl
      rw [this]; decide

end N2.HU
