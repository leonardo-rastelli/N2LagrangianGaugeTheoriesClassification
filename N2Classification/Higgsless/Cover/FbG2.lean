import N2Classification.Higgsless.Cover.FinIrrPl
import N2Classification.Higgsless.Cover.FbSpinC

/-!
# Family (3): `USp(8)+½𝟖[G₂]` ends, every `m = 8 + 4k` (`fb_`)

`USp(m)[SO((m+4)/2)², SO(m)[USp(m−4)[⋯ SO(12)[USp(8)+½𝟖[G₂]]]]]`.  Its extended graph (the `½𝟖`
drawn as an `SO(1)` leaf, `G₂` through its `𝟕` as an `SO(7)` leaf) is the affine `D̃_{2k+4}`:
the `G₂` node plays the role `g2F`, an orthosymplectic role of type `SO`, dimension `7`
(`ade_SD`, `RoleModel` `rm_G2`: `𝔤₂ ⊂ 𝔰𝔬(7)`, so an `SO(7)`-flat point is `G₂`-flat).  Hence the
member carries a `D̃` placement `FirPl` (`fir_DtPlaced`) and `fir_DtPlaced_wit` applies.  The
`D̃` placements of `scripts/higgsless_finirr/firpl_cov.py` excluded `G₂` and the `SO(7)` spinor;
`scripts/finB/firpl_ext.py` allows them and places 11 rows of the open list (these, and the two
stars below).

**Pattern numbering** (that of `dtilde (2k)`): path `0 … 2k` (`USp(m)`, `SO(m)`, …, `SO(12)`, `USp(8)`;
node `a` is `USp(8 + 4k − 2a)` for `a` even, `SO(10 + 4k − 2a)` for `a` odd), legs `2k+1, 2k+2`
(`SO(6+2k)`), `2k+3` the `G₂`; the virtual leaf `2k+4` is the `½𝟖` (residual `1` at node `2k`).

* `fb_g2_shape`: every skeleton with this shape (`FbG2Shape`, any node numbering, other
  nodes/edges arbitrary) and every flavor-free `D4Uniform` realisation has a Higgs witness
  (`k ≥ 1`); `fb_g2_pl`: the placed `D̃`.  Applied to `fa_skV3` in `Cover/FbFam.lean`.
* `fb_g2star_placed` (`m = 8`): `USp(8)+½𝟖[G₂, SU(4), SU(4)]`;
  `fb_u10star_placed`: `USp(10)+½𝟏𝟎[SO(7), SO(7)_S, SO(8)[SU(2)]]` (the `SO(7)_S` as an `SO(8)`
  leaf, role `so7S`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- Kinds (`k ≥ 1`). -/
def g2K (k v : Nat) : Kind :=
  if v ≤ 2 * k then (if v % 2 = 0 then .fac (.C (4 + 2 * k - v)) else .fac (.D (5 + 2 * k - v)))
  else if v ≤ 2 * k + 2 then .fac (.D (3 + k)) else .fac .G2

/-- Irreps. -/
def g2R (k v : Nat) : Rep :=
  if v ≤ 2 * k then (if v % 2 = 0 then .F else .V) else if v ≤ 2 * k + 2 then .V else .seven

/-- Roles. -/
def g2ρ (k v : Nat) : Role :=
  if v ≤ 2 * k then (if v % 2 = 0 then .uspF (4 + 2 * k - v) else .soV (10 + 4 * k - 2 * v))
  else if v ≤ 2 * k + 2 then .soV (6 + 2 * k) else .g2F

/-- The skeleton edge of the pattern edge `p`, nodes relabelled by `nd`, oriented by `f`. -/
def g2E (k : Nat) (nd : Nat → Nat) (f : Bool) (p : Nat × Nat) : Edge :=
  if f then ⟨nd p.1, nd p.2, g2R k p.1, g2R k p.2, true⟩
  else ⟨nd p.2, nd p.1, g2R k p.2, g2R k p.1, true⟩

/-- **The shape of family (3)**: the real vertices `v < 2k + 4` of `D̃_{2k}` at the nodes `nd v`
(kinds `g2K k v`), the real pattern edges (`e ≠ 3`; edge `3` is the virtual `½□` leaf) at the
skeleton edges `sk e`, oriented by `fw e`, and the residual `½□` at the `USp(8)` (`nd (2k)`). -/
structure FbG2Shape (s : Skeleton) (k : Nat) (nd sk : Nat → Nat) (fw : Nat → Bool) : Prop where
  nlen : ∀ v < 2 * k + 4, nd v < s.nodes.length
  ndinj : ∀ v < 2 * k + 4, ∀ v' < 2 * k + 4, nd v = nd v' → v = v'
  kind : ∀ v < 2 * k + 4, kindAt s (nd v) = g2K k v
  elen : ∀ e < 2 * k + 4, e ≠ 3 → sk e < s.edges.length
  edge : ∀ e < 2 * k + 4, e ≠ 3 → s.edges.getD (sk e) dE = g2E k nd (fw e) (pE (dtilde (2 * k)) e)
  res : (s.nodes.getD (nd (2 * k)) dfltNode).residual = 1

theorem g2_vertex (k : Nat) (hk : 1 ≤ k) {v : Nat} (hv : v < 2 * k + 4) :
    roleOf (g2K k v) (g2R k v) = some (g2ρ k v) ∧ g2K k v ≠ .so4 ∧
    (g2K k v = .fac (.D 4) → 2 * k < v) ∧
    (ade_SD (g2ρ k v)).isSome ∧ roleSO (g2ρ k v) = dtT false (2 * k) v ∧
    dtD false (2 * k) v ≤ roleDim (g2ρ k v) := by
  have hdtD : dtD false (2 * k) v = if v ≤ 2 * k then 2 else 1 := by
    simp [dtD]
  rw [hdtD]
  by_cases hp : v ≤ 2 * k
  · by_cases he : v % 2 = 0
    · simp only [g2K, g2R, g2ρ, hp, he, if_true]
      refine ⟨fb_roleOf_CF _, by simp, by simp, rfl, ?_, ?_⟩
      · simp [dtT, hp, he, roleSO, ade_SD, cov_roleSD]
      · simp [roleDim, ade_SD, cov_roleSD] <;> omega
    · simp only [g2K, g2R, g2ρ, hp, he, if_true, if_false]
      refine ⟨?_, by simp, ?_, rfl, ?_, ?_⟩
      · simp only [roleOf, Option.some.injEq, Role.soV.injEq]; omega
      · intro h; simp at h; omega
      · simp [dtT, hp, he, roleSO, ade_SD, cov_roleSD]
      · simp [roleDim, ade_SD, cov_roleSD] <;> omega
  · by_cases hl : v ≤ 2 * k + 2
    · simp only [g2K, g2R, g2ρ, hp, hl, if_true, if_false]
      refine ⟨?_, by simp, fun _ => by omega, rfl, ?_, ?_⟩
      · simp only [roleOf, Option.some.injEq, Role.soV.injEq]; omega
      · simp [dtT, hp, hl, roleSO, ade_SD, cov_roleSD] <;> omega
      · simp [roleDim, ade_SD, cov_roleSD] <;> omega
    · simp only [g2K, g2R, g2ρ, hp, hl, if_false]
      refine ⟨rfl, by simp, by simp, rfl, ?_, ?_⟩
      · simp [dtT, hp, hl, roleSO, ade_SD, cov_roleSD] <;> omega
      · simp [roleDim, ade_SD, cov_roleSD]

/-- The chain data. -/
def FbG2Shape.dt {s : Skeleton} {k : Nat} {nd sk : Nat → Nat} {fw : Nat → Bool}
    (S : FbG2Shape s k nd sk fw) (hk : 1 ≤ k) : FirDt s false (2 * k) where
  nd := nd
  virt v := v == 2 * k + 4
  sk := sk
  fw := fw
  ρ := g2ρ k
  vleaf v _ h := by
    have : v = 2 * k + 4 := by simpa using h
    subst this
    simp [dtD, dtT]
  node v hv h := by
    have hv' : v < 2 * k + 4 := by
      have : v ≠ 2 * k + 4 := by simpa using h
      omega
    refine ⟨S.nlen v hv', ?_⟩
    rw [S.kind v hv']; exact (g2_vertex k hk hv').2.1
  ndinj v hv v' hv' h h' e := by
    have a : v ≠ 2 * k + 4 := by simpa using h
    have b : v' ≠ 2 * k + 4 := by simpa using h'
    exact S.ndinj v (by omega) v' (by omega) e
  sd v hv h := by
    have hv' : v < 2 * k + 4 := by
      have : v ≠ 2 * k + 4 := by simpa using h
      omega
    exact (g2_vertex k hk hv').2.2.2
  edge e he h1 h2 := by
    have h1' : (pE (dtilde (2 * k)) e).1 ≠ 2 * k + 4 := by simpa using h1
    have h2' : (pE (dtilde (2 * k)) e).2 ≠ 2 * k + 4 := by simpa using h2
    have hr : (pE (dtilde (2 * k)) e).1 < 2 * k + 4 ∧ (pE (dtilde (2 * k)) e).2 < 2 * k + 4 := by
      rcases fir_dt_ends (2 * k) he with ⟨_, hp⟩ | ⟨_, hp⟩ <;> rw [hp] at h1' h2' ⊢ <;>
        simp only at h1' h2' ⊢ <;> (try split) <;> (try split at h2') <;> omega
    have he3 : e ≠ 3 := by
      intro h; subst h; rw [dt_pE_leaf _ (by omega)] at h1'; simp at h1'
    refine ⟨S.elen e he he3, by rw [S.edge e he he3]; unfold g2E; split <;> rfl, ?_⟩
    rw [S.edge e he he3]
    have r1 := (g2_vertex k hk hr.1).1
    have r2 := (g2_vertex k hk hr.2).1
    unfold EdgeOK g2E
    cases fw e
    · simp only [Bool.false_eq_true, if_false]
      refine ⟨trivial, trivial, ?_, ?_⟩
      · rw [S.kind _ hr.1]; exact r1
      · rw [S.kind _ hr.2]; exact r2
    · simp only [if_true]
      refine ⟨trivial, trivial, ?_, ?_⟩
      · rw [S.kind _ hr.1]; exact r1
      · rw [S.kind _ hr.2]; exact r2
  leaf j hj h := by
    have hj3 : j = 3 := by
      have : 2 * k + 1 + j = 2 * k + 4 := by simpa using h
      omega
    subst hj3
    simp only [show ¬ (3 < 2) by omega, if_false]
    rw [S.res, S.kind _ (by omega)]
    simp only [g2K, g2ρ, Nat.le_refl, Nat.mul_mod_right, if_true,
      show 4 + 2 * k - 2 * k = 4 by omega]
    decide
  vone j hj j' hj' h h' _ := by
    have a : 2 * k + 1 + j = 2 * k + 4 := by simpa using h
    have b : 2 * k + 1 + j' = 2 * k + 4 := by simpa using h'
    omega

/-- **Family (3), every `m = 8 + 4k ≥ 12`, on every shaped skeleton: Higgs witness** (through
the placed `D̃_{2k}`; local uniformity from `D4Uniform`). -/
theorem fb_g2_shape {s : Skeleton} (k : Nat) (hk : 1 ≤ k) {nd sk : Nat → Nat} {fw : Nat → Bool}
    (S : FbG2Shape s k nd sk fw) {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hU : D4Uniform fs c) (hR : Realizes s fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  exact fir_dt_witness' (S.dt hk).toPl hfs hff D hD ((S.dt hk).toPl.uni_of D hU)

/-- **Family (3) in every realisation**: no path vertex of the placed `D̃_{2k}` is an `SO(8)`
(`g2_vertex`), so no uniformity is needed. -/
theorem fb_g2_shape0 {s : Skeleton} (k : Nat) (hk : 1 ≤ k) {nd sk : Nat → Nat} {fw : Nat → Bool}
    (S : FbG2Shape s k nd sk fw) {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes s fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  refine fir_dt_witness' (S.dt hk).toPl hfs hff D hD ((S.dt hk).toPl.uni_dtNoD4 D ?_)
  intro v hv h4
  have h4' : kindAt s (nd v) = .fac (.D 4) := h4
  rw [S.kind v (by omega)] at h4'
  have := (g2_vertex k hk (v := v) (by omega)).2.2.1 h4'
  omega

/-- The same, as a placed `D̃` (for `fir_DtPlaced`). -/
theorem fb_g2_pl {s : Skeleton} (k : Nat) (hk : 1 ≤ k) {nd sk : Nat → Nat} {fw : Nat → Bool}
    (S : FbG2Shape s k nd sk fw) {fs : List Factor} {c : List SHyper} (hU : D4Uniform fs c)
    (hR : Realizes s fs c) : ∃ (F : FirPl s (dtilde (2 * k)) (dtT false (2 * k)) (dtD false (2 * k)))
      (D : RealData s fs c), D.ResEq ∧ F.Uni D := by
  obtain ⟨D, hD⟩ := tk_realData hR
  exact ⟨(S.dt hk).toPl, D, hD, (S.dt hk).toPl.uni_of D hU⟩

/-! ## The stars `D̃₄` -/

/-- **Local uniformity** when every real `SO(8)` vertex lies on one real pattern edge. -/
theorem FirPl.uni_single {s : Skeleton} {P : Pattern} {t : Nat → Bool} {d : Nat → Nat}
    (F : FirPl s P t d) {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
    (h : ∀ v < P.m, F.virt v = false → kindAt s (F.nd v) = .fac (.D 4) →
      ∀ e < P.edges.length, ∀ e' < P.edges.length, ((pE P e).1 = v ∨ (pE P e).2 = v) →
        ((pE P e').1 = v ∨ (pE P e').2 = v) → e = e') : F.Uni D := by
  intro e he e' he' a1 a2 _ _ v hv hv' h4
  have hvm : v < P.m := by
    rcases hv with rfl | rfl
    · exact (F.rng e he).1
    · exact (F.rng e he).2
  have hvr : F.virt v = false := by
    rcases hv with rfl | rfl
    · exact a1
    · exact a2
  have hn := (F.node v hvm hvr).1
  have hk4 := D.kind _ hn (D.φ (F.nd v)) (self_mem_nodeFacs _)
  rw [h4] at hk4
  have hK : kindAt s (F.nd v) = .fac (.D 4) := by
    cases hkv : kindAt s (F.nd v) with
    | so4 => rw [hkv] at hk4; exact absurd hk4 (by simp [KindOK])
    | fac g =>
      rw [hkv] at hk4
      obtain ⟨_, h1 | ⟨_, h2⟩⟩ := hk4
      · rw [h1]
      · cases h2
  rw [h v hvm hvr hK e he e' he' hv hv']

/-- `USp(8)+½𝟖[G₂, SU(4), SU(4)]` (`m = 8` of family (3)). -/
def fb_g2StarSk : Skeleton :=
  ⟨[fb_node (.fac (.C 4)) 8 1, fb_node (.fac (.A 3)) 4 0, fb_node (.fac (.A 3)) 4 0,
    fb_node (.fac .G2) 5 0],
   [⟨1, 0, .L2, .F, true⟩, ⟨2, 0, .L2, .F, true⟩, ⟨3, 0, .seven, .F, true⟩]⟩

/-- `USp(10)+½𝟏𝟎[SO(7), SO(7)_S, SO(8)[SU(2)]]`. -/
def fb_u10StarSk : Skeleton :=
  ⟨[fb_node (.fac (.C 5)) 10 1, fb_node (.fac (.B 3)) 5 0, fb_node (.fac (.B 3)) 5 0,
    fb_node (.fac (.D 4)) 6 0, fb_node (.fac (.A 1)) 2 0],
   [⟨1, 0, .V, .F, true⟩, ⟨2, 0, .S, .F, true⟩, ⟨3, 0, .V, .F, true⟩, ⟨3, 4, .V, .F, true⟩]⟩

/-- Star chain data: centre `0`, real leaves `1, 2, 3`, virtual leaf `4` (the `½□`). -/
def fb_starDt (s : Skeleton) (ρ : Nat → Role)
    (h1 : ∀ v < 4, v < s.nodes.length ∧ kindAt s v ≠ .so4)
    (h2 : ∀ v < 4, (ade_SD (ρ v)).isSome ∧ roleSO (ρ v) = dtT false 0 v ∧ dtD false 0 v ≤ roleDim (ρ v))
    (h3 : ∀ e < 3, e < s.edges.length ∧ (s.edges.getD e dE).half = true ∧
      (s.edges.getD e dE).a = e + 1 ∧ (s.edges.getD e dE).b = 0 ∧
      roleOf (kindAt s (e + 1)) (s.edges.getD e dE).ra = some (ρ (e + 1)) ∧
      roleOf (kindAt s 0) (s.edges.getD e dE).rb = some (ρ 0))
    (h4 : leafRole (kindAt s 0) = some (ρ 0) ∧
      tk_leafOK (kindAt s 0) (s.nodes.getD 0 dfltNode).residual = true) :
    FirDt s false 0 where
  nd := id
  virt v := v == 4
  sk := id
  fw _ := true
  ρ := ρ
  vleaf v _ h := by
    have : v = 4 := by simpa using h
    subst this; decide
  node v hv h := by
    have : v ≠ 4 := by simpa using h
    exact h1 v (by omega)
  ndinj _ _ _ _ _ _ h := h
  sd v hv h := by
    have : v ≠ 4 := by simpa using h
    exact h2 v (by omega)
  edge e he a1 a2 := by
    rcases fir_dt_ends 0 he with ⟨he4, hp⟩ | ⟨he4, _⟩
    · rw [hp] at a1 ⊢
      have he3 : e < 3 := by
        have : 0 + 1 + e ≠ 4 := by
          have a1' : (0 + 1 + e == 4) = false := a1
          simpa using a1'
        omega
      obtain ⟨x1, x2, x3, x4, x5, x6⟩ := h3 e he3
      refine ⟨x1, x2, ?_⟩
      simp only [EdgeOK, if_true, id, show (if e < 2 then 0 else 0) = 0 by split <;> rfl]
      refine ⟨by rw [x3]; omega, x4, ?_, ?_⟩
      · rw [x3, show 0 + 1 + e = e + 1 by omega]; exact x5
      · rw [x4]; exact x6
    · omega
  leaf j hj h := by
    simp only [id, show (if j < 2 then 0 else 0) = 0 by split <;> rfl]
    exact h4
  vone j hj j' hj' h h' _ := by
    have a : 0 + 1 + j = 4 := by simpa using h
    have b : 0 + 1 + j' = 4 := by simpa using h'
    omega

/-- **`USp(8)+½𝟖[G₂, SU(4), SU(4)]`: Higgs witness** (placed `D̃₄` star). -/
theorem fb_g2Star_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes fb_g2StarSk fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  let C := fb_starDt fb_g2StarSk (fun v => ([.uspF 4, .soV 6, .soV 6, .g2F] : List Role).getD v .g2F)
    (by decide) (by decide) (by decide) (by decide)
  have hk4 : ∀ v < 5, kindAt fb_g2StarSk v ≠ .fac (.D 4) := by decide
  exact fir_dt_witness' C.toPl hfs hff D hD (C.toPl.uni_single D (by
    intro v hv _ hk
    exact absurd hk (hk4 v hv)))

/-- **`USp(10)+½𝟏𝟎[SO(7), SO(7)_S, SO(8)[SU(2)]]`: Higgs witness** (placed `D̃₄` star, the
`SO(7)_S` leaf with role `so7S`). -/
theorem fb_u10Star_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes fb_u10StarSk fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  let C := fb_starDt fb_u10StarSk (fun v => ([.uspF 5, .soV 7, .so7S, .soV 8] : List Role).getD v .g2F)
    (by decide) (by decide) (by decide) (by decide)
  have hk4 : ∀ v < 5, kindAt fb_u10StarSk v = .fac (.D 4) → v = 3 := by decide
  exact fir_dt_witness' C.toPl hfs hff D hD (C.toPl.uni_single D (by
    intro v hv _ hk e he e' he' hve hve'
    rw [dt_len] at he he'
    have hv3 : v = 3 := hk4 v hv hk
    subst hv3
    rcases fir_dt_ends 0 he with ⟨_, hp⟩ | ⟨_, hp⟩ <;> rcases fir_dt_ends 0 he' with ⟨_, hp'⟩ | ⟨_, hp'⟩ <;>
      rw [hp] at hve <;> rw [hp'] at hve' <;> simp at hve hve' <;> omega))

end N2.HU
