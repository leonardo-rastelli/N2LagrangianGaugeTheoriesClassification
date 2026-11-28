import N2Classification.Higgsless.Mixed.EtSplit
import N2Classification.Higgsless.Cover.ADEEtilde

/-!
# Regular `Ẽ` skeleta with triality-mixed `SO(8)` nodes (`mxe_`)

* `TreeCtx.mxe_excl`: in a regular (`ade_EtReg`) realised `Ẽ₆,₇,₈` skeleton, an `SO(8)` node sits
  at a pattern vertex with `δ ≤ 2`, or at the `δ = 3` leaf of `Ẽ₈` (`mxeAl`).  For `δ = 4` the
  load of the `SO(8)` exceeds its budget (`∑ 4δ_b = 32 > 24`); for a non-leaf `δ = 3` vertex the
  load is saturated, so the `δ = 2` neighbour is a `USp(4)`, whose budget forces the next (leaf)
  neighbour to be an `SU(2)` with adjoint role, whose budget is then exceeded (`16 > 8`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- The pattern vertices that may carry an `SO(8)` node in a regular realisation. -/
def mxeAl6 : List Nat := [1, 2, 3, 4, 5, 6]
def mxeAl7 : List Nat := [1, 3, 4, 6, 7]
def mxeAl8 : List Nat := [1, 3, 7, 8]

namespace TreeCtx

theorem mxe_ends_symm {s : Skeleton} {P : Pattern} (C : TreeCtx s P) {e a b : Nat} (h : C.Ends e a b) : C.Ends e b a := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

theorem mxe_ends_of {s : Skeleton} {P : Pattern} (C : TreeCtx s P) {e a b : Nat} (h : pE P e = (a, b)) : C.Ends e a b := by
  unfold Ends; rw [h]; exact Or.inl ⟨rfl, rfl⟩

variable {s : Skeleton} {P : Pattern} (C : TreeCtx s P)
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
include D hfs hff

/-- The view of an edge between two non-`so4` vertices. -/
theorem mxe_view {e a b : Nat} (hreg : ade_EtReg s P C.vs) (he : e < P.edges.length)
    (h : C.Ends e a b) : ∃ ρ σ, roleOf (C.K a) (C.Rp e a) = some ρ ∧
      roleOf (C.K b) (C.Rp e b) = some σ ∧ (ade_SD ρ).isSome ∧ (ade_SD σ).isSome ∧
      roleSO σ = !roleSO ρ ∧ C.Cn e a = ell (C.K a) (C.Rp e a) * roleDim σ ∧
      2 * P.δ b ≤ roleDim σ ∧ 2 * P.δ a ≤ roleDim ρ ∧
      ((roleSO σ = true → (C.K b = .fac (.A 1) ∧ C.Rp e b = .adj ∧ σ = .soV 3) ∨ 5 ≤ roleDim σ)) := by
  obtain ⟨hso4, -, hdim⟩ := hreg
  have hl := Ends.lt C he h
  obtain ⟨-, -, F3⟩ := C.view D hfs hff he h
  obtain ⟨ρ, σ, r1, r2, s1, s2, so, ct, -, -, -, ⟨c1, -⟩⟩ := F3 (hso4 a hl.1) (hso4 b hl.2)
  exact ⟨ρ, σ, r1, r2, s1, s2, so, ct,
    hdim b hl.2 _ (C.ks_lt e he) (Ends.inc C he (C.mxe_ends_symm h)) σ r2,
    hdim a hl.1 _ (C.ks_lt e he) (Ends.inc C he h) ρ r1, c1⟩

/-- At an `SO(8)` end the cost of an edge is twice the `USp` rank of the other end. -/
theorem mxe_d4_edge {e a b : Nat} (hreg : ade_EtReg s P C.vs) (he : e < P.edges.length)
    (h : C.Ends e a b) (hK : C.K a = .fac (.D 4)) : ∃ σ, roleOf (C.K b) (C.Rp e b) = some σ ∧
      roleSO σ = false ∧ C.Cn e a = 2 * roleDim σ ∧ 2 * P.δ b ≤ roleDim σ := by
  obtain ⟨ρ, σ, r1, r2, -, -, so, ct, d1, -, -⟩ := C.mxe_view D hfs hff hreg he h
  have hV : C.Rp e a = .V := by
    revert r1; rw [hK]; cases C.Rp e a <;> simp [roleOf]
  have hρ : ρ = .soV 8 := by rw [hK, hV] at r1; simp [roleOf] at r1; exact r1.symm
  refine ⟨σ, r2, ?_, ?_, d1⟩
  · rw [so, hρ]; simp [roleSO, ade_SD, cov_roleSD]
  · rw [ct, hK, hV]; rfl

/-- The load at a pattern vertex bounds the costs of distinct pattern edges there. -/
theorem mxe_load (hb : budgetOK s = true) {a : Nat} (ha : a < P.m) (es : List Nat)
    (hnd : es.Nodup) (hlt : ∀ e ∈ es, e < P.edges.length) :
    (es.map fun e => C.Cn e a).sum ≤ budget (C.K a) :=
  Nat.le_trans (C.load_ge (C.vx a) es hnd hlt) (C.load_le_budget hb ha)

/-- **`δ = 4`**: an `SO(8)` vertex whose neighbours have `∑ δ > 6` is impossible. -/
theorem mxe_excl2 (hb : budgetOK s = true) (hreg : ade_EtReg s P C.vs) {a b1 b2 e1 e2 : Nat}
    (ha : a < P.m) (he1 : e1 < P.edges.length) (he2 : e2 < P.edges.length) (hne : e1 ≠ e2)
    (h1 : C.Ends e1 a b1) (h2 : C.Ends e2 a b2) (hK : C.K a = .fac (.D 4))
    (hδ : 6 < P.δ b1 + P.δ b2) : False := by
  obtain ⟨_, -, -, c1, d1⟩ := C.mxe_d4_edge D hfs hff hreg he1 h1 hK
  obtain ⟨_, -, -, c2, d2⟩ := C.mxe_d4_edge D hfs hff hreg he2 h2 hK
  have := C.mxe_load D hfs hff hb ha [e1, e2] (by simp [hne])
    (by intro e he; simp at he; rcases he with rfl | rfl <;> assumption)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hK] at this
  simp [budget] at this; omega

theorem mxe_excl3 (hb : budgetOK s = true) (hreg : ade_EtReg s P C.vs) {a b1 b2 b3 e1 e2 e3 : Nat}
    (ha : a < P.m) (he1 : e1 < P.edges.length) (he2 : e2 < P.edges.length)
    (he3 : e3 < P.edges.length) (hnd : [e1, e2, e3].Nodup)
    (h1 : C.Ends e1 a b1) (h2 : C.Ends e2 a b2) (h3 : C.Ends e3 a b3) (hK : C.K a = .fac (.D 4))
    (hδ : 6 < P.δ b1 + P.δ b2 + P.δ b3) : False := by
  obtain ⟨_, -, -, c1, d1⟩ := C.mxe_d4_edge D hfs hff hreg he1 h1 hK
  obtain ⟨_, -, -, c2, d2⟩ := C.mxe_d4_edge D hfs hff hreg he2 h2 hK
  obtain ⟨_, -, -, c3, d3⟩ := C.mxe_d4_edge D hfs hff hreg he3 h3 hK
  have := C.mxe_load D hfs hff hb ha [e1, e2, e3] hnd
    (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;> assumption)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hK] at this
  simp [budget] at this; omega

/-- **The chain `SO(8) – USp(4) – leaf`**: if the `USp` neighbour `b` of an `SO(8)` vertex has
rank `4` and its other neighbour is `c`, the budgets of `b` and `c` are exceeded. -/
theorem mxe_chain4 (hb : budgetOK s = true) (hreg : ade_EtReg s P C.vs) {a b cc e2 e3 : Nat}
    (he2 : e2 < P.edges.length) (he3 : e3 < P.edges.length) (hne : e2 ≠ e3)
    (h2 : C.Ends e2 a b) (h3 : C.Ends e3 b cc) (hK : C.K a = .fac (.D 4)) {σ : Role}
    (hσ : roleOf (C.K b) (C.Rp e2 b) = some σ) (hd : roleDim σ ≤ 4) (hd4 : 4 ≤ roleDim σ) :
    False := by
  obtain ⟨σ', r2, so2, -, -⟩ := C.mxe_d4_edge D hfs hff hreg he2 h2 hK
  rw [hσ] at r2; cases r2
  have hl2 := Ends.lt C he2 h2
  have hl3 := Ends.lt C he3 h3
  obtain ⟨ρ', τ, r1', -, -, -, so', ct', -, -, cτ⟩ := C.mxe_view D hfs hff hreg he3 h3
  have hsame : ρ' = σ := by
    have := hreg.2.1 (C.vx b) (C.ks e3) (C.ks e2) (C.ks_lt e3 he3) (C.ks_lt e2 he2)
      (Ends.inc C he3 h3) (Ends.inc C he2 (C.mxe_ends_symm h2))
    have e1 : roleOf (C.K b) (C.Rp e3 b) = roleOf (C.K b) (C.Rp e2 b) := this
    rw [r1', hσ] at e1; cases e1; rfl
  subst hsame
  -- `b` is a `USp(4)`
  have hb4 : C.K b = .fac (.C 2) ∧ ρ' = .uspF 2 := by
    rcases ade_roleOf_inv r1' with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨n, hk, -, rfl⟩ | ⟨-, -, rfl⟩ |
      ⟨n, hk, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨n, -, -, rfl⟩ | ⟨n, -, -, rfl⟩ | ⟨-, -, rfl⟩
    all_goals first
      | (simp [roleSO, ade_SD, cov_roleSD] at so2; done)
      | skip
    · exfalso
      by_cases h2' : n + 1 = 2
      · rw [h2'] at hd4; simp [roleDim, ade_SD] at hd4
      · have : ade_SD (.suF (n + 1)) = none := by
          unfold ade_SD; split
          · rename_i h; simp at h; omega
          · simp [cov_roleSD]
        simp [roleDim, this] at hd4
    · have : n = 2 := by simp [roleDim, ade_SD, cov_roleSD] at hd hd4; omega
      subst this; exact ⟨hk, rfl⟩
  obtain ⟨hKb, rfl⟩ := hb4
  have hF2 : C.Rp e2 b = .F := by
    revert hσ; rw [hKb]; cases C.Rp e2 b <;> simp [roleOf]
  have hF3 : C.Rp e3 b = .F := by
    revert r1'; rw [hKb]; cases C.Rp e3 b <;> simp [roleOf]
  -- costs at `b`
  obtain ⟨-, ρa, -, ra, -, -, -, cta, -, -, -⟩ :=
    C.mxe_view D hfs hff hreg he2 (C.mxe_ends_symm h2)
  have hρa : ρa = .soV 8 := by
    have hV : C.Rp e2 a = .V := by revert ra; rw [hK]; cases C.Rp e2 a <;> simp [roleOf]
    rw [hK, hV] at ra; simp [roleOf] at ra; exact ra.symm
  have lb := C.mxe_load D hfs hff hb hl2.2 [e2, e3] (by simp [hne])
    (by intro e he; simp at he; rcases he with rfl | rfl <;> assumption)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at lb
  rw [cta, ct', hKb, hF2, hF3, hρa] at lb
  have r8 : roleDim (.soV 8) = 8 := rfl
  have b12 : budget (.fac (.C 2)) = 12 := rfl
  have l1 : ell (.fac (.C 2)) .F = 1 := rfl
  rw [r8, b12, l1] at lb
  -- `τ` is an `SO`-type role of dimension `≤ 4`: the adjoint of an `SU(2)`
  have hso : roleSO τ = true := by rw [so']; simp [roleSO, ade_SD, cov_roleSD]
  rcases cτ hso with ⟨hKc, hadj, rfl⟩ | h5
  · obtain ⟨-, σb, -, rb, -, -, -, ctc, -, -, -⟩ :=
      C.mxe_view D hfs hff hreg he3 (C.mxe_ends_symm h3)
    rw [hKb, hF3] at rb; simp [roleOf] at rb; subst rb
    have lc := C.mxe_load D hfs hff hb hl3.2 [e3] (by simp)
      (by intro e he; simp at he; subst he; assumption)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at lc
    rw [ctc, hKc, hadj] at lc
    have r4 : roleDim (.uspF 2) = 4 := rfl
    have b8 : budget (.fac (.A 1)) = 8 := rfl
    have l4 : ell (.fac (.A 1)) .adj = 4 := rfl
    rw [r4, b8, l4] at lc; omega
  · omega

/-- A non-leaf `δ = 3` vertex of degree 2 (neighbour ranks `≥ 2δ`, `∑ δ = 6`). -/
theorem mxe_excl_ch2 (hb : budgetOK s = true) (hreg : ade_EtReg s P C.vs) {a b1 b2 cc e1 e2 e3 : Nat}
    (ha : a < P.m) (he1 : e1 < P.edges.length) (he2 : e2 < P.edges.length)
    (he3 : e3 < P.edges.length) (h12 : e1 ≠ e2) (h23 : e2 ≠ e3)
    (h1 : C.Ends e1 a b1) (h2 : C.Ends e2 a b2) (h3 : C.Ends e3 b2 cc) (hK : C.K a = .fac (.D 4))
    (hδ : P.δ b1 + P.δ b2 = 6) (hδ2 : P.δ b2 = 2) : False := by
  obtain ⟨_, -, -, c1, d1⟩ := C.mxe_d4_edge D hfs hff hreg he1 h1 hK
  obtain ⟨σ, r2, -, c2, d2⟩ := C.mxe_d4_edge D hfs hff hreg he2 h2 hK
  have := C.mxe_load D hfs hff hb ha [e1, e2] (by simp [h12])
    (by intro e he; simp at he; rcases he with rfl | rfl <;> assumption)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hK] at this
  simp [budget] at this
  exact C.mxe_chain4 D hfs hff hb hreg he2 he3 h23 h2 h3 hK r2 (by omega) (by omega)

theorem mxe_excl_ch3 (hb : budgetOK s = true) (hreg : ade_EtReg s P C.vs)
    {a b1 b2 b3 cc e1 e2 e3 e4 : Nat}
    (ha : a < P.m) (he1 : e1 < P.edges.length) (he2 : e2 < P.edges.length)
    (he3 : e3 < P.edges.length) (he4 : e4 < P.edges.length) (hnd : [e1, e2, e3].Nodup)
    (h14 : e1 ≠ e4)
    (h1 : C.Ends e1 a b1) (h2 : C.Ends e2 a b2) (h3 : C.Ends e3 a b3) (h4 : C.Ends e4 b1 cc)
    (hK : C.K a = .fac (.D 4)) (hδ : P.δ b1 = 2 ∧ P.δ b2 = 2 ∧ P.δ b3 = 2) : False := by
  obtain ⟨σ, r1, -, c1, d1⟩ := C.mxe_d4_edge D hfs hff hreg he1 h1 hK
  obtain ⟨_, -, -, c2, d2⟩ := C.mxe_d4_edge D hfs hff hreg he2 h2 hK
  obtain ⟨_, -, -, c3, d3⟩ := C.mxe_d4_edge D hfs hff hreg he3 h3 hK
  have := C.mxe_load D hfs hff hb ha [e1, e2, e3] hnd
    (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;> assumption)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hK] at this
  simp [budget] at this
  exact C.mxe_chain4 D hfs hff hb hreg he1 he4 h14 h1 h4 hK r1 (by omega) (by omega)

/-- `δ ≤ 4` at an `SO(8)` vertex. -/
theorem mxe_excl_big (hreg : ade_EtReg s P C.vs) {a b e : Nat} (he : e < P.edges.length)
    (h : C.Ends e a b) (hK : C.K a = .fac (.D 4)) : P.δ a ≤ 4 := by
  obtain ⟨ρ, -, r1, -, -, -, -, -, -, dρ, -⟩ := C.mxe_view D hfs hff hreg he h
  have hV : C.Rp e a = .V := by revert r1; rw [hK]; cases C.Rp e a <;> simp [roleOf]
  rw [hK, hV] at r1; simp [roleOf] at r1; subst r1
  simp [roleDim, ade_SD, cov_roleSD] at dρ; omega

end TreeCtx

section
variable {s : Skeleton} {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true)
include D hfs hff hb

theorem mxe_excl6 (C : TreeCtx s e6t) (hreg : ade_EtReg s e6t C.vs) {a : Nat} (ha : a < 7)
    (hK : C.K a = .fac (.D 4)) : a ∈ mxeAl6 := by
  rcases (by omega : a = 0 ∨ 0 < a) with rfl | h
  · exact (C.mxe_excl_ch3 D hfs hff hb hreg (a := 0) (b1 := 1) (b2 := 3) (b3 := 5) (cc := 2)
      (e1 := 0) (e2 := 2) (e3 := 4) (e4 := 1) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (C.mxe_ends_of (by decide)) (C.mxe_ends_of (by decide))
      (C.mxe_ends_of (by decide)) (C.mxe_ends_of (by decide)) hK (by decide)).elim
  · simp [mxeAl6]; omega

theorem mxe_excl7 (C : TreeCtx s e7t) (hreg : ade_EtReg s e7t C.vs) {a : Nat} (ha : a < 8)
    (hK : C.K a = .fac (.D 4)) : a ∈ mxeAl7 := by
  rcases (by omega : a = 0 ∨ a = 2 ∨ a = 5 ∨ (a ≠ 0 ∧ a ≠ 2 ∧ a ≠ 5)) with rfl | rfl | rfl | h
  · exact (C.mxe_excl3 D hfs hff hb hreg (a := 0) (b1 := 1) (b2 := 2) (b3 := 5) (e1 := 0) (e2 := 1)
      (e3 := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
      (C.mxe_ends_of (by decide)) (C.mxe_ends_of (by decide)) (C.mxe_ends_of (by decide)) hK
      (by decide)).elim
  · exact (C.mxe_excl_ch2 D hfs hff hb hreg (a := 2) (b1 := 0) (b2 := 3) (cc := 4) (e1 := 1) (e2 := 2)
      (e3 := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (C.mxe_ends_symm (C.mxe_ends_of (by decide))) (C.mxe_ends_of (by decide))
      (C.mxe_ends_of (by decide)) hK (by decide) (by decide)).elim
  · exact (C.mxe_excl_ch2 D hfs hff hb hreg (a := 5) (b1 := 0) (b2 := 6) (cc := 7) (e1 := 4) (e2 := 5)
      (e3 := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (C.mxe_ends_symm (C.mxe_ends_of (by decide))) (C.mxe_ends_of (by decide))
      (C.mxe_ends_of (by decide)) hK (by decide) (by decide)).elim
  · simp [mxeAl7]; omega

theorem mxe_excl8 (C : TreeCtx s e8t) (hreg : ade_EtReg s e8t C.vs) {a : Nat} (ha : a < 9)
    (hK : C.K a = .fac (.D 4)) : a ∈ mxeAl8 := by
  rcases (by omega : a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨
      (a ≠ 0 ∧ a ≠ 2 ∧ a ≠ 4 ∧ a ≠ 5 ∧ a ≠ 6)) with rfl | rfl | rfl | rfl | rfl | h
  · have := C.mxe_excl_big D hfs hff hreg (b := 1) (e := 0) (by decide) (C.mxe_ends_of (by decide)) hK
    exact absurd this (by decide)
  · exact (C.mxe_excl2 D hfs hff hb hreg (a := 2) (b1 := 0) (b2 := 3) (e1 := 1) (e2 := 2)
      (by decide) (by decide) (by decide) (by decide)
      (C.mxe_ends_symm (C.mxe_ends_of (by decide))) (C.mxe_ends_of (by decide)) hK
      (by decide)).elim
  · have := C.mxe_excl_big D hfs hff hreg (b := 0) (e := 3) (by decide)
      (C.mxe_ends_symm (C.mxe_ends_of (by decide))) hK
    exact absurd this (by decide)
  · exact (C.mxe_excl2 D hfs hff hb hreg (a := 5) (b1 := 4) (b2 := 6) (e1 := 4) (e2 := 5)
      (by decide) (by decide) (by decide) (by decide)
      (C.mxe_ends_symm (C.mxe_ends_of (by decide))) (C.mxe_ends_of (by decide)) hK
      (by decide)).elim
  · exact (C.mxe_excl_ch2 D hfs hff hb hreg (a := 6) (b1 := 5) (b2 := 7) (cc := 8) (e1 := 5) (e2 := 6)
      (e3 := 7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (C.mxe_ends_symm (C.mxe_ends_of (by decide))) (C.mxe_ends_of (by decide))
      (C.mxe_ends_of (by decide)) hK (by decide) (by decide)).elim
  · simp [mxeAl8]; omega

end

end N2.HU
