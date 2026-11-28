import N2Classification.Higgsless.Affine.Bridge

/-!
# Clean labels along a realised affine tree (`aff_`)

`aff_role_tab`: the label/dimension/index/budget table of the orthosymplectic roles.
`aff_edge_lab`: the cost of a pattern edge at an end bounds the label of the other end.
`aff_vertex_lab`: at every pattern vertex, `∑_{b ∼ a} (Y_b + 1) ≤ 2 Y_a + 4` (`Y = aff_lab`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- `USp`-type kinds (`SU(2)`, `USp(2n)`). -/
def aff_sp : Kind → Bool
  | .fac (.A 1) => true
  | .fac (.C _) => true
  | _ => false

/-- The kinds that can carry an orthosymplectic role. -/
def AffValid (K : Kind) : Prop :=
  K = .fac (.A 1) ∨ K = .fac (.A 3) ∨ K = .fac .G2 ∨ K = .so4 ∨
    (∃ n, 2 ≤ n ∧ (K = .fac (.B n) ∨ K = .fac (.C n))) ∨ (∃ n, 4 ≤ n ∧ K = .fac (.D n))

theorem aff_budget_lab {K : Kind} (hK : AffValid K) :
    (aff_sp K = true → budget K = 2 * aff_lab K + 4) ∧
    (aff_sp K = false → budget K = 4 * aff_lab K) ∧ 2 ≤ aff_lab K := by
  rcases hK with rfl | rfl | rfl | rfl | ⟨n, hn, rfl | rfl⟩ | ⟨n, hn, rfl⟩
  all_goals first
    | (refine ⟨fun h => ?_, fun h => ?_, ?_⟩ <;> simp_all [aff_sp, budget, aff_lab] <;> omega)
    | skip

/-- **Role table.** -/
theorem aff_role_tab {K : Kind} {r : Rep} {ρ : Role} (h : roleOf K r = some ρ)
    (hs : (ade_SD ρ).isSome) (hadm : ∀ g, K = .fac g → g.Adm) :
    aff_lab K + (if roleSO ρ then 1 else 0) ≤ roleDim ρ ∧
    (roleSO ρ = false → ell K r = 1) ∧ (roleSO ρ = true → 2 ≤ ell K r) ∧
    (aff_sp K = false → roleSO ρ = true) ∧ r ∈ aff_reps K ∧ AffValid K := by
  rcases ade_roleOf_inv h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ |
    ⟨n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨by simp [aff_lab, roleSO, roleDim, ade_SD, cov_roleSD], by simp [roleSO, ade_SD, cov_roleSD],
      fun _ => by simp [ell], fun h => by simp [aff_sp] at h, by simp [aff_reps], Or.inl rfl⟩
  · refine ⟨by simp [aff_lab, roleSO, roleDim, ade_SD, cov_roleSD], by simp [roleSO, ade_SD, cov_roleSD],
      fun _ => by simp [ell], fun _ => by simp [roleSO, ade_SD, cov_roleSD], by simp [aff_reps],
      Or.inr (Or.inl rfl)⟩
  · by_cases h2 : n = 1
    · subst h2
      refine ⟨by simp [aff_lab, roleSO, roleDim, ade_SD], fun _ => by simp [ell],
        fun h => by simp [roleSO, ade_SD] at h, fun h => by simp [aff_sp] at h, by simp [aff_reps],
        Or.inl rfl⟩
    · have : ade_SD (.suF (n + 1)) = none := by
        unfold ade_SD; split
        · rename_i h; simp at h; omega
        · rfl
      rw [this] at hs; simp at hs
  · refine ⟨by simp [aff_lab, roleSO, roleDim, ade_SD, cov_roleSD], by simp [roleSO, ade_SD, cov_roleSD],
      fun _ => by simp [ell], fun h => by simp [aff_sp] at h, by simp [aff_reps],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, Nat.le_refl _, Or.inr rfl⟩))))⟩
  · have := hadm _ rfl; simp [Factor.Adm] at this
    refine ⟨by simp [aff_lab, roleSO, roleDim, ade_SD, cov_roleSD], fun _ => by simp [ell],
      fun h => by simp [roleSO, ade_SD, cov_roleSD] at h, fun h => by simp [aff_sp] at h, ?_,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, this, Or.inr rfl⟩))))⟩
    unfold aff_reps; split <;> simp_all
  · refine ⟨by simp [aff_lab, roleSO, roleDim, ade_SD, cov_roleSD], by simp [roleSO, ade_SD, cov_roleSD],
      fun _ => by simp [ell], fun _ => by simp [roleSO, ade_SD, cov_roleSD], by simp [aff_reps],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨3, by omega, Or.inl rfl⟩))))⟩
  · have := hadm _ rfl; simp [Factor.Adm] at this
    refine ⟨by simp [aff_lab, roleSO, roleDim, ade_SD, cov_roleSD] <;> omega,
      by simp [roleSO, ade_SD, cov_roleSD], fun _ => by simp [ell],
      fun _ => by simp [roleSO, ade_SD, cov_roleSD], ?_,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, this, Or.inl rfl⟩))))⟩
    unfold aff_reps; split <;> simp_all
  · have := hadm _ rfl; simp [Factor.Adm] at this
    refine ⟨by simp [aff_lab, roleSO, roleDim, ade_SD, cov_roleSD] <;> omega,
      by simp [roleSO, ade_SD, cov_roleSD], fun _ => by simp [ell],
      fun _ => by simp [roleSO, ade_SD, cov_roleSD], by simp [aff_reps],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, this, rfl⟩))))⟩
  · refine ⟨by simp [aff_lab, roleSO, roleDim, ade_SD, cov_roleSD], by simp [roleSO, ade_SD, cov_roleSD],
      fun _ => by simp [ell], fun _ => by simp [roleSO, ade_SD, cov_roleSD], by simp [aff_reps],
      Or.inr (Or.inr (Or.inl rfl))⟩

theorem aff_eok_so4 {ku : Kind} {ru rv : Rep} (h : aff_eok ku ru .so4 rv = true) :
    ku = .fac (.C 2) ∧ ru = .F ∧ rv = .V := by
  unfold aff_eok aff_s4 aff_role at h
  simp only [roleOf, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (⟨⟨⟨h1, h2⟩, -⟩, h4⟩ | ⟨⟨⟨h1, -⟩, -⟩, -⟩) | h
  · refine ⟨?_, h2, h4⟩
    unfold aff_isC2 at h1; split at h1 <;> simp_all
  · simp [aff_isC2] at h1
  · split at h <;> simp_all

theorem aff_reps_role {K : Kind} {r : Rep} (h : r ∈ aff_reps K) (hK : K ≠ .so4) :
    ∃ ρ, roleOf K r = some ρ ∧ (ade_SD ρ).isSome := by
  unfold aff_reps at h
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
    (try rcases h with rfl | rfl) <;> (try subst h) <;>
    first | exact absurd rfl hK | simp [roleOf, ade_SD, cov_roleSD]
  all_goals (rename_i n _ _; cases n <;> simp_all [roleOf, ade_SD, cov_roleSD])

theorem aff_reps_two {K : Kind} {r r' : Rep} (h : r ∈ aff_reps K) (h' : r' ∈ aff_reps K)
    (hne : r ≠ r') : aff_lab K ≤ 5 := by
  unfold aff_reps at h h'
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h h' <;>
    (try (rcases h with rfl | rfl)) <;> (try (rcases h' with rfl | rfl)) <;>
    (try subst h) <;> (try subst h') <;> simp_all [aff_lab]

/-- The other end of edge `e` at `a`. -/
def aff_oth (sp : AffSpec) (e a : Nat) : Nat := if (sp.eE e).1 = a then (sp.eE e).2 else (sp.eE e).1

theorem aff_lsum_add1 {α : Type} (f : α → Nat) : ∀ l : List α,
    lsum (l.map fun x => f x + 1) = lsum (l.map f) + l.length
  | [] => rfl
  | x :: l => by simp only [List.map_cons, lsum, List.length_cons, aff_lsum_add1 f l]; omega

theorem aff_lsum_mul2 {α : Type} (f : α → Nat) : ∀ l : List α,
    lsum (l.map fun x => 2 * f x) = 2 * lsum (l.map f)
  | [] => rfl
  | x :: l => by simp only [List.map_cons, lsum, aff_lsum_mul2 f l]; omega

namespace TreeCtx
variable {s : Skeleton} {P : Pattern} (C : TreeCtx s P)
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
include D hfs hff

theorem aff_no_so4_so4 {e : Nat} (he : e < P.edges.length) :
    ¬ (C.K (pE P e).1 = .so4 ∧ C.K (pE P e).2 = .so4) := by
  intro ⟨h1, h2⟩
  have := (aff_sedge D hfs hff (C.ks_lt e he) (C.sE_half he)).2
  rcases C.sE_ends he with ⟨ha, -⟩ | ⟨ha, -⟩
  · exact this (by unfold sE at ha; rw [ha]; exact h1)
  · exact this (by unfold sE at ha; rw [ha]; exact h2)

/-- The orientation-free validity of a pattern edge. -/
theorem aff_eok_pat {e : Nat} (he : e < P.edges.length) :
    aff_eok (C.K (pE P e).1) (C.Rp e (pE P e).1) (C.K (pE P e).2) (C.Rp e (pE P e).2) = true := by
  have h := (aff_sedge D hfs hff (C.ks_lt e he) (C.sE_half he)).1
  have hne := C.vx_ne he
  unfold K Rp
  rcases C.sE_ends he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [C.crep_a he h1, C.crep_b he h2]
    unfold sE at h1 h2; rw [← h1, ← h2]; exact h
  · rw [C.crep_b he h2, C.crep_a he h1, aff_eok_symm]
    unfold sE at h1 h2; rw [← h1, ← h2]; exact h

/-- **Edge view in labels.** -/
theorem aff_edge_lab {e a b : Nat} (he : e < P.edges.length) (h : C.Ends e a b) :
    AffValid (C.K a) ∧ C.Rp e a ∈ aff_reps (C.K a) ∧
    (aff_sp (C.K a) = true → aff_lab (C.K b) + 1 ≤ C.Cn e a) ∧
    (aff_sp (C.K a) = false → 2 * aff_lab (C.K b) ≤ C.Cn e a) := by
  have hl := Ends.lt C he h
  have adm : ∀ x, x < P.m → ∀ g, C.K x = .fac g → g.Adm :=
    fun x hx g hg => ade_kind_adm D hfs (C.vx_lt hx) hg
  have hss : ¬ (C.K a = .so4 ∧ C.K b = .so4) := by
    have := C.aff_no_so4_so4 D hfs hff he
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · exact fun ⟨x, y⟩ => this ⟨y, x⟩
  obtain ⟨F1, F2, F3⟩ := C.view D hfs hff he h
  have hbsym : C.Ends e b a := by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩
  obtain ⟨-, F2b, -⟩ := C.view D hfs hff he hbsym
  by_cases ha4 : C.K a = .so4
  · have hb4 : C.K b ≠ .so4 := fun h' => hss ⟨ha4, h'⟩
    obtain ⟨kb, -, -⟩ := F2b hb4 ha4
    have h8 := F1 ha4
    -- the irrep at the `so4` end
    have hrep : C.Rp e a = .V := by
      have := C.aff_eok_pat D hfs hff he
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [ha4, aff_eok_symm] at this; exact (aff_eok_so4 this).2.2
      · rw [ha4] at this; exact (aff_eok_so4 this).2.2
    refine ⟨by rw [ha4]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))), by rw [ha4, hrep]; simp [aff_reps],
      fun hs => by rw [ha4] at hs; simp [aff_sp] at hs, fun _ => ?_⟩
    rw [kb]; simp only [aff_lab]; omega
  · by_cases hb4 : C.K b = .so4
    · obtain ⟨ka, ra, cn⟩ := F2 ha4 hb4
      refine ⟨by rw [ka]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, Nat.le_refl _, Or.inr rfl⟩)))),
        by rw [ka, ra]; simp [aff_reps], fun _ => ?_, fun hs => by rw [ka] at hs; simp [aff_sp] at hs⟩
      rw [hb4, cn]; simp [aff_lab]
    · obtain ⟨ρ, σ, r1, r2, s1, s2, so, ct, -⟩ := F3 ha4 hb4
      obtain ⟨ta1, ta2, ta3, ta4, ta5, ta6⟩ := aff_role_tab r1 s1 (adm a hl.1)
      obtain ⟨tb1, -, -, -, -, tb6⟩ := aff_role_tab r2 s2 (adm b hl.2)
      have lb := (aff_budget_lab tb6).2.2
      refine ⟨ta6, ta5, fun hsp => ?_, fun hsp => ?_⟩
      · rw [ct]
        cases hρ : roleSO ρ
        · rw [ta2 hρ]; rw [hρ] at so; rw [so] at tb1; simp at tb1; omega
        · have := ta3 hρ; rw [hρ] at so; rw [so] at tb1; simp at tb1
          have := Nat.mul_le_mul this tb1
          omega
      · rw [ct]
        have hρ := ta4 hsp
        have := ta3 hρ; rw [hρ] at so; rw [so] at tb1; simp at tb1
        have := Nat.mul_le_mul this tb1
        omega

/-- **Vertex inequality in labels.** -/
theorem aff_vertex_lab (hb : budgetOK s = true) (sp : AffSpec) (hE : sp.E = P.edges)
    (hm : sp.m = P.m) (h1 : sp.okB = true) (h2 : sp.ok2 = true) {a : Nat} (ha : a < P.m)
    (hl4 : (sp.adj.getD a []).length ≤ 4) (hne : sp.adj.getD a [] ≠ []) :
    lsum ((sp.adj.getD a []).map fun e => aff_lab (C.K (aff_oth sp e a)) + 1) ≤
      2 * aff_lab (C.K a) + 4 := by
  obtain ⟨-, -, -, -, -, hnd, hinc⟩ := sp.ok_of h1
  obtain ⟨-, hlt, -, -, -⟩ := AffSpec.ok2_of h2
  have hee : ∀ e, sp.eE e = pE P e := fun e => by unfold AffSpec.eE pE; rw [hE]
  have hlen : sp.E.length = P.edges.length := by rw [hE]
  have ha' : a < sp.m := by rw [hm]; exact ha
  have hEnds : ∀ e ∈ sp.adj.getD a [], e < P.edges.length ∧ C.Ends e a (aff_oth sp e a) := by
    intro e he
    refine ⟨hlen ▸ hlt a ha' e he, ?_⟩
    unfold aff_oth Ends; rw [hee]
    rcases hinc a ha' e he with h | h <;> rw [hee] at h
    · rw [if_pos h]; exact Or.inl ⟨h.symm, rfl⟩
    · by_cases h' : (pE P e).1 = a
      · rw [if_pos h']; exact Or.inl ⟨h'.symm, rfl⟩
      · rw [if_neg h']; exact Or.inr ⟨h.symm, rfl⟩
  have F := fun e (he : e ∈ sp.adj.getD a []) =>
    C.aff_edge_lab D hfs hff (hEnds e he).1 (hEnds e he).2
  obtain ⟨e0, he0⟩ : ∃ e, e ∈ sp.adj.getD a [] := by
    cases h : sp.adj.getD a [] with
    | nil => exact absurd h hne
    | cons x _ => exact ⟨x, by simp⟩
  have hval := (F e0 he0).1
  have hload := C.load_ge (C.vx a) (sp.adj.getD a []) (hnd a ha') (fun e he => (hEnds e he).1)
  have hbud := C.load_le_budget hb ha
  have hsum : lsum ((sp.adj.getD a []).map fun e => C.Cn e a) ≤ budget (C.K a) := by
    rw [aff_lsum_sum]; unfold Cn; exact Nat.le_trans hload hbud
  obtain ⟨bs, bo, -⟩ := aff_budget_lab hval
  cases hsp : aff_sp (C.K a)
  · have := aff_lsum_le (fun e => 2 * aff_lab (C.K (aff_oth sp e a))) (fun e => C.Cn e a) _
      (fun e he => (F e he).2.2.2 hsp)
    rw [aff_lsum_mul2] at this
    rw [aff_lsum_add1]
    have := bo hsp
    omega
  · have := aff_lsum_le (fun e => aff_lab (C.K (aff_oth sp e a)) + 1) (fun e => C.Cn e a) _
      (fun e he => (F e he).2.2.1 hsp)
    have := bs hsp
    omega

end TreeCtx

end N2.HU
