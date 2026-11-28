import N2Classification.Higgsless.Arms.Run

/-!
# Segments of a tree context (`seg_`)

The path lemmas of `Arms/Path.lean`, `Arms/Large.lean` for an arbitrary tree context
`C : TreeCtx s P`.  An `ArmSeg C n` is a sequence of pattern vertices `av 0, …, av n` joined by
pattern edges `ae 0, …, ae (n − 1)`, with the node equation of a degree-two vertex at the interior
vertices `0 < i < n`.  Nothing is assumed at the two ends: `av 0` may be the centre of a `D`
shape, `av n` the end of an arm.

* `gen_edge_large`, `gen_res_large`: an edge and the residual at a vertex of label `≥ 22`;
* `ArmSeg.conc`: concavity of the label-scale slopes `dd` at interior large vertices;
* `ArmSeg.bdyL`, `bdyR`, `endN`: the slopes at the boundary of a large interval;
* `ArmSeg.two_of_slopes`: a drop of the slope by `≥ 2` along a large stretch gives two interior
  `USp` vertices with a `½□`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

namespace TreeCtx
variable {s : Skeleton} {P : Pattern} (C : TreeCtx s P)

/-- The residual at pattern vertex `a`. -/
def gres (a : Nat) : Nat := (s.nodes.getD (C.vx a) dfltNode).residual
/-- The role at pattern vertex `a` on edge `e`. -/
def grl (e a : Nat) : Option Role := roleOf (C.K a) (C.Rp e a)
/-- Its label-scale value. -/
def gzz (e a : Nat) : Int := arm_z ((C.grl e a).getD (.uspF 1))

theorem gen_ends_symm {e a b : Nat} (h : C.Ends e a b) : C.Ends e b a := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
include D hfs hff

omit hff in
theorem gen_adm {a : Nat} (ha : a < P.m) : ∀ g, C.K a = .fac g → g.Adm :=
  fun _ hg => ade_kind_adm D hfs (C.vx_lt ha) hg

/-- Roles at the two ends of an edge between non-`so4` vertices. -/
theorem gen_role_some {e a b : Nat} (he : e < P.edges.length) (h : C.Ends e a b)
    (ha : C.K a ≠ .so4) (hb : C.K b ≠ .so4) :
    ∃ ρ σ, C.grl e a = some ρ ∧ C.grl e b = some σ ∧ roleSO σ = !roleSO ρ := by
  obtain ⟨-, -, F3⟩ := C.view D hfs hff he h
  obtain ⟨ρ, σ, r1, r2, -, -, so, -⟩ := F3 ha hb
  exact ⟨ρ, σ, r1, r2, so⟩

/-- **An edge at a large vertex.** -/
theorem gen_edge_large {e a b : Nat} (he : e < P.edges.length) (h : C.Ends e a b)
    (hY : 22 ≤ aff_lab (C.K a)) :
    C.K b ≠ .so4 ∧ C.gzz e a = aff_lab (C.K a) ∧
    (∃ σ, C.grl e b = some σ ∧ roleSO σ = aff_sp (C.K a)) ∧
    C.Rp e a = (if aff_sp (C.K a) then .F else .V) ∧
    C.grl e a = roleOf (C.K a) (if aff_sp (C.K a) then .F else .V) ∧
    ((aff_sp (C.K a) = true ∧ (C.Cn e a : Int) = C.gzz e b + 2 ∧
        budget (C.K a) = 2 * aff_lab (C.K a) + 4 ∧ leafRole (C.K a) = C.grl e a ∧
        ∀ r, r ≤ 1 → clLeafOK (C.K a) r = true ∨ r = 0) ∨
     (aff_sp (C.K a) = false ∧ (C.Cn e a : Int) = 2 * C.gzz e b ∧
        budget (C.K a) = 4 * aff_lab (C.K a))) := by
  have hl := Ends.lt C he h
  obtain ⟨-, F2, F3⟩ := C.view D hfs hff he h
  have ha4 : C.K a ≠ .so4 := fun h4 => by rw [h4] at hY; simp [aff_lab] at hY
  have hb4 : C.K b ≠ .so4 := by
    intro h4
    obtain ⟨hk, -, -⟩ := F2 ha4 h4
    rw [hk] at hY; simp [aff_lab] at hY
  obtain ⟨ρ, σ, r1, r2, s1, s2, so, ct, -⟩ := F3 ha4 hb4
  obtain ⟨z1, hk⟩ := arm_large_role r1 s1 (C.gen_adm D hfs hl.1) hY
  have hzz : C.gzz e a = aff_lab (C.K a) := by unfold gzz grl; rw [r1]; exact z1
  have hzb : C.gzz e b = arm_z σ := by unfold gzz grl; rw [r2]; rfl
  rcases hk with ⟨n, hn, hK, hr, hell, hso, hbud⟩ | ⟨n, hn, hK, hr, hell, hso, hbud⟩
  · have hsp : aff_sp (C.K a) = true := by rw [hK]; rfl
    have hsσ : roleSO σ = true := by rw [so, hso]; rfl
    refine ⟨hb4, hzz, ⟨σ, r2, by rw [hsσ, hsp]⟩, by rw [hsp, hr]; rfl, ?_, ?_⟩
    · unfold grl; rw [hr, hsp]; rfl
    refine Or.inl ⟨hsp, ?_, hbud, ?_, ?_⟩
    · rw [ct, hell, Nat.one_mul, hzb]
      unfold arm_z; rw [hsσ]; simp
    · unfold grl; rw [hK, hr]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      rfl
    · intro r hr
      rcases (show r = 0 ∨ r = 1 by omega) with h0 | h1
      · exact Or.inr h0
      · left; subst h1; rw [hK]; simp [clLeafOK, hn]
  · have hsp : aff_sp (C.K a) = false := by rcases hK with hK | hK <;> rw [hK] <;> rfl
    have hsσ : roleSO σ = false := by rw [so, hso]; rfl
    refine ⟨hb4, hzz, ⟨σ, r2, by rw [hsσ, hsp]⟩, by rw [hsp, hr]; rfl, ?_, ?_⟩
    · unfold grl; rw [hr, hsp]; rfl
    refine Or.inr ⟨hsp, ?_, hbud⟩
    rw [ct, hell, hzb]
    unfold arm_z; rw [hsσ]; simp

/-- The role of a large vertex on an edge. -/
theorem gen_role_large {e a b : Nat} (he : e < P.edges.length) (h : C.Ends e a b)
    (hY : 22 ≤ aff_lab (C.K a)) :
    ∃ ρ, C.grl e a = some ρ ∧ roleSO ρ = !aff_sp (C.K a) := by
  have hl := Ends.lt C he h
  obtain ⟨-, F2, F3⟩ := C.view D hfs hff he h
  have ha4 : C.K a ≠ .so4 := fun h4 => by rw [h4] at hY; simp [aff_lab] at hY
  have hb4 : C.K b ≠ .so4 := by
    intro h4
    obtain ⟨hk, -, -⟩ := F2 ha4 h4
    rw [hk] at hY; simp [aff_lab] at hY
  obtain ⟨ρ, σ, r1, r2, s1, s2, so, ct, -⟩ := F3 ha4 hb4
  obtain ⟨-, hk⟩ := arm_large_role r1 s1 (C.gen_adm D hfs hl.1) hY
  refine ⟨ρ, r1, ?_⟩
  rcases hk with ⟨n, hn, hK, hr, hell, hso, hbud⟩ | ⟨n, hn, hK, hr, hell, hso, hbud⟩
  · rw [hso, hK]; rfl
  · rw [hso]; rcases hK with hK | hK <;> rw [hK] <;> rfl

/-- Residuals at a large vertex. -/
theorem gen_res_large (hb : budgetOK s = true) (hR : Realizes s fs c) {e a b : Nat}
    (he : e < P.edges.length) (h : C.Ends e a b) (hY : 22 ≤ aff_lab (C.K a)) :
    (aff_sp (C.K a) = true → C.gres a ≤ 1) ∧ (aff_sp (C.K a) = false → C.gres a = 0) := by
  have hl := Ends.lt C he h
  have hval := (C.aff_edge_lab D hfs hff he h).1
  have hres := cl_res_large hfs hR hff hb (C.vx_lt hl.1)
  rcases cl_large_kind hval hY with ⟨n, hn, hk⟩ | ⟨n, hn, hk⟩
  · exact ⟨fun _ => hres.1 n hn hk, fun h' => by rw [hk] at h'; simp [aff_sp] at h'⟩
  · refine ⟨fun h' => by rcases hk with hk | hk <;> rw [hk] at h' <;> simp [aff_sp] at h', fun _ => ?_⟩
    exact hres.2 n hn hk

end TreeCtx

/-- **A segment** of a tree context: vertices `av 0 … av n`, edges `ae 0 … ae (n − 1)`, node
equation of a degree-two vertex at `0 < i < n`. -/
structure ArmSeg {s : Skeleton} {P : Pattern} (C : TreeCtx s P) (n : Nat) where
  av : Nat → Nat
  ae : Nat → Nat
  he : ∀ i < n, ae i < P.edges.length
  ends : ∀ i < n, C.Ends (ae i) (av i) (av (i + 1))
  inj : ∀ i ≤ n, ∀ j ≤ n, av i = av j → i = j
  node : ∀ i, 0 < i → i < n →
    C.gres (av i) + C.Cn (ae (i - 1)) (av i) + C.Cn (ae i) (av i) = budget (C.K (av i))

namespace ArmSeg
variable {s : Skeleton} {P : Pattern} {C : TreeCtx s P} {n : Nat} (T : ArmSeg C n)

theorem ends' {i : Nat} (hi : i < n) : C.Ends (T.ae i) (T.av (i + 1)) (T.av i) :=
  C.gen_ends_symm (T.ends i hi)

/-- The edge to the left of `i`, read from `i`. -/
theorem endsL {i : Nat} (h0 : 0 < i) (hi : i ≤ n) : C.Ends (T.ae (i - 1)) (T.av i) (T.av (i - 1)) := by
  have := T.ends' (i := i - 1) (by omega)
  rwa [show i - 1 + 1 = i by omega] at this

theorem lt {i : Nat} (hn : 0 < n) (hi : i ≤ n) : T.av i < P.m := by
  by_cases h : i < n
  · exact (TreeCtx.Ends.lt C (T.he i h) (T.ends i h)).1
  · exact (TreeCtx.Ends.lt C (T.he (i - 1) (by omega)) (T.endsL (by omega) hi)).1

/-- The slope on edge `i`. -/
def dd (i : Nat) : Int := C.gzz (T.ae i) (T.av (i + 1)) - C.gzz (T.ae i) (T.av i)

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
include D hfs hff

/-- Slope into a large interval from a small vertex on the left. -/
theorem bdyL {i : Nat} (h0 : 0 < i) (hi : i ≤ n) (hY : 22 ≤ aff_lab (C.K (T.av i)))
    (hs : aff_lab (C.K (T.av (i - 1))) ≤ 21) : 1 ≤ T.dd (i - 1) := by
  have E1 := T.endsL h0 hi
  obtain ⟨-, z1, ⟨σ, hσ, -⟩, -⟩ := C.gen_edge_large D hfs hff (T.he (i - 1) (by omega)) E1 hY
  have hz := arm_z_le hσ (C.gen_adm D hfs (T.lt (by omega) (i := i - 1) (by omega))) hs
  unfold dd; rw [show i - 1 + 1 = i by omega, z1]
  unfold TreeCtx.gzz; rw [hσ]; simp only [Option.getD_some]; omega

/-- Slope out of a large interval into a small vertex on the right. -/
theorem bdyR {i : Nat} (hi : i < n) (hY : 22 ≤ aff_lab (C.K (T.av i)))
    (hs : aff_lab (C.K (T.av (i + 1))) ≤ 21) : T.dd i ≤ -1 := by
  obtain ⟨-, z2, ⟨σ, hσ, -⟩, -⟩ := C.gen_edge_large D hfs hff (T.he i hi) (T.ends i hi) hY
  have hz := arm_z_le hσ (C.gen_adm D hfs (T.lt (by omega) (i := i + 1) (by omega))) hs
  unfold dd; rw [z2]
  unfold TreeCtx.gzz; rw [hσ]; simp only [Option.getD_some]; omega

variable (hb : budgetOK s = true) (hR : Realizes s fs c)
include hb hR

/-- **Concavity** at an interior large vertex. -/
theorem conc {i : Nat} (h0 : 0 < i) (h1 : i < n) (hY : 22 ≤ aff_lab (C.K (T.av i))) :
    T.dd (i - 1) - T.dd i = (C.gres (T.av i) : Int) := by
  have eq := T.node i h0 h1
  have E1 := T.endsL h0 (by omega)
  have E2 := T.ends i h1
  obtain ⟨-, z1, -, -, -, b1⟩ := C.gen_edge_large D hfs hff (T.he (i - 1) (by omega)) E1 hY
  obtain ⟨-, z2, -, -, -, b2⟩ := C.gen_edge_large D hfs hff (T.he i h1) E2 hY
  obtain ⟨r1, r2⟩ := C.gen_res_large D hfs hff hb hR (T.he i h1) E2 hY
  unfold dd
  rw [show i - 1 + 1 = i by omega, z1, z2]
  rcases b1 with ⟨s1, c1, bu, -⟩ | ⟨s1, c1, bu⟩ <;> rcases b2 with ⟨s2, c2, -, -⟩ | ⟨s2, c2, -⟩
  · rw [bu] at eq; omega
  · rw [s1] at s2; simp at s2
  · rw [s1] at s2; simp at s2
  · rw [bu] at eq; have := r2 s1; omega

/-- Slope into a large end vertex of degree one. -/
theorem endN (hn : 0 < n) (hY : 22 ≤ aff_lab (C.K (T.av n)))
    (hN : C.gres (T.av n) + C.Cn (T.ae (n - 1)) (T.av n) = budget (C.K (T.av n))) :
    T.dd (n - 1) ≤ -22 := by
  have E1 := T.endsL hn (Nat.le_refl _)
  obtain ⟨-, z1, -, -, -, b1⟩ := C.gen_edge_large D hfs hff (T.he (n - 1) (by omega)) E1 hY
  obtain ⟨r1, r2⟩ := C.gen_res_large D hfs hff hb hR (T.he (n - 1) (by omega)) E1 hY
  unfold dd; rw [show n - 1 + 1 = n by omega, z1]
  rcases b1 with ⟨s1, c1, bu, -⟩ | ⟨s1, c1, bu⟩
  · rw [bu] at hN; have := r1 s1; omega
  · rw [bu] at hN; have := r2 s1; omega

/-- Residuals `≤ 1` on a large stretch. -/
theorem res_le {i : Nat} (hi : i < n) (hY : 22 ≤ aff_lab (C.K (T.av i))) :
    C.gres (T.av i) ≤ 1 ∧ (C.gres (T.av i) = 1 → aff_sp (C.K (T.av i)) = true) := by
  obtain ⟨r1, r2⟩ := C.gen_res_large D hfs hff hb hR (T.he i hi) (T.ends i hi) hY
  cases hsp : aff_sp (C.K (T.av i))
  · have := r2 hsp; exact ⟨by omega, fun h => by omega⟩
  · exact ⟨r1 hsp, fun _ => rfl⟩

/-- **A slope drop `≥ 2` along a large stretch** gives two interior vertices with residual `1`. -/
theorem two_of_slopes {lo hi : Nat} (hlo : 0 < lo) (hhi : hi < n) (hlohi : lo ≤ hi + 1)
    (hall : ∀ a, lo ≤ a → a ≤ hi → 22 ≤ aff_lab (C.K (T.av a)))
    (hd : 2 ≤ T.dd (lo - 1) - T.dd hi) :
    ∃ x y, lo ≤ x ∧ x < y ∧ y ≤ hi ∧ C.gres (T.av x) = 1 ∧ C.gres (T.av y) = 1 := by
  have htel := arm_tele T.dd (fun a => C.gres (T.av a)) lo hlo (hi + 1 - lo)
    (fun a h1 h2 => T.conc D hfs hff hb hR (by omega) (by omega) (hall a h1 (by omega)))
  rw [show lo + (hi + 1 - lo) - 1 = hi by omega] at htel
  have hres1 : ∀ t < hi + 1 - lo, C.gres (T.av (lo + t)) ≤ 1 := fun t ht =>
    (T.res_le D hfs hff hb hR (i := lo + t) (by omega) (hall _ (by omega) (by omega))).1
  obtain ⟨t1, t2, ht12, ht2, hx1, hy1⟩ :=
    arm_two (fun a => C.gres (T.av a)) lo (hi + 1 - lo) hres1 (by omega)
  exact ⟨lo + t1, lo + t2, by omega, by omega, by omega, hx1, hy1⟩

end ArmSeg

end N2.HU
