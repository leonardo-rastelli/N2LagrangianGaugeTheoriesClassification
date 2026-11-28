import N2Classification.Higgsless.Cover.ADELoad

/-!
# The four-valent shape `D̃₄` (`ade_`)

A flavor-free tree whose effective graph is `D̃₄ = dtilde 0` has a centre `i` with four half
edges. Budget at the centre (`budgetOK`, `ade_load_ge4`) excludes an `so4` or `SU(2)` centre,
an `so4` leaf, and a `USp(4)` centre acting through both `4` and `5`; an `SO(7)` centre is
excluded by the residual test (`ade_dt0_B3`: with centre residual `0` one leaf is a `USp(4)` of
residual `4` or `5`). So every centre acts through a single role and `ade_star_witness` applies
(`ade_dt0`), at every rank, under `D4Uniform`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

section
variable {s : Skeleton} {fs : List Factor} {c : List SHyper}

theorem ade_kind_adm (D : RealData s fs c) (hfs : ∀ f ∈ fs, f.Adm) {i : Nat}
    (hi : i < s.nodes.length) {g : Factor} (hg : kindAt s i = .fac g) : g.Adm := by
  have hK := D.kind i hi (D.φ i) (self_mem_nodeFacs i)
  rw [hg] at hK
  have ha := cov_adm hfs (D.φ_lt hi)
  rcases hK.2 with h | ⟨h1, _⟩
  · rw [← h]; exact ha
  · subst h1; simp [Factor.Adm]

/-- The rep at the `i` end of an edge, and the other end. -/
def ade_crep (i : Nat) (E : Edge) : Rep := if E.a = i then E.ra else E.rb
def ade_oend (i : Nat) (E : Edge) : Nat := if E.a = i then E.b else E.a
def ade_orep (i : Nat) (E : Edge) : Rep := if E.a = i then E.rb else E.ra

theorem ade_contrib_eq {i : Nat} {E : Edge} (hh : E.half = true) (hne : E.a ≠ E.b)
    (hinc : E.a = i ∨ E.b = i) :
    ade_contrib s i E = ell (kindAt s i) (ade_crep i E) * dim (kindAt s (ade_oend i E)) (ade_orep i E) := by
  unfold ade_contrib ade_crep ade_oend ade_orep
  simp only [hh, if_true]
  by_cases h : E.a = i
  · rw [if_pos h, if_pos h, if_pos h, if_pos h, if_neg (by omega), Nat.one_mul, Nat.add_zero]
  · rw [if_neg h, if_neg h, if_neg h, if_neg h, if_pos (by omega), Nat.one_mul, Nat.zero_add]

/-- **Facts at the centre end of a half edge.** -/
theorem ade_cedge (D : RealData s fs c) (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    {k : Nat} (hk : k < s.edges.length) (hh : (s.edges.getD k dE).half = true) {i : Nat}
    (hinc : (s.edges.getD k dE).a = i ∨ (s.edges.getD k dE).b = i) :
    (s.edges.getD k dE).a ≠ (s.edges.getD k dE).b ∧
    (kindAt s i = .so4 → 8 ≤ ade_contrib s i (s.edges.getD k dE)) ∧
    (kindAt s i ≠ .so4 → kindAt s (ade_oend i (s.edges.getD k dE)) = .so4 →
      kindAt s i = .fac (.C 2) ∧ ade_crep i (s.edges.getD k dE) = .F ∧
      ade_contrib s i (s.edges.getD k dE) = 4) ∧
    (kindAt s i ≠ .so4 → kindAt s (ade_oend i (s.edges.getD k dE)) ≠ .so4 →
      ∃ ρ σ, roleOf (kindAt s i) (ade_crep i (s.edges.getD k dE)) = some ρ ∧
        roleOf (kindAt s (ade_oend i (s.edges.getD k dE))) (ade_orep i (s.edges.getD k dE)) = some σ ∧
        (ade_SD ρ).isSome ∧ (ade_SD σ).isSome ∧ roleSO σ = !roleSO ρ ∧
        ade_contrib s i (s.edges.getD k dE) =
          ell (kindAt s i) (ade_crep i (s.edges.getD k dE)) * roleDim σ ∧
        2 ≤ roleDim σ ∧ (roleSO σ = true → 3 ≤ roleDim σ) ∧ 2 ≤ roleDim ρ ∧
        (roleSO ρ = true → 3 ≤ roleDim ρ)) := by
  generalize hE : s.edges.getD k dE = E at hh hinc ⊢
  obtain ⟨_, hEH⟩ := D.half_edge hk (hE ▸ hh)
  rw [hE] at hEH
  obtain ⟨hv, hEH⟩ := hEH
  have hab : E.a ≠ E.b := by
    split at hEH
    · obtain ⟨_, _, _, _, _, g, _⟩ := hEH; intro h; apply g.1; rw [h]
    · intro h; apply hEH.1.1; rw [h]
  refine ⟨hab, ?_, ?_, ?_⟩
  · intro hi
    rw [ade_contrib_eq hh hab hinc]
    split at hEH
    · rename_i hb
      obtain ⟨ka, ra, rb, _⟩ := hEH
      have hb' : E.b = i := by
        rcases hinc with h | h
        · rw [h] at ka; rw [hi] at ka; cases ka
        · exact h
      unfold ade_crep ade_oend ade_orep
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), ka, ra, ← hb', hb, rb]
      decide
    · obtain ⟨_, ⟨ρa, ha, _⟩, ⟨ρb, hb, _⟩⟩ := hEH
      rcases hinc with h | h
      · rw [h, hi] at ha; simp [roleOf] at ha
      · rw [h, hi] at hb; simp [roleOf] at hb
  · intro hi ho
    split at hEH
    · rename_i hb
      obtain ⟨ka, ra, rb, _⟩ := hEH
      have ha' : E.a = i := by
        rcases hinc with h | h
        · exact h
        · rw [h] at hb; exact absurd hb hi
      unfold ade_crep
      refine ⟨by rw [← ha', ka], by rw [if_pos ha', ra], ?_⟩
      rw [ade_contrib_eq hh hab hinc]
      unfold ade_crep ade_oend ade_orep
      rw [if_pos ha', if_pos ha', if_pos ha', ra, hb, rb, ← ha', ka]; decide
    · rename_i hb
      obtain ⟨_, ⟨ρa, ha, _⟩, _⟩ := hEH
      unfold ade_oend at ho
      rcases hinc with h | h
      · rw [if_pos h] at ho; exact absurd ho hb
      · rw [if_neg (by omega)] at ho; rw [ho] at ha; simp [roleOf] at ha
  · intro hi ho
    have hbn : kindAt s E.b ≠ .so4 := by
      unfold ade_oend at ho
      rcases hinc with h | h
      · rw [if_pos h] at ho; exact ho
      · rw [h]; exact hi
    obtain ⟨g, ⟨ρa, ha, ma⟩, ⟨ρb, hb, mb⟩⟩ := cov_edge_roles D hk (hE ▸ hh) (hE ▸ hbn)
    rw [hE] at g ha ma hb mb
    obtain ⟨sa, sb, hsab⟩ := ade_edge_types D hfs hff hk (hE ▸ hh) (hE ▸ hbn)
      (by rw [hE]; exact ha) (by rw [hE]; exact hb)
    have la := g.2.1; have lb := g.2.2.1
    rw [len_gaugeOf] at la lb
    have da := ade_roleDim_ge (cov_adm hfs la) ma sa
    have db := ade_roleDim_ge (cov_adm hfs lb) mb sb
    rw [ade_contrib_eq hh hab hinc]
    unfold ade_crep ade_oend ade_orep
    by_cases h : E.a = i
    · rw [if_pos h, if_pos h, if_pos h]
      rw [h] at ha
      refine ⟨ρa, ρb, ha, hb, sa, sb, ?_, by rw [ade_dim_role hb sb], db.1, db.2, da.1, da.2⟩
      rw [hsab]; cases roleSO ρb <;> rfl
    · have h' : E.b = i := by omega
      rw [if_neg h, if_neg h, if_neg h]
      rw [h'] at hb
      exact ⟨ρb, ρa, hb, ha, sb, sa, hsab, by rw [ade_dim_role ha sa], da.1, da.2, db.1, db.2⟩

/-- Inversion of `roleOf` on orthosymplectic roles. -/
theorem ade_roleOf_inv {k : Kind} {r : Rep} {ρ : Role} (h : roleOf k r = some ρ) :
    (k = .fac (.A 1) ∧ r = .adj ∧ ρ = .soV 3) ∨ (k = .fac (.A 3) ∧ r = .L2 ∧ ρ = .soV 6) ∨
    (∃ n, k = .fac (.A n) ∧ r = .F ∧ ρ = .suF (n + 1)) ∨
    (k = .fac (.C 2) ∧ r = .L2 ∧ ρ = .soV 5) ∨ (∃ n, k = .fac (.C n) ∧ r = .F ∧ ρ = .uspF n) ∨
    (k = .fac (.B 3) ∧ r = .S ∧ ρ = .so7S) ∨
    (∃ n, k = .fac (.B n) ∧ r = .V ∧ ρ = .soV (2 * n + 1)) ∨
    (∃ n, k = .fac (.D n) ∧ r = .V ∧ ρ = .soV (2 * n)) ∨ (k = .fac .G2 ∧ r = .seven ∧ ρ = .g2F) := by
  unfold roleOf at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp

/-- The role of a node of a kind with a single orthosymplectic role. -/
def ade_canon : Kind → Role
  | .fac (.A _) => .soV 6
  | .fac (.C n) => .uspF n
  | .fac (.B n) => .soV (2 * n + 1)
  | .fac (.D n) => .soV (2 * n)
  | _ => .g2F

theorem ade_role_det {k : Kind} {r : Rep} {ρ : Role} (h : roleOf k r = some ρ)
    (hs : (ade_SD ρ).isSome) (h1 : k ≠ .fac (.A 1)) (h2 : k ≠ .fac (.C 2)) (h3 : k ≠ .fac (.B 3)) :
    ρ = ade_canon k := by
  rcases ade_roleOf_inv h with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨n, rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ |
    ⟨n, rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨n, rfl, -, rfl⟩ | ⟨n, rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
  all_goals first | rfl | (exfalso; exact h1 rfl) | (exfalso; exact h2 rfl) |
    (exfalso; exact h3 rfl) | skip
  -- `SU(n+1)` fundamental: orthosymplectic only for `n = 1`
  have : n + 1 = 2 := by
    refine Classical.byContradiction fun hne => ?_
    have : ade_SD (.suF (n + 1)) = none := by
      unfold ade_SD; split
      · rename_i h; simp at h; omega
      · rfl
    rw [this] at hs; simp at hs
  have : n = 1 := by omega
  subst this; exact absurd rfl h1

theorem ade_soV3 {k : Kind} {r : Rep} (h : roleOf k r = some (.soV 3)) :
    k = .fac (.A 1) ∨ k = .fac (.B 1) := by
  rcases ade_roleOf_inv h with ⟨h1, -, -⟩ | ⟨-, -, h2⟩ | ⟨n, -, -, h2⟩ | ⟨-, -, h2⟩ |
    ⟨n, -, -, h2⟩ | ⟨-, -, h2⟩ | ⟨n, h1, -, h2⟩ | ⟨n, -, -, h2⟩ | ⟨-, -, h2⟩
  · exact Or.inl h1
  all_goals (try (simp at h2; done))
  · simp at h2
    have : n = 1 := by omega
    subst this; exact Or.inr h1
  · simp at h2; omega

theorem ade_dim3 {ρ : Role} (hs : (ade_SD ρ).isSome) (hso : roleSO ρ = true) (h3 : roleDim ρ ≤ 3) :
    ρ = .soV 3 ∨ roleDim ρ < 3 := by
  cases ρ with
  | soV N => simp [roleDim, ade_SD, cov_roleSD] at h3 ⊢; omega
  | suF N =>
    by_cases h2 : N = 2
    · subst h2; simp [roleSO, ade_SD] at hso
    · have : ade_SD (.suF N) = none := by
        unfold ade_SD; split
        · rename_i h; simp at h; omega
        · rfl
      rw [this] at hs; simp at hs
  | uspF m => simp [roleSO, ade_SD, cov_roleSD] at hso
  | so7S => simp [roleDim, ade_SD, cov_roleSD] at h3
  | g2F => simp [roleDim, ade_SD, cov_roleSD] at h3
  | so9S => simp [ade_SD, cov_roleSD] at hs
  | su3Adj => simp [ade_SD, cov_roleSD] at hs

theorem ade_A1_roles {r : Rep} {ρ : Role} (h : roleOf (.fac (.A 1)) r = some ρ) :
    (r = .F ∧ ρ = .suF 2) ∨ (r = .adj ∧ ρ = .soV 3) := by
  cases r <;> simp [roleOf] at h <;> subst h <;> simp

theorem ade_C2_roles {r : Rep} {ρ : Role} (h : roleOf (.fac (.C 2)) r = some ρ) :
    (r = .F ∧ ρ = .uspF 2) ∨ (r = .L2 ∧ ρ = .soV 5) := by
  cases r <;> simp [roleOf] at h <;> subst h <;> simp

theorem ade_B3_roles {r : Rep} {ρ : Role} (h : roleOf (.fac (.B 3)) r = some ρ) :
    (r = .S ∧ ρ = .so7S) ∨ (r = .V ∧ ρ = .soV 7) := by
  cases r <;> simp [roleOf] at h <;> subst h <;> simp

theorem ade_dtilde0_adj {t : Nat} (ht : t < 4) : (dtilde 0).adj 0 (t + 1) = 1 := by
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

theorem ade_getD_inj {vs : List Nat} (hnd : vs.Nodup) {a b : Nat} (ha : a < vs.length)
    (hb : b < vs.length) (h : vs.getD a 0 = vs.getD b 0) : a = b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb] at h
  exact (List.getElem_inj hnd).mp h

theorem ade_resB3 : ∀ r ≤ 4, resOK (.fac (.B 3)) r = true → r = 0 := by decide
theorem ade_resC2 : resOK (.fac (.C 2)) 4 = false ∧ resOK (.fac (.C 2)) 5 = false := by decide

theorem ade_swap {E : Edge} {i j : Nat} (hij : j ≠ i)
    (h : (E.a = i ∧ E.b = j) ∨ (E.a = j ∧ E.b = i)) :
    ade_crep j E = ade_orep i E ∧ ade_oend j E = i ∧ ade_orep j E = ade_crep i E := by
  have hji : i ≠ j := Ne.symm hij
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [ade_crep, ade_orep, ade_oend, h1, h2, hij, hji]

theorem ade_budget_eq (hb : budgetOK s = true) {x : Nat} (hx : x < s.nodes.length) :
    load s x + (s.nodes.getD x dfltNode).residual = budget (kindAt s x) := by
  unfold budgetOK at hb
  have := List.all_eq_true.mp hb x (List.mem_range.mpr hx)
  simpa [dfltNode] using this

theorem ade_resok (hf : ffB s = true) {x : Nat} (hx : x < s.nodes.length) :
    resOK (kindAt s x) (s.nodes.getD x dfltNode).residual = true := by
  unfold ffB resAllB at hf
  simp only [Bool.and_eq_true, List.all_eq_true] at hf
  exact hf.2 x (List.mem_range.mpr hx)

theorem ade_mem_vs {vs : List Nat} (hlen : vs.length = 5) {y : Nat} (hy : y ∈ vs) :
    ∃ b < 5, vs.getD b 0 = y := by
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hy
  exact ⟨b, hlen ▸ hb, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]; rfl⟩

theorem ade_dt0_adj_c (b : Nat) (hb : b < 5) (h : 1 ≤ (dtilde 0).adj 0 b) : 1 ≤ b := by
  have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> first | omega | (revert h; decide)

theorem ade_dt0_adj_l (t b : Nat) (ht : t < 4) (hb : b < 5) (h : 1 ≤ (dtilde 0).adj (t + 1) b) :
    b = 0 := by
  have h4 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  have h5 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;>
    rcases h5 with rfl | rfl | rfl | rfl | rfl <;> first | rfl | (revert h; decide)

/-- **No `SO(7)` centre** in a flavor-free `D̃₄` tree. -/
theorem ade_dt0_B3 (D : RealData s fs c) (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hb : budgetOK s = true) (hf : ffB s = true) {vs : List Nat} (hlen : vs.length = 5)
    (hnd : vs.Nodup) (hlt : ∀ v ∈ vs, v < s.nodes.length) (hallv : ∀ j < s.nodes.length, j ∈ vs)
    (hadj : ∀ a b, a < (dtilde 0).m → b < (dtilde 0).m →
      effAdj s (vs.getD a 0) (vs.getD b 0) = (dtilde 0).adj a b)
    {i : Nat} (hi : vs.getD 0 0 = i) (hil : i < s.nodes.length) {ks : Nat → Nat}
    (hks : ∀ t < 4, ks t < s.edges.length ∧
      (((s.edges.getD (ks t) dE).a = i ∧ (s.edges.getD (ks t) dE).b = vs.getD (t + 1) 0) ∨
       ((s.edges.getD (ks t) dE).a = vs.getD (t + 1) 0 ∧ (s.edges.getD (ks t) dE).b = i)))
    (hkinj : ∀ t < 4, ∀ t' < 4, ks t = ks t' → t = t')
    (hji : ∀ t < 4, vs.getD (t + 1) 0 ≠ i)
    (hhalf : ∀ k < s.edges.length, (s.edges.getD k dE).half = true)
    (hB3 : kindAt s i = .fac (.B 3)) : False := by
  have hm : (dtilde 0).m = 5 := rfl
  have hmemE : ∀ k < s.edges.length, s.edges.getD k dE ∈ s.edges := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem _
  -- the edges at the centre are the `ks t`
  have hcen : ∀ k < s.edges.length, ((s.edges.getD k dE).a = i ∨ (s.edges.getD k dE).b = i) →
      k ∈ [ks 0, ks 1, ks 2, ks 3] := by
    intro k hk hinc
    obtain ⟨hab, -⟩ := ade_cedge D hfs hff hk (hhalf k hk) hinc
    have hends := D.ends _ (hmemE k hk)
    generalize hy : ade_oend i (s.edges.getD k dE) = y
    have hyl : y < s.nodes.length := by
      rw [← hy]; unfold ade_oend; split
      · exact hends.2
      · exact hends.1
    have hj : ade_joins s k i y := by
      unfold ade_joins; rw [← hy]; unfold ade_oend
      rcases hinc with h | h
      · rw [if_pos h]; exact Or.inl ⟨h, rfl⟩
      · rw [if_neg (by rw [h] at hab; exact hab)]; exact Or.inr ⟨rfl, h⟩
    obtain ⟨b, hb5, hbv⟩ := ade_mem_vs hlen (hallv y hyl)
    have h1 := ade_effAdj_one hk hj
    rw [← hi, ← hbv, hadj 0 b (by rw [hm]; omega) (by rw [hm]; omega)] at h1
    have hb1 := ade_dt0_adj_c b hb5 h1
    have hkt := hks (b - 1) (by omega)
    rw [show b - 1 + 1 = b by omega, hbv] at hkt
    by_cases he : k = ks (b - 1)
    · subst he
      have : b - 1 = 0 ∨ b - 1 = 1 ∨ b - 1 = 2 ∨ b - 1 = 3 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> simp
    · exfalso
      have h2 := ade_effAdj_two hk hkt.1 he hj hkt.2
      rw [← hi, ← hbv, hadj 0 b (by rw [hm]; omega) (by rw [hm]; omega)] at h2
      have : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> revert h2 <;> decide
  -- the edges at a leaf
  have hleaf : ∀ t < 4, ∀ k < s.edges.length, ((s.edges.getD k dE).a = vs.getD (t + 1) 0 ∨
      (s.edges.getD k dE).b = vs.getD (t + 1) 0) → k ∈ [ks t] := by
    intro t ht k hk hinc
    obtain ⟨hab, -⟩ := ade_cedge D hfs hff hk (hhalf k hk) hinc
    have hends := D.ends _ (hmemE k hk)
    generalize hy : ade_oend (vs.getD (t + 1) 0) (s.edges.getD k dE) = y
    have hyl : y < s.nodes.length := by
      rw [← hy]; unfold ade_oend; split
      · exact hends.2
      · exact hends.1
    have hj : ade_joins s k (vs.getD (t + 1) 0) y := by
      unfold ade_joins; rw [← hy]; unfold ade_oend
      rcases hinc with h | h
      · rw [if_pos h]; exact Or.inl ⟨h, rfl⟩
      · rw [if_neg (by rw [h] at hab; exact hab)]; exact Or.inr ⟨rfl, h⟩
    obtain ⟨b, hb5, hbv⟩ := ade_mem_vs hlen (hallv y hyl)
    have h1 := ade_effAdj_one hk hj
    rw [← hbv, hadj (t + 1) b (by rw [hm]; omega) (by rw [hm]; omega)] at h1
    have hb0 := ade_dt0_adj_l t b ht hb5 h1
    subst hb0
    rw [hi] at hbv; rw [← hbv] at hj
    have hkt := hks t ht
    by_cases he : k = ks t
    · subst he; simp
    · exfalso
      have hj' : ade_joins s (ks t) (vs.getD (t + 1) 0) i := by
        unfold ade_joins; rcases hkt.2 with h | h
        · exact Or.inr h
        · exact Or.inl h
      have h2 := ade_effAdj_two hk hkt.1 he hj hj'
      rw [← hi, hadj (t + 1) 0 (by rw [hm]; omega) (by rw [hm]; omega)] at h2
      have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> revert h2 <;> decide
  -- centre: exact load, residual `0`
  have hnd4 : [ks 0, ks 1, ks 2, ks 3].Nodup := by
    have n01 : ks 0 ≠ ks 1 := fun h => by have := hkinj 0 (by omega) 1 (by omega) h; omega
    have n02 : ks 0 ≠ ks 2 := fun h => by have := hkinj 0 (by omega) 2 (by omega) h; omega
    have n03 : ks 0 ≠ ks 3 := fun h => by have := hkinj 0 (by omega) 3 (by omega) h; omega
    have n12 : ks 1 ≠ ks 2 := fun h => by have := hkinj 1 (by omega) 2 (by omega) h; omega
    have n13 : ks 1 ≠ ks 3 := fun h => by have := hkinj 1 (by omega) 3 (by omega) h; omega
    have n23 : ks 2 ≠ ks 3 := fun h => by have := hkinj 2 (by omega) 3 (by omega) h; omega
    simp [n01, n02, n03, n12, n13, n23]
  have hcl := ade_load_exact s i _ hnd4 (fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> exact (hks _ (by omega)).1) hcen
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hcl
  have hbc := ade_budget_eq hb hil
  have hrc := ade_resok hf hil
  rw [hB3] at hbc hrc
  -- each centre contribution is `2 · dim` of a `USp`-type leaf role
  have hE : ∀ t < 4, ∃ σ, roleOf (kindAt s (vs.getD (t + 1) 0))
        (ade_orep i (s.edges.getD (ks t) dE)) = some σ ∧ roleSO σ = false ∧ 2 ≤ roleDim σ ∧
      ade_contrib s i (s.edges.getD (ks t) dE) = 2 * roleDim σ ∧
      (ade_crep i (s.edges.getD (ks t) dE) = .S ∨ ade_crep i (s.edges.getD (ks t) dE) = .V) := by
    intro t ht
    have hinc : (s.edges.getD (ks t) dE).a = i ∨ (s.edges.getD (ks t) dE).b = i := by
      rcases (hks t ht).2 with h | h; exact Or.inl h.1; exact Or.inr h.2
    obtain ⟨hab, -, F3, F4⟩ := ade_cedge D hfs hff (hks t ht).1 (hhalf _ (hks t ht).1) hinc
    have ho : ade_oend i (s.edges.getD (ks t) dE) = vs.getD (t + 1) 0 := by
      unfold ade_oend; rcases (hks t ht).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [if_pos h1, h2]
      · rw [if_neg (by rw [h1]; exact hji t ht), h1]
    rw [ho] at F3 F4
    have hK4 : kindAt s i ≠ .so4 := by rw [hB3]; simp
    have hj4 : kindAt s (vs.getD (t + 1) 0) ≠ .so4 := fun h => by
      have := (F3 hK4 h).1; rw [hB3] at this; cases this
    obtain ⟨ρ, σ, hr, hσ, -, -, hso, hct, d1, -, -⟩ := F4 hK4 hj4
    rw [hB3] at hr hct
    rcases ade_B3_roles hr with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · refine ⟨σ, hσ, by rw [hso]; rfl, d1, by rw [hct, h1]; rfl, Or.inl h1⟩
    · refine ⟨σ, hσ, by rw [hso]; rfl, d1, by rw [hct, h1]; rfl, Or.inr h1⟩
  obtain ⟨σ0, r0, s0, d0, c0, -⟩ := hE 0 (by omega)
  obtain ⟨σ1, r1, s1, d1, c1, -⟩ := hE 1 (by omega)
  obtain ⟨σ2, r2, s2, d2, c2, -⟩ := hE 2 (by omega)
  obtain ⟨σ3, r3, s3, d3, c3, -⟩ := hE 3 (by omega)
  rw [c0, c1, c2, c3] at hcl
  simp only [budget] at hbc
  have hres0 := ade_resB3 _ (by omega) hrc
  rw [hres0] at hbc
  -- a leaf of dimension `≥ 4` is a `USp(4)` with residual `4` or `5`
  have key : ∀ t < 4, ∀ σ, roleOf (kindAt s (vs.getD (t + 1) 0))
      (ade_orep i (s.edges.getD (ks t) dE)) = some σ → roleSO σ = false → roleDim σ ≤ 4 →
      roleDim σ ≤ 2 := by
    intro t ht σ hr hso hd
    refine Classical.byContradiction fun hgt => ?_
    obtain ⟨-, -, -, -, -, hcr⟩ := hE t ht
    rcases ade_roleOf_inv hr with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨n, -, -, rfl⟩ | ⟨-, -, rfl⟩ |
      ⟨n, hk, hrep, rfl⟩ | ⟨-, -, rfl⟩ | ⟨n, -, -, rfl⟩ | ⟨n, -, -, rfl⟩ | ⟨-, -, rfl⟩
    all_goals (try (simp [roleSO, ade_SD, cov_roleSD] at hso; done))
    all_goals (try (simp [roleDim, ade_SD, cov_roleSD] at hd hgt; omega))
    · -- `SU(n+1)` fundamental
      by_cases h2 : n + 1 = 2
      · rw [h2] at hgt; exact hgt (by simp [roleDim, ade_SD])
      · apply hgt
        have : ade_SD (.suF (n + 1)) = none := by
          unfold ade_SD; split
          · rename_i h; simp at h; omega
          · rfl
        simp [roleDim, this]
    · -- `USp(2n)` with `n = 2`
      simp [roleDim, ade_SD, cov_roleSD] at hd hgt
      have hn : n = 2 := by omega
      subst hn
      have hjl := hlt (vs.getD (t + 1) 0) (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact List.getElem_mem _)
      have hll := ade_load_exact s (vs.getD (t + 1) 0) [ks t] (by simp)
        (by simp; exact (hks t ht).1) (hleaf t ht)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hll
      have hinc' : (s.edges.getD (ks t) dE).a = vs.getD (t + 1) 0 ∨
          (s.edges.getD (ks t) dE).b = vs.getD (t + 1) 0 := by
        rcases (hks t ht).2 with h | h; exact Or.inr h.2; exact Or.inl h.1
      obtain ⟨hab, -⟩ := ade_cedge D hfs hff (hks t ht).1 (hhalf _ (hks t ht).1) hinc'
      rw [ade_contrib_eq (hhalf _ (hks t ht).1) hab hinc'] at hll
      obtain ⟨sw1, sw2, sw3⟩ := ade_swap (hji t ht) (hks t ht).2
      rw [sw1, sw2, sw3, hrep, hk, hB3] at hll
      have hbl := ade_budget_eq hb hjl
      have hrl := ade_resok hf hjl
      rw [hk] at hbl hrl
      simp only [budget] at hbl
      rcases hcr with h | h <;> rw [h] at hll
      · rw [show ell (.fac (.C 2)) .F * dim (.fac (.B 3)) .S = 8 from rfl] at hll
        rw [hll] at hbl
        have : (s.nodes.getD (vs.getD (t + 1) 0) dfltNode).residual = 4 := by omega
        rw [this, ade_resC2.1] at hrl; cases hrl
      · rw [show ell (.fac (.C 2)) .F * dim (.fac (.B 3)) .V = 7 from rfl] at hll
        rw [hll] at hbl
        have : (s.nodes.getD (vs.getD (t + 1) 0) dfltNode).residual = 5 := by omega
        rw [this, ade_resC2.2] at hrl; cases hrl
  have k0 := key 0 (by omega) σ0 r0 s0 (by omega)
  have k1 := key 1 (by omega) σ1 r1 s1 (by omega)
  have k2 := key 2 (by omega) σ2 r2 s2 (by omega)
  have k3 := key 3 (by omega) σ3 r3 s3 (by omega)
  omega

/-- **The `D̃₄` shape**, given a witness for the centre star (`hstar`: `ade_star_witness` under
`D4Uniform`; `mx_ade_star_witness` (`Mixed/ADE.lean`) without it). -/
theorem ade_dt0_of (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hstar : ∀ (D : RealData s fs c) {i : Nat} {ρ : Role} {ks js : Nat → Nat},
      StarAt s i ρ ks js → (roleSO ρ = true → 4 ≤ roleDim ρ) → HasHiggsWitness fs c)
    (hb : budgetOK s = true) (hf : ffB s = true) (hS : EffShape s (dtilde 0))
    (hR : Realizes s fs c) : HasHiggsWitness fs c := by
  obtain ⟨D⟩ := realData_of hR
  obtain ⟨vs, hlen, hnd, hlt, hallv, hadj⟩ := hS
  have hm : (dtilde 0).m = 5 := rfl
  rw [hm] at hlen
  have hvl : ∀ a < 5, vs.getD a 0 < s.nodes.length := fun a ha =>
    hlt _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)];
              exact List.getElem_mem _)
  generalize hi : vs.getD 0 0 = i
  have hil : i < s.nodes.length := hi ▸ hvl 0 (by omega)
  let js : Nat → Nat := fun t => vs.getD (t + 1) 0
  have hjl : ∀ t < 4, js t < s.nodes.length := fun t ht => hvl _ (by omega)
  have hjinj : ∀ t < 4, ∀ t' < 4, js t = js t' → t = t' := fun t ht t' ht' h => by
    have := ade_getD_inj hnd (by omega) (by omega) h; omega
  have hji : ∀ t < 4, js t ≠ i := fun t ht h => by
    rw [← hi] at h; have := ade_getD_inj hnd (by omega) (by omega) h; omega
  have hex : ∀ t, ∃ k, t < 4 → k < s.edges.length ∧
      (((s.edges.getD k dE).a = i ∧ (s.edges.getD k dE).b = js t) ∨
       ((s.edges.getD k dE).a = js t ∧ (s.edges.getD k dE).b = i)) := by
    intro t
    by_cases ht : t < 4
    · have h1 : effAdj s i (js t) = 1 := by
        rw [← hi]; rw [hadj 0 (t + 1) (by rw [hm]; omega) (by rw [hm]; omega)]
        exact ade_dtilde0_adj ht
      obtain ⟨k, hk, h⟩ := ade_edge_of_adj (by omega : 0 < effAdj s i (js t))
      exact ⟨k, fun _ => ⟨hk, h⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  let ks : Nat → Nat := fun t => Classical.choose (hex t)
  have hks : ∀ t < 4, ks t < s.edges.length ∧
      (((s.edges.getD (ks t) dE).a = i ∧ (s.edges.getD (ks t) dE).b = js t) ∨
       ((s.edges.getD (ks t) dE).a = js t ∧ (s.edges.getD (ks t) dE).b = i)) :=
    fun t ht => Classical.choose_spec (hex t) ht
  have hhalf : ∀ k < s.edges.length, (s.edges.getD k dE).half = true := by
    intro k hk
    unfold ffB allHalfB at hf
    simp only [Bool.and_eq_true, List.all_eq_true] at hf
    apply hf.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem _
  have hkinj : ∀ t < 4, ∀ t' < 4, ks t = ks t' → t = t' := by
    intro t ht t' ht' h
    apply hjinj t ht t' ht'
    have a := (hks t ht).2; have b := (hks t' ht').2
    rw [h] at a
    have := hji t ht; have := hji t' ht'
    omega
  have hinc : ∀ t < 4, (s.edges.getD (ks t) dE).a = i ∨ (s.edges.getD (ks t) dE).b = i :=
    fun t ht => by rcases (hks t ht).2 with h | h; exact Or.inl h.1; exact Or.inr h.2
  have hoend : ∀ t < 4, ade_oend i (s.edges.getD (ks t) dE) = js t := fun t ht => by
    unfold ade_oend
    rcases (hks t ht).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h1, h2]
    · rw [if_neg (by rw [h1]; exact hji t ht), h1]
  have F := fun t (ht : t < 4) =>
    ade_cedge D hfs hff (hks t ht).1 (hhalf _ (hks t ht).1) (hinc t ht)
  -- budget at the centre
  have hbud : load s i ≤ budget (kindAt s i) := by
    unfold budgetOK at hb
    have := List.all_eq_true.mp hb i (List.mem_range.mpr hil)
    simp only [beq_iff_eq] at this; omega
  have hload := ade_load_ge4 s i ks (fun t ht => (hks t ht).1) hkinj
  generalize hC : (fun t => ade_contrib s i (s.edges.getD (ks t) dE)) = C
  have hC' : ∀ t, ade_contrib s i (s.edges.getD (ks t) dE) = C t := fun t => by rw [← hC]
  rw [hC', hC', hC', hC'] at hload
  -- `so4` centre
  by_cases hK4 : kindAt s i = .so4
  · exfalso
    have := fun t (ht : t < 4) => (F t ht).2.1 hK4
    rw [hK4] at hbud
    have h0 := this 0 (by omega); have h1 := this 1 (by omega)
    have h2 := this 2 (by omega); have h3 := this 3 (by omega)
    rw [hC'] at h0 h1 h2 h3
    simp only [budget] at hbud; omega
  -- per edge: an `so4` leaf or roles
  have G : ∀ t < 4, (kindAt s (js t) = .so4 ∧ kindAt s i = .fac (.C 2) ∧
        ade_crep i (s.edges.getD (ks t) dE) = .F ∧ C t = 4) ∨
      (kindAt s (js t) ≠ .so4 ∧ ∃ ρ σ, roleOf (kindAt s i) (ade_crep i (s.edges.getD (ks t) dE)) = some ρ ∧
        roleOf (kindAt s (js t)) (ade_orep i (s.edges.getD (ks t) dE)) = some σ ∧
        (ade_SD ρ).isSome ∧ (ade_SD σ).isSome ∧ roleSO σ = !roleSO ρ ∧
        C t = ell (kindAt s i) (ade_crep i (s.edges.getD (ks t) dE)) * roleDim σ ∧
        2 ≤ roleDim σ ∧ (roleSO σ = true → 3 ≤ roleDim σ) ∧ 2 ≤ roleDim ρ ∧
        (roleSO ρ = true → 3 ≤ roleDim ρ)) := by
    intro t ht
    obtain ⟨-, -, F3, F4⟩ := F t ht
    rw [hoend t ht] at F3 F4
    by_cases hj4 : kindAt s (js t) = .so4
    · obtain ⟨a, b, d⟩ := F3 hK4 hj4
      exact Or.inl ⟨hj4, a, b, by rw [← hC', d]⟩
    · obtain ⟨ρ, σ, a, a', b, d, e, f, g⟩ := F4 hK4 hj4
      exact Or.inr ⟨hj4, ρ, σ, a, a', b, d, e, by rw [← hC', f], g⟩
  -- `SU(2)` centre: excluded
  by_cases hA1 : kindAt s i = .fac (.A 1)
  · exfalso
    have : ∀ t < 4, 3 ≤ C t := by
      intro t ht
      rcases G t ht with ⟨-, h, -⟩ | ⟨-, ρ, σ, hr, -, hsr, hss, hso, hct, d1, d2, -, -⟩
      · rw [hA1] at h; cases h
      · rw [hct]; rw [hA1] at hr ⊢
        rcases ade_A1_roles hr with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
        · rw [h1]
          have : roleSO σ = true := by rw [hso]; simp [roleSO, ade_SD]
          have := d2 this; simp [ell]; omega
        · rw [h1]; simp [ell]; omega
    rw [hA1] at hbud; simp only [budget] at hbud
    have a0 := this 0 (by omega); have a1 := this 1 (by omega)
    have a2 := this 2 (by omega); have a3 := this 3 (by omega)
    omega
  -- `USp(4)` centre: only through `4`, no `so4` leaf
  have hC2 : kindAt s i = .fac (.C 2) → ∀ t < 4, kindAt s (js t) ≠ .so4 ∧
      roleOf (kindAt s i) (ade_crep i (s.edges.getD (ks t) dE)) = some (.uspF 2) := by
    intro hk2
    have lb : ∀ t < 4, 3 ≤ C t ∧ (kindAt s (js t) ≠ .so4 ∧
        roleOf (kindAt s i) (ade_crep i (s.edges.getD (ks t) dE)) = some (.uspF 2) ∨ 4 ≤ C t) := by
      intro t ht
      rcases G t ht with ⟨-, -, -, h⟩ | ⟨hj, ρ, σ, hr, -, hsr, hss, hso, hct, d1, d2, -, -⟩
      · omega
      · rw [hct]; rw [hk2] at hr ⊢
        rcases ade_C2_roles hr with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
        · rw [h1]
          have : roleSO σ = true := by rw [hso]; simp [roleSO, ade_SD, cov_roleSD]
          have := d2 this
          refine ⟨by simp [ell]; omega, Or.inl ⟨hj, ?_⟩⟩
          rw [← h1]; exact hr
        · rw [h1]; simp [ell]; omega
    rw [hk2] at hbud; simp only [budget] at hbud
    intro t ht
    rcases (lb t ht).2 with h | h
    · exact h
    · exfalso
      have a0 := (lb 0 (by omega)).1; have a1 := (lb 1 (by omega)).1
      have a2 := (lb 2 (by omega)).1; have a3 := (lb 3 (by omega)).1
      have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> omega
  -- roles at the centre
  have hrole : ∀ t < 4, kindAt s (js t) ≠ .so4 ∧ ∃ ρ,
      roleOf (kindAt s i) (ade_crep i (s.edges.getD (ks t) dE)) = some ρ ∧ (ade_SD ρ).isSome ∧
      (roleSO ρ = true → 3 ≤ roleDim ρ) := by
    intro t ht
    rcases G t ht with ⟨h4, h, -⟩ | ⟨hj, ρ, σ, hr, -, hsr, -, -, -, -, -, -, d⟩
    · exact absurd h4 (hC2 h t ht).1
    · exact ⟨hj, ρ, hr, hsr, d⟩
  -- a common role, unless `SO(7)` is mixed
  have hcommon : ∃ ρ, ∀ t < 4,
      roleOf (kindAt s i) (ade_crep i (s.edges.getD (ks t) dE)) = some ρ := by
    by_cases hk2 : kindAt s i = .fac (.C 2)
    · exact ⟨.uspF 2, fun t ht => (hC2 hk2 t ht).2⟩
    by_cases hB3 : kindAt s i = .fac (.B 3)
    · exfalso
      exact ade_dt0_B3 D hfs hff hb hf hlen hnd hlt hallv hadj hi hil hks hkinj hji hhalf hB3
    · refine ⟨ade_canon (kindAt s i), fun t ht => ?_⟩
      obtain ⟨-, ρ, hr, hs, -⟩ := hrole t ht
      rw [← ade_role_det hr hs hA1 hk2 hB3]; exact hr
  obtain ⟨ρ, hρ⟩ := hcommon
  · have H : StarAt s i ρ ks js :=
      { hi := ⟨hil, hK4⟩
        hk := fun t ht => ⟨(hks t ht).1, hhalf _ (hks t ht).1⟩
        hend := fun t ht => by
          have h := hρ t ht
          unfold ade_crep at h
          rcases (hks t ht).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [if_pos h1] at h; exact Or.inl ⟨h1, h2, by rw [h1]; exact h⟩
          · rw [if_neg (by rw [h1]; exact hji t ht)] at h
            exact Or.inr ⟨h2, h1, by rw [h2]; exact h⟩
        hj := fun t ht => ⟨hjl t ht, (hrole t ht).1⟩
        hjinj := hjinj }
    refine hstar D H (fun hso => ?_)
    obtain ⟨-, ρ', hr', hs', d'⟩ := hrole 0 (by omega)
    rw [hρ 0 (by omega)] at hr'; cases hr'
    have h3 := d' hso
    refine Classical.byContradiction fun hlt => ?_
    rcases ade_dim3 hs' hso (by omega) with rfl | h
    · rcases ade_soV3 (hρ 0 (by omega)) with h | h
      · exact hA1 h
      · have := ade_kind_adm D hfs hil h; simp [Factor.Adm] at this
    · omega

/-- **The `D̃₄` shape** (uniform `SO(8)` nodes). -/
theorem ade_dt0 (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hU : D4Uniform fs c)
    (hb : budgetOK s = true) (hf : ffB s = true) (hS : EffShape s (dtilde 0))
    (hR : Realizes s fs c) : HasHiggsWitness fs c :=
  ade_dt0_of hfs hff (fun D _ _ _ _ H hd => ade_star_witness D hfs hff hU H hd) hb hf hS hR

end

end N2.HU
