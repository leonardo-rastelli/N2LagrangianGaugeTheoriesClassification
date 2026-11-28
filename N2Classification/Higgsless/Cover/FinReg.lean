import N2Classification.Higgsless.Cover.FinArith
import N2Classification.Higgsless.Cover.ADEDtilde
import N2Classification.Higgsless.Cover.ADEEtilde
import N2Classification.Higgsless.Upper.Paper
import N2Classification.Catalogue.Iso

/-!
# Regular finite-shape trees are on the paper's list (`fin_`)

A skeleton is **regular** (`fin_Reg`) if it has no local matter (all residuals `0`), every edge
end uses a *standard* irrep (`fin_std`: `□` of `USp`/`SU(2)`, vectors of `SO`, `SO(3)`, `SO(5)`,
`SO(6)` and `SO(4)` through `adj`, `Λ²`, `Λ²` and the `so4` node; **not** the `SO(7)` spinor or the
`G₂` seven), and every node uses one irrep on all its edges (no mixed `USp(4)`, `SO(7)`, `SU(2)`).

**`fin_reg_paper`**: a flavor-free realisation of a regular skeleton whose effective graph is a
finite `A, D, E` diagram realises `skDn k` (`k ≥ 1`), `skE7` or `skE8`.  Proof:
1. the edges of the skeleton are exactly the pattern edges (`fin_surj`), so the node equation at
   every vertex is the balance `∑_{b∼a} D b = 2 D a ∓ 4` of the dimensions `D a = dim` of the
   standard irreps (`fin_budget`), with alternating types (pseudoreality, `ade_cedge`);
2. `fin_sol` (`FinArith.lean`) fixes the pattern and `(t, D)`;
3. the dimensions fix the kinds (`fin_kind`; `SO(4)` is the `so4` node, `SO(6)` is `SU(4)`), and
   the skeleton is isomorphic (`SkMap`) to the canonical skeleton `finCanon P t D`, which is
   `skDn k`, or isomorphic to `skE7`, `skE8`.
No `D4Uniform` is needed: a mixed `SO(8)` gives the triality frames `InPaperListTwisted`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-! ## Standard irreps -/

/-- Standard orthosymplectic irreps of a node kind. -/
def fin_std : Kind → Rep → Bool
  | .fac (.A 1), .F => true
  | .fac (.A 1), .adj => true
  | .fac (.A 3), .L2 => true
  | .fac (.C _), .F => true
  | .fac (.C 2), .L2 => true
  | .fac (.B _), .V => true
  | .fac (.D _), .V => true
  | .so4, .V => true
  | _, _ => false

/-- The type of a standard irrep: `F` is `USp` (`false`), the others `SO` (`true`). -/
def fin_so : Rep → Bool
  | .F => false
  | _ => true

/-- **Regular skeleton**: no local matter, standard irreps, one irrep per node. -/
def fin_Reg (s : Skeleton) : Prop :=
  (∀ i < s.nodes.length, (s.nodes.getD i dfltNode).residual = 0) ∧
  (∀ E ∈ s.edges, fin_std (kindAt s E.a) E.ra = true ∧ fin_std (kindAt s E.b) E.rb = true) ∧
  (∀ E ∈ s.edges, ∀ E' ∈ s.edges, ∀ i, (E.a = i ∨ E.b = i) → (E'.a = i ∨ E'.b = i) →
    ade_crep i E = ade_crep i E')

theorem fin_std_cases {k : Kind} {r : Rep} (h : fin_std k r = true) :
    (k = .fac (.A 1) ∧ r = .F) ∨ (k = .fac (.A 1) ∧ r = .adj) ∨ (k = .fac (.A 3) ∧ r = .L2) ∨
    (∃ n, k = .fac (.C n) ∧ r = .F) ∨ (k = .fac (.C 2) ∧ r = .L2) ∨
    (∃ n, k = .fac (.B n) ∧ r = .V) ∨ (∃ n, k = .fac (.D n) ∧ r = .V) ∨ (k = .so4 ∧ r = .V) := by
  unfold fin_std at h
  split at h <;> simp_all

/-- **Budget of a standard irrep**: `budget = ℓ (2 dim ∓ 4)`. -/
theorem fin_budget {k : Kind} {r : Rep} (h : fin_std k r = true)
    (hadm : ∀ g, k = .fac g → g.Adm) :
    budget k + (if fin_so r then 4 * ell k r else 0) =
      ell k r * (2 * dim k r) + (if fin_so r then 0 else 4 * ell k r) := by
  rcases fin_std_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · decide
  · decide
  · decide
  · have := hadm _ rfl; simp [Factor.Adm] at this
    rcases n with _ | _ | n
    · omega
    · omega
    · simp [budget, ell, dim, fin_so]; omega
  · decide
  · have := hadm _ rfl; simp [Factor.Adm] at this
    rcases n with _ | _ | n
    · omega
    · omega
    · simp [budget, ell, dim, fin_so]; omega
  · have := hadm _ rfl; simp [Factor.Adm] at this
    rcases n with _ | _ | _ | _ | n
    all_goals first | omega | (simp [budget, ell, dim, fin_so]; omega)
  · decide

theorem fin_dim_ge {k : Kind} {r : Rep} (h : fin_std k r = true)
    (hadm : ∀ g, k = .fac g → g.Adm) :
    2 ≤ dim k r ∧ (fin_so r = true → 3 ≤ dim k r) ∧ 0 < ell k r := by
  rcases fin_std_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · decide
  · decide
  · decide
  · have := hadm _ rfl; simp [Factor.Adm] at this
    rcases n with _ | _ | n
    · omega
    · omega
    · simp [ell, dim, fin_so]; omega
  · decide
  · have := hadm _ rfl; simp [Factor.Adm] at this
    rcases n with _ | _ | n
    · omega
    · omega
    · simp [ell, dim, fin_so]; omega
  · have := hadm _ rfl; simp [Factor.Adm] at this
    rcases n with _ | _ | _ | _ | n
    all_goals first | omega | (simp [ell, dim, fin_so]; omega)
  · decide

/-- The role type of a standard irrep. -/
theorem fin_roleSO {k : Kind} {r : Rep} {ρ : Role} (h : fin_std k r = true)
    (hρ : roleOf k r = some ρ) : roleSO ρ = fin_so r := by
  rcases fin_std_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals simp [roleOf] at hρ
  all_goals first
    | (subst hρ; first | exact roleSO_suF2 | exact roleSO_soV _ | exact roleSO_uspF _)
    | (rcases n with _ | _ | n <;> simp [roleOf] at hρ <;> subst hρ <;>
        first | exact roleSO_soV _ | exact roleSO_uspF _ | rfl)
    | skip

/-- **Kinds from types and dimensions** (`D` even `≥ 4`). -/
theorem fin_kind {k : Kind} {r : Rep} (h : fin_std k r = true) (hadm : ∀ g, k = .fac g → g.Adm)
    (hev : dim k r % 2 = 0) (h4 : 4 ≤ dim k r) :
    (fin_so r = false → k = .fac (.C (dim k r / 2)) ∧ r = .F) ∧
    (fin_so r = true → k = soK (dim k r) ∧ r = soR (dim k r)) := by
  rcases fin_std_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [dim] at h4
  · simp [dim] at h4
  · exact ⟨fun h => by simp [fin_so] at h, fun _ => by simp [dim, soK, soR]⟩
  · have := hadm _ rfl; simp [Factor.Adm] at this
    rcases n with _ | _ | n
    · omega
    · omega
    · refine ⟨fun _ => ⟨?_, rfl⟩, fun h => by simp [fin_so] at h⟩
      simp [dim]
  · simp [dim] at hev
  · have := hadm _ rfl; simp [Factor.Adm] at this
    rcases n with _ | _ | n
    · omega
    · omega
    · simp [dim] at hev
  · have := hadm _ rfl; simp [Factor.Adm] at this
    rcases n with _ | _ | _ | _ | n
    all_goals first | omega | skip
    refine ⟨fun h => by simp [fin_so] at h, fun _ => ?_⟩
    dsimp only [dim, soK, soR]
    refine ⟨?_, ?_⟩
    · rw [if_neg (by omega), if_neg (by omega)]; congr 2; omega
    · rw [if_neg (by omega)]
  · exact ⟨fun h => by simp [fin_so] at h, fun _ => by simp [dim, soK, soR]⟩

/-! ## Edges of a realisation -/

section
variable {s : Skeleton} {fs : List Factor} {c : List SHyper}

/-- The `a` end of an edge is never `so4`; an `so4` `b` end hangs off a `USp(4)` through `□`. -/
theorem fin_edge_so4 (D : RealData s fs c) {k : Nat} (hk : k < s.edges.length)
    (hh : (s.edges.getD k dE).half = true) :
    kindAt s (s.edges.getD k dE).a ≠ .so4 ∧
    (kindAt s (s.edges.getD k dE).b = .so4 → kindAt s (s.edges.getD k dE).a = .fac (.C 2) ∧
      (s.edges.getD k dE).ra = .F ∧ (s.edges.getD k dE).rb = .V) := by
  obtain ⟨_, hEH⟩ := D.half_edge hk hh
  generalize s.edges.getD k dE = E at hEH ⊢
  obtain ⟨_, hEH⟩ := hEH
  split at hEH
  · rename_i hb
    obtain ⟨ka, ra, rb, _⟩ := hEH
    exact ⟨by rw [ka]; decide, fun _ => ⟨ka, ra, rb⟩⟩
  · rename_i hb
    obtain ⟨_, ⟨ρa, ha, _⟩, _⟩ := hEH
    refine ⟨fun h => by rw [h] at ha; simp [roleOf] at ha, fun h => absurd h hb⟩


/-- The two irreps of an edge of a regular realisation have opposite types. -/
theorem fin_edge_alt (D : RealData s fs c) (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hreg : fin_Reg s) {k : Nat} (hk : k < s.edges.length)
    (hh : (s.edges.getD k dE).half = true) :
    fin_so (s.edges.getD k dE).ra ≠ fin_so (s.edges.getD k dE).rb := by
  have hmem : s.edges.getD k dE ∈ s.edges := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem _
  obtain ⟨std1, std2⟩ := hreg.2.1 _ hmem
  obtain ⟨na, hso4⟩ := fin_edge_so4 D hk hh
  by_cases hb : kindAt s (s.edges.getD k dE).b = .so4
  · obtain ⟨_, ra, rb⟩ := hso4 hb
    rw [ra, rb]; decide
  · obtain ⟨-, -, -, F4⟩ := ade_cedge D hfs hff hk hh (i := (s.edges.getD k dE).a) (Or.inl rfl)
    have ho : ade_oend (s.edges.getD k dE).a (s.edges.getD k dE) = (s.edges.getD k dE).b := by
      simp [ade_oend]
    rw [ho] at F4
    obtain ⟨ρ, σ, h1, h2, -, -, h3, -⟩ := F4 na hb
    simp only [ade_crep, ade_orep, if_true] at h1 h2
    rw [← fin_roleSO std1 h1, ← fin_roleSO std2 h2, h3]
    cases roleSO ρ <;> decide

end

/-! ## Adjacency facts for simple patterns -/

theorem fin_lsum_pos {l : List (Nat × Nat)} {a b : Nat}
    (h : 1 ≤ lsum (l.map fun e =>
      (if e.1 = a ∧ e.2 = b then 1 else 0) + (if e.2 = a ∧ e.1 = b then 1 else 0))) :
    ∃ x ∈ l, (x.1 = a ∧ x.2 = b) ∨ (x.2 = a ∧ x.1 = b) := by
  induction l with
  | nil => simp [lsum] at h
  | cons x xs ih =>
    simp only [List.map_cons, lsum] at h
    by_cases hx : (x.1 = a ∧ x.2 = b) ∨ (x.2 = a ∧ x.1 = b)
    · exact ⟨x, List.mem_cons_self .., hx⟩
    · have h1 : ¬ (x.1 = a ∧ x.2 = b) := fun h => hx (Or.inl h)
      have h2 : ¬ (x.2 = a ∧ x.1 = b) := fun h => hx (Or.inr h)
      rw [if_neg h1, if_neg h2] at h
      obtain ⟨y, hy, hy'⟩ := ih (by omega)
      exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩

theorem fin_adj_pos {P : Pattern} {a b : Nat} (h : 1 ≤ P.adj a b) :
    ∃ e < P.edges.length, ((pE P e).1 = a ∧ (pE P e).2 = b) ∨ ((pE P e).2 = a ∧ (pE P e).1 = b) := by
  obtain ⟨x, hx, hx'⟩ := fin_lsum_pos h
  obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hx
  refine ⟨e, he, ?_⟩
  unfold pE; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]; exact hx'

theorem fin_adj_self {P : Pattern} (hne : ∀ e ∈ P.edges, e.1 ≠ e.2) (a : Nat) : P.adj a a = 0 := by
  unfold Pattern.adj
  generalize P.edges = l at hne
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have := hne x (List.mem_cons_self ..)
    simp only [List.map_cons, lsum]
    rw [if_neg (by omega), if_neg (by omega), ih (fun y hy => hne y (List.mem_cons_of_mem _ hy))]

/-! ## The pattern edges are all the skeleton edges -/

namespace TreeCtx
variable {s : Skeleton} {P : Pattern} (C : TreeCtx s P)

theorem vx_of {j : Nat} (hj : j < s.nodes.length) : ∃ a < P.m, C.vx a = j := by
  obtain ⟨a, ha, h⟩ := List.getElem_of_mem (C.iso.2.2.2.1 j hj)
  refine ⟨a, by rw [← C.iso.1]; exact ha, ?_⟩
  unfold vx; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]; exact h

/-- **Every skeleton edge is the image of a pattern edge.** -/
theorem fin_surj (hends : ∀ E ∈ s.edges, E.a < s.nodes.length ∧ E.b < s.nodes.length)
    (hne : ∀ e ∈ P.edges, e.1 ≠ e.2) (hnd : (P.edges.map maxE).Nodup) :
    ∀ k < s.edges.length, ∃ e < P.edges.length, C.ks e = k := by
  intro k hk
  have hmem : s.edges.getD k dE ∈ s.edges := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem _
  obtain ⟨ha, hb⟩ := hends _ hmem
  obtain ⟨a, ha', hva⟩ := C.vx_of ha
  obtain ⟨b, hb', hvb⟩ := C.vx_of hb
  have j : ade_joins s k (C.vx a) (C.vx b) := Or.inl ⟨hva.symm, hvb.symm⟩
  have h1 := ade_effAdj_one hk j
  have hadj := C.iso.2.2.2.2 a b ha' hb'
  have e1 : effAdj s (C.vx a) (C.vx b) = P.adj a b := hadj
  rw [e1] at h1
  by_cases hab : a = b
  · subst hab; rw [fin_adj_self hne] at h1; omega
  obtain ⟨e, he, hE⟩ := fin_adj_pos h1
  refine ⟨e, he, ?_⟩
  have j' : ade_joins s (C.ks e) (C.vx a) (C.vx b) := by
    have := C.ks_j e he
    rcases hE with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at this; exact this
    · rw [h1, h2] at this
      unfold ade_joins at this ⊢
      rcases this with h | h
      · exact Or.inr h
      · exact Or.inl h
  by_cases hk' : C.ks e = k
  · exact hk'
  exfalso
  have := ade_effAdj_two (C.ks_lt e he) hk hk' j' j
  rw [e1] at this
  have := adj_le_one_of P hne hnd a b
  omega

/-- **The load is the sum over pattern edges.** -/
theorem fin_load (hsurj : ∀ k < s.edges.length, ∃ e < P.edges.length, C.ks e = k) (x : Nat) :
    load s x = ((List.range P.edges.length).map fun e => ade_contrib s x (C.sE e)).sum := by
  rw [ade_load_eq, ade_sum_eq_nsum _ dE]
  rw [ade_nsum_eq_sum _ _ ((List.range P.edges.length).map C.ks)
    (ade_nodup_map List.nodup_range (fun e he e' he' h =>
      C.ks_inj e (List.mem_range.mp he) e' (List.mem_range.mp he') h))
    (fun k hk => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk; exact C.ks_lt e (List.mem_range.mp he))
    (fun k hk hni => by
      obtain ⟨e, he, rfl⟩ := hsurj k hk
      exact absurd (List.mem_map.mpr ⟨e, List.mem_range.mpr he, rfl⟩) hni)]
  simp [List.map_map, sE, Function.comp_def]

/-- Contribution of a pattern edge at one of its ends. -/
theorem fin_contrib {e a b : Nat} (he : e < P.edges.length) (h : C.Ends e a b) :
    ade_contrib s (C.vx a) (C.sE e) = ell (C.K a) (C.Rp e a) * dim (C.K b) (C.Rp e b) := by
  have hne : (C.sE e).a ≠ (C.sE e).b := by
    have := C.vx_ne he
    rcases C.sE_ends he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
      first | exact this | exact Ne.symm this
  rw [ade_contrib_eq (C.sE_half he) hne (Ends.inc C he h), Ends.oend C he h, Ends.orep C he h]
  rfl

/-- Contribution of a pattern edge at a vertex that is not one of its ends. -/
theorem fin_contrib0 {e a : Nat} (he : e < P.edges.length) (ha : a < P.m)
    (h1 : (pE P e).1 ≠ a) (h2 : (pE P e).2 ≠ a) : ade_contrib s (C.vx a) (C.sE e) = 0 := by
  have r := C.rng e he
  have n1 : C.vx (pE P e).1 ≠ C.vx a := fun h => h1 (C.vx_inj r.1 ha h)
  have n2 : C.vx (pE P e).2 ≠ C.vx a := fun h => h2 (C.vx_inj r.2 ha h)
  unfold ade_contrib
  rcases C.sE_ends he with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> simp [n1, n2]

end TreeCtx

/-! ## The balance equations -/

theorem fin_sum_range_pE (P : Pattern) (c : Nat) (g : Nat × Nat → Nat) :
    ((List.range P.edges.length).map fun e => c * g (pE P e)).sum = c * lsum (P.edges.map g) := by
  have hl : (List.range P.edges.length).map (pE P) = P.edges := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [pE, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  have aux : ∀ L : List Nat, (L.map fun e => c * g (pE P e)).sum = c * lsum ((L.map (pE P)).map g) := by
    intro L
    induction L with
    | nil => simp [lsum]
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, lsum, ih]; rw [Nat.mul_add]
  rw [aux, hl]


section Sol
variable {s : Skeleton} {P : Pattern} (C : TreeCtx s P) {fs : List Factor} {c : List SHyper}
  (D : RealData s fs c)

include D in
theorem fin_budget_pos {i : Nat} (hi : i < s.nodes.length) : 0 < budget (kindAt s i) := by
  have hK := D.kind i hi (D.φ i) (self_mem_nodeFacs i)
  generalize kindAt s i = k at hK ⊢
  cases k with
  | fac g => exact hK.1
  | so4 => decide

theorem fin_sE_mem {e : Nat} (he : e < P.edges.length) : C.sE e ∈ s.edges := by
  unfold TreeCtx.sE
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (C.ks_lt e he)]; exact List.getElem_mem _

theorem fin_crep_cases {e : Nat} (he : e < P.edges.length) :
    (C.Rp e (pE P e).1 = (C.sE e).ra ∧ C.Rp e (pE P e).2 = (C.sE e).rb ∧
      C.K (pE P e).1 = kindAt s (C.sE e).a ∧ C.K (pE P e).2 = kindAt s (C.sE e).b) ∨
    (C.Rp e (pE P e).1 = (C.sE e).rb ∧ C.Rp e (pE P e).2 = (C.sE e).ra ∧
      C.K (pE P e).1 = kindAt s (C.sE e).b ∧ C.K (pE P e).2 = kindAt s (C.sE e).a) := by
  unfold TreeCtx.Rp TreeCtx.K
  rcases C.sE_ends he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨C.crep_a he h1, C.crep_b he h2, by rw [h1], by rw [h2]⟩
  · right; exact ⟨C.crep_b he h2, C.crep_a he h1, by rw [h2], by rw [h1]⟩

include D in
/-- **A regular finite-shape realisation gives a balanced alternating dimension vector.** -/
theorem fin_solOf (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true)
    (hreg : fin_Reg s) (hsurj : ∀ k < s.edges.length, ∃ e < P.edges.length, C.ks e = k) :
    ∃ r : Nat → Rep, (∀ a < P.m, fin_std (C.K a) (r a) = true) ∧
      (∀ e < P.edges.length, ∀ a b, C.Ends e a b → C.Rp e a = r a) ∧
      FinSol P (fun a => fin_so (r a)) (fun a => dim (C.K a) (r a)) := by
  have hadm : ∀ a < P.m, ∀ g, C.K a = .fac g → g.Adm :=
    fun a ha g hg => ade_kind_adm D hfs (C.vx_lt ha) hg
  -- every vertex has an edge
  have hinc : ∀ a < P.m, ∃ e, e < P.edges.length ∧ ((pE P e).1 = a ∨ (pE P e).2 = a) := by
    intro a ha
    refine Classical.byContradiction fun hn => ?_
    have hz : load s (C.vx a) = 0 := by
      rw [C.fin_load hsurj]
      have : ∀ e ∈ List.range P.edges.length, ade_contrib s (C.vx a) (C.sE e) = 0 := by
        intro e he
        have he' := List.mem_range.mp he
        exact C.fin_contrib0 he' ha (fun h => hn ⟨e, he', Or.inl h⟩) (fun h => hn ⟨e, he', Or.inr h⟩)
      rw [List.map_congr_left this]
      generalize List.range P.edges.length = l
      induction l with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]
    have := ade_budget_eq hb (C.vx_lt ha)
    rw [hz, hreg.1 _ (C.vx_lt ha)] at this
    have := fin_budget_pos D (C.vx_lt ha)
    omega
  let r : Nat → Rep := fun a =>
    if h : ∃ e, e < P.edges.length ∧ ((pE P e).1 = a ∨ (pE P e).2 = a) then
      C.Rp (Classical.choose h) a else .V
  have hr : ∀ e < P.edges.length, ∀ a b, C.Ends e a b → C.Rp e a = r a := by
    intro e he a b hab
    have ha := (TreeCtx.Ends.lt C he hab).1
    have h := hinc a ha
    simp only [r, dif_pos h]
    obtain ⟨he0, hi0⟩ := Classical.choose_spec h
    have i1 : (C.sE e).a = C.vx a ∨ (C.sE e).b = C.vx a := TreeCtx.Ends.inc C he hab
    have i2 : (C.sE (Classical.choose h)).a = C.vx a ∨ (C.sE (Classical.choose h)).b = C.vx a := by
      rcases hi0 with h0 | h0
      · have := C.sE_inc1 he0; rw [h0] at this; exact this
      · have := C.sE_inc2 he0; rw [h0] at this; exact this
    exact hreg.2.2 _ (fin_sE_mem C he) _ (fin_sE_mem C he0) _ i1 i2
  have hstd : ∀ a < P.m, fin_std (C.K a) (r a) = true := by
    intro a ha
    obtain ⟨e, he, hi⟩ := hinc a ha
    have hst := hreg.2.1 _ (fin_sE_mem C he)
    rcases hi with rfl | rfl
    · rw [← hr e he _ _ (Or.inl ⟨rfl, rfl⟩)]
      rcases fin_crep_cases C he with ⟨h1, -, h3, -⟩ | ⟨h1, -, h3, -⟩ <;> rw [h1, h3]
      · exact hst.1
      · exact hst.2
    · rw [← hr e he _ _ (Or.inr ⟨rfl, rfl⟩)]
      rcases fin_crep_cases C he with ⟨-, h1, -, h3⟩ | ⟨-, h1, -, h3⟩ <;> rw [h1, h3]
      · exact hst.2
      · exact hst.1
  refine ⟨r, hstd, hr, ⟨?_, ?_, ?_, ?_⟩⟩
  · -- balance
    intro a ha
    have hl : load s (C.vx a) = ell (C.K a) (r a) * finNbr P (fun a => dim (C.K a) (r a)) a := by
      rw [C.fin_load hsurj]
      unfold finNbr
      rw [← fin_sum_range_pE]
      apply congrArg
      apply List.map_congr_left
      intro e he
      have he' := List.mem_range.mp he
      have hne := C.ne12 e he'
      by_cases h1 : (pE P e).1 = a
      · have hE : C.Ends e a (pE P e).2 := Or.inl ⟨h1.symm, rfl⟩
        rw [C.fin_contrib he' hE, hr e he' _ _ hE, hr e he' _ _ (Or.inr ⟨rfl, h1.symm⟩),
          if_pos h1, if_neg (by omega)]
        simp
      · by_cases h2 : (pE P e).2 = a
        · have hE : C.Ends e a (pE P e).1 := Or.inr ⟨h2.symm, rfl⟩
          rw [C.fin_contrib he' hE, hr e he' _ _ hE, hr e he' _ _ (Or.inl ⟨rfl, h2.symm⟩),
            if_neg h1, if_pos h2]
          simp
        · rw [C.fin_contrib0 he' ha h1 h2, if_neg h1, if_neg h2]; simp
    have hbud := ade_budget_eq hb (C.vx_lt ha)
    rw [hreg.1 _ (C.vx_lt ha), hl] at hbud
    have hf := fin_budget (hstd a ha) (hadm a ha)
    have hpos := (fin_dim_ge (hstd a ha) (hadm a ha)).2.2
    show finNbr P (fun a => dim (C.K a) (r a)) a + (if fin_so (r a) then 4 else 0) =
      2 * dim (C.K a) (r a) + (if fin_so (r a) then 0 else 4)
    unfold TreeCtx.K at hf hbud hpos ⊢
    apply Nat.eq_of_mul_eq_mul_left hpos
    revert hf hbud
    cases fin_so (r a) <;> simp <;> intros <;>
      first | (rw [Nat.mul_add]; omega) | (rw [Nat.mul_add, Nat.mul_comm 2]; omega) |
        (simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm] at *; omega)
  · -- alternation
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hx
    have hpE : P.edges[e] = pE P e := by
      unfold pE; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]; rfl
    rw [hpE]
    have halt := fin_edge_alt D hfs hff hreg (C.ks_lt e he) (C.sE_half he)
    have e1 := hr e he _ _ (Or.inl ⟨rfl, rfl⟩)
    have e2 := hr e he _ _ (Or.inr ⟨rfl, rfl⟩)
    show fin_so (r (pE P e).1) ≠ fin_so (r (pE P e).2)
    rw [← e1, ← e2]
    rcases fin_crep_cases C he with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩ <;> rw [h1, h2]
    · exact halt
    · exact fun h => halt h.symm
  · intro a ha; exact (fin_dim_ge (hstd a ha) (hadm a ha)).1
  · intro a ha h; exact (fin_dim_ge (hstd a ha) (hadm a ha)).2.1 h

end Sol


/-! ## The canonical skeleton -/

/-- The half-bifundamental of the pattern edge `x` (oriented `SO → USp`, or `USp → so4`). -/
def finCE (t : Nat → Bool) (D : Nat → Nat) (x : Nat × Nat) : Edge :=
  if t x.1 then bfe (D x.1) x.1 x.2 else bfe (D x.2) x.2 x.1

/-- The bifundamental orthosymplectic skeleton on `P` with types `t`, dimensions `D`. -/
def finCanon (P : Pattern) (t : Nat → Bool) (D : Nat → Nat) : Skeleton :=
  ⟨(List.range P.m).map (fun a => if t a then soN (D a) else spN (D a)), P.edges.map (finCE t D)⟩

theorem finCanon_congr {P : Pattern} {t t' : Nat → Bool} {D D' : Nat → Nat}
    (h : ∀ a < P.m, t a = t' a ∧ D a = D' a) (hrng : ∀ x ∈ P.edges, x.1 < P.m ∧ x.2 < P.m) :
    finCanon P t D = finCanon P t' D' := by
  unfold finCanon
  congr 1
  · apply List.map_congr_left
    intro a ha
    obtain ⟨h1, h2⟩ := h a (List.mem_range.mp ha)
    rw [h1, h2]
  · apply List.map_congr_left
    intro x hx
    obtain ⟨r1, r2⟩ := hrng x hx
    unfold finCE
    rw [(h _ r1).1, (h _ r1).2, (h _ r2).2]

theorem fin_soK_so4 {N : Nat} : soK N = .so4 ↔ N = 4 := by
  unfold soK; constructor
  · intro h; split at h
    · assumption
    · split at h <;> cases h
  · intro h; subst h; rfl

theorem fin_soR_ne_F (N : Nat) : soR N ≠ .F := by unfold soR; split <;> decide

section Map
variable {s : Skeleton} {P : Pattern} (C : TreeCtx s P) {fs : List Factor} {c : List SHyper}
  (D : RealData s fs c)

include D in
/-- **The skeleton is the canonical one** (once the dimensions are even and `≥ 4`). -/
theorem fin_skmap (hfs : ∀ f ∈ fs, f.Adm) (hreg : fin_Reg s)
    (hsurj : ∀ k < s.edges.length, ∃ e < P.edges.length, C.ks e = k) (r : Nat → Rep)
    (hstd : ∀ a < P.m, fin_std (C.K a) (r a) = true)
    (hr : ∀ e < P.edges.length, ∀ a b, C.Ends e a b → C.Rp e a = r a)
    (hsol : FinSol P (fun a => fin_so (r a)) (fun a => dim (C.K a) (r a)))
    (hev : ∀ a < P.m, dim (C.K a) (r a) % 2 = 0 ∧ 4 ≤ dim (C.K a) (r a)) :
    ∃ σ τ fl, SkMap s (finCanon P (fun a => fin_so (r a)) (fun a => dim (C.K a) (r a))) σ τ fl := by
  have hadm : ∀ a < P.m, ∀ g, C.K a = .fac g → g.Adm :=
    fun a ha g hg => ade_kind_adm D hfs (C.vx_lt ha) hg
  have hkind := fun a (ha : a < P.m) => fin_kind (hstd a ha) (hadm a ha) (hev a ha).1 (hev a ha).2
  -- sizes
  have hn : s.nodes.length = P.m := by
    obtain ⟨hlen, hnd, hlt, hall, _⟩ := C.iso
    have := (perm_of_nodup_mem hnd List.nodup_range (fun j => by
      constructor
      · intro hj; exact List.mem_range.mpr (hlt j hj)
      · intro hj; exact hall j (List.mem_range.mp hj))).length_eq
    simp at this; omega
  let σ : Nat → Nat := fun j => if h : ∃ a, a < P.m ∧ C.vx a = j then Classical.choose h else 0
  have hσ : ∀ a < P.m, σ (C.vx a) = a := by
    intro a ha
    have h : ∃ a', a' < P.m ∧ C.vx a' = C.vx a := ⟨a, ha, rfl⟩
    simp only [σ, dif_pos h]
    obtain ⟨h1, h2⟩ := Classical.choose_spec h
    exact C.vx_inj h1 ha h2
  let fl : Edge → Bool := fun E => decide (E.ra = .F) && !decide (kindAt s E.b = .so4)
  -- the edge identity
  have hedge : ∀ e < P.edges.length,
      imgE σ fl (C.sE e) = finCE (fun a => fin_so (r a)) (fun a => dim (C.K a) (r a)) (pE P e) := by
    intro e he
    have hrng := C.rng e he
    have halt := hsol.alt (pE P e) (pE_mem he)
    have hh := C.sE_half he
    obtain ⟨na, nb⟩ := fin_edge_so4 D (C.ks_lt e he) hh
    -- symmetric form of `finCE`
    have hsym : ∀ x y, fin_so (r x) ≠ fin_so (r y) →
        finCE (fun a => fin_so (r a)) (fun a => dim (C.K a) (r a)) (x, y) =
        finCE (fun a => fin_so (r a)) (fun a => dim (C.K a) (r a)) (y, x) := by
      intro x y hxy
      unfold finCE; simp only
      revert hxy; cases fin_so (r x) <;> cases fin_so (r y) <;> simp
    -- reduce to the orientation of the skeleton edge
    have key : ∀ α β, α < P.m → β < P.m → (C.sE e).a = C.vx α → (C.sE e).b = C.vx β →
        C.Ends e α β →
        imgE σ fl (C.sE e) =
          finCE (fun a => fin_so (r a)) (fun a => dim (C.K a) (r a)) (α, β) := by
      intro α β hα hβ ea eb hab
      have rα : (C.sE e).ra = r α := by rw [← hr e he _ _ hab]; exact (C.crep_a he ea).symm
      have hba : C.Ends e β α := by
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      have rβ : (C.sE e).rb = r β := by
        rw [← hr e he _ _ hba]
        exact (C.crep_b he eb).symm
      have kα : kindAt s (C.sE e).a = C.K α := by rw [ea]; rfl
      have kβ : kindAt s (C.sE e).b = C.K β := by rw [eb]; rfl
      have tab : fin_so (r α) ≠ fin_so (r β) := by
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact halt
        · rw [h1, h2]; exact fun h => halt h.symm
      have hE : C.sE e = ⟨C.vx α, C.vx β, r α, r β, true⟩ := by
        rw [← ea, ← eb, ← rα, ← rβ, ← hh]
      change kindAt s (C.sE e).a ≠ .so4 at na
      change kindAt s (C.sE e).b = .so4 → kindAt s (C.sE e).a = .fac (.C 2) ∧ (C.sE e).ra = .F ∧
        (C.sE e).rb = .V at nb
      rw [kα] at na; rw [kβ, kα] at nb
      unfold finCE
      simp only
      cases hta : fin_so (r α)
      · -- `α` is the `USp` end
        have htb : fin_so (r β) = true := by rw [hta] at tab; revert tab; cases fin_so (r β) <;> simp
        obtain ⟨kA, rA⟩ := (hkind α hα).1 hta
        obtain ⟨kB, rB⟩ := (hkind β hβ).2 htb
        rw [if_neg (by simp)]
        generalize hNb : dim (C.K β) (r β) = Nb at kB rB ⊢
        by_cases h4 : Nb = 4
        · have : C.K β = .so4 := by rw [kB, h4]; rfl
          have hfl : fl (C.sE e) = false := by simp [fl, kβ, this]
          rw [imgE, if_neg (by simp [hfl]), hE]
          unfold mapE bfe; simp only
          rw [if_pos h4, hσ α hα, hσ β hβ, rA, rB, h4]; rfl
        · have hk4 : C.K β ≠ .so4 := by rw [kB]; exact fun h => h4 (fin_soK_so4.mp h)
          have hfl : fl (C.sE e) = true := by simp [fl, kβ, hk4, rα, rA]
          rw [imgE, if_pos hfl, hE]
          unfold mapE flipE bfe; simp only
          rw [if_neg h4, hσ α hα, hσ β hβ, rA, rB]
      · -- `α` is the `SO` end
        obtain ⟨kA, rA⟩ := (hkind α hα).2 hta
        have htb : fin_so (r β) = false := by rw [hta] at tab; revert tab; cases fin_so (r β) <;> simp
        obtain ⟨kB, rB⟩ := (hkind β hβ).1 htb
        generalize hNa : dim (C.K α) (r α) = Na at kA rA ⊢
        have h4 : Na ≠ 4 := fun h => na (by rw [kA, h]; rfl)
        have hfl : fl (C.sE e) = false := by simp [fl, rα, rA, fin_soR_ne_F]
        rw [if_pos rfl, imgE, if_neg (by simp [hfl]), hE]
        unfold mapE bfe; simp only
        rw [if_neg h4, hσ α hα, hσ β hβ, rA, rB]
    rcases C.sE_ends he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact key _ _ hrng.1 hrng.2 h1 h2 (Or.inl ⟨rfl, rfl⟩)
    · rw [key _ _ hrng.2 hrng.1 h1 h2 (Or.inr ⟨rfl, rfl⟩)]
      exact hsym _ _ (fun h => halt h.symm)
  refine ⟨σ, C.vx, fl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [finCanon, hn]
  · intro j hj
    rw [hn] at hj
    obtain ⟨a, ha, rfl⟩ := C.vx_of (by rw [hn]; exact hj)
    rw [hσ a ha, hn]; exact ha
  · intro a ha; rw [hn] at ha; exact C.vx_lt ha
  · intro j hj
    obtain ⟨a, ha, rfl⟩ := C.vx_of hj
    rw [hσ a ha]
  · intro a ha; rw [hn] at ha; exact hσ a ha
  · intro j hj
    obtain ⟨a, ha, rfl⟩ := C.vx_of hj
    rw [hσ a ha]
    simp only [kindAt, finCanon, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range ha, Option.map_some, Option.getD_some]
    show (if fin_so (r a) then soN _ else spN _).k = C.K a
    cases h : fin_so (r a)
    · obtain ⟨k1, -⟩ := (hkind a ha).1 h
      exact k1.symm
    · obtain ⟨k1, -⟩ := (hkind a ha).2 h
      exact k1.symm
  · intro j hj
    obtain ⟨a, ha, rfl⟩ := C.vx_of hj
    rw [hσ a ha, hreg.1 _ hj]
    simp only [finCanon, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range ha, Option.map_some, Option.getD_some]
    split <;> rfl
  · -- edges
    have hperm : ((List.range P.edges.length).map C.ks).Perm (List.range s.edges.length) :=
      perm_of_nodup_mem (ade_nodup_map List.nodup_range (fun e he e' he' h =>
        C.ks_inj e (List.mem_range.mp he) e' (List.mem_range.mp he') h)) List.nodup_range
        (fun k => by
          constructor
          · intro hk; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
            exact List.mem_range.mpr (C.ks_lt e (List.mem_range.mp he))
          · intro hk; obtain ⟨e, he, rfl⟩ := hsurj k (List.mem_range.mp hk)
            exact List.mem_map.mpr ⟨e, List.mem_range.mpr he, rfl⟩)
    have hs : s.edges = (List.range s.edges.length).map (fun k => s.edges.getD k dE) := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    have hP : P.edges = (List.range P.edges.length).map (pE P) := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp [pE, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    have h1 := (hperm.map (fun k => s.edges.getD k dE)).map (imgE σ fl)
    rw [← hs, List.map_map, List.map_map] at h1
    refine List.Perm.trans ?_ h1
    have hP' : ∀ f : Nat × Nat → Edge,
        P.edges.map f = (List.range P.edges.length).map (fun e => f (pE P e)) := by
      intro f; conv => lhs; rw [hP]
      rw [List.map_map]; rfl
    show (P.edges.map _).Perm _
    rw [hP']
    apply List.Perm.of_eq
    apply List.map_congr_left
    intro e he
    exact (hedge e (List.mem_range.mp he)).symm
  · intro E hE hfl
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hE
    have hg : s.edges[k] = s.edges.getD k dE := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
    rw [hg] at hfl ⊢
    refine ⟨(fin_edge_so4 D hk (C.half k hk)).1, ?_⟩
    simp [fl] at hfl
    exact hfl.2

end Map


/-! ## The canonical skeleta are the paper's -/

theorem fin_canon_Dn {k : Nat} (hk : 1 ≤ k) : finCanon (tri 1 1 (2 * k - 1)) fdnT (fdnD k) = skDn k := by
  unfold finCanon skDn
  congr 1
  · show (List.range (1 + 1 + 1 + (2 * k - 1))).map _ = _
    rw [show 1 + 1 + 1 + (2 * k - 1) = 3 + (2 * k - 1) by omega, List.range_add, List.map_append,
      List.map_map]
    congr 1
    unfold dnChainNodes
    apply List.map_congr_left
    intro u hu
    have hu' := List.mem_range.mp hu
    show (if fdnT (3 + u) then soN (fdnD k (3 + u)) else spN (fdnD k (3 + u))) = _
    unfold fdnT fdnD
    by_cases h : u % 2 = 0
    · simp [h, show 3 + u - 3 = u by omega, show ¬ (3 + u ≤ 2) by omega]
    · simp [h, show 3 + u - 3 = u by omega, show ¬ (3 + u ≤ 2) by omega]
  · show (triEdges 1 1 (2 * k - 1)).map _ = _
    have hr : 2 * k - 1 ≠ 0 := by omega
    simp only [triEdges, show (1 : Nat) ≠ 0 by omega, hr, if_false, List.cons_append,
      List.nil_append, List.map_cons, fin_chainEdges, Nat.sub_self, List.range_zero, List.map_nil]
    unfold dnChainEdges
    rw [show 2 * k - 1 = (2 * k - 1 - 1) + 1 by omega, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.map_map]
    simp only [List.cons.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [finCE, fdnT, fdnD]
    · simp [finCE, fdnT, fdnD]
    · simp [finCE, fdnT, fdnD]
    · apply List.map_congr_left
      intro i hi
      have hi' := List.mem_range.mp hi
      show finCE fdnT (fdnD k) (1 + 1 + 1 + i, 1 + 1 + 1 + i + 1) = _
      unfold finCE fdnT fdnD
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      by_cases h : i % 2 = 0
      · have h1 : ¬ (i + 1) % 2 = 0 := by omega
        simp [h, h1, show 1 + 1 + 1 + i - 3 = i by omega, show ¬ (3 + i ≤ 2) by omega]
        congr 1 <;> omega
      · have h1 : (i + 1) % 2 = 0 := by omega
        simp [h, h1, show 1 + 1 + 1 + i - 3 = i by omega, show 1 + 1 + 1 + i + 1 - 3 = i + 1 by omega,
          show ¬ (3 + i ≤ 2) by omega, show ¬ (3 + i ≤ 1) by omega]
        congr 1 <;> omega

/-- `finCanon (tri 1 2 3) e7T e7D` is `skE7` up to relabelling. -/
theorem fin_canon_E7 : SkMap (finCanon (tri 1 2 3) e7T e7D) skE7
    (fun a => [0, 6, 4, 5, 1, 2, 3].getD a 0) (fun j => [0, 4, 5, 6, 2, 3, 1].getD j 0)
    (fun _ => false) where
  len := by decide +kernel
  ltσ := by decide +kernel
  ltτ := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel
  kind := by decide +kernel
  res := by decide +kernel
  edges := by decide +kernel
  flip := by decide +kernel

/-- `finCanon (tri 1 2 4) e8T e8D` is `skE8` up to relabelling. -/
theorem fin_canon_E8 : SkMap (finCanon (tri 1 2 4) e8T e8D) skE8
    (fun a => [0, 7, 5, 6, 1, 2, 3, 4].getD a 0) (fun j => [0, 4, 5, 6, 7, 2, 3, 1].getD j 0)
    (fun _ => false) where
  len := by decide +kernel
  ltσ := by decide +kernel
  ltτ := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel
  kind := by decide +kernel
  res := by decide +kernel
  edges := by decide +kernel
  flip := by decide +kernel


/-! ## The theorem -/

theorem fin_rng {P : Pattern} (hP : IsFiniteADE P) : ∀ e ∈ P.edges, e.1 < P.m ∧ e.2 < P.m := by
  rcases hP with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩ | rfl | rfl | rfl
  · intro e he
    simp only [path, fin_chainEdges, List.mem_map, List.mem_range] at he ⊢
    obtain ⟨i, hi, rfl⟩ := he
    simp; omega
  all_goals exact tri_rng _ _ _ _

theorem fdnD_ev {k a : Nat} (hk : 1 ≤ k) (ha : a < 2 * k + 2) : fdnD k a % 2 = 0 ∧ 4 ≤ fdnD k a := by
  unfold fdnD
  split
  · omega
  · split
    · omega
    · split <;> omega

/-- **Regular finite-shape trees are (iii), (iv) or (v)** (paper §3.6, "Bifundamental quivers on
Dynkin graphs"; any `8_v/8_s/8_c` choice at `SO(8)` nodes). -/
theorem fin_reg_paper {s : Skeleton} {P : Pattern} {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true) (hf : ffB s = true)
    (hP : IsFiniteADE P) (hS : EffShape s P) (hR : Realizes s fs c) (hreg : fin_Reg s) :
    Realizes skE7 fs c ∨ Realizes skE8 fs c ∨ ∃ k, 1 ≤ k ∧ Realizes (skDn k) fs c := by
  obtain ⟨vs, hiso⟩ := hS
  obtain ⟨D⟩ := realData_of hR
  have hsimp := tree_simple (P := P) (Or.inl hP)
  have hrng := fin_rng hP
  obtain ⟨C, -⟩ := treeCtx_of hiso hf hsimp.1 hsimp.2 hrng
  have hsurj := C.fin_surj D.ends hsimp.1 hsimp.2
  obtain ⟨r, hstd, hr, hsol⟩ := fin_solOf C D hfs hff hb hreg hsurj
  rcases fin_sol hP hsol with ⟨k, hk, hPk, hv⟩ | ⟨hP7, hv⟩ | ⟨hP8, hv⟩
  · subst hPk
    have hm : (tri 1 1 (2 * k - 1)).m = 2 * k + 2 := by simp [tri]; omega
    obtain ⟨σ, τ, fl, hmap⟩ := fin_skmap C D hfs hreg hsurj r hstd hr hsol (fun a ha => by
      rw [hm] at ha; rw [(hv a ha).2]; exact fdnD_ev hk ha)
    have h1 := realizes_map hmap hR
    rw [finCanon_congr (t' := fdnT) (D' := fdnD k) (fun a ha => hv a (by rw [hm] at ha; exact ha))
      hrng, fin_canon_Dn hk] at h1
    exact Or.inr (Or.inr ⟨k, hk, h1⟩)
  · subst hP7
    obtain ⟨σ, τ, fl, hmap⟩ := fin_skmap C D hfs hreg hsurj r hstd hr hsol (fun a ha => by
      rw [(hv a ha).2]; revert a; decide)
    have h1 := realizes_map hmap hR
    rw [finCanon_congr (t' := e7T) (D' := e7D) hv hrng] at h1
    exact Or.inl (realizes_map fin_canon_E7 h1)
  · subst hP8
    obtain ⟨σ, τ, fl, hmap⟩ := fin_skmap C D hfs hreg hsurj r hstd hr hsol (fun a ha => by
      rw [(hv a ha).2]; revert a; decide)
    have h1 := realizes_map hmap hR
    rw [finCanon_congr (t' := e8T) (D' := e8D) hv hrng] at h1
    exact Or.inr (Or.inl (realizes_map fin_canon_E8 h1))

end N2.HU
