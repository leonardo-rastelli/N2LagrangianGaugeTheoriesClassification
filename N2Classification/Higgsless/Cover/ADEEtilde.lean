import N2Classification.Higgsless.Cover.ADEDtilde
import N2Classification.Higgsless.Cover.ADEEtW

/-!
# The shapes `Ẽ₆, Ẽ₇, Ẽ₈` (`ade_`)

`ade_etilde_witness`: a flavor-free `Ẽ` skeleton that is **regular** (`ade_EtReg`: no `so4`
node, every node acts through a single orthosymplectic role, and every role dimension is at least
`2δ`) has a Higgs witness for every `D4Uniform` realisation (the `Ẽ` certificates at `2δ`,
`ADEEtW.lean`, placed by `TreeCtx.witness`).

The irregular members are not all witnessed: they contain the `SO(5) ≅ USp(4)` dual frame
`SO(5)–(USp(2)–SO(3))³` of (v) at `m = 4` (rank `< 2δ`), `SO(4)` leaves (e.g.
`SO(8)[USp(4)[SO(4)]³]`, `SO(4)`-essential), and mixed `USp(4)` nodes (`SO(5)–USp(2)–SO(3)`
tails); they are the named hypothesis `adeH_etIrr` (`Targets/HiggslessADE.lean`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-! ## Types along a tree -/

/-- Every non-root vertex has an edge to a smaller vertex. -/
def PatOrd (P : Pattern) : Prop :=
  ∀ a < P.m, a = 0 ∨ ∃ e < P.edges.length,
    ((pE P e).1 = a ∧ (pE P e).2 < a) ∨ ((pE P e).2 = a ∧ (pE P e).1 < a)

theorem patOrd_types {P : Pattern} (hord : PatOrd P) (t t' : Nat → Bool)
    (ht : ∀ e < P.edges.length, t (pE P e).1 ≠ t (pE P e).2)
    (ht' : ∀ e < P.edges.length, t' (pE P e).1 ≠ t' (pE P e).2) (h0 : t 0 = t' 0) :
    ∀ a < P.m, t a = t' a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha
    rcases hord a ha with rfl | ⟨e, he, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · exact h0
    · have := ih _ h2 (by omega)
      have a1 := ht e he; have a2 := ht' e he
      rw [h1] at a1 a2
      revert a1 a2 this
      cases t a <;> cases t' a <;> cases t (pE P e).2 <;> cases t' (pE P e).2 <;> simp
    · have := ih _ h2 (by omega)
      have a1 := ht e he; have a2 := ht' e he
      rw [h1] at a1 a2
      revert a1 a2 this
      cases t a <;> cases t' a <;> cases t (pE P e).1 <;> cases t' (pE P e).1 <;> simp

/-! ## Regular `Ẽ` skeleta -/

/-- Every node acts through a single role on all its edges. -/
def ade_SingleRole (s : Skeleton) : Prop :=
  ∀ x k k', k < s.edges.length → k' < s.edges.length →
    ((s.edges.getD k dE).a = x ∨ (s.edges.getD k dE).b = x) →
    ((s.edges.getD k' dE).a = x ∨ (s.edges.getD k' dE).b = x) →
    roleOf (kindAt s x) (ade_crep x (s.edges.getD k dE)) =
      roleOf (kindAt s x) (ade_crep x (s.edges.getD k' dE))

/-- **Regular `Ẽ` skeleton** (for the isomorphism `vs`): no `so4` node, single roles, ranks
`≥ 2δ`. -/
def ade_EtReg (s : Skeleton) (P : Pattern) (vs : List Nat) : Prop :=
  (∀ a < P.m, kindAt s (vs.getD a 0) ≠ .so4) ∧ ade_SingleRole s ∧
  ∀ a < P.m, ∀ k < s.edges.length,
    ((s.edges.getD k dE).a = vs.getD a 0 ∨ (s.edges.getD k dE).b = vs.getD a 0) → ∀ ρ,
    roleOf (kindAt s (vs.getD a 0)) (ade_crep (vs.getD a 0) (s.edges.getD k dE)) = some ρ →
    2 * P.δ a ≤ roleDim ρ

section
open TreeCtx
variable {s : Skeleton} {P : Pattern} (C : TreeCtx s P)

/-- The first edge at a vertex. -/
noncomputable def fe (a : Nat) : Nat :=
  if h : ∃ e, e < P.edges.length ∧ ((pE P e).1 = a ∨ (pE P e).2 = a) then Classical.choose h else 0

/-- **The `Ẽ` placement.** -/
theorem et_witness {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hU : D4Uniform fs c) (par : List Nat)
    (hord : PatOrd P) (hpar0 : par.getD 0 0 = 0) (hpar : ∀ e < P.edges.length,
      etT par true (pE P e).1 ≠ etT par true (pE P e).2)
    (hinc : ∀ a < P.m, ∃ e < P.edges.length, (pE P e).1 = a ∨ (pE P e).2 = a)
    (hW : ∀ b, Nonempty (Witness GI (patQ P (etT par b) (etD P))))
    (hreg : ade_EtReg s P C.vs) : HasHiggsWitness fs c := by
  obtain ⟨hso4, hsing, hdim⟩ := hreg
  have hso4' : ∀ a < P.m, kindAt s (C.vx a) ≠ .so4 := hso4
  -- roles exist at both ends of each edge
  have hex : ∀ e < P.edges.length, ∀ a b, C.Ends e a b →
      ∃ ρ, roleOf (C.K a) (C.Rp e a) = some ρ ∧ (ade_SD ρ).isSome := by
    intro e he a b h
    have hl := Ends.lt C he h
    obtain ⟨-, -, F3⟩ := C.view D hfs hff he h
    obtain ⟨ρ, -, r1, -, s1, -⟩ := F3 (hso4 a hl.1) (hso4 b hl.2)
    exact ⟨ρ, r1, s1⟩
  let ρ : Nat → Role := fun a => (roleOf (C.K a) (C.Rp (fe (P := P) a) a)).getD .g2F
  have hfe : ∀ a < P.m, fe (P := P) a < P.edges.length ∧
      ((pE P (fe (P := P) a)).1 = a ∨ (pE P (fe (P := P) a)).2 = a) := by
    intro a ha
    have h : ∃ e, e < P.edges.length ∧ ((pE P e).1 = a ∨ (pE P e).2 = a) := by
      obtain ⟨e, he, h⟩ := hinc a ha; exact ⟨e, he, h⟩
    unfold fe; rw [dif_pos h]; exact Classical.choose_spec h
  have hEnds : ∀ e < P.edges.length, ∀ a, ((pE P e).1 = a ∨ (pE P e).2 = a) →
      ∃ b, C.Ends e a b := by
    intro e he a h
    rcases h with h | h
    · exact ⟨_, Or.inl ⟨h.symm, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨h.symm, rfl⟩⟩
  have hρ : ∀ e < P.edges.length, ∀ a b, C.Ends e a b →
      roleOf (C.K a) (C.Rp e a) = some (ρ a) ∧ (ade_SD (ρ a)).isSome := by
    intro e he a b h
    have hl := Ends.lt C he h
    obtain ⟨f1, f2⟩ := hfe a hl.1
    obtain ⟨b', hb'⟩ := hEnds _ f1 a f2
    have hs : roleOf (C.K a) (C.Rp e a) = roleOf (C.K a) (C.Rp (fe (P := P) a) a) :=
      hsing _ _ _ (C.ks_lt e he) (C.ks_lt _ f1) (Ends.inc C he h) (Ends.inc C f1 hb')
    obtain ⟨σ, r, sσ⟩ := hex _ f1 a b' hb'
    have : ρ a = σ := by show (roleOf (C.K a) (C.Rp (fe (P := P) a) a)).getD .g2F = σ; rw [r]; rfl
    rw [hs, r, this]; exact ⟨rfl, sσ⟩
  have hR : C.Roles ρ := fun e he =>
    ⟨(hρ e he _ _ (Or.inl ⟨rfl, rfl⟩)).1, (hρ e he _ _ (Or.inr ⟨rfl, rfl⟩)).1⟩
  have halt := fun e (he : e < P.edges.length) => C.alt D hfs hff hR hso4' he
  generalize hb0 : roleSO (ρ 0) = b0
  have ht : ∀ a < P.m, roleSO (ρ a) = etT par b0 a := by
    refine patOrd_types hord _ _ (fun e he => by rw [halt e he]; cases roleSO (ρ (pE P e).2) <;> simp)
      (fun e he => ?_) ?_
    · have := hpar e he
      unfold etT at this ⊢
      revert this
      cases b0 <;> split <;> split <;> simp
    · rw [hb0]; unfold etT; rw [if_pos hpar0]
  obtain ⟨W⟩ := hW b0
  refine C.witness D hfs hff hU (etT par b0) (etD P) ρ hR hso4' (fun a ha => ?_) hinc
    (etD_even P par b0) W
  obtain ⟨f1, f2⟩ := hfe a ha
  obtain ⟨b', hb'⟩ := hEnds _ f1 a f2
  obtain ⟨r, sσ⟩ := hρ _ f1 a b' hb'
  exact ⟨sσ, ht a ha, hdim a ha _ (C.ks_lt _ f1) (Ends.inc C f1 hb') _ r⟩

end

end N2.HU

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

theorem tri_rng (p q r : Nat) (δ : Nat → Nat) :
    ∀ e ∈ (tri p q r δ).edges, e.1 < (tri p q r δ).m ∧ e.2 < (tri p q r δ).m := by
  intro e he
  simp only [tri, triEdges_eq, List.mem_append] at he ⊢
  have arm : ∀ st l, 1 ≤ st → ∀ e ∈ arm st l, e.1 < st + l ∧ e.2 < st + l := by
    intro st l hst e he
    unfold arm at he
    split at he
    · simp at he
    · rcases List.mem_cons.mp he with rfl | h
      · simp; omega
      · unfold chainEdges at h
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        simp at hi ⊢; omega
  rcases he with (h | h) | h
  · have := arm 1 p (by omega) e h; omega
  · have := arm (p + 1) q (by omega) e h; omega
  · have := arm (p + q + 1) r (by omega) e h; omega

/-- **`Ẽ₆, Ẽ₇, Ẽ₈`: regular skeleta have a Higgs witness.** -/
theorem ade_etilde_witness {s : Skeleton} {P : Pattern} {fs : List Factor} {c : List SHyper}
    (hP : P = e6t ∨ P = e7t ∨ P = e8t)
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hU : D4Uniform fs c)
    (hf : ffB s = true) {vs : List Nat}
    (hiso : IsoTo s.nodes.length (effAdj s) P vs) (hR : Realizes s fs c)
    (hreg : ade_EtReg s P vs) : HasHiggsWitness fs c := by
  obtain ⟨D⟩ := realData_of hR
  have hT : IsTreeADE P := by
    rcases hP with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hrng : ∀ e ∈ P.edges, e.1 < P.m ∧ e.2 < P.m := by
    rcases hP with rfl | rfl | rfl <;> exact tri_rng _ _ _ _
  obtain ⟨C, hC⟩ := treeCtx_of hiso hf (tree_simple hT).1 (tree_simple hT).2 hrng
  subst hC
  rcases hP with rfl | rfl | rfl
  · exact et_witness C D hfs hff hU e6Par (by unfold PatOrd pE; decide) rfl (by decide)
      (by unfold pE; decide) (fun b => ⟨e6W b⟩) hreg
  · exact et_witness C D hfs hff hU e7Par (by unfold PatOrd pE; decide) rfl (by decide)
      (by unfold pE; decide) (fun b => ⟨e7W b⟩) hreg
  · exact et_witness C D hfs hff hU e8Par (by unfold PatOrd pE; decide) rfl (by decide)
      (by unfold pE; decide) (fun b => ⟨e8W b⟩) hreg

end N2.HU
