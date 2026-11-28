import N2Classification.Higgsless.Cover.Basic
import N2Classification.Higgsless.Upper.Adapters

/-!
# Placing a pattern quiver on a skeleton with *local* `SO(8)` uniformity (`trk_`)

`TrkPat s Γ` is a pattern quiver `Γ` placed on the skeleton `s` (no virtual leaves): pattern node
`v ↦ τ v`, pattern edge `e ↦ σ e` (a half edge of `s`, oriented by `fwd e`), and an
orthosymplectic role `ρ v` at every pattern node (`cov_roleSD (ρ v) = (Γ.so v, Γ.dim v)`).  The
skeleton irreps of the edge play `ρ` up to `trk_orth` (`SU(2)` fundamental `= USp(2)`).

`TrkPat.Uni D`: at every pattern node that sits at an `SO(8)` factor, the hypers of the pattern
edges at that node all use the same `8` (only the pattern's own nodes, not the whole content:
this is weaker than `D4Uniform`, `TrkPat.uni_of_D4Uniform`).

* `TrkPat.cpat`: the content-level placement (`CPat`), for the adapters of `Upper/Adapters.lean`;
* `TrkPat.witness`: an ordinary witness on `Γ` gives `HasHiggsWitness`;
* `TrkPat.spinWitness`: a `SpinWitness` with its `Spin(7)` nodes at `so7S` pattern nodes.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- `SU(2)`'s fundamental is `USp(2)`'s. -/
def trk_orth : Role → Role
  | .suF 2 => .uspF 1
  | r => r

theorem trk_orth_mem {f : Factor} {w : List Nat} {ρ : Role} (h : ρ ∈ roles f w) :
    trk_orth ρ ∈ roles f w := by
  cases ρ with
  | suF N =>
    by_cases hN : N = 2
    · subst hN
      show Role.uspF 1 ∈ roles f w
      cases f <;> simp [roles] at h ⊢
      rename_i n
      obtain ⟨h1, h2⟩ := h
      subst h2
      refine ⟨rfl, ?_⟩
      rcases h1 with h1 | h1 <;> (rw [h1]; rfl)
    · have : trk_orth (.suF N) = .suF N := by unfold trk_orth; split <;> simp_all
      rw [this]; exact h
  | _ => exact h

/-- **A pattern placed on a skeleton** (all pattern nodes real). -/
structure TrkPat (s : Skeleton) (Γ : OSQ) where
  nV : Nat
  τ : Nat → Nat
  σ : Nat → Nat
  fwd : Nat → Bool
  ρ : Nat → Role
  rep : Nat → Nat
  wf : Γ.WF
  bnd : ∀ e < Γ.ne, Γ.eso e < nV ∧ Γ.esp e < nV
  nlt : ∀ v < nV, τ v < s.nodes.length
  kind : ∀ v < nV, kindAt s (τ v) ≠ .so4
  sd : ∀ v < nV, cov_roleSD (ρ v) = some (Γ.so v, Γ.dim v)
  elt : ∀ e < Γ.ne, σ e < s.edges.length
  eh : ∀ e < Γ.ne, (s.edges.getD (σ e) dE).half = true
  ea : ∀ e < Γ.ne, (s.edges.getD (σ e) dE).a = τ (if fwd e then Γ.eso e else Γ.esp e)
  eb : ∀ e < Γ.ne, (s.edges.getD (σ e) dE).b = τ (if fwd e then Γ.esp e else Γ.eso e)
  ra : ∀ e < Γ.ne, ∃ ρ', roleOf (kindAt s (s.edges.getD (σ e) dE).a) (s.edges.getD (σ e) dE).ra =
    some ρ' ∧ trk_orth ρ' = ρ (if fwd e then Γ.eso e else Γ.esp e)
  rb : ∀ e < Γ.ne, ∃ ρ', roleOf (kindAt s (s.edges.getD (σ e) dE).b) (s.edges.getD (σ e) dE).rb =
    some ρ' ∧ trk_orth ρ' = ρ (if fwd e then Γ.esp e else Γ.eso e)
  inj : ∀ e < Γ.ne, ∀ e' < Γ.ne, σ e = σ e' → e = e'
  rep_lt : ∀ v < nV, rep v < Γ.ne ∧ (Γ.eso (rep v) = v ∨ Γ.esp (rep v) = v)

namespace TrkPat
variable {s : Skeleton} {Γ : OSQ} {fs : List Factor} {c : List SHyper} (P : TrkPat s Γ)
  (D : RealData s fs c)

/-- `v` is an end of the pattern edge `e`. -/
def IsEnd (e v : Nat) : Prop := v = Γ.eso e ∨ v = Γ.esp e

/-- **Local uniformity** at the `SO(8)` pattern nodes. -/
def Uni : Prop :=
  ∀ e < Γ.ne, ∀ e' < Γ.ne, ∀ v, IsEnd (Γ := Γ) e v → IsEnd (Γ := Γ) e' v →
    fs.getD (D.φ (P.τ v)) .G2 = .D 4 →
    wAt (D.hyp (P.σ e)) (D.φ (P.τ v)) = wAt (D.hyp (P.σ e')) (D.φ (P.τ v))

theorem end_lt {e v : Nat} (he : e < Γ.ne) (hv : IsEnd (Γ := Γ) e v) : v < P.nV := by
  rcases hv with rfl | rfl
  · exact (P.bnd e he).1
  · exact (P.bnd e he).2

/-- At an end `v` of a pattern edge `e`: the hyper is non-trivial at the slot of `v`, its weight
plays `ρ v`. -/
theorem at_end (_hfs : ∀ f ∈ fs, f.Adm) {e v : Nat} (he : e < Γ.ne) (hv : IsEnd (Γ := Γ) e v) :
    ¬ TrivAt (gaugeOf fs) (D.hyp (P.σ e)) (D.φ (P.τ v)) ∧
    P.ρ v ∈ roles (fs.getD (D.φ (P.τ v)) .G2) (wAt (D.hyp (P.σ e)) (D.φ (P.τ v))) := by
  have hkb : kindAt s (s.edges.getD (P.σ e) dE).b ≠ .so4 := by
    rw [P.eb e he]; exact P.kind _ (by split <;> first | exact (P.bnd e he).2 | exact (P.bnd e he).1)
  obtain ⟨g, ⟨ρa, hρa, ma⟩, ⟨ρb, hρb, mb⟩⟩ := cov_edge_roles D (P.elt e he) (P.eh e he) hkb
  obtain ⟨ρa', hra, hoa⟩ := P.ra e he
  obtain ⟨ρb', hrb, hob⟩ := P.rb e he
  rw [hρa] at hra; cases hra
  rw [hρb] at hrb; cases hrb
  have ma' := trk_orth_mem ma
  have mb' := trk_orth_mem mb
  rw [hoa] at ma'; rw [hob] at mb'
  rw [P.ea e he] at g ma'
  rw [P.eb e he] at g mb'
  have hne : Γ.eso e ≠ Γ.esp e := by
    intro h
    have := P.wf.edge_types e he
    rw [h] at this; rw [this.2] at this; exact absurd this.1 (by decide)
  rcases hv with rfl | rfl
  · cases hf : P.fwd e
    · simp only [hf, Bool.false_eq_true, if_false] at g mb'
      exact ⟨g.2.2.2.2.1, mb'⟩
    · simp only [hf, if_true] at g ma'
      exact ⟨g.2.2.2.1, ma'⟩
  · cases hf : P.fwd e
    · simp only [hf, Bool.false_eq_true, if_false] at g ma'
      exact ⟨g.2.2.2.1, ma'⟩
    · simp only [hf, if_true] at g mb'
      exact ⟨g.2.2.2.2.1, mb'⟩

theorem same_w (hfs : ∀ f ∈ fs, f.Adm) (hu : P.Uni D) {e e' v : Nat} (he : e < Γ.ne)
    (he' : e' < Γ.ne) (hv : IsEnd (Γ := Γ) e v) (hv' : IsEnd (Γ := Γ) e' v) :
    wAt (D.hyp (P.σ e)) (D.φ (P.τ v)) = wAt (D.hyp (P.σ e')) (D.φ (P.τ v)) := by
  by_cases h4 : fs.getD (D.φ (P.τ v)) .G2 = .D 4
  · exact hu e he e' he' v hv hv' h4
  · have m1 := (P.at_end D hfs he hv).2
    have m2 := (P.at_end D hfs he' hv').2
    exact cov_role_uniq h4 m1 m2 (by rw [P.sd v (P.end_lt he hv)]; rfl)

/-- The skeleton node `i` sits at an `SO(8)` factor that acts through two different `8`s on the
hypers of two half edges at `i`. -/
def MixedAt (s : Skeleton) {fs : List Factor} {c : List SHyper} (D : RealData s fs c) (i : Nat) :
    Prop :=
  fs.getD (D.φ i) .G2 = .D 4 ∧ ∃ k < s.edges.length, ∃ k' < s.edges.length,
    (s.edges.getD k dE).half = true ∧ (s.edges.getD k' dE).half = true ∧
    ((s.edges.getD k dE).a = i ∨ (s.edges.getD k dE).b = i) ∧
    ((s.edges.getD k' dE).a = i ∨ (s.edges.getD k' dE).b = i) ∧
    wAt (D.hyp k) (D.φ i) ≠ wAt (D.hyp k') (D.φ i)

theorem end_sk {e v : Nat} (he : e < Γ.ne) (hv : IsEnd (Γ := Γ) e v) :
    (s.edges.getD (P.σ e) dE).a = P.τ v ∨ (s.edges.getD (P.σ e) dE).b = P.τ v := by
  rw [P.ea e he, P.eb e he]
  rcases hv with rfl | rfl <;> cases P.fwd e <;> simp

/-- **Uniform, or mixed at a pattern node.** -/
theorem uni_or_mixed : P.Uni D ∨ ∃ v < P.nV, MixedAt s D (P.τ v) := by
  by_cases h : ∃ v < P.nV, MixedAt s D (P.τ v)
  · exact Or.inr h
  · left
    intro e he e' he' v hv hv' h4
    refine Classical.byContradiction fun hne => h ⟨v, P.end_lt he hv, h4, P.σ e, P.elt e he,
      P.σ e', P.elt e' he', P.eh e he, P.eh e' he', P.end_sk he hv, P.end_sk he' hv', hne⟩

/-- **`D4Uniform` gives local uniformity.** -/
theorem uni_of_D4Uniform (hfs : ∀ f ∈ fs, f.Adm) (hU : D4Uniform fs c) : P.Uni D := by
  intro e he e' he' v hv hv' h4
  have hlt : D.φ (P.τ v) < fs.length := D.φ_lt (P.nlt v (P.end_lt he hv))
  exact hU _ hlt h4 _ (D.mem_c_of_flat (D.hyp_mem_flat (P.elt e he) (P.eh e he)))
    _ (D.mem_c_of_flat (D.hyp_mem_flat (P.elt e' he') (P.eh e' he')))
    (P.at_end D hfs he hv).1 (P.at_end D hfs he' hv').1

/-- The skeleton pattern (no leaves). -/
def skPat : SkPat s Γ where
  nV := P.nV
  node := P.τ
  virt _ := false
  sk := P.σ
  fwd := P.fwd
  wf := P.wf
  bnd := P.bnd
  vdim _ _ h := absurd h (by decide)
  node_lt v hv _ := ⟨P.nlt v hv, P.kind v hv⟩
  sk_lt e he _ := by
    refine ⟨P.elt e he, P.eh e he, ?_⟩
    have h1 := P.ea e he
    have h2 := P.eb e he
    cases hf : P.fwd e
    · simp only [hf, Bool.false_eq_true, if_false] at h1 h2 ⊢; exact ⟨h2, h1⟩
    · simp only [hf, if_true] at h1 h2 ⊢; exact ⟨h1, h2⟩
  sk_inj e he e' he' _ _ h := P.inj e he e' he' h
  leaf_inj _ _ _ _ h := absurd h (by decide)

/-- The weight at a pattern node (read off its representative edge). -/
def wt (v : Nat) : List Nat := wAt (D.hyp (P.σ (P.rep v))) (D.φ (P.τ v))

theorem leaves : P.skPat.Leaves D (P.wt D) := fun _ _ h => absurd h (by simp [skPat])

theorem hw (hfs : ∀ f ∈ fs, f.Adm) (hu : P.Uni D) : ∀ e < Γ.ne, P.skPat.virt (Γ.eso e) = false →
    wAt (D.hyp (P.skPat.sk e)) (D.φ (P.skPat.node (Γ.eso e))) = P.wt D (Γ.eso e) ∧
    wAt (D.hyp (P.skPat.sk e)) (D.φ (P.skPat.node (Γ.esp e))) = P.wt D (Γ.esp e) := by
  intro e he _
  have r1 := P.rep_lt _ (P.bnd e he).1
  have r2 := P.rep_lt _ (P.bnd e he).2
  refine ⟨P.same_w D hfs hu he r1.1 (Or.inl rfl) ?_, P.same_w D hfs hu he r2.1 (Or.inr rfl) ?_⟩
  · rcases r1.2 with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rcases r2.2 with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm

theorem hrole (hfs : ∀ f ∈ fs, f.Adm) : ∀ v < P.skPat.nV, P.skPat.virt v = false →
    RoleModel (fs.getD (D.φ (P.skPat.node v)) .G2) (P.wt D v) (Γ.so v) (Γ.dim v) := by
  intro v hv _
  have r := P.rep_lt v hv
  have hend : IsEnd (Γ := Γ) (P.rep v) v := by
    rcases r.2 with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  exact cov_role_model (cov_adm hfs (D.φ_lt (P.nlt v hv))) (P.at_end D hfs r.1 hend).2 (P.sd v hv)

/-- **The content-level placement.** -/
noncomputable def cpat (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hu : P.Uni D) :
    CPat Γ fs c :=
  P.skPat.toCPat D hff (P.wt D) (P.leaves D) (P.hw D hfs hu) (P.hrole D hfs)

theorem cpat_slot (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hu : P.Uni D) (v : Nat) :
    (P.cpat D hfs hff hu).slot v = D.φ (P.τ v) := by
  show (if P.skPat.virt v then fs.length else D.φ (P.skPat.node v)) = _
  rfl

theorem cpat_wt (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hu : P.Uni D) (v : Nat) :
    (P.cpat D hfs hff hu).wt v = P.wt D v := rfl

theorem cpat_nV (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hu : P.Uni D) :
    (P.cpat D hfs hff hu).nV = P.nV := rfl

/-- **Ordinary witness.** -/
theorem witness (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hu : P.Uni D)
    (W : Witness GI Γ) : HasHiggsWitness fs c :=
  (P.cpat D hfs hff hu).ofWitness W

include P in
/-- **Ordinary witness, `D4Uniform` content.** -/
theorem witness_of_uniform (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hU : D4Uniform fs c) (hR : Realizes s fs c) (W : Witness GI Γ) : HasHiggsWitness fs c := by
  obtain ⟨D⟩ := realData_of hR
  exact TrkPat.witness P D hfs hff (TrkPat.uni_of_D4Uniform P D hfs hU) W

/-- A role `so7S` sits at an `SO(7)` factor acting through the spinor. -/
theorem so7S_mem {f : Factor} {w : List Nat} (h : Role.so7S ∈ roles f w) :
    f = .B 3 ∧ w = [0, 0, 1] := by
  cases f <;> simp [roles] at h
  all_goals (try (rcases h with h | h | h | h | h <;> simp_all))
  all_goals (try (obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩))

/-- **`Spin(7)` witness**: the `Spin(7)` nodes are `so7S` pattern nodes. -/
theorem spinWitness (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hu : P.Uni D)
    {spin : Nat → Bool} (W : SpinWitness Γ spin)
    (hin : W.s.e < Γ.ne ∧ ∀ t ∈ W.ss, t.e < Γ.ne)
    (hspin : ∀ v < P.nV, spin v = true → P.ρ v = .so7S) : HasHiggsWitness fs c := by
  refine QModel.ofSpinWitness (P.cpat D hfs hff hu).toQModel W hin fun v hv hsv => ?_
  have hv' : v < P.nV := hv
  have r := P.rep_lt v hv'
  have hend : IsEnd (Γ := Γ) (P.rep v) v := by
    rcases r.2 with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have hm := (P.at_end D hfs r.1 hend).2
  rw [hspin v hv' hsv] at hm
  obtain ⟨hB, hw⟩ := so7S_mem hm
  have hsd := P.sd v hv'
  rw [hspin v hv' hsv] at hsd
  simp only [cov_roleSD, Option.some.injEq, Prod.mk.injEq] at hsd
  exact ⟨D.φ_lt (P.nlt v hv'), hB, hw, hsd.1.symm⟩

end TrkPat

end N2.HU
