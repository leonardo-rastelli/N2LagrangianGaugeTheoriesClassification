import N2Classification.Higgsless.Witness.Embed

/-!
# Higgs-branch certificates

A `Witness Γ` (over a commutative ring `R`; concretely `R = GI = ℤ[i] ⊂ ℂ`) consists of
* a configuration `Q` of the half-hypers of `Γ` with all F-terms zero (`flat`), and
* a closed walk whose invariant `O = wtrace Γ · s ss` is non-zero at `Q` (`ne`).

`O` is invariant under `∏ O(dᵥ) × ∏ Sp(dᵥ)` (`wtrace_gauge`, over any commutative ring) and
homogeneous of positive degree (`wtrace_smul`), so `O(0) = 0 ≠ O(Q)`.  Both `0` and `Q` lie on
the F-flat locus, so `O` is a non-constant regular function on `{F = 0} // G_ℂ`: the Higgs
branch is not a point.  (This uses nothing beyond the definition of the holomorphic quotient;
in particular no geometrization assumption: a certificate exhibits a non-nilpotent element of
the Higgs chiral ring.)

`Witness.ofEmb` is the subquiver lemma (with padding) for certificates, and
`Witness.theory_fflat` adds arbitrary further matter (set to zero).
-/

namespace N2.HW

/-- A Higgs-branch certificate for `Γ`. -/
structure Witness (R : Type) [Lean.Grind.CommRing R] (Γ : OSQ) where
  Q : Config R
  s : Step
  ss : List Step
  flat : FFlat Γ Q
  inΓ : s.e < Γ.ne ∧ ∀ t ∈ ss, t.e < Γ.ne
  closed : Closed Γ s ss
  ne : wtrace Γ Q s ss ≠ 0

namespace Witness
variable {R : Type} [Lean.Grind.CommRing R] {Γ : OSQ}

/-- **Subquiver lemma (certificate form).** A witness on a pattern `P` embedded in `Γ` (ranks of
`Γ` at least those of `P`) gives a witness on `Γ`. -/
def ofEmb {P Γ : OSQ} (hP : P.WF) (hΓ : Γ.WF) (E : Emb P Γ) (W : Witness R P) : Witness R Γ where
  Q := E.ext W.Q
  s := E.mapS W.s
  ss := W.ss.map E.mapS
  flat := E.fflat hP hΓ W.Q W.flat
  inΓ := ⟨E.ψ_lt _ W.inΓ.1, fun t ht => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact E.ψ_lt _ (W.inΓ.2 u hu)⟩
  closed := E.closed_map W.s W.ss W.inΓ W.closed
  ne := by rw [E.wtrace_map hP hΓ W.Q W.s W.ss W.inΓ W.closed]; exact W.ne

/-- The invariant of a witness separates `Q` from the origin. -/
theorem separates (W : Witness R Γ) :
    wtrace Γ W.Q W.s W.ss ≠ wtrace Γ (fun _ => fun _ _ => (0 : R)) W.s W.ss := by
  rw [wtrace_zero]; exact W.ne

/-- The origin is F-flat. -/
theorem fflat_zero (Γ : OSQ) : FFlat Γ (fun _ => fun _ _ => (0 : R)) := by
  intro v a _ b _
  unfold mom
  exact fsum_eq_zero _ (fun e _ => by
    rw [Emb.emom_zero Γ _ v e rfl])

/-- Further matter: any other fields `y : Y` contributing `μ y v` to the moment map at `v`, with
`μ y₀ = 0`.  A witness for the bifundamental part is F-flat for the full theory at `y = y₀`. -/
theorem theory_fflat (W : Witness R Γ) {Y : Type} (μ : Y → Nat → Mat R) (y₀ : Y)
    (h₀ : ∀ v a b, μ y₀ v a b = 0) :
    ∀ v, ∀ a < Γ.dim v, ∀ b < Γ.dim v, mom Γ W.Q v a b + μ y₀ v a b = 0 := by
  intro v a ha b hb
  rw [W.flat v a ha b hb, h₀]; grind

end Witness

/-! ## Concrete data -/

/-- Quiver from lists (`true` = `SO`). -/
def mkQ (types : List Bool) (dims : List Nat) (edges : List (Nat × Nat)) : OSQ :=
  ⟨fun v => types.getD v true, fun v => dims.getD v 0, edges⟩

/-- Configuration from nested lists. -/
def mkC (L : List (List (List GI))) : Config GI := fun e i j => ((L.getD e []).getD i []).getD j 0

/-- Bounded form of `FFlat` (decidable). -/
abbrev FFlatB {R : Type} [Lean.Grind.CommRing R] (q : OSQ) (nV : Nat) (Q : Config R) : Prop :=
  ∀ v < nV, ∀ a < q.dim v, ∀ b < q.dim v, mom q Q v a b = 0

theorem fflat_of_B {R : Type} [Lean.Grind.CommRing R] {q : OSQ} {nV : Nat} {Q : Config R}
    (hb : ∀ e < q.ne, q.eso e < nV ∧ q.esp e < nV) (h : FFlatB q nV Q) : FFlat q Q := by
  intro v a ha b hb'
  by_cases hv : v < nV
  · exact h v hv a ha b hb'
  · unfold mom
    exact fsum_eq_zero _ (fun e he => by
      have h1 : q.eso e ≠ v := by have := (hb e he).1; omega
      have h2 : q.esp e ≠ v := by have := (hb e he).2; omega
      simp [emom, h1, h2]; grind)

/-- Bounded well-formedness check. -/
theorem wf_of {q : OSQ} (h1 : ∀ e < q.ne, q.so (q.eso e) = true ∧ q.so (q.esp e) = false)
    (h2 : ∀ v, q.so v = false → q.dim v % 2 = 0) : q.WF := ⟨h1, h2⟩

/-- Boolean chain check. -/
def chainB (q : OSQ) : Step → List Step → Bool
  | _, [] => true
  | s, t :: ts => s.tgt q == t.src q && chainB q t ts

theorem chain_of_B (q : OSQ) : ∀ (s : Step) (ss : List Step), chainB q s ss = true → Chain q s ss := by
  intro s ss
  induction ss generalizing s with
  | nil => intro _; trivial
  | cons t ts ih =>
    intro h
    simp only [chainB, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, ih t h.2⟩

theorem closed_of_B (q : OSQ) (s : Step) (ss : List Step)
    (h : chainB q s ss = true ∧ lastTgt q s ss = s.src q) : Closed q s ss :=
  ⟨chain_of_B q s ss h.1, h.2⟩

theorem mkQ_wf (types : List Bool) (dims : List Nat) (edges : List (Nat × Nat))
    (h1 : ∀ e < edges.length, types.getD (edges.getD e (0, 0)).1 true = true ∧
      types.getD (edges.getD e (0, 0)).2 true = false)
    (h2 : ∀ v < types.length, types.getD v true = false → dims.getD v 0 % 2 = 0) :
    (mkQ types dims edges).WF := by
  refine ⟨fun e he => h1 e he, fun v hv => ?_⟩
  by_cases h : v < types.length
  · exact h2 v h hv
  · simp only [mkQ] at hv
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hv
    exact absurd hv (by decide)

end N2.HW
