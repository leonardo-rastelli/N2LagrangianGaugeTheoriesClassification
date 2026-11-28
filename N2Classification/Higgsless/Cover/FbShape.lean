import N2Classification.Higgsless.Cover.TrunkPat

/-!
# Pattern-shaped skeleta (`fb_`, branch `ub-finB`)

A skeleton `s` is **`Γ`-shaped** (`FbShape s Γ n K R τ σ`) if the vertices `v < n` of the pattern
quiver `Γ` sit at nodes `τ v` of kind `K v` and the edges of `Γ` are skeleton edges `σ e` (`σ`
injective), `SO` end first, each a half edge with the irreps `R (eso e)`, `R (esp e)`.  Further
nodes and edges (tails, local matter, residuals) are arbitrary: they are set to zero by the
witness.

With pattern facts `FbFacts` (roles of `K v` through `R v`, dimensions, single edge at `SO(8)`
vertices) this gives a `TrkPat s Γ` (`FbShape.trk`) locally uniform
(`FbShape.uni`), hence:

* `fb_shape_witness`: an ordinary witness on `Γ` gives `HasHiggsWitness`;
* `fb_shape_spin`: a `SpinWitness` on `Γ` whose `Spin(7)` vertices have role `so7S`.

No `D4Uniform` is needed.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- The skeleton edge of a pattern edge `p = (SO end, USp end)`, nodes relabelled by `τ`. -/
def fb_edge (τ : Nat → Nat) (R : Nat → Rep) (p : Nat × Nat) : Edge :=
  ⟨τ p.1, τ p.2, R p.1, R p.2, true⟩

/-- **`s` is `Γ`-shaped**: pattern vertex `v < n` at node `τ v` (kind `K v`), pattern edge `e` at
the skeleton edge `σ e` (`SO` end first, irreps `R`). -/
structure FbShape (s : Skeleton) (Γ : OSQ) (n : Nat) (K : Nat → Kind) (R : Nat → Rep)
    (τ σ : Nat → Nat) : Prop where
  nlen : ∀ v < n, τ v < s.nodes.length
  elen : ∀ e < Γ.ne, σ e < s.edges.length
  kind : ∀ v < n, kindAt s (τ v) = K v
  edge : ∀ e < Γ.ne, s.edges.getD (σ e) dE = fb_edge τ R (Γ.edges.getD e (0, 0))
  inj : ∀ e < Γ.ne, ∀ e' < Γ.ne, σ e = σ e' → e = e' 

/-- **Pattern facts**: the roles of the vertices, through the irreps `R`. -/
structure FbFacts (Γ : OSQ) (n : Nat) (K : Nat → Kind) (R : Nat → Rep) (ρ : Nat → Role)
    (rep : Nat → Nat) : Prop where
  wf : Γ.WF
  bnd : ∀ e < Γ.ne, Γ.eso e < n ∧ Γ.esp e < n
  kind : ∀ v < n, K v ≠ .so4
  role : ∀ v < n, ∃ ρ', roleOf (K v) (R v) = some ρ' ∧ trk_orth ρ' = ρ v
  sd : ∀ v < n, cov_roleSD (ρ v) = some (Γ.so v, Γ.dim v)
  rep : ∀ v < n, rep v < Γ.ne ∧ (Γ.eso (rep v) = v ∨ Γ.esp (rep v) = v)
  single4 : ∀ v < n, K v = .fac (.D 4) → ∀ e < Γ.ne, ∀ e' < Γ.ne,
    (v = Γ.eso e ∨ v = Γ.esp e) → (v = Γ.eso e' ∨ v = Γ.esp e') → e = e'

namespace FbShape
variable {s : Skeleton} {Γ : OSQ} {n : Nat} {K : Nat → Kind} {R : Nat → Rep} {τ σ : Nat → Nat}
  {ρ : Nat → Role} {rep : Nat → Nat} (S : FbShape s Γ n K R τ σ) (F : FbFacts Γ n K R ρ rep)

include S in
theorem ea {e : Nat} (he : e < Γ.ne) : (s.edges.getD (σ e) dE).a = τ (Γ.eso e) := by
  rw [S.edge e he]; rfl

include S in
theorem eb {e : Nat} (he : e < Γ.ne) : (s.edges.getD (σ e) dE).b = τ (Γ.esp e) := by
  rw [S.edge e he]; rfl

include S in
theorem era {e : Nat} (he : e < Γ.ne) : (s.edges.getD (σ e) dE).ra = R (Γ.eso e) := by
  rw [S.edge e he]; rfl

include S in
theorem erb {e : Nat} (he : e < Γ.ne) : (s.edges.getD (σ e) dE).rb = R (Γ.esp e) := by
  rw [S.edge e he]; rfl

/-- **The placement** (`τ = σ = id`). -/
def trk : TrkPat s Γ where
  nV := n
  τ := τ
  σ := σ
  fwd _ := true
  ρ := ρ
  rep := rep
  wf := F.wf
  bnd := F.bnd
  nlt := S.nlen
  kind v hv := by show kindAt s (τ v) ≠ .so4; rw [S.kind v hv]; exact F.kind v hv
  sd := F.sd
  elt := S.elen
  eh e he := by show (s.edges.getD (σ e) dE).half = true; rw [S.edge e he]; rfl
  ea e he := by simp only [if_true]; exact S.ea he
  eb e he := by simp only [if_true]; exact S.eb he
  ra e he := by
    simp only [if_true]
    rw [S.ea he, S.era he, S.kind _ (F.bnd e he).1]
    exact F.role _ (F.bnd e he).1
  rb e he := by
    simp only [if_true]
    rw [S.eb he, S.erb he, S.kind _ (F.bnd e he).2]
    exact F.role _ (F.bnd e he).2
  inj := S.inj
  rep_lt := F.rep

variable {fs : List Factor} {c : List SHyper}

/-- **Local uniformity** from `single4`. -/
theorem uni (D : RealData s fs c) : (S.trk F).Uni D := by
  intro e he e' he' v hv hv' h4
  have hvn : v < n := (S.trk F).end_lt he hv
  have hk := D.kind (τ v) (S.nlen v hvn) (D.φ (τ v)) (self_mem_nodeFacs (τ v))
  have h4' : fs.getD (D.φ (τ v)) .G2 = .D 4 := h4
  rw [h4', S.kind v hvn] at hk
  have hK : K v = .fac (.D 4) := by
    cases hkv : K v with
    | so4 => rw [hkv] at hk; exact absurd hk (by simp [KindOK])
    | fac g =>
      rw [hkv] at hk
      obtain ⟨_, h1 | ⟨_, h2⟩⟩ := hk
      · rw [h1]
      · cases h2
  have := F.single4 v hvn hK e he e' he' hv hv'
  subst this; rfl

end FbShape

/-- **Ordinary witness on a `Γ`-shaped skeleton.** -/
theorem fb_shape_witness {s : Skeleton} {Γ : OSQ} {n : Nat} {K : Nat → Kind} {R : Nat → Rep}
    {τ σ : Nat → Nat} {ρ : Nat → Role} {rep : Nat → Nat} (S : FbShape s Γ n K R τ σ) (F : FbFacts Γ n K R ρ rep)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes s fs c) (W : Witness GI Γ) : HasHiggsWitness fs c := by
  obtain ⟨D⟩ := realData_of hR
  exact TrkPat.witness (S.trk F) D hfs hff (S.uni F D) W

/-- **`Spin(7)` witness on a `Γ`-shaped skeleton.** -/
theorem fb_shape_spin {s : Skeleton} {Γ : OSQ} {n : Nat} {K : Nat → Kind} {R : Nat → Rep}
    {τ σ : Nat → Nat} {ρ : Nat → Role} {rep : Nat → Nat} (S : FbShape s Γ n K R τ σ) (F : FbFacts Γ n K R ρ rep)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes s fs c) {spin : Nat → Bool} (W : SpinWitness Γ spin)
    (hin : W.s.e < Γ.ne ∧ ∀ t ∈ W.ss, t.e < Γ.ne)
    (hspin : ∀ v < n, spin v = true → ρ v = .so7S) : HasHiggsWitness fs c := by
  obtain ⟨D⟩ := realData_of hR
  exact TrkPat.spinWitness (S.trk F) D hfs hff (S.uni F D) W hin hspin

end N2.HU
