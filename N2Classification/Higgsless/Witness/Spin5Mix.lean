import N2Classification.Higgsless.Witness.Usp6Spin

/-!
# Mixed `USp(4) = Spin(5)` nodes, and the local witness for the `USp(6)` end `#17`

A `USp(4)` node carrying both `𝟒`-edges and `𝟓`-edges is split into a `USp(4)` copy `u` (dimension
`4`, symplectic form `Jm`) and an `SO(5)` copy `v` (dimension `5`).  The `𝟓` is the `J`-traceless
part of `Λ²𝟒` with the Pfaffian form, in the orthonormal basis
`f = (E₀₂−E₁₃, i(E₀₂+E₁₃), E₀₃+E₁₂, i(E₀₃−E₁₂), i(E₀₁−E₂₃))`; `X ∈ sp(4)` acts by `A ↦ XA + AXᵀ`.
With `X₍ₖ₎ = Jm·S₍ₖ₎` (`S₍ₖ₎` the symmetric basis `E_ab + E_ba`, `a ≤ b`) and `R₍ₖ₎ = 2ρ₅(X₍ₖ₎)`
the F-term along `X₍ₖ₎` is (moment map `½ ω(Q, X·Q)` on each half-hyper)
`tr(Jm X₍ₖ₎ M₄) − ½ tr(R₍ₖ₎ M₅) = 0`, i.e. `2 tr(S₍ₖ₎ M₄) + tr(R₍ₖ₎ M₅) = 0` (`Mix5F`), where
`M₄ = mom u = ∑ QᵀQ` and `M₅ = mom v = ∑ QJQᵀ`.  Since the `S₍ₖ₎` span `Sym²(4) ≅ sp(4)`, this is the
full `sp(4)` F-term.  `x5_sp4`, `x5_bracket`, `r5_antisym`, `r5_bracket` check that `X ↦ R/2` is a
Lie algebra map `sp(4) → so(5)` on this basis (structure constants `C5`).

`s6_wE17`: end `#17` `USp(6) –S– SO(7) –V– USp(4)[½𝟒] –(𝟓)– SU(2)` (the `SU(2) –(adj)– SU(2)` edge set
to zero): the pattern `P1` of `Usp6Spin.lean` scaled by `2`, with the `SO(4)` edge of `P1` replaced
by the `𝟓`-edge `d = [e₀−ie₁, e₂−ie₃]` (null and orthogonal: the `SU(2)` F-term `dᵀd = 0`), whose
`sp(4)` moment cancels the remaining `e₀e₀ᵀ` of `aᵀa + cᵀc`.

Scripts: `scripts/higgsless_spin6/spin5.py`, `e17.py`, `gen_spin5.py`.
-/

namespace N2.HW

set_option synthInstance.maxSize 4096
set_option Elab.async false

/-- Symmetric basis `E_ab + E_ba` (`a ≤ b`) of `Sym²(4)`. -/
def S5raw : List (List (List Int)) :=
  [[[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 0, 1, 0], [0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 0, 0, 1], [0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0]],
   [[0, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 0]],
   [[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0], [0, 1, 0, 0]],
   [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 0]],
   [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]],
   [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1]]]

/-- `S5 k`. -/
def S5 (k : Nat) : Mat GI := fun a b => ⟨((S5raw.getD k []).getD a []).getD b 0, 0⟩

/-- `X5 k = Jm · S5 k ∈ sp(4)`. -/
def X5 (k : Nat) : Mat GI := mmul 4 Jm (S5 k)

/-- `R5 k = 2 ρ₅(X5 k)` in the orthonormal basis `f` of the `𝟓`. -/
def R5raw : List (List (List GI)) :=
  [[[0, 0, 1, ⟨0, 1⟩, 0], [0, 0, ⟨0, 1⟩, ⟨-1, 0⟩, 0], [⟨-1, 0⟩, ⟨0, -1⟩, 0, 0, 0], [⟨0, -1⟩, 1, 0, 0, 0], [0, 0, 0, 0, 0]],
   [[0, ⟨0, 2⟩, 0, 0, 0], [⟨0, -2⟩, 0, 0, 0, 0], [0, 0, 0, ⟨0, 2⟩, 0], [0, 0, ⟨0, -2⟩, 0, 0], [0, 0, 0, 0, 0]],
   [[0, 0, 0, 0, ⟨0, -2⟩], [0, 0, 0, 0, 2], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [⟨0, 2⟩, ⟨-2, 0⟩, 0, 0, 0]],
   [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, ⟨0, -2⟩], [0, 0, 0, 0, 2], [0, 0, ⟨0, 2⟩, ⟨-2, 0⟩, 0]],
   [[0, 0, 1, ⟨0, -1⟩, 0], [0, 0, ⟨0, -1⟩, ⟨-1, 0⟩, 0], [⟨-1, 0⟩, ⟨0, 1⟩, 0, 0, 0], [⟨0, 1⟩, 1, 0, 0, 0], [0, 0, 0, 0, 0]],
   [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, ⟨0, -2⟩], [0, 0, 0, 0, ⟨-2, 0⟩], [0, 0, ⟨0, 2⟩, 2, 0]],
   [[0, 0, 0, 0, ⟨0, 2⟩], [0, 0, 0, 0, 2], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [⟨0, -2⟩, ⟨-2, 0⟩, 0, 0, 0]],
   [[0, 0, 1, ⟨0, -1⟩, 0], [0, 0, ⟨0, 1⟩, 1, 0], [⟨-1, 0⟩, ⟨0, -1⟩, 0, 0, 0], [⟨0, 1⟩, ⟨-1, 0⟩, 0, 0, 0], [0, 0, 0, 0, 0]],
   [[0, ⟨0, 2⟩, 0, 0, 0], [⟨0, -2⟩, 0, 0, 0, 0], [0, 0, 0, ⟨0, -2⟩, 0], [0, 0, ⟨0, 2⟩, 0, 0], [0, 0, 0, 0, 0]],
   [[0, 0, 1, ⟨0, 1⟩, 0], [0, 0, ⟨0, -1⟩, 1, 0], [⟨-1, 0⟩, ⟨0, 1⟩, 0, 0, 0], [⟨0, -1⟩, ⟨-1, 0⟩, 0, 0, 0], [0, 0, 0, 0, 0]]]

/-- `R5 k`. -/
def R5 (k : Nat) : Mat GI := fun a b => (R5raw.getD k []).getD a [] |>.getD b 0

/-- Structure constants: `[X5 k, X5 l] = ∑ₘ C5 k l m · X5 m`. -/
def C5raw : List (List (List Int)) :=
  [[[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
   [[-2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
   [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 2, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0]],
   [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [-2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [0, 0, -1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
   [[0, -1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
   [[0, 0, -1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -2, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0]],
   [[0, 0, 0, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
   [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0]],
   [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2]],
   [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]]

/-- `C5 k l m`. -/
def C5 (k l m : Nat) : GI := ⟨((C5raw.getD k []).getD l []).getD m 0, 0⟩

theorem x5_sp4 : ∀ k < 10, ∀ a < 4, ∀ b < 4,
    mmul 4 (tp (X5 k)) Jm a b + mmul 4 Jm (X5 k) a b = 0 := by decide +kernel

theorem x5_bracket : ∀ k < 10, ∀ l < 10, ∀ a < 4, ∀ b < 4,
    mmul 4 (X5 k) (X5 l) a b - mmul 4 (X5 l) (X5 k) a b = fsum 10 (fun m => C5 k l m * X5 m a b) := by
  decide +kernel

theorem r5_antisym : ∀ k < 10, ∀ a < 5, ∀ b < 5, R5 k a b + R5 k b a = 0 := by decide +kernel

theorem r5_bracket : ∀ k < 10, ∀ l < 10, ∀ a < 5, ∀ b < 5,
    mmul 5 (R5 k) (R5 l) a b - mmul 5 (R5 l) (R5 k) a b =
      2 * fsum 10 (fun m => C5 k l m * R5 m a b) := by decide +kernel

/-- F-term of a mixed `USp(4)` node with `USp(4)` copy `u` and `SO(5)` copy `v`. -/
abbrev Mix5F (q : OSQ) (Q : Config GI) (u v : Nat) : Prop :=
  ∀ k < 10, 2 * tr 4 (mmul 4 (S5 k) (mom q Q u)) + tr 5 (mmul 5 (R5 k) (mom q Q v)) = 0

/-- A Higgs-branch certificate with mixed `SO(7)` nodes `sv` (pairs (spinor copy, vector copy)) and
mixed `USp(4)` nodes `uv` (pairs (`USp(4)` copy, `SO(5)` copy)). -/
structure Mix2Witness (Γ : OSQ) (std : Nat → Bool) (sv uv : List (Nat × Nat)) where
  Q : Config GI
  s : Step
  ss : List Step
  dims : ∀ p ∈ sv, Γ.dim p.1 = 8 ∧ Γ.dim p.2 = 7 ∧ Γ.so p.1 = true ∧ Γ.so p.2 = true
  dims5 : ∀ p ∈ uv, Γ.dim p.1 = 4 ∧ Γ.dim p.2 = 5 ∧ Γ.so p.1 = false ∧ Γ.so p.2 = true
  cover : ∀ v, std v = false → ∃ p ∈ sv ++ uv, v = p.1 ∨ v = p.2
  flat : ∀ v, std v = true → ∀ a < Γ.dim v, ∀ b < Γ.dim v, mom Γ Q v a b = 0
  mix : ∀ p ∈ sv, MixF Γ Q p.1 p.2
  mix5 : ∀ p ∈ uv, Mix5F Γ Q p.1 p.2
  closed : Closed Γ s ss
  ne : wtrace Γ Q s ss ≠ 0

/-- End `#17` (`USp(6)[SO(7)_S[USp(4)+½𝟒[SU(2)_𝟓[SU(2)_𝟑]]]]`), invariant `tr((aJaᵀ)²) = 128`. -/
def s6_wE17Q : OSQ := mkQ [false, true, true, false, true, false, true] [6, 8, 7, 4, 5, 2, 1] [(1, 0), (2, 3), (6, 3), (4, 5)]
/-- Nodes with the ordinary F-term. -/
def s6_wE17Std (v : Nat) : Bool := ([true, false, false, false, false, true, true] : List Bool).getD v true
/-- Configuration. -/
def s6_wE17C : Config GI := mkC
  [[[2, 0, 0, 0, 0, 0], [⟨0, 2⟩, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0], [0, ⟨0, 2⟩, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0], [0, 0, ⟨0, 2⟩, 0, 0, 0], [0, 0, 0, 2, 0, 0], [0, 0, 0, ⟨0, -2⟩, 0, 0]],
    [[2, 0, 0, 0], [0, ⟨0, -4⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[0, 4, 0, 0]],
    [[1, 0], [⟨0, -1⟩, 0], [0, 1], [0, ⟨0, -1⟩], [0, 0]]]
/-- Higgs-branch witness. -/
def s6_wE17 : Mix2Witness s6_wE17Q s6_wE17Std [(1, 2)] [(3, 4)] where
  Q := s6_wE17C
  s := ⟨1, true⟩
  ss := [⟨1, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  dims := by decide
  dims5 := by decide
  cover := cover_of_B _ _ (by decide)
  flat := mixflat_of_B (nV := 7) (by decide) (by decide +kernel)
  mix := by decide +kernel
  mix5 := by decide +kernel
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

end N2.HW
