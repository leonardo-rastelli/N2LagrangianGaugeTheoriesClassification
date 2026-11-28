import N2Classification.Higgsless.Witness.Cert

/-!
# `SO(7)` nodes acting through the spinor `8`

A half-hyper `½(8_s, 2m)` of `Spin(7) × USp(2m)` is an `8 × 2m` matrix `Q`.  `Spin(7)` acts on
the `8` through orthogonal matrices (the spin representation preserves the symmetric form `δ₈`),
so it is modelled as a node of dimension `8` of an `OSQ`, and every closed-walk invariant that
contracts spinor indices with `δ₈` is `Spin(7)`-invariant (`wtrace_gauge` with `G ∈ O(8)`).
The F-term at such a node is the projection of the `so(8)`-moment map `M = ∑ Q J Qᵀ` to
`spin(7) ⊂ so(8)`: `tr (ρ(T) M) = 0` for `ρ(T)` in the image of `so(7)`.

The image is spanned by `Lᵢ Lⱼ` (`i < j`), where `L₁, …, L₇` are the matrices of left
multiplication by the imaginary octonion units (`ρ(Tᵢⱼ) = -½ Lᵢ Lⱼ`, a Lie algebra map
`so(7) → so(8)`; `Lmat`).  `clifford` checks `Lᵢ Lⱼ + Lⱼ Lᵢ = -2 δᵢⱼ`, which is what makes
`Tᵢⱼ ↦ -½ LᵢLⱼ` a representation of `so(7)` (the spin representation of `Cl(7)`).
The complement of `spin(7)` in `so(8)` is spanned by the `Lᵢ` themselves.

Scripts: `scripts/higgsless_witness/spinexact.py` (exact check), `gen.py` (numerical search).
-/

namespace N2.HW

/-- Left multiplication by the imaginary octonion units `e₁ … e₇` on `𝕆 = ℝ⁸`. -/
def Lraw : List (List (List Int)) :=
  [[[0, -1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, -1, 0]],
   [[0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0]],
   [[0, 0, 0, -1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0]],
   [[0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0]],
   [[0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, -1, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0]],
   [[0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0]],
   [[0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]]]

/-- `Lᵢ` as a matrix over `GI`. -/
def Lmat (i : Nat) : Mat GI := fun a b => ⟨((Lraw.getD i []).getD a []).getD b 0, 0⟩

/-- The Clifford relations `Lᵢ Lⱼ + Lⱼ Lᵢ = -2 δᵢⱼ` (so `ρ(Tᵢⱼ) = -½ LᵢLⱼ` is the spin
representation of `so(7)`). -/
theorem clifford : ∀ i < 7, ∀ j < 7, ∀ a < 8, ∀ b < 8,
    mmul 8 (Lmat i) (Lmat j) a b + mmul 8 (Lmat j) (Lmat i) a b =
      if i = j ∧ a = b then -2 else 0 := by decide +kernel

/-- F-flatness when the nodes with `spin v = true` are `Spin(7)` nodes acting on the `8`. -/
def FFlatSpin (q : OSQ) (spin : Nat → Bool) (Q : Config GI) : Prop :=
  ∀ v, (spin v = false → ∀ a < q.dim v, ∀ b < q.dim v, mom q Q v a b = 0) ∧
    (spin v = true → ∀ i < 7, ∀ j < 7, tr 8 (mmul 8 (mmul 8 (Lmat i) (Lmat j)) (mom q Q v)) = 0)

/-- Bounded form. -/
abbrev FFlatSpinB (q : OSQ) (spin : Nat → Bool) (nV : Nat) (Q : Config GI) : Prop :=
  ∀ v < nV, (spin v = false → ∀ a < q.dim v, ∀ b < q.dim v, mom q Q v a b = 0) ∧
    (spin v = true → ∀ i < 7, ∀ j < 7, tr 8 (mmul 8 (mmul 8 (Lmat i) (Lmat j)) (mom q Q v)) = 0)

theorem fflatSpin_of_B {q : OSQ} {spin : Nat → Bool} {nV : Nat} {Q : Config GI}
    (hb : ∀ e < q.ne, q.eso e < nV ∧ q.esp e < nV) (hs : ∀ v, nV ≤ v → spin v = false)
    (h : FFlatSpinB q spin nV Q) : FFlatSpin q spin Q := by
  intro v
  by_cases hv : v < nV
  · exact h v hv
  · refine ⟨fun _ a _ b _ => ?_, fun h' => absurd h' (by rw [hs v (by omega)]; decide)⟩
    unfold mom
    exact fsum_eq_zero _ (fun e he => by
      have h1 : q.eso e ≠ v := by have := (hb e he).1; omega
      have h2 : q.esp e ≠ v := by have := (hb e he).2; omega
      simp [emom, h1, h2]; grind)

/-- A Higgs-branch certificate for a quiver with `Spin(7)` spinor nodes. -/
structure SpinWitness (Γ : OSQ) (spin : Nat → Bool) where
  Q : Config GI
  s : Step
  ss : List Step
  flat : FFlatSpin Γ spin Q
  closed : Closed Γ s ss
  ne : wtrace Γ Q s ss ≠ 0

end N2.HW
