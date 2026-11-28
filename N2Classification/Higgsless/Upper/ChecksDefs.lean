import N2Classification.Higgsless.Upper.Irrep

/-!
# Boolean checkers for `Upper/Checks.lean` (list matrices, brackets, characters)
-/

namespace N2.HU
open N2.HW

/-- `d × d` list matrix of `M`. -/
def lmat (d : Nat) (M : Mat GI) : List (List GI) :=
  (List.range d).map fun r => (List.range d).map fun s => M r s
def lmul (d : Nat) (A B : List (List GI)) : List (List GI) :=
  A.map fun row => (List.range d).map fun s =>
    (row.zipWith (fun x brow => x * brow.getD s 0) B).foldr (· + ·) 0
def lzip (f : GI → GI → GI) (A B : List (List GI)) : List (List GI) :=
  A.zipWith (fun r r' => r.zipWith f r') B
def lsc (k : GI) (A : List (List GI)) : List (List GI) := A.map fun r => r.map (k * ·)
def ltr (A : List (List GI)) : GI :=
  ((List.range A.length).map fun i => (A.getD i []).getD i 0).foldr (· + ·) 0

/-- `ρ(T_(j,i)) = -ρ(T_(i,j))` for all `i, j < N`. -/
def soAntiB (N d : Nat) (G : Nat → Mat GI) : Bool :=
  (List.range N).all fun i => (List.range N).all fun j =>
    lmat d (G (N * j + i)) == lsc (-1) (lmat d (G (N * i + j)))

/-- The `so(N)` bracket relations with first index pair `(i, j)`, `j > i`. -/
def soRelB (N d : Nat) (G : Nat → Mat GI) (i : Nat) : Bool :=
  (List.range N).all fun j => j ≤ i || (List.range N).all fun k => (List.range N).all fun l =>
    l ≤ k ||
    (let g := fun a b => lmat d (G (N * a + b))
     let z : List (List GI) := lmat d (fun _ _ => 0)
     lzip (· - ·) (lmul d (g i j) (g k l)) (lmul d (g k l) (g i j)) ==
       lsc 2 (lzip (· + ·) (lzip (· - ·) (lzip (· - ·)
         (if j = k then g i l else z) (if i = k then g j l else z))
         (if j = l then g i k else z)) (if i = l then g j k else z)))

/-- `ρ(T_(j,i)) = -ρ(T_(i,j))` (Prop form, checked by `decide`). -/
def SoAntiP (N d : Nat) (G : Nat → Mat GI) : Prop :=
  ∀ i < N, ∀ j < N, ∀ a < d, ∀ b < d, G (N * j + i) a b = - G (N * i + j) a b

/-- The `so(N)` bracket relations `[ρ(T_ij), ρ(T_kl)] = 2(δ_jk ρ(T_il) - δ_ik ρ(T_jl) - δ_jl ρ(T_ik)
+ δ_il ρ(T_jk))` for one pair `(i, j)` and all `k < l`. -/
def SoRelP (N d : Nat) (G : Nat → Mat GI) (i j : Nat) : Prop :=
  ∀ k < N, ∀ l < N, k < l → ∀ a < d, ∀ b < d,
    mmul d (G (N * i + j)) (G (N * k + l)) a b - mmul d (G (N * k + l)) (G (N * i + j)) a b =
      2 * ((if j = k then G (N * i + l) a b else 0) - (if i = k then G (N * j + l) a b else 0) -
        (if j = l then G (N * i + k) a b else 0) + (if i = l then G (N * j + k) a b else 0))

/-- Clifford relations of the generators `γ` (row `i`): `γᵢγⱼ + γⱼγᵢ = 2 s δᵢⱼ`. -/
def CliffP (N d : Nat) (γ : List (List (List GI))) (s : GI) (i : Nat) : Prop :=
  ∀ j < N, ∀ a < d, ∀ b < d,
    fsum d (fun l => tget γ i a l * tget γ j l b) + fsum d (fun l => tget γ j a l * tget γ i l b) =
      if i = j ∧ a = b then 2 * s else 0

/-- Traces of `H, H², …, Hⁿ`. -/
def powTrs (d : Nat) (H : List (List GI)) : Nat → List (List GI) → List GI
  | 0, _ => []
  | n + 1, P => ltr (lmul d P H) :: powTrs d H n (lmul d P H)

/-- Power sums of a list. -/
def psum (l : List GI) (p : Nat) : GI := (l.map fun x => x ^ p).foldr (· + ·) 0

/-- The Cartan element `∑ₖ cₖ T_(2k,2k+1)`. -/
def cartanL (N d : Nat) (G : Nat → Mat GI) (c : List Int) : List (List GI) :=
  lmat d fun r s => ((List.range c.length).map fun k =>
    (⟨c.getD k 0, 0⟩ : GI) * G (N * (2 * k) + (2 * k + 1)) r s).foldr (· + ·) 0

/-- Eigenvalues `i⟨2μ, c⟩` of the weights `2μ`. -/
def eigs (c : List Int) (ws : List (List Int)) : List GI :=
  ws.map fun w => ⟨0, ((List.range c.length).map fun k => w.getD k 0 * c.getD k 0).foldr (· + ·) 0⟩

/-- `tr(Hᵖ) = ∑ λᵖ` for `p = 1 … d`. -/
def charB (d : Nat) (H : List (List GI)) (ev : List GI) : Bool :=
  powTrs d H d (lmat d one) == (List.range d).map fun p => psum ev (p + 1)

end N2.HU
