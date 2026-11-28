import N2Classification.Higgsless.Converse.Content4
import N2Classification.Higgsless.Cycles

/-!
# (ii): `SU(3) × SU(2)` with `½(8, 2)` (`cvr_`)

The half-hyper is a pair `(A, B)` of traceless `3 × 3` matrices (`cvrMat`, in the Chevalley basis
of `su3adM`), the `SU(2)` doublet index labelling the pair.  The content F-terms are
(`cvr_flat`):
* `SU(3)`: `[A, B] = 0` (from `μ_{su(3),T} = 2 tr(T [A, B])` and the spanning set);
* `SU(2)`: `tr A² = tr AB = tr B² = 0`.

**Classical input `CvPair`** (not formalised): a homogeneous `SL(3) × SL(2)`-invariant of positive
degree vanishes at such a pair.  Derivation: by Cayley–Hamilton, `X³ = det X` for every `X` in the
pencil `sA + tB` (traceless with `tr X² = 0`), so `A³ = a`, `A²B = b`, `AB² = c`, `B³ = d` are
scalars with `ac = b²`, `ad = bc`, `bd = c²` (from `(A²B)² = A³ · AB²` etc.): the binary cubic
`det(sA + tB)` is a perfect cube.  All traces `tr(sA + tB)^k` are powers of this cubic; by
Procesi's theorem the `SL(3)`-invariants are polynomials in traces of words, and an
`SL(2)`-invariant of a perfect cube and its powers vanishes (the perfect cubes are the null cone
of the binary cubics).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxRecDepth 100000

/-! ## Bilinear forms -/

/-- `∑ uᵢ C_ij vⱼ`. -/
def cvrBil (d : Nat) (C : Mat GI) (u v : Nat → GI) : GI :=
  fsum d fun i => fsum d fun j => u i * C i j * v j

theorem cvrBil_congr {d : Nat} {C C' : Mat GI} (h : ∀ i < d, ∀ j < d, C i j = C' i j)
    (u v : Nat → GI) : cvrBil d C u v = cvrBil d C' u v :=
  fsum_congr d fun i hi => fsum_congr d fun j hj => by rw [h i hi j hj]

theorem cvrBil_tp (d : Nat) (C : Mat GI) (u v : Nat → GI) : cvrBil d C v u = cvrBil d (tp C) u v := by
  unfold cvrBil tp
  rw [fsum_comm]
  exact fsum_congr d fun i _ => fsum_congr d fun j _ => by grind

theorem cvrBil_sub (d : Nat) (C C' : Mat GI) (u v : Nat → GI) :
    cvrBil d (fun i j => C i j - C' i j) u v = cvrBil d C u v - cvrBil d C' u v := by
  unfold cvrBil
  have : ∀ i, fsum d (fun j => u i * (C i j - C' i j) * v j) =
      fsum d (fun j => u i * C i j * v j) + -fsum d (fun j => u i * C' i j * v j) := fun i => by
    rw [← fsum_neg, ← fsum_add]; exact fsum_congr d fun j _ => by grind
  rw [fsum_congr d (fun i _ => this i), fsum_add, fsum_neg]; grind

theorem cvrBil_smul (d : Nat) (t : GI) (C : Mat GI) (u v : Nat → GI) :
    cvrBil d (fun i j => t * C i j) u v = t * cvrBil d C u v := by
  unfold cvrBil
  rw [← fsum_mul_left]
  refine fsum_congr d fun i _ => ?_
  rw [← fsum_mul_left]
  exact fsum_congr d fun j _ => by grind

theorem cvrBil_lin (d n : Nat) (lam : Nat → GI) (C : Nat → Mat GI) (u v : Nat → GI) :
    cvrBil d (fun i j => fsum n (fun A => lam A * C A i j)) u v =
      fsum n (fun A => lam A * cvrBil d (C A) u v) := by
  unfold cvrBil
  have e1 : ∀ i, fsum d (fun j => u i * fsum n (fun A => lam A * C A i j) * v j) =
      fsum n (fun A => lam A * fsum d (fun j => u i * C A i j * v j)) := by
    intro i
    have : ∀ j, u i * fsum n (fun A => lam A * C A i j) * v j =
        fsum n (fun A => lam A * (u i * C A i j * v j)) := fun j => by
      rw [← fsum_mul_left, ← fsum_mul_right]
      exact fsum_congr n fun A _ => by grind
    rw [fsum_congr d (fun j _ => this j), fsum_comm]
    exact fsum_congr n fun A _ => fsum_mul_left d (lam A) _
  rw [fsum_congr d (fun i _ => e1 i), fsum_comm]
  exact fsum_congr n fun A _ => fsum_mul_left d (lam A) _

/-- `∑ uᵢ K_ii' (∑ⱼ G_i'j vⱼ) = cvrBil (K G)`. -/
theorem cvrBil_mmul (d : Nat) (K G : Mat GI) (u v : Nat → GI) :
    fsum d (fun i => fsum d (fun i' => u i * K i i' * fsum d (fun j => G i' j * v j))) =
      cvrBil d (mmul d K G) u v := by
  unfold cvrBil mmul
  refine fsum_congr d fun i _ => ?_
  have e1 : ∀ i', u i * K i i' * fsum d (fun j => G i' j * v j) =
      fsum d (fun j => u i * K i i' * (G i' j * v j)) := fun i' => (fsum_mul_left d _ _).symm
  rw [fsum_congr d (fun i' _ => e1 i'), fsum_comm]
  refine fsum_congr d fun j _ => ?_
  have e2 : u i * fsum d (fun l => K i l * G l j) * v j =
      fsum d (fun l => u i * (K i l * G l j) * v j) := by
    rw [← fsum_mul_left, ← fsum_mul_right]
  rw [e2]
  exact fsum_congr d fun l _ => by grind

/-! ## The `3 × 3` matrices -/

/-- The Chevalley basis `E₁₂, E₁₃, E₂₃, F₂₁, F₃₁, F₃₂, H₁, H₂` of `sl(3)`. -/
def cvrE (i : Nat) : Mat GI := fun r s =>
  ((([[[0, 1, 0], [0, 0, 0], [0, 0, 0]], [[0, 0, 1], [0, 0, 0], [0, 0, 0]],
     [[0, 0, 0], [0, 0, 1], [0, 0, 0]], [[0, 0, 0], [1, 0, 0], [0, 0, 0]],
     [[0, 0, 0], [0, 0, 0], [1, 0, 0]], [[0, 0, 0], [0, 0, 0], [0, 1, 0]],
     [[1, 0, 0], [0, (-1), 0], [0, 0, 0]], [[0, 0, 0], [0, 1, 0], [0, 0, (-1)]]] :
    List (List (List GI))).getD i []).getD r []).getD s 0

/-- The traceless matrix with coordinates `u` in the Chevalley basis. -/
def cvrMat (u : Nat → GI) : Mat GI := fun r s => fsum 8 (fun i => u i * cvrE i r s)

/-- `(Eᵢ Eⱼ)_{rs}`. -/
def cvrP (r s : Nat) : Mat GI := fun i j => mmul 3 (cvrE i) (cvrE j) r s

theorem cvr_mul (u v : Nat → GI) (r s : Nat) :
    mmul 3 (cvrMat u) (cvrMat v) r s = cvrBil 8 (cvrP r s) u v := by
  unfold mmul cvrMat cvrBil cvrP mmul
  have e1 : ∀ l, fsum 8 (fun i => u i * cvrE i r l) * fsum 8 (fun j => v j * cvrE j l s) =
      fsum 8 (fun i => fsum 8 (fun j => u i * (cvrE i r l * cvrE j l s) * v j)) := by
    intro l
    rw [← fsum_mul_right]
    refine fsum_congr 8 fun i _ => ?_
    rw [← fsum_mul_left]
    exact fsum_congr 8 fun j _ => by grind
  rw [fsum_congr 3 (fun l _ => e1 l), fsum_comm]
  refine fsum_congr 8 fun i _ => ?_
  rw [fsum_comm]
  refine fsum_congr 8 fun j _ => ?_
  rw [← fsum_mul_left, ← fsum_mul_right]

/-- The trace form in the Chevalley basis is the form of `su3adM`. -/
theorem cvr_trK : ∀ i < 8, ∀ j < 8,
    fsum 3 (fun r => cvrP r r i j) = su3adM.form i j := by decide +kernel

theorem cvr_tr (u v : Nat → GI) :
    tr 3 (mmul 3 (cvrMat u) (cvrMat v)) = cvrBil 8 su3adM.form u v := by
  unfold tr
  rw [fsum_congr 3 (fun r _ => cvr_mul u v r r)]
  unfold cvrBil
  rw [fsum_comm]
  refine fsum_congr 8 fun i hi => ?_
  rw [fsum_comm]
  refine fsum_congr 8 fun j hj => ?_
  rw [← cvr_trK i hi j hj, ← fsum_mul_left, ← fsum_mul_right]

/-- `K · ad(b_A)`. -/
def cvrM (A : Nat) : Mat GI := mmul 8 su3adM.form (su3adM.gen A)

/-- Coefficients: `6 [Eᵢ, Eⱼ]_{rs} = ∑_A λ^{rs}_A (M^A − M^Aᵀ)_{ij}` (row `3r + s`). -/
def cvrLam : List (List GI) := [
  [0, 0, 0, 0, 0, 0, (-2), (-1)],
  [0, 0, 0, (-3), 0, 0, 0, 0],
  [0, 0, 0, 0, (-3), 0, 0, 0],
  [(-3), 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, (-1)],
  [0, 0, 0, 0, 0, (-3), 0, 0],
  [0, (-3), 0, 0, 0, 0, 0, 0],
  [0, 0, (-3), 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 2]]

theorem cvr_comm_cert : ∀ r < 3, ∀ s < 3, ∀ i < 8, ∀ j < 8,
    6 * (cvrP r s i j - cvrP r s j i) =
      fsum 8 (fun A => ((cvrLam.getD (3 * r + s) []).getD A 0) * (cvrM A i j - cvrM A j i)) := by
  decide +kernel

/-- **The commutator from the `su(3)` pairings.** -/
theorem cvr_comm (u v : Nat → GI)
    (h : ∀ A < 8, cvrBil 8 (cvrM A) u v - cvrBil 8 (cvrM A) v u = 0) :
    ∀ r < 3, ∀ s < 3, mmul 3 (cvrMat u) (cvrMat v) r s = mmul 3 (cvrMat v) (cvrMat u) r s := by
  intro r hr s hs
  have h6 : 6 * (cvrBil 8 (cvrP r s) u v - cvrBil 8 (cvrP r s) v u) = 0 := by
    rw [cvrBil_tp 8 (cvrP r s) u v, ← cvrBil_sub, ← cvrBil_smul,
      cvrBil_congr (C := fun i j => 6 * (cvrP r s i j - tp (cvrP r s) i j))
        (C' := fun i j => fsum 8 (fun A =>
        ((cvrLam.getD (3 * r + s) []).getD A 0) * (cvrM A i j - cvrM A j i)))
        (fun i hi j hj => cvr_comm_cert r hr s hs i hi j hj),
      cvrBil_lin 8 8 _ (fun A i j => cvrM A i j - cvrM A j i)]
    refine fsum_eq_zero 8 fun A hA => ?_
    have := h A hA
    rw [cvrBil_tp 8 (cvrM A) u v, ← cvrBil_sub] at this
    show _ * cvrBil 8 (fun i j => cvrM A i j - tp (cvrM A) i j) u v = 0
    rw [this]; grind
  rw [cvr_mul, cvr_mul]
  exact cvc_eq_of_sub (cvc_gi_six h6)

/-! ## The content F-terms -/

/-- Normal form of the F-term sum (`SU(3)` index outer in the form). -/
theorem cvr_quad (K F : Mat GI) (X Y : Nat → Nat → GI) :
    fsum 2 (fun m => fsum 8 (fun i => fsum 2 (fun m' => fsum 8 (fun i' =>
      X i m * (1 * K i i' * F m m') * Y i' m')))) =
    fsum 2 (fun m => fsum 2 (fun m' => F m m' *
      fsum 8 (fun i => fsum 8 (fun i' => X i m * K i i' * Y i' m')))) := by
  refine fsum_congr 2 fun m _ => ?_
  rw [fsum_comm]
  refine fsum_congr 2 fun m' _ => ?_
  rw [← fsum_mul_left]
  refine fsum_congr 8 fun i _ => ?_
  rw [← fsum_mul_left]
  exact fsum_congr 8 fun i' _ => by grind

/-- The same with the `SU(2)` slot first. -/
theorem cvr_quad' (K F : Mat GI) (X Y : Nat → Nat → GI) :
    fsum 8 (fun i => fsum 2 (fun m => fsum 8 (fun i' => fsum 2 (fun m' =>
      X i m * (1 * F m m' * K i i') * Y i' m')))) =
    fsum 2 (fun m => fsum 2 (fun m' => F m m' *
      fsum 8 (fun i => fsum 8 (fun i' => X i m * K i i' * Y i' m')))) := by
  rw [fsum_comm]
  refine fsum_congr 2 fun m _ => ?_
  have e1 : ∀ i, fsum 8 (fun i' => fsum 2 (fun m' => X i m * (1 * F m m' * K i i') * Y i' m')) =
      fsum 2 (fun m' => fsum 8 (fun i' => X i m * (1 * F m m' * K i i') * Y i' m')) :=
    fun i => fsum_comm 8 2 _
  rw [fsum_congr 8 (fun i _ => e1 i), fsum_comm]
  refine fsum_congr 2 fun m' _ => ?_
  rw [← fsum_mul_left]
  refine fsum_congr 8 fun i _ => ?_
  rw [← fsum_mul_left]
  exact fsum_congr 8 fun i' _ => by grind

theorem cvr_Jvals : a1M.form 0 0 = 0 ∧ a1M.form 0 1 = 1 ∧ a1M.form 1 0 = -1 ∧
    a1M.form 1 1 = 0 := by decide

/-- `∑ J_{mm'} S(m, m') = S(0, 1) − S(1, 0)`. -/
theorem cvr_Jsum (S : Nat → Nat → GI) :
    fsum 2 (fun m => fsum 2 (fun m' => a1M.form m m' * S m m')) = S 0 1 - S 1 0 := by
  obtain ⟨j00, j01, j10, j11⟩ := cvr_Jvals
  rw [fsum2, fsum2, fsum2, j00, j01, j10, j11]; grind

/-- The `su(3)` F-term: `K(x₀, [T, x₁]) − K(x₁, [T, x₀])`. -/
theorem cvr_F3 (A : Nat) (X Y : Nat → Nat → GI)
    (hY : ∀ i' m', Y i' m' = fsum 8 (fun j => su3adM.gen A i' j * X j m')) :
    fsum 2 (fun m => fsum 2 (fun m' => a1M.form m m' *
      fsum 8 (fun i => fsum 8 (fun i' => X i m * su3adM.form i i' * Y i' m')))) =
    cvrBil 8 (cvrM A) (fun i => X i 0) (fun i => X i 1) -
      cvrBil 8 (cvrM A) (fun i => X i 1) (fun i => X i 0) := by
  rw [cvr_Jsum]
  have e : ∀ m m', fsum 8 (fun i => fsum 8 (fun i' => X i m * su3adM.form i i' * Y i' m')) =
      cvrBil 8 (cvrM A) (fun i => X i m) (fun i => X i m') := by
    intro m m'
    show _ = cvrBil 8 (mmul 8 su3adM.form (su3adM.gen A)) _ _
    rw [← cvrBil_mmul]
    exact fsum_congr 8 fun i _ => fsum_congr 8 fun i' _ => by rw [hY]
  rw [e, e]

theorem cvr_Ksym : ∀ i < 8, ∀ j < 8, su3adM.form i j = su3adM.form j i := by decide +kernel

theorem cvrBil_Ksym (u v : Nat → GI) : cvrBil 8 su3adM.form u v = cvrBil 8 su3adM.form v u := by
  rw [cvrBil_tp 8 su3adM.form u v]
  exact cvrBil_congr (C' := tp su3adM.form) (fun i hi j hj => cvr_Ksym i hi j hj) u v

theorem cvrBil_add_r (d : Nat) (K : Mat GI) (g0 g1 : GI) (u v0 v1 : Nat → GI) :
    fsum d (fun i => fsum d (fun i' => u i * K i i' * (g0 * v0 i' + g1 * v1 i'))) =
      g0 * cvrBil d K u v0 + g1 * cvrBil d K u v1 := by
  unfold cvrBil
  rw [← fsum_mul_left, ← fsum_mul_left, ← fsum_add]
  refine fsum_congr d fun i _ => ?_
  rw [← fsum_mul_left, ← fsum_mul_left, ← fsum_add]
  exact fsum_congr d fun i' _ => by grind

/-- The `su(2)` F-term in terms of `k_{mn} = tr(x_m x_n)`. -/
theorem cvr_F2 (A : Nat) (X Y : Nat → Nat → GI)
    (hY : ∀ i' m', Y i' m' = fsum 2 (fun n => a1M.gen A m' n * X i' n)) :
    fsum 2 (fun m => fsum 2 (fun m' => a1M.form m m' *
      fsum 8 (fun i => fsum 8 (fun i' => X i m * su3adM.form i i' * Y i' m')))) =
    (a1M.gen A 1 0 * cvrBil 8 su3adM.form (fun i => X i 0) (fun i => X i 0) +
      a1M.gen A 1 1 * cvrBil 8 su3adM.form (fun i => X i 0) (fun i => X i 1)) -
    (a1M.gen A 0 0 * cvrBil 8 su3adM.form (fun i => X i 1) (fun i => X i 0) +
      a1M.gen A 0 1 * cvrBil 8 su3adM.form (fun i => X i 1) (fun i => X i 1)) := by
  rw [cvr_Jsum]
  have e : ∀ m m', fsum 8 (fun i => fsum 8 (fun i' => X i m * su3adM.form i i' * Y i' m')) =
      a1M.gen A m' 0 * cvrBil 8 su3adM.form (fun i => X i m) (fun i => X i 0) +
      a1M.gen A m' 1 * cvrBil 8 su3adM.form (fun i => X i m) (fun i => X i 1) := by
    intro m m'
    rw [← cvrBil_add_r]
    exact fsum_congr 8 fun i _ => fsum_congr 8 fun i' _ => by rw [hY, fsum2]
  rw [e, e]

theorem cvr_gvals : a1M.gen 1 0 0 = GI.I ∧ a1M.gen 1 0 1 = 0 ∧ a1M.gen 1 1 0 = 0 ∧
    a1M.gen 1 1 1 = -GI.I ∧ a1M.gen 2 0 0 = 0 ∧ a1M.gen 2 0 1 = -1 ∧ a1M.gen 2 1 0 = 1 ∧
    a1M.gen 2 1 1 = 0 ∧ a1M.gen 5 0 0 = 0 ∧ a1M.gen 5 0 1 = GI.I ∧ a1M.gen 5 1 0 = GI.I ∧
    a1M.gen 5 1 1 = 0 := by decide

/-- **From the F-term normal forms to the matrix relations.** -/
theorem cvr_relations (X : Nat → Nat → GI)
    (h3 : ∀ A < 8, cvrBil 8 (cvrM A) (fun i => X i 0) (fun i => X i 1) -
      cvrBil 8 (cvrM A) (fun i => X i 1) (fun i => X i 0) = 0)
    (h2 : ∀ A < 9,
      (a1M.gen A 1 0 * cvrBil 8 su3adM.form (fun i => X i 0) (fun i => X i 0) +
        a1M.gen A 1 1 * cvrBil 8 su3adM.form (fun i => X i 0) (fun i => X i 1)) -
      (a1M.gen A 0 0 * cvrBil 8 su3adM.form (fun i => X i 1) (fun i => X i 0) +
        a1M.gen A 0 1 * cvrBil 8 su3adM.form (fun i => X i 1) (fun i => X i 1)) = 0) :
    MEq 3 3 (mmul 3 (cvrMat fun i => X i 0) (cvrMat fun i => X i 1))
      (mmul 3 (cvrMat fun i => X i 1) (cvrMat fun i => X i 0)) ∧
    tr 3 (mmul 3 (cvrMat fun i => X i 0) (cvrMat fun i => X i 0)) = 0 ∧
    tr 3 (mmul 3 (cvrMat fun i => X i 0) (cvrMat fun i => X i 1)) = 0 ∧
    tr 3 (mmul 3 (cvrMat fun i => X i 1) (cvrMat fun i => X i 1)) = 0 := by
  refine ⟨cvr_comm _ _ h3, ?_⟩
  rw [cvr_tr, cvr_tr, cvr_tr]
  obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4⟩ := cvr_gvals
  have e1 := h2 1 (by omega)
  have e2 := h2 2 (by omega)
  have e5 := h2 5 (by omega)
  rw [a1, a2, a3, a4] at e1
  rw [b1, b2, b3, b4] at e2
  rw [c1, c2, c3, c4] at e5
  have hs := cvrBil_Ksym (fun i => X i 1) (fun i => X i 0)
  rw [hs] at e1
  generalize cvrBil 8 su3adM.form (fun i => X i 0) (fun i => X i 0) = k00 at *
  generalize cvrBil 8 su3adM.form (fun i => X i 0) (fun i => X i 1) = k01 at *
  generalize cvrBil 8 su3adM.form (fun i => X i 1) (fun i => X i 1) = k11 at *
  clear h2 h3 hs
  have hI := cvc_I_sq
  have z01 : k01 = 0 := by
    have m := congrArg (HMul.hMul (GI.I : GI)) e1
    exact cvc_gi_two (by grind)
  have z5 : k00 - k11 = 0 := by
    have m := congrArg (HMul.hMul (-GI.I : GI)) e5
    grind
  have z00 : k00 = 0 := cvc_gi_two (by grind)
  have z11 : k11 = 0 := by grind
  exact ⟨z00, z01, z11⟩

/-- The F-term relations of a pair `(A, B) = (X · 0, X · 1)`: `[A, B] = 0` and
`tr A² = tr AB = tr B² = 0`. -/
def CvrRel (X : Nat → Nat → GI) : Prop :=
  MEq 3 3 (mmul 3 (cvrMat fun i => X i 0) (cvrMat fun i => X i 1))
    (mmul 3 (cvrMat fun i => X i 1) (cvrMat fun i => X i 0)) ∧
  tr 3 (mmul 3 (cvrMat fun i => X i 0) (cvrMat fun i => X i 0)) = 0 ∧
  tr 3 (mmul 3 (cvrMat fun i => X i 0) (cvrMat fun i => X i 1)) = 0 ∧
  tr 3 (mmul 3 (cvrMat fun i => X i 1) (cvrMat fun i => X i 1)) = 0

/-! ## The presentation `[.A 2, .A 1]` -/

def cvrFs : List Factor := [.A 2, .A 1]
def cvrH : SHyper := ⟨[[1, 1], [1]], true⟩

theorem cvr_modelled : Modelled cvrFs cvrH := by
  refine ⟨by decide, rfl, by decide, by decide⟩

open Classical in
theorem cvr_mu (q : Cfg GI) (a A : Nat) : mu cvrFs [cvrH] q a A =
    fsum 2 (fun m => fsum 8 (fun i => fsum 2 (fun m' => fsum 8 (fun i' =>
      q 0 (k2 0 1 i m) * hform cvrFs cvrH (k2 0 1 i m) (k2 0 1 i' m') *
        gact cvrFs (RHom.id GI) cvrH a A (q 0) (k2 0 1 i' m'))))) := by
  unfold mu
  show fsum 1 _ = _
  rw [fsum_one]
  show (if Modelled cvrFs cvrH then _ else _) = _
  rw [if_pos cvr_modelled]
  rfl

theorem cvr_mu3 (q : Cfg GI) (A : Nat) : mu cvrFs [cvrH] q 0 A =
    cvrBil 8 (cvrM A) (fun i => q 0 (k2 0 1 i 0)) (fun i => q 0 (k2 0 1 i 1)) -
      cvrBil 8 (cvrM A) (fun i => q 0 (k2 0 1 i 1)) (fun i => q 0 (k2 0 1 i 0)) := by
  rw [cvr_mu]
  have hY : ∀ i' m', gact cvrFs (RHom.id GI) cvrH 0 A (q 0) (k2 0 1 i' m') =
      fsum 8 (fun j => su3adM.gen A i' j * q 0 (k2 0 1 j m')) := by
    intro i' m'
    show fsum 8 (fun j => su3adM.gen A ((k2 0 1 i' m') 0) j *
      q 0 (upd (k2 0 1 i' m') 0 j)) = _
    refine fsum_congr 8 fun j _ => ?_
    rw [QModel.upd_k2_fst (by decide), QModel.k2_fst (by decide)]
  exact ((cvr_quad su3adM.form a1M.form (fun i m => q 0 (k2 0 1 i m))
    (fun i' m' => gact cvrFs (RHom.id GI) cvrH 0 A (q 0) (k2 0 1 i' m'))).trans
    (cvr_F3 A _ _ hY))

theorem cvr_mu2 (q : Cfg GI) (A : Nat) : mu cvrFs [cvrH] q 1 A =
    (a1M.gen A 1 0 * cvrBil 8 su3adM.form (fun i => q 0 (k2 0 1 i 0)) (fun i => q 0 (k2 0 1 i 0)) +
      a1M.gen A 1 1 * cvrBil 8 su3adM.form (fun i => q 0 (k2 0 1 i 0)) (fun i => q 0 (k2 0 1 i 1))) -
    (a1M.gen A 0 0 * cvrBil 8 su3adM.form (fun i => q 0 (k2 0 1 i 1)) (fun i => q 0 (k2 0 1 i 0)) +
      a1M.gen A 0 1 * cvrBil 8 su3adM.form (fun i => q 0 (k2 0 1 i 1)) (fun i => q 0 (k2 0 1 i 1))) := by
  rw [cvr_mu]
  have hY : ∀ i' m', gact cvrFs (RHom.id GI) cvrH 1 A (q 0) (k2 0 1 i' m') =
      fsum 2 (fun n => a1M.gen A m' n * q 0 (k2 0 1 i' n)) := by
    intro i' m'
    show fsum 2 (fun n => a1M.gen A ((k2 0 1 i' m') 1) n *
      q 0 (upd (k2 0 1 i' m') 1 n)) = _
    refine fsum_congr 2 fun n _ => ?_
    rw [QModel.upd_k2_snd, QModel.k2_snd]
  exact ((cvr_quad su3adM.form a1M.form (fun i m => q 0 (k2 0 1 i m))
    (fun i' m' => gact cvrFs (RHom.id GI) cvrH 1 A (q 0) (k2 0 1 i' m'))).trans
    (cvr_F2 A _ _ hY))

/-- **The F-terms of the content**, as matrix relations. -/
theorem cvr_flat (q : Cfg GI) (h : FFlatC cvrFs [cvrH] q) :
    CvrRel (fun i m => q 0 (k2 0 1 i m)) :=
  by
  have h3 : ∀ A < 8, mu cvrFs [cvrH] q 0 A = 0 := fun A hA => h 0 (by decide) A hA
  have h2 : ∀ A < 9, mu cvrFs [cvrH] q 1 A = 0 := fun A hA => h 1 (by decide) A hA
  refine cvr_relations (fun i m => q 0 (k2 0 1 i m)) (fun A hA => ?_) (fun A hA => ?_)
  · exact (cvr_mu3 q A).symm.trans (h3 A hA)
  · exact (cvr_mu2 q A).symm.trans (h2 A hA)

/-! ## The presentation `[.A 1, .A 2]` -/

def cvrFs' : List Factor := [.A 1, .A 2]
def cvrH' : SHyper := ⟨[[1], [1, 1]], true⟩

theorem cvr_modelled' : Modelled cvrFs' cvrH' := by
  refine ⟨by decide, rfl, by decide, by decide⟩

open Classical in
theorem cvr_mu' (q : Cfg GI) (a A : Nat) : mu cvrFs' [cvrH'] q a A =
    fsum 8 (fun i => fsum 2 (fun m => fsum 8 (fun i' => fsum 2 (fun m' =>
      q 0 (k2 0 1 m i) * hform cvrFs' cvrH' (k2 0 1 m i) (k2 0 1 m' i') *
        gact cvrFs' (RHom.id GI) cvrH' a A (q 0) (k2 0 1 m' i'))))) := by
  unfold mu
  show fsum 1 _ = _
  rw [fsum_one]
  show (if Modelled cvrFs' cvrH' then _ else _) = _
  rw [if_pos cvr_modelled']
  rfl

theorem cvr_mu3' (q : Cfg GI) (A : Nat) : mu cvrFs' [cvrH'] q 1 A =
    cvrBil 8 (cvrM A) (fun i => q 0 (k2 0 1 0 i)) (fun i => q 0 (k2 0 1 1 i)) -
      cvrBil 8 (cvrM A) (fun i => q 0 (k2 0 1 1 i)) (fun i => q 0 (k2 0 1 0 i)) := by
  rw [cvr_mu']
  have hY : ∀ i' m', gact cvrFs' (RHom.id GI) cvrH' 1 A (q 0) (k2 0 1 m' i') =
      fsum 8 (fun j => su3adM.gen A i' j * q 0 (k2 0 1 m' j)) := by
    intro i' m'
    show fsum 8 (fun j => su3adM.gen A ((k2 0 1 m' i') 1) j *
      q 0 (upd (k2 0 1 m' i') 1 j)) = _
    refine fsum_congr 8 fun j _ => ?_
    rw [QModel.upd_k2_snd, QModel.k2_snd]
  exact ((cvr_quad' su3adM.form a1M.form (fun i m => q 0 (k2 0 1 m i))
    (fun i' m' => gact cvrFs' (RHom.id GI) cvrH' 1 A (q 0) (k2 0 1 m' i'))).trans
    (cvr_F3 A _ _ hY))

theorem cvr_mu2' (q : Cfg GI) (A : Nat) : mu cvrFs' [cvrH'] q 0 A =
    (a1M.gen A 1 0 * cvrBil 8 su3adM.form (fun i => q 0 (k2 0 1 0 i)) (fun i => q 0 (k2 0 1 0 i)) +
      a1M.gen A 1 1 * cvrBil 8 su3adM.form (fun i => q 0 (k2 0 1 0 i)) (fun i => q 0 (k2 0 1 1 i))) -
    (a1M.gen A 0 0 * cvrBil 8 su3adM.form (fun i => q 0 (k2 0 1 1 i)) (fun i => q 0 (k2 0 1 0 i)) +
      a1M.gen A 0 1 * cvrBil 8 su3adM.form (fun i => q 0 (k2 0 1 1 i)) (fun i => q 0 (k2 0 1 1 i))) := by
  rw [cvr_mu']
  have hY : ∀ i' m', gact cvrFs' (RHom.id GI) cvrH' 0 A (q 0) (k2 0 1 m' i') =
      fsum 2 (fun n => a1M.gen A m' n * q 0 (k2 0 1 n i')) := by
    intro i' m'
    show fsum 2 (fun n => a1M.gen A ((k2 0 1 m' i') 0) n *
      q 0 (upd (k2 0 1 m' i') 0 n)) = _
    refine fsum_congr 2 fun n _ => ?_
    rw [QModel.upd_k2_fst (by decide), QModel.k2_fst (by decide)]
  exact ((cvr_quad' su3adM.form a1M.form (fun i m => q 0 (k2 0 1 m i))
    (fun i' m' => gact cvrFs' (RHom.id GI) cvrH' 0 A (q 0) (k2 0 1 m' i'))).trans
    (cvr_F2 A _ _ hY))

/-- **The F-terms of the content**, as matrix relations. -/
theorem cvr_flat' (q : Cfg GI) (h : FFlatC cvrFs' [cvrH'] q) :
    CvrRel (fun i m => q 0 (k2 0 1 m i)) :=
  by
  have h3 : ∀ A < 8, mu cvrFs' [cvrH'] q 1 A = 0 := fun A hA => h 1 (by decide) A hA
  have h2 : ∀ A < 9, mu cvrFs' [cvrH'] q 0 A = 0 := fun A hA => h 0 (by decide) A hA
  refine cvr_relations (fun i m => q 0 (k2 0 1 m i)) (fun A hA => ?_) (fun A hA => ?_)
  · exact (cvr_mu3' q A).symm.trans (h3 A hA)
  · exact (cvr_mu2' q A).symm.trans (h2 A hA)

/-! ## The statement -/

/-- The classical input for one presentation (`X` reads the pair off the half-hyper). -/
def CvPairAt (fs : List Factor) (h : SHyper) (X : ((Nat → Nat) → GI) → Nat → Nat → GI) : Prop :=
  ∀ (P : InvFun) (deg : Nat), 0 < deg →
    (∀ (S T : Type) [Lean.Grind.CommRing S] [Lean.Grind.CommRing T] (ιS : RHom GI S)
      (ιT : RHom GI T) (φ : RHom S T), (∀ z, φ.f (ιS.f z) = ιT.f z) →
      ∀ x : Cfg S, P T ιT (fun n κ => φ.f (x n κ)) = φ.f (P S ιS x)) →
    (∀ (S : Type) [Lean.Grind.CommRing S] (ι : RHom GI S) (x y : Cfg S),
      (∀ n < [h].length, Modelled fs ([h].getD n ⟨[], false⟩) →
        ∀ κ, ValidIdx fs ([h].getD n ⟨[], false⟩) κ → x n κ = y n κ) →
      P S ι x = P S ι y) →
    (∀ (S : Type) [Lean.Grind.CommRing S] (ι : RHom GI S) (x : Cfg S) (ε : S), ε * ε = 0 →
      ∀ a < fs.length, ∀ A < ng (fs.getD a .G2),
        P S ι (fun n κ => x n κ + ε * gact fs ι ([h].getD n ⟨[], false⟩) a A (x n) κ) = P S ι x) →
    (∀ (S : Type) [Lean.Grind.CommRing S] (ι : RHom GI S) (x : Cfg S) (t : S),
      P S ι (fun n κ => t * x n κ) = t ^ deg * P S ι x) →
    ∀ x : Cfg GI, CvrRel (X (x 0)) → P GI (RHom.id GI) x = 0

/-- **Classical input for (ii)** (Procesi's theorem and the null cone of the binary cubics; see
the header): an invariant of positive degree vanishes at a commuting pair of traceless `3 × 3`
matrices with `tr A² = tr AB = tr B² = 0`.  Stated for the two orders of the factors. -/
def CvPair : Prop :=
  CvPairAt cvrFs cvrH (fun y i m => y (k2 0 1 i m)) ∧
  CvPairAt cvrFs' cvrH' (fun y i m => y (k2 0 1 m i))

/-- **(ii) `SU(3) × SU(2)` with `½(8, 2)` has no Higgs witness**, from `CvPair`. -/
theorem cv_rare_noWitness (hF : CvPair) {fs : List Factor} {c : List SHyper}
    (h : FFRare fs c) : ¬ HasHiggsWitness fs c := by
  obtain ⟨p, hp, h1, h2⟩ := h
  have hp' : p = (cvrFs, [cvrH]) ∨ p = (cvrFs', [cvrH']) := by
    have : rareList.take 2 = [(cvrFs, [cvrH]), (cvrFs', [cvrH'])] := by decide
    rw [this] at hp
    simpa using hp
  rintro ⟨C⟩
  rcases hp' with rfl | rfl
  · have hc : c = [cvrH] := List.perm_singleton.mp h2
    subst h1; subst hc
    exact C.ne (hF.1 C.P C.deg C.deg_pos C.nat C.loc C.inv C.hom C.q (cvr_flat C.q C.flat))
  · have hc : c = [cvrH'] := List.perm_singleton.mp h2
    subst h1; subst hc
    exact C.ne (hF.2 C.P C.deg C.deg_pos C.nat C.loc C.inv C.hom C.q (cvr_flat' C.q C.flat))

end N2.HU
