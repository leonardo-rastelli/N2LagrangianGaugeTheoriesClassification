/-!
# Higgs-branch witnesses: scalars, finite sums, matrices

Core-only infrastructure for certified Higgs-branch witnesses (see `Witness/Quiver.lean`).

* `HW.GI`: Gaussian integers `ℤ[i]`, a `Lean.Grind.CommRing`; all concrete witnesses live here.
  (Witnesses over `ℚ(i)` can always be rescaled to `ℤ[i]`: the F-terms are homogeneous
  quadratic and the invariants homogeneous.)
* `HW.fsum n f = f 0 + ⋯ + f (n-1)` over any commutative ring.
* Matrices are functions `Nat → Nat → R`; their size is carried by the operations
  (`mmul k` contracts over `l < k`, `tr n` sums the diagonal over `i < n`), and equality of
  matrices of size `r × c` is `MEq r c`.
* `Jm`: the standard symplectic form, block diagonal with `2 × 2` blocks
  `[[0, 1], [-1, 0]]` on the coordinate pairs `(2t, 2t+1)`.  Being block diagonal, its
  restriction to the first `m` coordinates (`m` even) is again the standard form, which is
  what the padding lemma (`Witness/Embed.lean`) uses.
-/

namespace N2.HW

/-! ## Gaussian integers -/

@[ext] structure GI where
  re : Int
  im : Int
deriving DecidableEq, Repr

namespace GI
instance : Add GI := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Mul GI := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : Neg GI := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub GI := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : OfNat GI n := ⟨⟨n, 0⟩⟩
instance : NatCast GI := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast GI := ⟨fun n => ⟨n, 0⟩⟩
instance : SMul Nat GI := ⟨fun n a => ⟨n * a.re, n * a.im⟩⟩
instance : SMul Int GI := ⟨fun n a => ⟨n * a.re, n * a.im⟩⟩
/-- Powers. -/
def npow (a : GI) : Nat → GI
  | 0 => ⟨1, 0⟩
  | n + 1 => npow a n * a
instance : HPow GI Nat GI := ⟨npow⟩
/-- The imaginary unit. -/
def I : GI := ⟨0, 1⟩

@[simp] theorem add_re (a b : GI) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : GI) : (a + b).im = a.im + b.im := rfl
@[simp] theorem mul_re (a b : GI) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem mul_im (a b : GI) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem neg_re (a : GI) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : GI) : (-a).im = -a.im := rfl
@[simp] theorem sub_re (a b : GI) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : GI) : (a - b).im = a.im - b.im := rfl
@[simp] theorem ofNat_re (n : Nat) : (OfNat.ofNat n : GI).re = n := rfl
@[simp] theorem ofNat_im (n : Nat) : (OfNat.ofNat n : GI).im = 0 := rfl
@[simp] theorem natCast_re (n : Nat) : (n : GI).re = n := rfl
@[simp] theorem natCast_im (n : Nat) : (n : GI).im = 0 := rfl
@[simp] theorem intCast_re (n : Int) : (n : GI).re = n := rfl
@[simp] theorem intCast_im (n : Int) : (n : GI).im = 0 := rfl
@[simp] theorem nsmul_re (n : Nat) (a : GI) : (n • a).re = n * a.re := rfl
@[simp] theorem nsmul_im (n : Nat) (a : GI) : (n • a).im = n * a.im := rfl
@[simp] theorem zsmul_re (n : Int) (a : GI) : (n • a).re = n * a.re := rfl
@[simp] theorem zsmul_im (n : Int) (a : GI) : (n • a).im = n * a.im := rfl
@[simp] theorem zero_re : (0 : GI).re = 0 := rfl
@[simp] theorem zero_im : (0 : GI).im = 0 := rfl
@[simp] theorem one_re : (1 : GI).re = 1 := rfl
@[simp] theorem one_im : (1 : GI).im = 0 := rfl
@[simp] theorem I_re : I.re = 0 := rfl
@[simp] theorem I_im : I.im = 1 := rfl

instance : Lean.Grind.CommRing GI where
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> omega
  add_assoc a b c := by ext <;> simp <;> omega
  mul_assoc a b c := by ext <;> simp <;> grind
  mul_one a := by ext <;> simp
  one_mul a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> grind
  right_distrib a b c := by ext <;> simp <;> grind
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  pow_zero a := rfl
  pow_succ a n := rfl
  ofNat_succ n := by ext <;> simp
  ofNat_eq_natCast n := rfl
  nsmul_eq_natCast_mul n a := by ext <;> simp
  neg_add_cancel a := by ext <;> simp <;> omega
  sub_eq_add_neg a b := by ext <;> simp <;> omega
  neg_zsmul i a := by ext <;> simp <;> grind
  zsmul_natCast_eq_nsmul n a := by ext <;> simp
  intCast_ofNat n := rfl
  intCast_neg i := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> grind

theorem I_mul_I : I * I = -1 := by ext <;> simp
end GI

/-! ## Finite sums -/

section
variable {R : Type} [Lean.Grind.CommRing R]

/-- `fsum n f = f 0 + ⋯ + f (n - 1)`. -/
def fsum (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => 0
  | n + 1 => fsum n f + f n

@[simp] theorem fsum_zero (f : Nat → R) : fsum 0 f = 0 := rfl
theorem fsum_succ (n : Nat) (f : Nat → R) : fsum (n + 1) f = fsum n f + f n := rfl

theorem fsum_congr (n : Nat) {f g : Nat → R} (h : ∀ k < n, f k = g k) :
    fsum n f = fsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fsum_succ, fsum_succ, ih (fun k hk => h k (by omega)), h n (by omega)]

theorem fsum_const_zero (n : Nat) : fsum n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fsum_succ, ih]; grind

theorem fsum_eq_zero (n : Nat) {f : Nat → R} (h : ∀ k < n, f k = 0) : fsum n f = 0 :=
  (fsum_congr n h).trans (fsum_const_zero n)

theorem fsum_add (n : Nat) (f g : Nat → R) :
    fsum n (fun k => f k + g k) = fsum n f + fsum n g := by
  induction n with
  | zero => show (0 : R) = 0 + 0; grind
  | succ n ih => rw [fsum_succ, fsum_succ, fsum_succ, ih]; grind

theorem fsum_neg (n : Nat) (f : Nat → R) :
    fsum n (fun k => - f k) = - fsum n f := by
  induction n with
  | zero => show (0 : R) = -0; grind
  | succ n ih => rw [fsum_succ, fsum_succ, ih]; grind

theorem fsum_mul_left (n : Nat) (c : R) (f : Nat → R) :
    fsum n (fun k => c * f k) = c * fsum n f := by
  induction n with
  | zero => show (0 : R) = c * 0; grind
  | succ n ih => rw [fsum_succ, fsum_succ, ih]; grind

theorem fsum_mul_right (n : Nat) (c : R) (f : Nat → R) :
    fsum n (fun k => f k * c) = fsum n f * c := by
  induction n with
  | zero => show (0 : R) = 0 * c; grind
  | succ n ih => rw [fsum_succ, fsum_succ, ih]; grind

theorem fsum_comm (n m : Nat) (f : Nat → Nat → R) :
    fsum n (fun i => fsum m (fun j => f i j)) = fsum m (fun j => fsum n (fun i => f i j)) := by
  induction n with
  | zero => rw [fsum_zero]; exact (fsum_const_zero m).symm
  | succ n ih =>
    rw [fsum_succ, ih, ← fsum_add]
    rfl

/-- Terms beyond `m` vanish: the sum to `n ≥ m` is the sum to `m`. -/
theorem fsum_extend {m n : Nat} (hmn : m ≤ n) {f : Nat → R} (h : ∀ k, m ≤ k → k < n → f k = 0) :
    fsum n f = fsum m f := by
  induction n with
  | zero => have : m = 0 := by omega
            subst this; rfl
  | succ n ih =>
    by_cases hm : m = n + 1
    · subst hm; rfl
    · rw [fsum_succ, ih (by omega) (fun k h1 h2 => h k h1 (by omega)), h n (by omega) (by omega)]
      grind

/-- A sum with at most one non-zero term. -/
theorem fsum_single {n p : Nat} (hp : p < n) {f : Nat → R} (h : ∀ k < n, k ≠ p → f k = 0) :
    fsum n f = f p := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fsum_succ]
    by_cases hpn : p = n
    · subst hpn
      rw [fsum_eq_zero p (fun k hk => h k (by omega) (by omega))]; grind
    · rw [ih (by omega) (fun k hk hkp => h k (by omega) hkp), h n (by omega) (Ne.symm hpn)]
      grind

/-! ## Matrices -/

/-- A matrix is a function `Nat → Nat → R`; sizes are carried by the operations. -/
abbrev Mat (R : Type) := Nat → Nat → R

/-- Product, contracting over `l < k`. -/
def mmul (k : Nat) (A B : Mat R) : Mat R := fun i j => fsum k (fun l => A i l * B l j)
/-- Transpose. -/
def tp (A : Mat R) : Mat R := fun i j => A j i
/-- Trace over `i < n`. -/
def tr (n : Nat) (A : Mat R) : R := fsum n (fun i => A i i)
/-- Scalar multiple. -/
def msmul (c : R) (A : Mat R) : Mat R := fun i j => c * A i j
/-- Equality of `r × c` matrices. -/
def MEq (r c : Nat) (A B : Mat R) : Prop := ∀ i < r, ∀ j < c, A i j = B i j
/-- The unit matrix (any size). -/
def one : Mat R := fun i j => if i = j then 1 else 0

/-- The standard symplectic form: `J (2t) (2t+1) = 1`, `J (2t+1) (2t) = -1`, else `0`. -/
def Jm : Mat R := fun i j =>
  if i % 2 = 0 ∧ j = i + 1 then 1 else if j % 2 = 0 ∧ i = j + 1 then -1 else 0

omit [Lean.Grind.CommRing R] in
theorem MEq.refl (r c : Nat) (A : Mat R) : MEq r c A A := fun _ _ _ _ => rfl
omit [Lean.Grind.CommRing R] in
theorem MEq.symm {r c : Nat} {A B : Mat R} (h : MEq r c A B) : MEq r c B A :=
  fun i hi j hj => (h i hi j hj).symm
omit [Lean.Grind.CommRing R] in
theorem MEq.trans {r c : Nat} {A B C : Mat R} (h₁ : MEq r c A B) (h₂ : MEq r c B C) :
    MEq r c A C := fun i hi j hj => (h₁ i hi j hj).trans (h₂ i hi j hj)

theorem mmul_congr {r k c : Nat} {A A' B B' : Mat R} (hA : MEq r k A A') (hB : MEq k c B B') :
    MEq r c (mmul k A B) (mmul k A' B') := by
  intro i hi j hj
  exact fsum_congr k (fun l hl => by rw [hA i hi l hl, hB l hl j hj])

theorem mmul_assoc (k l : Nat) (A B C : Mat R) :
    mmul l (mmul k A B) C = mmul k A (mmul l B C) := by
  funext i j
  unfold mmul
  have h1 : fsum l (fun m => fsum k (fun n => A i n * B n m) * C m j)
      = fsum l (fun m => fsum k (fun n => A i n * B n m * C m j)) :=
    fsum_congr l (fun m _ => (fsum_mul_right k (C m j) _).symm)
  have h2 : fsum k (fun n => A i n * fsum l (fun m => B n m * C m j))
      = fsum k (fun n => fsum l (fun m => A i n * B n m * C m j)) :=
    fsum_congr k (fun n _ => by
      rw [← fsum_mul_left]; exact fsum_congr l (fun m _ => by grind))
  rw [h1, h2, fsum_comm]

theorem tr_congr {n : Nat} {A B : Mat R} (h : MEq n n A B) : tr n A = tr n B :=
  fsum_congr n (fun i hi => h i hi i hi)

/-- Cyclicity of the trace (an `n × m` times an `m × n` matrix). -/
theorem tr_mmul_comm (n m : Nat) (A B : Mat R) : tr n (mmul m A B) = tr m (mmul n B A) := by
  unfold tr mmul
  rw [fsum_comm]
  exact fsum_congr m (fun j _ => fsum_congr n (fun i _ => by grind))

theorem tp_mmul (k : Nat) (A B : Mat R) : tp (mmul k A B) = mmul k (tp B) (tp A) := by
  funext i j; unfold tp mmul; exact fsum_congr k (fun l _ => by grind)

theorem mmul_smul_left (k : Nat) (c : R) (A B : Mat R) :
    mmul k (msmul c A) B = msmul c (mmul k A B) := by
  funext i j; unfold mmul msmul; rw [← fsum_mul_left]; exact fsum_congr k (fun l _ => by grind)

theorem mmul_smul_right (k : Nat) (c : R) (A B : Mat R) :
    mmul k A (msmul c B) = msmul c (mmul k A B) := by
  funext i j; unfold mmul msmul; rw [← fsum_mul_left]; exact fsum_congr k (fun l _ => by grind)

theorem msmul_msmul (c d : R) (A : Mat R) : msmul c (msmul d A) = msmul (c * d) A := by
  funext i j; unfold msmul; grind

theorem mmul_one (r n : Nat) (A : Mat R) : MEq r n (mmul n A one) A := by
  intro i _ j hj
  unfold mmul
  rw [fsum_single hj (fun k _ hk => by simp [one, hk]; grind)]
  simp [one]; grind

theorem one_mmul (n c : Nat) (A : Mat R) : MEq n c (mmul n one A) A := by
  intro i hi j _
  unfold mmul
  rw [fsum_single hi (fun k _ hk => by simp [one, Ne.symm hk]; grind)]
  simp [one]; grind
end

end N2.HW
