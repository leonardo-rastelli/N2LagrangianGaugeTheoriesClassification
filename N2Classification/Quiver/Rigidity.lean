import N2Classification.Basic

/-!
# Rigidity of balanced quivers (rank-free)

A quiver on vertices `0, …, n-1` is a symmetric matrix `A i j : ℕ` of edge multiplicities
(`A i i = 2 · #loops`, so an adjoint hyper on an SU node is a loop). Labels `N i > 0` are the
ranks (`SU(N i)`), and the **balance inequality**
  `∑ⱼ A i j · N j ≤ 2 · N i`
says that the bifundamentals and adjoints at node `i` do not exceed `2h^∨ = 2N`; the
deficit is filled by fundamentals.

**Rigidity lemma.** Suppose `B ≤ A` is a symmetric subgraph with a non-negative null vector
`δ`, i.e. `∑ⱼ B i j δ j = 2 δ i` for all `i` (affine Dynkin diagrams have one). Then on the
support of `δ`, `A = B` and the balance is exact.

Proof: `∑ᵢ δᵢ (B N)ᵢ = ∑ⱼ Nⱼ (B δ)ⱼ = ∑ⱼ 2 δⱼ Nⱼ` (symmetry), while termwise
`δᵢ (B N)ᵢ ≤ δᵢ (A N)ᵢ ≤ 2 δᵢ Nᵢ`. So every inequality is an equality.

With connectivity: a balanced connected quiver containing a subgraph with a nowhere-zero
null vector *is* that subgraph, and is exactly balanced (no fundamentals).

No bound on `n` or on the labels appears anywhere.
-/

namespace N2.Quiver

/-- `∑_{i<n} f i`. -/
def fsum (n : Nat) (f : Nat → Nat) : Nat := lsum ((List.range n).map f)

theorem lsum_append (l₁ l₂ : List Nat) : lsum (l₁ ++ l₂) = lsum l₁ + lsum l₂ := by
  induction l₁ with
  | nil => simp [lsum]
  | cons x xs ih => simp [lsum, ih, Nat.add_assoc]

@[simp] theorem fsum_zero (f : Nat → Nat) : fsum 0 f = 0 := rfl

theorem fsum_succ (n : Nat) (f : Nat → Nat) : fsum (n + 1) f = fsum n f + f n := by
  simp [fsum, List.range_succ, List.map_append, lsum_append, lsum]

theorem fsum_add (n : Nat) (f g : Nat → Nat) :
    fsum n (fun i => f i + g i) = fsum n f + fsum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fsum_succ, ih]; omega

theorem fsum_mul_left (n c : Nat) (f : Nat → Nat) :
    fsum n (fun i => c * f i) = c * fsum n f := by
  induction n with
  | zero => simp
  | succ n ih => simp only [fsum_succ, ih, Nat.mul_add]

theorem fsum_congr (n : Nat) {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    fsum n f = fsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [fsum_succ]
      rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem fsum_le (n : Nat) {f g : Nat → Nat} (h : ∀ i < n, f i ≤ g i) :
    fsum n f ≤ fsum n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
      simp only [fsum_succ]
      exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem fsum_zero_fun (n : Nat) : fsum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fsum_succ, ih]

/-- Exchange of a double sum. -/
theorem fsum_comm (n m : Nat) (g : Nat → Nat → Nat) :
    fsum n (fun i => fsum m (g i)) = fsum m (fun j => fsum n (fun i => g i j)) := by
  induction n with
  | zero =>
      simp only [fsum_zero]
      exact (fsum_zero_fun m).symm
  | succ n ih =>
      simp only [fsum_succ, ih]
      rw [← fsum_add]

/-- If `f ≤ g` pointwise and the sums agree, then `f = g` pointwise. -/
theorem fsum_eq_of_le (n : Nat) {f g : Nat → Nat} (h : ∀ i < n, f i ≤ g i)
    (hs : fsum n f = fsum n g) : ∀ i < n, f i = g i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
      simp only [fsum_succ] at hs
      have h1 := fsum_le n (fun i hi => h i (by omega))
      have h2 := h n (by omega)
      have hn : f n = g n := by omega
      have hs' : fsum n f = fsum n g := by omega
      intro i hi
      by_cases hin : i = n
      · subst hin; exact hn
      · exact ih (fun j hj => h j (by omega)) hs' i (by omega)

theorem fsum_eq_zero (n : Nat) {f : Nat → Nat} (hs : fsum n f = 0) : ∀ i < n, f i = 0 :=
  fun i hi => (fsum_eq_of_le n (f := fun _ => 0) (g := f) (fun _ _ => Nat.zero_le _)
    (by rw [hs, fsum_zero_fun]) i hi).symm

/-! ## The rigidity lemma -/

section
variable (n : Nat) (A B : Nat → Nat → Nat) (δ N : Nat → Nat)

/-- **Rigidity.** A symmetric subgraph `B ≤ A` with null vector `δ ≥ 0` inside a balanced
quiver `(A, N)`: wherever `δ i > 0`, row `i` of `A` equals row `i` of `B` and the balance at
`i` is exact. -/
theorem rigidity
    (hBsymm : ∀ i j, B i j = B j i)
    (hBA : ∀ i j, B i j ≤ A i j)
    (hnull : ∀ i < n, fsum n (fun j => B i j * δ j) = 2 * δ i)
    (hN : ∀ i < n, 0 < N i)
    (hbal : ∀ i < n, fsum n (fun j => A i j * N j) ≤ 2 * N i) :
    ∀ i < n, 0 < δ i →
      fsum n (fun j => A i j * N j) = 2 * N i ∧ ∀ j < n, A i j = B i j := by
  -- D i := (B N)ᵢ ≤ (A N)ᵢ ≤ 2 Nᵢ
  have hBN : ∀ i < n, fsum n (fun j => B i j * N j) ≤ fsum n (fun j => A i j * N j) :=
    fun i _ => fsum_le n (fun j _ => Nat.mul_le_mul_right _ (hBA i j))
  -- ∑ᵢ δᵢ (B N)ᵢ = ∑ᵢ δᵢ 2Nᵢ
  have hswap : fsum n (fun i => δ i * fsum n (fun j => B i j * N j)) =
      fsum n (fun i => δ i * (2 * N i)) := by
    calc fsum n (fun i => δ i * fsum n (fun j => B i j * N j))
        = fsum n (fun i => fsum n (fun j => δ i * (B i j * N j))) := by
          apply fsum_congr; intro i _; rw [fsum_mul_left]
      _ = fsum n (fun j => fsum n (fun i => δ i * (B i j * N j))) := fsum_comm _ _ _
      _ = fsum n (fun j => N j * fsum n (fun i => B j i * δ i)) := by
          apply fsum_congr; intro j _
          rw [← fsum_mul_left]; apply fsum_congr; intro i _
          rw [hBsymm i j]; ac_rfl
      _ = fsum n (fun j => N j * (2 * δ j)) := by
          apply fsum_congr; intro j hj; rw [hnull j hj]
      _ = fsum n (fun i => δ i * (2 * N i)) := by
          apply fsum_congr; intro i _
          ac_rfl
  have hterm := fsum_eq_of_le n
    (f := fun i => δ i * fsum n (fun j => B i j * N j)) (g := fun i => δ i * (2 * N i))
    (fun i hi => Nat.mul_le_mul_left _ (Nat.le_trans (hBN i hi) (hbal i hi))) hswap
  intro i hi hδ
  have hD : fsum n (fun j => B i j * N j) = 2 * N i :=
    Nat.eq_of_mul_eq_mul_left hδ (hterm i hi)
  have hA : fsum n (fun j => A i j * N j) = 2 * N i :=
    Nat.le_antisymm (hbal i hi) (hD ▸ hBN i hi)
  refine ⟨hA, ?_⟩
  have hrow := fsum_eq_of_le n (f := fun j => B i j * N j) (g := fun j => A i j * N j)
    (fun j _ => Nat.mul_le_mul_right _ (hBA i j)) (by rw [hD, hA])
  intro j hj
  exact (Nat.eq_of_mul_eq_mul_right (hN j hj) (hrow j hj)).symm

/-! ## Connectivity -/

/-- `j` is reachable from `i` through edges of `A`. -/
inductive Reach (A : Nat → Nat → Nat) : Nat → Nat → Prop
  | refl (i : Nat) : Reach A i i
  | step {i j k : Nat} : Reach A i j → 0 < A j k → Reach A i k

/-- `A` lives on the vertices `0, …, n-1`. -/
def Supported : Prop := ∀ i j, 0 < A i j → i < n ∧ j < n

def Connected : Prop := ∀ i j, i < n → j < n → Reach A i j

/-- **Rigidity, global form.** In a connected balanced quiver, a symmetric subgraph with a
non-negative null vector that is non-zero somewhere is the whole quiver: `δ` is nowhere
zero, `A = B`, and the balance is exact at every node (no fundamentals). -/
theorem rigidity_connected
    (hsupp : Supported n A) (hconn : Connected n A)
    (hBsymm : ∀ i j, B i j = B j i)
    (hBA : ∀ i j, B i j ≤ A i j)
    (hnull : ∀ i < n, fsum n (fun j => B i j * δ j) = 2 * δ i)
    (hN : ∀ i < n, 0 < N i)
    (hbal : ∀ i < n, fsum n (fun j => A i j * N j) ≤ 2 * N i)
    (i₀ : Nat) (hi₀ : i₀ < n) (hδ₀ : 0 < δ i₀) :
    (∀ i < n, 0 < δ i) ∧ (∀ i j, i < n → j < n → A i j = B i j) ∧
      (∀ i < n, fsum n (fun j => A i j * N j) = 2 * N i) := by
  have hrig := rigidity n A B δ N hBsymm hBA hnull hN hbal
  -- positivity of δ propagates along edges
  have hprop : ∀ k, Reach A i₀ k → k < n → 0 < δ k := by
    intro k hk
    induction hk with
    | refl => intro _; exact hδ₀
    | @step j k hjk hA ih =>
        intro hk
        have hj : j < n := (hsupp j k hA).1
        have hδj := ih hj
        have hAB := (hrig j hj hδj).2 k hk
        have hB : 0 < B k j := by rw [hBsymm, ← hAB]; exact hA
        rcases Nat.eq_zero_or_pos (δ k) with hδk0 | hδk
        · exfalso
          have hz : fsum n (fun l => B k l * δ l) = 0 := by rw [hnull k hk, hδk0]
          have := fsum_eq_zero n hz j hj
          have : 0 < B k j * δ j := Nat.mul_pos hB hδj
          omega
        · exact hδk
  have hpos : ∀ i < n, 0 < δ i := fun i hi => hprop i (hconn i₀ i hi₀ hi) hi
  exact ⟨hpos, fun i j hi hj => (hrig i hi (hpos i hi)).2 j hj,
    fun i hi => (hrig i hi (hpos i hi)).1⟩

end

end N2.Quiver
