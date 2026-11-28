import N2Classification.Higgsless.Converse.Content
import N2Classification.Higgsless.Cover.Models

/-!
# The spanning sets detect the moment matrices (`cvc_span_`)

For the models of the orthosymplectic roles, the pairings `⟨K(A), X⟩` with the spanning set
determine an antisymmetric (`SO` node) or symmetric (`USp` node) matrix `X`:

* `cvc_span_vec`: `vecM N` (`T_{(i,j)} = 2(e_ij − e_ji)`): `⟨T, X⟩ = 2 X_ij − 2 X_ji`;
* `cvc_span_sp`: `spM n` (`J T_{(i,j)} = −(e_ij + e_ji)`): `⟨J T, X⟩ = −(X_ij + X_ji)`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

theorem cvc_gi_two {x : GI} (h : 2 * x = 0) : x = 0 := by
  have h1 : (2 : Int) * x.re - 0 * x.im = 0 := congrArg GI.re h
  have h2 : (2 : Int) * x.im + 0 * x.re = 0 := congrArg GI.im h
  ext
  · show x.re = 0; omega
  · show x.im = 0; omega

theorem cvc_fsum2 {d i j : Nat} (hi : i < d) (hj : j < d) (x : GI) :
    fsum d (fun r => fsum d (fun s => if r = i ∧ s = j then x else 0)) = x := by
  rw [fsum_single hi (fun r _ hr => fsum_eq_zero _ (fun s _ => if_neg (fun h => hr h.1)))]
  rw [fsum_single hj (fun s _ hs => if_neg (fun h => hs h.2))]
  rw [if_pos ⟨rfl, rfl⟩]

/-- Pairing with a kernel supported at `(i, j)` and `(j, i)`. -/
theorem cvc_fro_two {d i j : Nat} (hi : i < d) (hj : j < d) (a b : GI) (K X : Mat GI)
    (hK : ∀ r < d, ∀ s < d, K r s = (if r = i ∧ s = j then a else 0) +
      (if r = j ∧ s = i then b else 0)) :
    fro d K X = a * X i j + b * X j i := by
  unfold fro
  have hterm : ∀ r < d, ∀ s < d, K r s * X r s =
      (if r = i ∧ s = j then a * X i j else 0) + (if r = j ∧ s = i then b * X j i else 0) := by
    intro r hr s hs
    rw [hK r hr s hs]
    by_cases h1 : r = i ∧ s = j
    · obtain ⟨rfl, rfl⟩ := h1
      by_cases h2 : r = s ∧ s = r
      · obtain ⟨rfl, -⟩ := h2
        simp; grind
      · simp [h2] <;> grind
    · by_cases h2 : r = j ∧ s = i
      · obtain ⟨rfl, rfl⟩ := h2
        simp [h1] <;> grind
      · simp [h1, h2] <;> grind
  rw [fsum_congr d (fun r hr => fsum_congr d (fun s hs => hterm r hr s hs))]
  rw [fsum_congr d (fun r _ => fsum_add d _ _), fsum_add, cvc_fsum2 hi hj, cvc_fsum2 hj hi]

/-- **`vecM N`**: the spanning set detects an antisymmetric matrix. -/
theorem cvc_span_vec (N : Nat) (X : Mat GI) (hX : ∀ i j, X j i = - X i j)
    (h : ∀ A < N * N, fro N (vecGen N A) X = 0) : ∀ i < N, ∀ j < N, X i j = 0 := by
  intro i hi j hj
  by_cases hij : i = j
  · subst hij
    have := hX i i
    exact cvc_gi_two (by grind)
  · have hA : N * i + j < N * N := by
      have : N * (i + 1) ≤ N * N := Nat.mul_le_mul_left N (by omega)
      rw [Nat.mul_add] at this; omega
    have hN : 0 < N := by omega
    have hd : (N * i + j) / N = i := by
      rw [Nat.mul_add_div hN, Nat.div_eq_of_lt hj]; rfl
    have hm : (N * i + j) % N = j := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have key := cvc_fro_two hi hj 2 (-2) (vecGen N (N * i + j)) X (fun r _ s _ => by
      unfold vecGen
      rw [hd, hm]
      by_cases h1 : r = i ∧ s = j
      · have h2 : ¬ (r = j ∧ s = i) := by omega
        simp [hij, h1, h2] <;> grind
      · by_cases h2 : r = j ∧ s = i
        · simp [hij, h1, h2] <;> grind
        · simp [h1, h2] <;> grind)
    have h0 := h _ hA
    rw [key, hX i j] at h0
    exact cvc_gi_two (cvc_gi_two (by grind))

/-- **`spM n`**: the spanning set detects a symmetric matrix. -/
theorem cvc_span_sp (n : Nat) (X : Mat GI) (hX : ∀ i j, X j i = X i j)
    (h : ∀ A < 2 * n * (2 * n), fro (2 * n) (mmul (2 * n) Jm (spGen (2 * n) A)) X = 0) :
    ∀ i < 2 * n, ∀ j < 2 * n, X i j = 0 := by
  intro i hi j hj
  have hA : 2 * n * i + j < 2 * n * (2 * n) := by
    have : 2 * n * (i + 1) ≤ 2 * n * (2 * n) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add] at this; omega
  have hN : 0 < 2 * n := by omega
  have hd : (2 * n * i + j) / (2 * n) = i := by
    rw [Nat.mul_add_div hN, Nat.div_eq_of_lt hj]; rfl
  have hm : (2 * n * i + j) % (2 * n) = j := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have key := cvc_fro_two hi hj (-1) (-1) (mmul (2 * n) Jm (spGen (2 * n) (2 * n * i + j))) X
    (fun r hr s _ => by
      rw [cov_mmul_J_left (by omega) _ hr, cov_spGen, hd, hm, cov_σ_p, cov_p_p]
      have hs := cov_σ_sq r
      by_cases h1 : r = i ∧ s = j <;> by_cases h2 : r = j ∧ s = i <;> simp [h1, h2] <;> grind)
  have h0 := h _ hA
  rw [key, hX i j] at h0
  exact cvc_gi_two (by grind)

end N2.HU
