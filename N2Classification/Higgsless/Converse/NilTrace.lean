import N2Classification.Higgsless.Converse.Path

/-!
# The trace of a nilpotent matrix over a field vanishes

`cv_tr_nilpotent`: if `M` is an `n × n` matrix over a field `K` (any characteristic) and
`M ^ k = 0`, then `tr M = 0`.

Proof (induction on `n`): a nilpotent matrix has a non-zero kernel vector `v` (the last non-zero
vector in `e₀, M e₀, M² e₀, …`).  If `v_p ≠ 0`, the elementary matrix `S` (identity with column
`p` replaced by `v`) has an explicit two-sided inverse `T`, and `M' = T M S` has zero `p`-th
column, the same trace, and `M'^k = T M^k S = 0`.  Deleting row and column `p` gives an
`(n-1) × (n-1)` nilpotent matrix with the same trace.
-/

namespace N2.HW

section
variable {R : Type} [Lean.Grind.CommRing R]

/-- Matrix powers `M^k = M · M^(k-1)`. -/
def mpow (n : Nat) (M : Mat R) : Nat → Mat R
  | 0 => one
  | k + 1 => mmul n M (mpow n M k)

theorem fsum_ite_eq (N c : Nat) (x : R) :
    fsum N (fun l => if l = c then x else 0) = if c < N then x else 0 := by
  by_cases hc : c < N
  · rw [if_pos hc, fsum_single hc (fun k _ hk => by simp [hk])]; simp
  · rw [if_neg hc]; exact fsum_eq_zero N (fun k hk => by
      have : k ≠ c := by omega
      simp [this])

/-- Skip index `p`. -/
def skipI (p a : Nat) : Nat := if a < p then a else a + 1

theorem fsum_skip (f : Nat → R) : ∀ (n p : Nat), p ≤ n →
    fsum (n + 1) f = fsum n (fun a => f (skipI p a)) + f p := by
  intro n; induction n with
  | zero => intro p hp; have : p = 0 := by omega
            subst this; rfl
  | succ n ih =>
    intro p hp
    by_cases hpn : p = n + 1
    · subst hpn
      rw [fsum_succ]
      congr 1
      exact fsum_congr _ (fun a ha => by simp [skipI, ha])
    · rw [fsum_succ, ih p (by omega), fsum_succ]
      have : skipI p n = n + 1 := by simp [skipI]; omega
      rw [this]; grind

theorem skipI_lt {p a n : Nat} (hp : p ≤ n) (ha : a < n) : skipI p a < n + 1 := by
  unfold skipI; split <;> omega

theorem skipI_ne (p a : Nat) : skipI p a ≠ p := by unfold skipI; split <;> omega

theorem skipI_inj {p a b : Nat} (h : skipI p a = skipI p b) : a = b := by
  unfold skipI at h; split at h <;> split at h <;> omega

end

section
variable {K : Type} [Lean.Grind.Field K]

/-- Existence of a last non-zero vector in a sequence that starts non-zero and ends zero. -/
theorem cv_last_nonzero (P : Nat → Prop) (h0 : P 0) : ∀ k, ¬ P k → ∃ t, P t ∧ ¬ P (t + 1) := by
  intro k; induction k with
  | zero => intro h; exact absurd h0 h
  | succ k ih =>
    intro hk
    by_cases h : P k
    · exact ⟨k, h, hk⟩
    · exact ih h

/-- A nilpotent matrix has a non-zero kernel vector. -/
theorem cv_kernel_vec (N : Nat) (hN : 0 < N) (M : Mat K) (k : Nat)
    (hk : MEq N N (mpow N M k) zm) :
    ∃ v : Nat → K, (∃ p < N, v p ≠ 0) ∧ ∀ a < N, fsum N (fun b => M a b * v b) = 0 := by
  let w : Nat → Nat → K := fun t a => mpow N M t a 0
  let P : Nat → Prop := fun t => ∃ a < N, w t a ≠ 0
  have h0 : P 0 := ⟨0, hN, by simp [w, mpow, one]; grind⟩
  have hkP : ¬ P k := by
    rintro ⟨a, ha, hne⟩; exact hne (hk a ha 0 hN)
  obtain ⟨t, ht, ht1⟩ := cv_last_nonzero P h0 k hkP
  refine ⟨w t, ht, fun a ha => ?_⟩
  have : w (t + 1) a = 0 := by
    by_cases h : w (t + 1) a = 0
    · exact h
    · exact absurd ⟨a, ha, h⟩ ht1
  exact this

/-- `tr` of a nilpotent matrix over a field is zero. -/
theorem cv_tr_nilpotent : ∀ (n : Nat) (M : Mat K) (k : Nat),
    MEq n n (mpow n M k) zm → tr n M = 0 := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro M k hk
    obtain ⟨v, ⟨p, hp, hvp⟩, hMv⟩ := cv_kernel_vec (n + 1) (by omega) M k hk
    -- the elementary matrices
    let S : Mat K := fun i j => if j = p then v i else (if i = j then 1 else 0)
    let T : Mat K := fun i j =>
      if j = p then (if i = p then 1 / v p else - (v i / v p)) else (if i = j then 1 else 0)
    have hST : MEq (n + 1) (n + 1) (mmul (n + 1) S T) one := by
      intro i hi j hj
      unfold mmul
      by_cases hjp : j = p
      · subst hjp
        by_cases hip : i = j
        · subst hip
          rw [fsum_congr (n + 1) (g := fun l => if l = i then v i * (1 / v i) else 0)
            (fun l _ => by simp only [S, T]; grind)]
          rw [fsum_ite_eq]; simp [one, hi]; grind
        · rw [fsum_congr (n + 1)
            (g := fun l => (if l = j then v i * (1 / v j) else 0) + (if l = i then - (v i / v j) else 0))
(fun l _ => by simp only [S, T]; grind)]
          rw [fsum_add, fsum_ite_eq, fsum_ite_eq]; simp [one, hi, hj, hip]; grind
      · rw [fsum_congr (n + 1) (g := fun l => if l = j then S i j else 0)
          (fun l _ => by simp only [T]; grind)]
        rw [fsum_ite_eq]; simp [S, one, hj, hjp]
    have hTS : MEq (n + 1) (n + 1) (mmul (n + 1) T S) one := by
      intro i hi j hj
      unfold mmul
      by_cases hjp : j = p
      · subst hjp
        by_cases hip : i = j
        · subst hip
          rw [fsum_congr (n + 1) (g := fun l => if l = i then 1 / v i * v i else 0)
            (fun l _ => by simp only [S, T]; grind)]
          rw [fsum_ite_eq]; simp [one, hi]; grind
        · rw [fsum_congr (n + 1)
            (g := fun l => (if l = i then v i else 0) + (if l = j then - (v i / v j) * v j else 0))
(fun l _ => by simp only [S, T]; grind)]
          rw [fsum_add, fsum_ite_eq, fsum_ite_eq]; simp [one, hi, hj, hip]; grind
      · rw [fsum_congr (n + 1) (g := fun l => if l = i then T i j else 0)
          (fun l _ => by simp only [S]; grind)]
        rw [fsum_ite_eq]; simp [T, one, hi, hjp]
    let M' : Mat K := mmul (n + 1) (mmul (n + 1) T M) S
    -- powers
    have hpow : ∀ j, MEq (n + 1) (n + 1) (mpow (n + 1) M' j)
        (mmul (n + 1) (mmul (n + 1) T (mpow (n + 1) M j)) S) := by
      intro j; induction j with
      | zero =>
        simp only [mpow]
        exact MEq.trans (MEq.symm hTS) (mmul_congr (mmul_one _ _ _).symm (MEq.refl _ _ _))
      | succ j ihj =>
        simp only [mpow]
        refine MEq.trans (mmul_congr (MEq.refl _ _ _) ihj) ?_
        -- (T M S)(T M^j S) = T M (S T) M^j S
        have e1 : mmul (n + 1) M' (mmul (n + 1) (mmul (n + 1) T (mpow (n + 1) M j)) S) =
            mmul (n + 1) (mmul (n + 1) T (mmul (n + 1) M
              (mmul (n + 1) (mmul (n + 1) S T) (mpow (n + 1) M j)))) S := by
          simp only [M', mmul_assoc]
        rw [e1]
        refine mmul_congr (mmul_congr (MEq.refl _ _ _) (mmul_congr (MEq.refl _ _ _) ?_))
          (MEq.refl _ _ _)
        exact MEq.trans (mmul_congr hST (MEq.refl _ _ _)) (one_mmul _ _ _)
    have hk' : MEq (n + 1) (n + 1) (mpow (n + 1) M' k) zm := by
      refine MEq.trans (hpow k) ?_
      have := mmul_congr (r := n + 1) (mmul_congr (MEq.refl (n + 1) (n + 1) T) hk)
        (MEq.refl (n + 1) (n + 1) S)
      refine MEq.trans this ?_
      rw [mmul_zm_right, mmul_zm_left]; exact MEq.refl _ _ _
    -- trace
    have htr : tr (n + 1) M' = tr (n + 1) M := by
      simp only [M']
      rw [tr_mmul_comm, ← mmul_assoc]
      exact tr_congr (MEq.trans (mmul_congr hST (MEq.refl _ _ _)) (one_mmul _ _ _))
    -- column p of M' is zero
    have hcol : ∀ a < n + 1, M' a p = 0 := by
      intro a ha
      simp only [M']
      rw [mmul_assoc]
      unfold mmul
      exact fsum_eq_zero _ (fun c hc => by
        have : fsum (n + 1) (fun b => M c b * S b p) = 0 := by
          rw [← hMv c hc]; exact fsum_congr _ (fun b _ => by simp [S])
        rw [this]; grind)
    -- deletion of index `p`
    let M'' : Mat K := fun a b => M' (skipI p a) (skipI p b)
    have hp' : p ≤ n := by omega
    have hdel : ∀ j, ∀ a < n, ∀ b < n,
        mpow n M'' j a b = mpow (n + 1) M' j (skipI p a) (skipI p b) := by
      intro j; induction j with
      | zero =>
        intro a _ b _
        simp only [mpow, one]
        by_cases hab : a = b
        · subst hab; simp
        · have : skipI p a ≠ skipI p b := fun h => hab (skipI_inj h)
          simp [hab, this]
      | succ j ihj =>
        intro a ha b hb
        simp only [mpow]
        unfold mmul
        rw [fsum_skip _ n p hp', hcol _ (skipI_lt hp' ha)]
        have : fsum n (fun l => M'' a l * mpow n M'' j l b) =
            fsum n (fun l => M' (skipI p a) (skipI p l) * mpow (n + 1) M' j (skipI p l) (skipI p b)) :=
          fsum_congr _ (fun l hl => by rw [ihj l hl b hb])
        rw [this]; grind
    have hk'' : MEq n n (mpow n M'' k) zm := by
      intro a ha b hb
      rw [hdel k a ha b hb]
      exact hk' _ (skipI_lt hp' ha) _ (skipI_lt hp' hb)
    have h1 := ih M'' k hk''
    rw [← htr]
    unfold tr
    rw [fsum_skip _ n p hp', hcol p hp]
    unfold tr at h1
    rw [show fsum n (fun a => M' (skipI p a) (skipI p a)) = fsum n (fun i => M'' i i) from rfl, h1]
    grind

end

end N2.HW
