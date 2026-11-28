import N2Classification.Higgsless.Upper.So4.Data

/-!
# Three-slot multi-indices (`so4_`)

`k3 b c s α β j`: slot `b ↦ α`, `c ↦ β`, `s ↦ j`, zero elsewhere; `i4 b c s p j` the flattened
form `p = 2α + β`.  `tsum_three`, `gprod_three`: multi-index sums and products with at most three
non-trivial slots (the three-slot versions of `tsum_two`, `gprod_two`); `fsum22`: `∑_{α,β<2}`
as `∑_{p<4}`.
-/

namespace N2.HU
open N2.HW Semisimple

/-- The three-slot multi-index. -/
def k3 (b c s α β j : Nat) : Nat → Nat := upd (upd (upd zidx b α) c β) s j
/-- Flattened: `p = 2α + β`. -/
def i4 (b c s p j : Nat) : Nat → Nat := k3 b c s (p / 2) (p % 2) j

section
variable {b c s : Nat}

theorem k3_b (hbc : b ≠ c) (hbs : b ≠ s) (α β j : Nat) : k3 b c s α β j b = α := by
  simp [k3, upd, hbc, hbs]
theorem k3_c (hcs : c ≠ s) (α β j : Nat) : k3 b c s α β j c = β := by
  simp [k3, upd, hcs]
theorem k3_s (α β j : Nat) : k3 b c s α β j s = j := by simp [k3, upd]
theorem k3_other {x : Nat} (h1 : x ≠ b) (h2 : x ≠ c) (h3 : x ≠ s) (α β j : Nat) :
    k3 b c s α β j x = 0 := by simp [k3, upd, h1, h2, h3, zidx]

theorem k3_upd_b (hbc : b ≠ c) (hbs : b ≠ s) (α β j γ : Nat) :
    upd (k3 b c s α β j) b γ = k3 b c s γ β j := by
  funext x; unfold k3 upd
  by_cases h1 : x = b
  · subst h1; simp [hbc, hbs]
  · simp [h1]
theorem k3_upd_c (hbc : b ≠ c) (hcs : c ≠ s) (α β j γ : Nat) :
    upd (k3 b c s α β j) c γ = k3 b c s α γ j := by
  funext x; unfold k3 upd
  by_cases h1 : x = c
  · subst h1; simp [hcs]
  · simp [h1]
theorem k3_upd_s (α β j γ : Nat) : upd (k3 b c s α β j) s γ = k3 b c s α β γ := by
  funext x; unfold k3 upd
  by_cases h1 : x = s
  · simp [h1]
  · simp [h1]
theorem k3_upd_other {x : Nat} (h1 : x ≠ b) (h2 : x ≠ c) (h3 : x ≠ s) (α β j : Nat) :
    upd (k3 b c s α β j) x 0 = k3 b c s α β j := by
  funext y; unfold upd
  by_cases hy : y = x
  · subst hy; rw [if_pos rfl, k3_other h1 h2 h3]
  · rw [if_neg hy]

end

section
variable {S : Type} [Lean.Grind.CommRing S]

/-- **A multi-index sum with at most three non-trivial slots.** -/
theorem tsum_three (d : Nat → Nat) {b c s : Nat} (hbc : b ≠ c) (hbs : b ≠ s) (hcs : c ≠ s) :
    ∀ (k : Nat) (f : (Nat → Nat) → S), (∀ x < k, x ≠ b → x ≠ c → x ≠ s → d x = 1) →
      tsum k d f = fsum (bd d b k) fun α => fsum (bd d c k) fun β => fsum (bd d s k) fun j =>
        f (k3 b c s α β j) := by
  intro k
  induction k with
  | zero =>
    intro f _
    simp only [tsum, bd, Nat.not_lt_zero, if_false, fsum_one, k3, upd_zidx_zero]
  | succ k ih =>
    intro f hd
    rw [tsum]
    have ih' := fun i => ih (fun κ => f (upd κ k i)) (fun x hx h1 h2 h3 => hd x (by omega) h1 h2 h3)
    simp only [ih']
    by_cases hkb : k = b
    · subst hkb
      rw [(bd_self d k).1, (bd_self d k).2, bd_succ d (Ne.symm hbc), bd_succ d (Ne.symm hbs)]
      refine fsum_congr _ fun i _ => ?_
      rw [fsum_one]
      exact fsum_congr _ fun β _ => fsum_congr _ fun j _ => by rw [k3_upd_b hbc hbs]
    · by_cases hkc : k = c
      · subst hkc
        rw [(bd_self d k).1, (bd_self d k).2, bd_succ d hbc, bd_succ d (Ne.symm hcs), fsum_comm]
        refine fsum_congr _ fun α _ => fsum_congr _ fun i _ => ?_
        rw [fsum_one]
        exact fsum_congr _ fun j _ => by rw [k3_upd_c hbc hcs]
      · by_cases hks : k = s
        · subst hks
          rw [(bd_self d k).1, (bd_self d k).2, bd_succ d hbs, bd_succ d hcs, fsum_comm]
          refine fsum_congr _ fun α _ => ?_
          rw [fsum_comm]
          refine fsum_congr _ fun β _ => fsum_congr _ fun j _ => ?_
          rw [fsum_one, k3_upd_s]
        · have hdk : d k = 1 := hd k (by omega) hkb hkc hks
          rw [hdk, fsum_one, bd_succ d (Ne.symm hkb), bd_succ d (Ne.symm hkc),
            bd_succ d (Ne.symm hks)]
          exact fsum_congr _ fun α _ => fsum_congr _ fun β _ => fsum_congr _ fun j _ => by
            rw [k3_upd_other hkb hkc hks]

theorem gprod_three (g : Nat → S) {b c s : Nat} (hbc : b ≠ c) (hbs : b ≠ s) (hcs : c ≠ s) :
    ∀ k, (∀ x < k, x ≠ b → x ≠ c → x ≠ s → g x = 1) →
      gprod k g = (if b < k then g b else 1) * (if c < k then g c else 1) *
        (if s < k then g s else 1) := by
  intro k
  induction k with
  | zero => intro _; simp [gprod]; grind
  | succ k ih =>
    intro hg
    rw [gprod, ih (fun x hx h1 h2 h3 => hg x (by omega) h1 h2 h3)]
    by_cases hkb : k = b
    · subst hkb
      have e1 : (c < k + 1) ↔ c < k := by omega
      have e2 : (s < k + 1) ↔ s < k := by omega
      simp only [e1, e2, Nat.lt_irrefl, if_false, Nat.lt_succ_self, if_true]; grind
    · by_cases hkc : k = c
      · subst hkc
        have e1 : (b < k + 1) ↔ b < k := by omega
        have e2 : (s < k + 1) ↔ s < k := by omega
        simp only [e1, e2, Nat.lt_irrefl, if_false, Nat.lt_succ_self, if_true]; grind
      · by_cases hks : k = s
        · subst hks
          have e1 : (b < k + 1) ↔ b < k := by omega
          have e2 : (c < k + 1) ↔ c < k := by omega
          simp only [e1, e2, Nat.lt_irrefl, if_false, Nat.lt_succ_self, if_true]; grind
        · rw [hg k (by omega) hkb hkc hks]
          have e1 : (b < k + 1) ↔ b < k := by omega
          have e2 : (c < k + 1) ↔ c < k := by omega
          have e3 : (s < k + 1) ↔ s < k := by omega
          simp only [e1, e2, e3]; grind

/-- `∑_{α<2} ∑_{β<2} g α β = ∑_{p<4} g (p/2) (p%2)`. -/
theorem fsum22 (g : Nat → Nat → S) :
    (fsum 2 fun α => fsum 2 fun β => g α β) = fsum 4 fun p => g (p / 2) (p % 2) := by
  simp only [fsum_succ, fsum_zero]
  show (0 + (0 + g 0 0 + g 0 1) + (0 + g 1 0 + g 1 1)) = 0 + g 0 0 + g 0 1 + g 1 0 + g 1 1
  grind

theorem fsum4 (g : Nat → S) : fsum 4 g = g 0 + g 1 + g 2 + g 3 := by
  simp only [fsum_succ, fsum_zero]; grind

theorem fsum2 (g : Nat → S) : fsum 2 g = g 0 + g 1 := by
  simp only [fsum_succ, fsum_zero]; grind

end

theorem p_cases {p : Nat} (hp : p < 4) : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega

end N2.HU
