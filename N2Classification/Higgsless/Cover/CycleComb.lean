import N2Classification.Higgsless.Cycles

/-!
# Combinatorics of the flavor-free cycles (`cov_`)

The mixed label-4 loops in `FFCycle` (`MixOK`, `NoTT`, length `≥ 3`) alternate strictly between
`SU(4) = SO(6)` and `USp(4)`, so their length is even (`cov_mix_alt`, `cov_mix_even`).
-/

namespace N2
namespace Higgsless

open Catalogue

theorem cov_mix_alt {w : List Bool} (hm : MixOK w) (ht : NoTT w) {i : Nat} (hi : i < w.length) :
    w.getD ((i + 1) % w.length) true = !w.getD i true := by
  have h1 := hm i hi
  have h2 := ht i hi
  cases ha : w.getD i true <;> cases hb : w.getD ((i + 1) % w.length) true <;> simp_all

theorem cov_mix_par {w : List Bool} (hm : MixOK w) (ht : NoTT w) :
    ∀ i < w.length, w.getD i true = (w.getD 0 true != (i % 2 == 1)) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have := cov_mix_alt hm ht (i := i) (by omega)
    rw [Nat.mod_eq_of_lt hi] at this
    rw [this, ih (by omega)]
    cases w.getD 0 true <;> rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
      have : (i + 1) % 2 = 1 - i % 2 := by omega
    all_goals simp_all

theorem cov_mix_even {w : List Bool} (hm : MixOK w) (ht : NoTT w) (h3 : 1 ≤ w.length) :
    w.length % 2 = 0 := by
  have hl := cov_mix_alt hm ht (i := w.length - 1) (by omega)
  rw [show w.length - 1 + 1 = w.length by omega, Nat.mod_self] at hl
  rw [cov_mix_par hm ht (w.length - 1) (by omega)] at hl
  rcases Nat.mod_two_eq_zero_or_one (w.length - 1) with h | h
  · cases w.getD 0 true <;> simp [h] at hl
  · omega

end Higgsless
end N2
