import N2Classification.ClassicalData
import N2Classification.Matter
import N2Classification.Families.SU
import N2Classification.Families.USp
import N2Classification.Families.SOeven

/-!
# Phase 2 targets: the classical families at arbitrary rank

All four statements are proved (proofs in `N2Classification/Families/`; see `BLUEPRINT.md`, §2).
They are stated in this separate, non-default library for historical reasons.

For every rank below the thresholds, the corresponding statement is already proved by a
certificate in `N2Classification/Classical/`.
-/

namespace N2

/-! ## SU(N), N = n+1

The weights `ω`, `suFund`, `suAsym`, `suSym`, `suAdj`, `suIrreps` are defined in
`N2Classification/Families/Defs.lean`. -/

/-- **SU(N), N ≥ 14.**  The conformal contents are exactly
`2N □`, `Λ² + (N+2) □`, `2Λ² + 4□`, `S² + (N-2)□`, `S² + Λ²`, `adj`. -/
theorem classification_SU (n : Nat) (hn : 13 ≤ n) (c : List Hyper)
    (hv : ∀ h ∈ c, (A n).HyperValid h) :
    (A n).Conformal c ↔
      (∀ h ∈ c, h.w ∈ suIrreps n) ∧
      [suFund n, suAsym n, suSym n, suAdj n].map ((A n).mult c) ∈
        [[2 * (n + 1), 0, 0, 0], [n + 3, 1, 0, 0], [4, 2, 0, 0],
         [n - 1, 0, 1, 0], [0, 1, 1, 0], [0, 0, 0, 1]] :=
  classification_SU_of n hn c hv

/-! ## USp(2n) -/

/-- **USp(2n), n ≥ 11.**  Counting half-hypers in the fundamental:
`(4n+4)·½□`, `Λ²₀ + 8·½□`, `adj`. -/
theorem classification_USp (n : Nat) (hn : 11 ≤ n) (c : List Hyper)
    (hv : ∀ h ∈ c, (C n).HyperValid h) :
    (C n).Conformal c ↔
      (∀ h ∈ c, h.w ∈ [ω n 0, ω n 1, single n 0 2]) ∧
      [ω n 0, ω n 1, single n 0 2].map ((C n).mult c) ∈
        [[4 * n + 4, 0, 0], [8, 1, 0], [0, 0, 1]] :=
  classification_USp_of n hn c hv

/-! ## SO(N) -/

/-- **SO(2n+1), n ≥ 11.**  `(N-2) vect` or `adj`. -/
theorem classification_SOodd (n : Nat) (hn : 11 ≤ n) (c : List Hyper)
    (hv : ∀ h ∈ c, (B n).HyperValid h) :
    (B n).Conformal c ↔
      (∀ h ∈ c, h.w ∈ [ω n 0, ω n 1]) ∧
      [ω n 0, ω n 1].map ((B n).mult c) ∈ [[2 * n - 1, 0], [0, 1]] :=
  classification_SOodd_of n hn c hv

/-- **SO(2n), n ≥ 11.**  `(N-2) vect` or `adj`. -/
theorem classification_SOeven (n : Nat) (hn : 11 ≤ n) (c : List Hyper)
    (hv : ∀ h ∈ c, (D n).HyperValid h) :
    (D n).Conformal c ↔
      (∀ h ∈ c, h.w ∈ [ω n 0, ω n 1]) ∧
      [ω n 0, ω n 1].map ((D n).mult c) ∈ [[2 * n - 2, 0], [0, 1]] :=
  classification_SOeven_of n hn c hv

end N2
