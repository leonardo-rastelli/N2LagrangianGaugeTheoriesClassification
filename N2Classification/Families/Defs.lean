import N2Classification.Basic

/-!
# Weights used in the statements of the family classifications

(Moved here from `Targets/Families.lean`, unchanged, so that the proofs in the library can
refer to them.)
-/

namespace N2

/-- `ωᵢ` (0-based) in rank `n`. -/
def ω (n i : Nat) : List Nat := single n i 1

def addW (a b : List Nat) : List Nat := List.zipWith (· + ·) a b

/-! ## SU(N), N = n+1 -/

/-- Canonical representatives (lexicographically smaller of `R`, `R̄`). -/
def suFund (n : Nat) := ω n (n - 1)                 -- □̄  (≅ □ as a hyper)
def suAsym (n : Nat) := ω n (n - 2)                 -- Λ²̄
def suSym  (n : Nat) := single n (n - 1) 2          -- S²̄
def suAdj  (n : Nat) := addW (ω n 0) (ω n (n - 1))  -- adj

def suIrreps (n : Nat) : List (List Nat) :=
  [ω n 0, ω n (n - 1), ω n 1, ω n (n - 2), single n 0 2, single n (n - 1) 2, suAdj n]

end N2
