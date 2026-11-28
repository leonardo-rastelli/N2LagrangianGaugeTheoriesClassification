import N2Classification.Catalogue.Defs

/-!
# Flavor-free contents and the hyper/vector count (Higgsless paper, §2.5)

Necessary conditions for Higgslessness of a Lagrangian `N=2` SCFT ([Higgsless paper,
`new_ver2.tex` §2.5]):

* **no continuous flavor symmetry** (`FlavorFree`): the flavor symmetry of the hypers
  `⊕ᵢ Rᵢ^{nᵢ}` is the commutant of the gauge group in `USp(2 n_h)`. A full hyper in any `R`
  carries a `U(1)` (complex `R`), `USp(2)` (real `R`) or `O(2)` (pseudoreal `R`: two half-hypers);
  `k` half-hypers in the same pseudoreal `R` carry `O(k)`. So: every hyper is a half-hyper (its
  irrep is then pseudoreal, by `Valid`) and no irrep occurs twice. An irrep of the semisimple
  algebra is its list of highest weights, one per factor, so "the same irrep" is equality of the
  `SHyper`s. Conjugation of `SU(N)` fundamentals is not an issue (a half-hyper is
  self-conjugate), and `SO(8)` triality images, `S` and `C` of `SO(2n)` are different irreps.
* **`n_h ≤ n_v`** (`NoMoreHypers`): `n_h` is the quaternionic dimension of the matter
  (`dim R / 2` for a half-hyper, `dim R` for a full hyper), `n_v = dim G`. In integers:
  `nH2 = 2 n_h = ∑ mulH · dim`, and `nH2 ≤ 2 · nV`.
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue

/-- **No continuous flavor symmetry**: every hyper is a half-hyper, no irrep occurs twice.
(`fs` is not needed by the definition; it is kept for uniformity with `Valid`/`Conformal`.) -/
def FlavorFree (_fs : List Factor) (c : List SHyper) : Prop :=
  (∀ h ∈ c, h.half = true) ∧ c.Nodup

instance (fs : List Factor) (c : List SHyper) : Decidable (FlavorFree fs c) := by
  unfold FlavorFree; infer_instance

/-- Dimension of the irrep of a hyper: `∏ₐ dim Rₐ`. -/
def hdim (gs : List SimpleData) (h : SHyper) : Nat :=
  fprod gs.length fun a => (fac gs a).dim (wAt h a)

/-- `2 n_h`: twice the quaternionic dimension of the matter, `∑ mulH · dim`. -/
def nH2 (fs : List Factor) (c : List SHyper) : Nat :=
  lsum (c.map fun h => mulH h * hdim (gaugeOf fs) h)

/-- `n_v = dim G`. -/
def nV (fs : List Factor) : Nat := lsum (fs.map fun f => f.data.dimG)

/-- **`n_h ≤ n_v`**, in integers. -/
def NoMoreHypers (fs : List Factor) (c : List SHyper) : Prop := nH2 fs c ≤ 2 * nV fs

instance (fs : List Factor) (c : List SHyper) : Decidable (NoMoreHypers fs c) := by
  unfold NoMoreHypers; infer_instance

/-! ## Sanity checks (paper, Table `tab:higgsless_summary`) -/

/-- `USp(4)` with `½ 16`: `n_h = 8`, `n_v = 10`. -/
theorem usp4_16_counts : nH2 [.C 2] [⟨[[1, 1]], true⟩] = 16 ∧ nV [.C 2] = 10 := by
  decide +kernel

/-- `SU(3) × SU(2)` with `½ (8, 2)`: `n_h = 8`, `n_v = 11`. -/
theorem su3su2_counts : nH2 [.A 2, .A 1] [⟨[[1, 1], [1]], true⟩] = 16 ∧ nV [.A 2, .A 1] = 11 := by
  decide +kernel

end Higgsless
end N2
