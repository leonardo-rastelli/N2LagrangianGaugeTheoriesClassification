import N2Classification.Catalogue.Complete
import N2Classification.Catalogue.TrunkFinal

/-!
# Census C7: reduction of `C7Stmt` to two realisation bridges

`plateau_trunk_family` (`Catalogue/TrunkFinal.lean`) proves the structure of a non-Dynkin
plateau component of the effective graph. What remains for `C7Stmt` is purely about building
realisations (`Realizes`) of skeleta from contents:

* `ADEBridge`: a generic content with a plateau whose effective component is a finite or affine
  ADE diagram is in `InADE` or `InCycle` (contrapositive: `¬ InADE`, not a cycle ⇒ the
  component is not ADE);
* `TrunkBridge`: a generic content with the structure of `plateau_trunk_family` (label `6`,
  `SO(8) – USp(6)` trunk, an exotic end) is in `InTrunk` (needs the classification of the other
  end, `Search/Ends.lean: end_complete`, through a bridge from contents to the search model
  `Br`, and the construction of the realisation of `trunk ea eb L`).

`c7_of` : `ADEBridge → TrunkBridge → C7Stmt`.
-/

namespace N2
namespace Catalogue

open Semisimple Semisimple.Trunk Quiver.CleanTrunk

/-- The structure proved by `plateau_trunk_family` at the plateau vertex `x₁`. -/
def TrunkStructure (fs : List Factor) (c : List SHyper) (x₁ : Nat) : Prop :=
  Yc fs c x₁ = 6 ∧ (∀ x, Quiver.Reach (effW fs c) x₁ x → Yc fs c x ≤ 6) ∧
    (∀ i j, Quiver.Reach (effW fs c) x₁ i → effW fs c i j ≤ 1) ∧
    (∀ x, Quiver.Reach (effW fs c) x₁ x → VTypeC fs.length (effW fs c) (Yc fs c) 6 x) ∧
    (∀ x, x < fs.length → DescV fs.length (effW fs c) (Yc fs c) x →
      Quiver.SOUSpTrunk.Forky fs.length (effW fs c) x) ∧
    (∀ x, Quiver.Reach (effW fs c) x₁ x → Yc fs c x = 6 → Good (fs.getD x .G2)) ∧
    (∀ z w, Quiver.Reach (effW fs c) x₁ z → w < fs.length → 0 < effW fs c z w →
      Yc fs c z = 6 → Yc fs c w = 6 → ∃ h ∈ c, (Gon2 (gaugeOf fs) h z w ∨
        Gon2 (gaugeOf fs) h w z) ∧ h.half = true) ∧
    ∃ v u, Quiver.Reach (effW fs c) x₁ v ∧ EndV fs.length (effW fs c) (Yc fs c) 6 v ∧
      TrunkV fs.length (effW fs c) (Yc fs c) 6 u ∧ 0 < effW fs c v u ∧ ExoticEnd fs c v u

/-- `i` is a plateau vertex of the effective graph (the data of `HasPlateau` at `i`). -/
def PlateauAt (fs : List Factor) (c : List SHyper) (i : Nat) : Prop :=
  ∃ j < fs.length, ∃ k < fs.length, j ≠ k ∧ 0 < effW fs c i j ∧ 0 < effW fs c i k ∧
    Yc fs c j = Yc fs c i ∧ Yc fs c k = Yc fs c i

/-- Realisation bridge for ADE-shaped plateau components.

(The first version of this statement had no plateau hypothesis `PlateauAt fs c x₁`; it was false:
the second `SU(2)` leg `q` of a 3-gon `½(2,2,4)` is an isolated vertex of `effW`, whose component
is the finite diagram `A₁`, so it applied to every generic content with a 3-gon, e.g. a trunk
`trunk ea eb L` whose exotic end `ea` has the `SO(4)` tail, which is neither `InADE` nor
`InCycle` for large `L`.) -/
def ADEBridge : Prop :=
  ∀ fs c, Generic fs c → ∀ x₁ < fs.length, PlateauAt fs c x₁ → CompADE (effW fs c) x₁ →
    InADE fs c ∨ InCycle fs c

/-- Realisation bridge for plateau components of type `Ã` (the cycles, CENSUS §3.3; open). The
tree types are `c7b_ade_tree` (`Catalogue/C7ADE.lean`), so `ADEBridge` follows
(`ade_bridge_of`). -/
def CycleBridge : Prop :=
  ∀ fs c, Generic fs c → ∀ x₁ < fs.length, PlateauAt fs c x₁ → ∀ m (vs : List Nat), 0 < m →
    vs.length = m → vs.Nodup → (∀ v, v ∈ vs ↔ Quiver.Reach (effW fs c) x₁ v) →
    (∀ i j, i < m → j < m →
      effW fs c (vs.getD i 0) (vs.getD j 0) = (Quiver.cycle m).adj i j) → InCycle fs c

/-- Realisation bridge for trunks (open). -/
def TrunkBridge : Prop :=
  ∀ fs c, Generic fs c → ∀ x₁ < fs.length, TrunkStructure fs c x₁ → InTrunk fs c

/-- **`C7Stmt` from the two realisation bridges.** -/
theorem c7_of (hA : ADEBridge) (hT : TrunkBridge) : C7Stmt := by
  intro fs c G hnA hP
  obtain ⟨i, hi, j, hj, k, hk, hjk, hAj, hAk, ej, ek⟩ := hP
  by_cases hC : CompADE (effW fs c) i
  · rcases hA fs c G i hi ⟨j, hj, k, hk, hjk, hAj, hAk, ej, ek⟩ hC with h | h
    · exact absurd h hnA
    · exact Or.inl h
  · exact Or.inr (hT fs c G i hi (plateau_trunk_family G.adm G.valid G.conf hj hi hk hjk hAj hAk
      ej ek hC))

end Catalogue
end N2
