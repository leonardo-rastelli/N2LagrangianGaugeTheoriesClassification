import N2Classification.Higgsless.Affine.Specs

/-!
# Splitting a search by the kind of its first vertex (`aff_`)

`affRunFrom sp k n st`: the states reached from `st` by the steps `k, …, k + n − 1`.
`aff_all_split`: `affRun sp` is checked by checking `affRunFrom sp 1 (m − 1)` from every first
state (used for the largest search, to keep each kernel check small).
-/

namespace N2.HU
open Catalogue

def affRunFrom (sp : AffSpec) (k : Nat) : Nat → AffSt → List AffSt
  | 0, st => [st]
  | n + 1, st => (affRunFrom sp k n st).flatMap (affStep sp (k + n))

theorem aff_runN_split (sp : AffSpec) (k : Nat) :
    ∀ n, affRunN sp (k + n) = (affRunN sp k).flatMap (affRunFrom sp k n)
  | 0 => by simp [affRunFrom]
  | n + 1 => by
    rw [show k + (n + 1) = (k + n) + 1 by omega, affRunN, aff_runN_split sp k n, List.flatMap_assoc]
    rfl

theorem aff_all_split (sp : AffSpec) (f : AffSt → Bool) {n : Nat} (hm : sp.m = 1 + n)
    (H : ∀ K ∈ aff_kinds (sp.bnd.getD (sp.ord.getD 0 0) 0),
      (affRunFrom sp 1 n (AffSt.empty.setK (sp.ord.getD 0 0) K)).all f = true) :
    (affRun sp).all f = true := by
  unfold affRun
  rw [hm, aff_runN_split sp 1 n]
  simp only [affRunN, List.flatMap_cons, List.flatMap_nil, List.append_nil, affStep, if_true,
    List.flatMap_map, List.all_flatMap, List.all_eq_true]
  intro K hK
  exact List.all_eq_true.mp (H K hK)

theorem aff_runFrom_add (sp : AffSpec) (k a : Nat) (st : AffSt) :
    ∀ b, affRunFrom sp k (a + b) st = (affRunFrom sp k a st).flatMap (affRunFrom sp (k + a) b)
  | 0 => by simp [affRunFrom]
  | b + 1 => by
    rw [show a + (b + 1) = (a + b) + 1 by omega, affRunFrom, aff_runFrom_add sp k a st b,
      List.flatMap_assoc]
    simp only [affRunFrom, Nat.add_assoc]

/-- Split one more level: check from every child of `st`. -/
theorem aff_all_split2 (sp : AffSpec) (f : AffSt → Bool) (k n : Nat) (st : AffSt) (N : Nat)
    (hN : (affStep sp k st).length = N)
    (H : ∀ j < N, (affRunFrom sp (k + 1) n ((affStep sp k st).getD j AffSt.empty)).all f = true) :
    (affRunFrom sp k (1 + n) st).all f = true := by
  rw [aff_runFrom_add sp k 1 st n]
  simp only [affRunFrom, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_zero,
    List.all_flatMap, List.all_eq_true]
  intro st1 hst1
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hst1
  have := H j (hN ▸ hj)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at this
  exact List.all_eq_true.mp this

end N2.HU
