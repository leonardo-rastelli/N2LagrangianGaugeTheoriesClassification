import N2Classification.Catalogue.Search.Bound.MidMat

/-!
# Splitting a root check

For the heavy root checks (`18, D₁₀` and `30, D₁₆`), the summary part (`bnd_chkA`: every non-ADE
root summary is `⟨M, false, 0, 0⟩`) and the materialised trees (`bnd_mat`, one `goodB` check per
tree) are checked separately.
-/

namespace N2.Catalogue.Search

open Semisimple

def bnd_chkA (M : Nat) (k : Kind) : Bool :=
  closedAt bnd_dom (rootSt k M) &&
    (stepP bnd_T (rootSt k M)).all fun σ => σ.ok || σ == ⟨M, false, 0, 0⟩

def bnd_mat (M : Nat) (k : Kind) : List RT := matP bnd_T (2 * M + 3) (rootSt k M) ⟨M, false, 0, 0⟩

theorem bnd_split {M : Nat} {k : Kind} (hA : bnd_chkA M k = true)
    (hB : ∀ i < (bnd_mat M k).length, goodB ((bnd_mat M k).getD i default) = true) :
    bnd_rootChkK M k = true := by
  unfold bnd_chkA at hA
  unfold bnd_rootChkK
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hA ⊢
  refine ⟨hA.1, fun σ hσ => ?_⟩
  rcases hA.2 σ hσ with h | h
  · exact .inl h
  · right; subst h
    intro t ht
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp ht
    have := hB i hi
    unfold bnd_mat at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
    simpa [e] using this

end N2.Catalogue.Search
