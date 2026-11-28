import Targets.HiggslessAffine

/-!
# Branch `ub-dpath` (`dpa_`): `adeH_mixEtilde` reduced to regular shapes and listed members

`adeH_mixEtilde` (`Ẽ₆, Ẽ₇, Ẽ₈` with a triality-mixed `SO(8)`, `¬ D4Uniform`):

* irregular skeleta (`¬ ade_EtReg`): `aff_etilde_out` (`hl-affine`) does not use uniformity, so
  they have `n_h > n_v` (contradiction with `NoMoreHypers`), or are the dual frame (on the list),
  or realise a listed member; a listed member **without an `SO(8)` node** forces `D4Uniform`
  (`dpa_noD4_uniform`), so only the listed members with an `SO(8)` node remain
  (`adeH_mixEtIrr`, a finite list: `dpa_etD4`);
* regular skeleta (`ade_EtReg`): the hypothesis `adeH_mixEtReg` (the `Ẽ` placement `et_witness`
  needs `D4Uniform`; a mixed version needs transports of its `SO(8)` edge blocks, as in
  `Mixed/`).

`dpa_adeH_mixEtilde : adeH_mixEtReg → adeH_mixEtIrr → adeH_mixEtilde`.
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue HU Quiver

/-- A realised skeleton without an `SO(8)` node is `D4Uniform`. -/
theorem dpa_noD4_uniform {t : Skeleton} {fs : List Factor} {c : List SHyper}
    (hR : Realizes t fs c) (hno : ∀ i < t.nodes.length, kindAt t i ≠ .fac (.D 4)) :
    D4Uniform fs c := by
  obtain ⟨φ, ψ, hp, hk, -⟩ := hR
  intro a ha hD
  exfalso
  have hm : a ∈ facList t φ ψ := hp.symm.subset (List.mem_range.mpr ha)
  unfold facList at hm
  obtain ⟨i, hi, hai⟩ := List.mem_flatMap.mp hm
  have hi' := List.mem_range.mp hi
  have hK := hk i hi' a hai
  rw [hD] at hK
  unfold KindOK at hK
  generalize hki : kindAt t i = k at hK
  cases k with
  | so4 => cases hK
  | fac g =>
    obtain ⟨-, h | ⟨-, h⟩⟩ := hK
    · subst h; exact hno i hi' hki
    · cases h

/-- Has an `SO(8)` node. -/
def dpa_hasD4 (t : Skeleton) : Bool :=
  (List.range t.nodes.length).any fun i => kindAt t i == .fac (.D 4)

theorem dpa_hasD4_of {t : Skeleton} (h : dpa_hasD4 t = false) :
    ∀ i < t.nodes.length, kindAt t i ≠ .fac (.D 4) := by
  intro i hi hk
  unfold dpa_hasD4 at h
  have := List.any_eq_false.mp h i (List.mem_range.mpr hi)
  rw [hk] at this; simp at this

/-- The listed irregular `Ẽ` members with an `SO(8)` node. -/
def dpa_etD4 : List Skeleton := (etIrrSk ++ etOpenSk).filter dpa_hasD4

/-- **Hypothesis: mixed regular `Ẽ`.** -/
def adeH_mixEtReg : Prop :=
  HLCover (fun fs c => ¬ D4Uniform fs c ∧ ∃ s P vs, (P = e6t ∨ P = e7t ∨ P = e8t) ∧
    budgetOK s = true ∧ ffB s = true ∧ IsoTo s.nodes.length (effAdj s) P vs ∧
    Realizes s fs c ∧ ade_EtReg s P vs)

/-- **Hypothesis: mixed realisations of the listed irregular members with an `SO(8)` node.** -/
def adeH_mixEtIrr : Prop :=
  HLCover (fun fs c => ¬ D4Uniform fs c ∧ ∃ t ∈ dpa_etD4, Realizes t fs c)

/-- **`adeH_mixEtilde` from the regular and the listed mixed members.** -/
theorem dpa_adeH_mixEtilde (hReg : adeH_mixEtReg) (hIrr : adeH_mixEtIrr) : adeH_mixEtilde := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨⟨s, hb, hf, ⟨P, hP, ⟨vs, hiso⟩⟩, hR⟩, hU⟩
  by_cases hreg : ade_EtReg s P vs
  · exact hReg fs c hfs hconn hpos hv hc hff hn ⟨hU, s, P, vs, hP, hb, hf, hiso, hR, hreg⟩
  obtain ⟨D⟩ := realData_of hR
  have hT : IsTreeADE P := by
    rcases hP with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hrng : ∀ e ∈ P.edges, e.1 < P.m ∧ e.2 < P.m := by
    rcases hP with rfl | rfl | rfl <;> exact tri_rng _ _ _ _
  obtain ⟨C, hC⟩ := treeCtx_of hiso hf (tree_simple hT).1 (tree_simple hT).2 hrng
  subst hC
  have listed : ∀ t ∈ etIrrSk ++ etOpenSk, Realizes t fs c →
      InPaperList fs c ∨ HasHiggsWitness fs c := by
    intro t ht hRt
    cases h4 : dpa_hasD4 t
    · exact absurd (dpa_noD4_uniform hRt (dpa_hasD4_of h4)) hU
    · exact hIrr fs c hfs hconn hpos hv hc hff hn ⟨hU, t, List.mem_filter.mpr ⟨ht, h4⟩, hRt⟩
  rcases C.aff_etilde_out D hfs hff hb hf hR hP hreg with ⟨T, hT', hgt⟩ | ⟨t, ht, hRt⟩ |
    ⟨t, ht, hRt⟩ | hdual
  · exact absurd hn (mec_not_nmh_of hgt hfs hff hT')
  · exact listed t (List.mem_append_left _ ht) hRt
  · exact listed t (List.mem_append_right _ ht) hRt
  · exact Or.inl (isDualFrameV_paper (Or.inl ⟨3, by omega, Nat.le_refl _, hdual⟩))

end Higgsless
end N2
