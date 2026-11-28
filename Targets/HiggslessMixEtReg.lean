import Targets.HiggslessMixEt
import N2Classification.Higgsless.Cover.EtMixT
import Targets.HiggslessEtOpen

/-!
# Branch `ub-mixe` (`mxe_`): the regular mixed `Ẽ` hypothesis

`mxe_adeH_mixEtReg : adeH_mixEtReg` (no hypotheses).  A regular `Ẽ₆, Ẽ₇, Ẽ₈` skeleton whose
`SO(8)` factors use any `8`s on their edges has a Higgs witness:

* `SO(8)` nodes only sit at pattern vertices with `δ ≤ 2` or at the `δ = 3` leaf of `Ẽ₈`
  (`mxe_excl6/7/8`, `Cover/EtMix.lean`, from the budgets);
* the `2δ` certificates `wE6o/u, wE7o/u, wE8o/u` have, at those vertices, edge moments that are
  zero or minimal nilpotent; the latter are transported exactly to `8₊, 8₋` (`Cover/EtMixT.lean`),
  every `SO(8)` edge is split onto a private copy (`AdeSub.mxe_witness`, `Mixed/EtSplit.lean`),
  and the certificates' invariant walks avoid the split nodes or only bounce there
  (`mxe_et_witness`, `Cover/EtMixW.lean`).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue HU Quiver

/-- **Regular `Ẽ` skeleta: a Higgs witness for every realisation** (no `D4Uniform`). -/
theorem mxe_etilde_witness {s : Skeleton} {P : Pattern} {fs : List Factor} {c : List SHyper}
    (hP : P = e6t ∨ P = e7t ∨ P = e8t)
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true)
    (hf : ffB s = true) {vs : List Nat}
    (hiso : IsoTo s.nodes.length (effAdj s) P vs) (hR : Realizes s fs c)
    (hreg : ade_EtReg s P vs) : HasHiggsWitness fs c := by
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
  rcases hP with rfl | rfl | rfl
  · exact mxe_et_witness C D hfs hff e6Par (by unfold PatOrd pE; decide) rfl (by decide)
      (by unfold pE; decide) mxeAl6 (fun a ha hK => mxe_excl6 D hfs hff hb C hreg ha hK)
      (fun b => by cases b; exact mxeD6u; exact mxeD6o) hreg
  · exact mxe_et_witness C D hfs hff e7Par (by unfold PatOrd pE; decide) rfl (by decide)
      (by unfold pE; decide) mxeAl7 (fun a ha hK => mxe_excl7 D hfs hff hb C hreg ha hK)
      (fun b => by cases b; exact mxeD7u; exact mxeD7o) hreg
  · exact mxe_et_witness C D hfs hff e8Par (by unfold PatOrd pE; decide) rfl (by decide)
      (by unfold pE; decide) mxeAl8 (fun a ha hK => mxe_excl8 D hfs hff hb C hreg ha hK)
      (fun b => by cases b; exact mxeD8u; exact mxeD8o) hreg

/-- **`adeH_mixEtReg` holds.** -/
theorem mxe_adeH_mixEtReg : adeH_mixEtReg := by
  intro fs c hfs _ _ _ _ hff _ ⟨_, s, P, vs, hP, hb, hf, hiso, hR, hreg⟩
  exact Or.inr (mxe_etilde_witness hP hfs hff hb hf hiso hR hreg)

/-- **`adeH_mixEtilde` from the listed members alone.** -/
theorem mxe_adeH_mixEtilde (hIrr : adeH_mixEtIrr) : adeH_mixEtilde :=
  dpa_adeH_mixEtilde mxe_adeH_mixEtReg hIrr

/-! ## The listed members -/

/-- The listed `Ẽ` members with an `SO(8)` node that can have `n_h ≤ n_v`. -/
def mxeIrrLE : List Skeleton := mecLE dpa_etD4

theorem mxe_irrLE_eq : mxeIrrLE =
    [etM14Sk, etM16Sk, etM17Sk, etM19Sk, so4M12Sk, eoM15Sk, eoM18Sk, eoM21Sk] := by
  decide +kernel

/-- **Hypothesis: mixed realisations of the eight `n_h ≤ n_v` members with an `SO(8)` node.** -/
def adeH_mixEtIrrLE : Prop :=
  HLCover (fun fs c => ¬ D4Uniform fs c ∧ ∃ t ∈ mxeIrrLE, Realizes t fs c)

/-- **`adeH_mixEtIrr` from its eight `n_h ≤ n_v` members** (the other four have `n_h > n_v`). -/
theorem mxe_adeH_mixEtIrr (h : adeH_mixEtIrrLE) : adeH_mixEtIrr := mec_cover_LE h

/-- **`adeH_mixEtilde` from the eight members.** -/
theorem mxe_adeH_mixEtilde' (h : adeH_mixEtIrrLE) : adeH_mixEtilde :=
  mxe_adeH_mixEtilde (mxe_adeH_mixEtIrr h)

end Higgsless
end N2
