import N2Classification.Higgsless.Classify.EBnd
import N2Classification.Higgsless.Cover.FinReg
import N2Classification.Higgsless.Classify.EChk_e6
import N2Classification.Higgsless.Classify.EChk_e7
import N2Classification.Higgsless.Classify.EChk_e8

/-!
# Finite `E₆, E₇, E₈` shapes: the cover (`cl_`)

**`cl_eshape_out`**: a flavor-free realised skeleton whose effective graph is `E₆, E₇` or `E₈`
has `n_h > n_v` on its canonical skeleton (`clGT`), or realises a target of `clTgt`.

Proof: the vertex inequalities `∑ (Y_b + 1) ≤ 2 Y_a + 4` (`aff_vertex_lab`) and, at labels
`≥ 22`, `2 Y_a ≤ ∑ (Y_b + [Y_b ≤ 21]) + 2 deg − 3` (`cl_vertex_up`, from the large-rank local
matter `cl_res_large`) bound every label (`clBnd_*`); the search with completion checks
`clRun` finds the configuration (`cl_run_complete`) and the kernel checks `clChk_*` cover it
(`cl_main`).  No hypothesis on the rank.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

namespace TreeCtx
variable {s : Skeleton} {P : Pattern} (C : TreeCtx s P)
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
include C D hfs hff

/-- One search: the bound lemma and the kernel check. -/
theorem cl_out (hb : budgetOK s = true) (hf : ffB s = true) (hR : Realizes s fs c)
    (sp : AffSpec) (dn : List (List Nat)) (certs : List AffCert)
    (hE : sp.E = P.edges) (hm : sp.m = P.m) (h1 : sp.okB = true) (h2 : sp.ok2 = true)
    (h3 : sp.ok3 = true) (h4 : sp.ok4 = true) (hP : affPatOK P = true) (hdn : clDnOK sp dn = true)
    (hB : ∀ {Y : Nat → Nat},
      (∀ x < P.m, lsum ((sp.adj.getD x []).map fun e => Y (aff_oth sp e x) + 1) ≤ 2 * Y x + 4) →
      (∀ x < P.m, 22 ≤ Y x → 2 * Y x ≤ lsum ((sp.adj.getD x []).map fun e =>
        Y (aff_oth sp e x) + (if Y (aff_oth sp e x) ≤ 21 then 1 else 0)) +
        (2 * (sp.adj.getD x []).length - 3)) →
      (∀ x < P.m, 2 ≤ Y x) → ∀ v < P.m, Y v ≤ sp.bnd.getD v 0)
    (hchk : (clRun sp dn).all (cl_fin sp certs) = true) : ClOut fs c := by
  refine C.cl_main D hfs hff hb hf hR sp dn certs hE hm h1 h2 h3 h4 hP hdn ?_ hchk
  refine hB (Y := fun x => aff_lab (C.K x)) (fun x hx => ?_) (fun x hx hY => ?_) (fun x hx => ?_)
  · obtain ⟨hne, hl4⟩ := AffSpec.ok4_of h4 (by rw [hm]; exact hx)
    exact C.aff_vertex_lab D hfs hff hb sp hE hm h1 h2 hx hl4 hne
  · obtain ⟨hne, -⟩ := AffSpec.ok4_of h4 (by rw [hm]; exact hx)
    exact C.cl_vertex_up D hfs hff hb hR sp hE hm h1 h2 hP hx hne hY
  · exact (aff_budget_lab (C.aff_valid D hfs hff sp hE hm h1 h2 h4 hx)).2.2

end TreeCtx

/-- **The finite `E` shapes.** -/
theorem cl_eshape_out {s : Skeleton} {P : Pattern} {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true)
    (hf : ffB s = true) (hS : EffShape s P) (hR : Realizes s fs c)
    (hP : P = tri 1 2 2 ∨ P = tri 1 2 3 ∨ P = tri 1 2 4) : ClOut fs c := by
  obtain ⟨vs, hiso⟩ := hS
  obtain ⟨D⟩ := realData_of hR
  have hF : IsFiniteADE P := by
    rcases hP with h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hsimp := tree_simple (P := P) (Or.inl hF)
  obtain ⟨C, -⟩ := treeCtx_of hiso hf hsimp.1 hsimp.2 (fin_rng hF)
  rcases hP with rfl | rfl | rfl
  · exact C.cl_out D hfs hff hb hf hR clSp_e6 clDn_e6 clCt_e6 (by decide) rfl (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) clBnd_e6 clChk_e6
  · exact C.cl_out D hfs hff hb hf hR clSp_e7 clDn_e7 clCt_e7 (by decide) rfl (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) clBnd_e7 clChk_e7
  · exact C.cl_out D hfs hff hb hf hR clSp_e8 clDn_e8 clCt_e8 (by decide) rfl (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) clBnd_e8 clChk_e8

end N2.HU
