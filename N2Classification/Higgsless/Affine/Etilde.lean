import N2Classification.Higgsless.Affine.Bnd
import N2Classification.Higgsless.Affine.Chk_e6t
import N2Classification.Higgsless.Affine.Chk_e7t
import N2Classification.Higgsless.Affine.Chk_e8t

/-!
# Irregular `Ẽ₆, Ẽ₇, Ẽ₈` skeleta: the cover (`aff_`)

**`aff_etilde_out`**: a flavor-free realised skeleton whose effective graph is `Ẽ₆, Ẽ₇` or `Ẽ₈`
and which is irregular (`¬ ade_EtReg`) has `n_h > n_v` on its canonical skeleton (`mecGT`), or
realises a witnessed member (`etIrrSk`), an open member (`etOpenSk`) or the dual frame
`skDual1 3`.

Proof: the irregular vertex `a₀` has label `≤ max (2δ − 1) 5` (`aff_irreg`); the vertex
inequalities `∑ (Y_b + 1) ≤ 2Y_a + 4` (`aff_vertex_lab`) bound every label (`affBnd_*`, `omega`);
the search `affRun affSp_P_a₀` finds the configuration (`aff_run_complete`) and the kernel check
`affChk_P_a₀` covers it (`aff_main`). No enumeration bounded by hand: the label bounds are
proved, for every rank.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

namespace TreeCtx
variable {s : Skeleton} {P : Pattern} (C : TreeCtx s P)
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
include D hfs hff

/-- One search: the bound lemma `hB` and the kernel check `hchk` for the vertex `a₀`. -/
theorem aff_out (hb : budgetOK s = true) (hf : ffB s = true) (hR : Realizes s fs c)
    (sp : AffSpec) (dl : List Nat) (certs : List AffCert)
    (hE : sp.E = P.edges) (hm : sp.m = P.m) (h1 : sp.okB = true) (h2 : sp.ok2 = true)
    (h3 : sp.ok3 = true) (h4 : sp.ok4 = true) (hP : affPatOK P = true)
    (hdl : ∀ a < P.m, dl.getD a 0 = P.δ a) (hreg : ¬ ade_EtReg s P C.vs) {a0 : Nat}
    (ha0 : aff_lab (C.K a0) ≤ max (2 * P.δ a0 - 1) 5)
    (hB : ∀ {Y : Nat → Nat},
      (∀ x < P.m, lsum ((sp.adj.getD x []).map fun e => Y (aff_oth sp e x) + 1) ≤ 2 * Y x + 4) →
      (∀ x < P.m, 2 ≤ Y x) → Y a0 ≤ max (2 * P.δ a0 - 1) 5 → ∀ v < P.m, Y v ≤ sp.bnd.getD v 0)
    (hchk : (affRun sp).all (aff_fin sp dl certs) = true) : AffOut fs c := by
  refine C.aff_main D hfs hff hb hf hR sp dl certs hE hm h1 h2 h3 h4 hP hdl hreg ?_ hchk
  refine hB (Y := fun x => aff_lab (C.K x)) (fun x hx => ?_) (fun x hx => ?_) ha0
  · obtain ⟨hne, hl4⟩ := AffSpec.ok4_of h4 (by rw [hm]; exact hx)
    exact C.aff_vertex_lab D hfs hff hb sp hE hm h1 h2 hx hl4 hne
  · exact (aff_budget_lab (C.aff_valid D hfs hff sp hE hm h1 h2 h4 hx)).2.2

theorem aff_out_e6t (hb : budgetOK s = true) (hf : ffB s = true) (hR : Realizes s fs c)
    (hP : P = e6t) (hreg : ¬ ade_EtReg s P C.vs) : AffOut fs c := by
  subst hP
  obtain ⟨a0, ha0, hlab, -⟩ := C.aff_irreg affSp_e6t_0 D hfs hff (by decide) rfl (by decide)
    (by decide) affDl_e6t (by decide) affPatOK_e6t hreg
  have : a0 = 0 ∨ a0 = 1 ∨ a0 = 2 ∨ a0 = 3 ∨ a0 = 4 ∨ a0 = 5 ∨ a0 = 6 := by
    have : e6t.m = 7 := rfl; omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C.aff_out D hfs hff hb hf hR affSp_e6t_0 affDl_e6t affCt_e6t_0 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e6t (by decide) hreg hlab
      affBnd_e6t_0 affChk_e6t_0
  · exact C.aff_out D hfs hff hb hf hR affSp_e6t_1 affDl_e6t affCt_e6t_1 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e6t (by decide) hreg hlab
      affBnd_e6t_1 affChk_e6t_1
  · exact C.aff_out D hfs hff hb hf hR affSp_e6t_2 affDl_e6t affCt_e6t_2 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e6t (by decide) hreg hlab
      affBnd_e6t_2 affChk_e6t_2
  · exact C.aff_out D hfs hff hb hf hR affSp_e6t_3 affDl_e6t affCt_e6t_3 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e6t (by decide) hreg hlab
      affBnd_e6t_3 affChk_e6t_3
  · exact C.aff_out D hfs hff hb hf hR affSp_e6t_4 affDl_e6t affCt_e6t_4 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e6t (by decide) hreg hlab
      affBnd_e6t_4 affChk_e6t_4
  · exact C.aff_out D hfs hff hb hf hR affSp_e6t_5 affDl_e6t affCt_e6t_5 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e6t (by decide) hreg hlab
      affBnd_e6t_5 affChk_e6t_5
  · exact C.aff_out D hfs hff hb hf hR affSp_e6t_6 affDl_e6t affCt_e6t_6 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e6t (by decide) hreg hlab
      affBnd_e6t_6 affChk_e6t_6

theorem aff_out_e7t (hb : budgetOK s = true) (hf : ffB s = true) (hR : Realizes s fs c)
    (hP : P = e7t) (hreg : ¬ ade_EtReg s P C.vs) : AffOut fs c := by
  subst hP
  obtain ⟨a0, ha0, hlab, -⟩ := C.aff_irreg affSp_e7t_0 D hfs hff (by decide) rfl (by decide)
    (by decide) affDl_e7t (by decide) affPatOK_e7t hreg
  have : a0 = 0 ∨ a0 = 1 ∨ a0 = 2 ∨ a0 = 3 ∨ a0 = 4 ∨ a0 = 5 ∨ a0 = 6 ∨ a0 = 7 := by
    have : e7t.m = 8 := rfl; omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C.aff_out D hfs hff hb hf hR affSp_e7t_0 affDl_e7t affCt_e7t_0 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e7t (by decide) hreg hlab
      affBnd_e7t_0 affChk_e7t_0
  · exact C.aff_out D hfs hff hb hf hR affSp_e7t_1 affDl_e7t affCt_e7t_1 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e7t (by decide) hreg hlab
      affBnd_e7t_1 affChk_e7t_1
  · exact C.aff_out D hfs hff hb hf hR affSp_e7t_2 affDl_e7t affCt_e7t_2 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e7t (by decide) hreg hlab
      affBnd_e7t_2 affChk_e7t_2
  · exact C.aff_out D hfs hff hb hf hR affSp_e7t_3 affDl_e7t affCt_e7t_3 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e7t (by decide) hreg hlab
      affBnd_e7t_3 affChk_e7t_3
  · exact C.aff_out D hfs hff hb hf hR affSp_e7t_4 affDl_e7t affCt_e7t_4 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e7t (by decide) hreg hlab
      affBnd_e7t_4 affChk_e7t_4
  · exact C.aff_out D hfs hff hb hf hR affSp_e7t_5 affDl_e7t affCt_e7t_5 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e7t (by decide) hreg hlab
      affBnd_e7t_5 affChk_e7t_5
  · exact C.aff_out D hfs hff hb hf hR affSp_e7t_6 affDl_e7t affCt_e7t_6 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e7t (by decide) hreg hlab
      affBnd_e7t_6 affChk_e7t_6
  · exact C.aff_out D hfs hff hb hf hR affSp_e7t_7 affDl_e7t affCt_e7t_7 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e7t (by decide) hreg hlab
      affBnd_e7t_7 affChk_e7t_7

theorem aff_out_e8t (hb : budgetOK s = true) (hf : ffB s = true) (hR : Realizes s fs c)
    (hP : P = e8t) (hreg : ¬ ade_EtReg s P C.vs) : AffOut fs c := by
  subst hP
  obtain ⟨a0, ha0, hlab, -⟩ := C.aff_irreg affSp_e8t_0 D hfs hff (by decide) rfl (by decide)
    (by decide) affDl_e8t (by decide) affPatOK_e8t hreg
  have : a0 = 0 ∨ a0 = 1 ∨ a0 = 2 ∨ a0 = 3 ∨ a0 = 4 ∨ a0 = 5 ∨ a0 = 6 ∨ a0 = 7 ∨ a0 = 8 := by
    have : e8t.m = 9 := rfl; omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C.aff_out D hfs hff hb hf hR affSp_e8t_0 affDl_e8t affCt_e8t_0 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e8t (by decide) hreg hlab
      affBnd_e8t_0 affChk_e8t_0
  · exact C.aff_out D hfs hff hb hf hR affSp_e8t_1 affDl_e8t affCt_e8t_1 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e8t (by decide) hreg hlab
      affBnd_e8t_1 affChk_e8t_1
  · exact C.aff_out D hfs hff hb hf hR affSp_e8t_2 affDl_e8t affCt_e8t_2 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e8t (by decide) hreg hlab
      affBnd_e8t_2 affChk_e8t_2
  · exact C.aff_out D hfs hff hb hf hR affSp_e8t_3 affDl_e8t affCt_e8t_3 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e8t (by decide) hreg hlab
      affBnd_e8t_3 affChk_e8t_3
  · exact C.aff_out D hfs hff hb hf hR affSp_e8t_4 affDl_e8t affCt_e8t_4 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e8t (by decide) hreg hlab
      affBnd_e8t_4 affChk_e8t_4
  · exact C.aff_out D hfs hff hb hf hR affSp_e8t_5 affDl_e8t affCt_e8t_5 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e8t (by decide) hreg hlab
      affBnd_e8t_5 affChk_e8t_5
  · exact C.aff_out D hfs hff hb hf hR affSp_e8t_6 affDl_e8t affCt_e8t_6 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e8t (by decide) hreg hlab
      affBnd_e8t_6 affChk_e8t_6
  · exact C.aff_out D hfs hff hb hf hR affSp_e8t_7 affDl_e8t affCt_e8t_7 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e8t (by decide) hreg hlab
      affBnd_e8t_7 affChk_e8t_7
  · exact C.aff_out D hfs hff hb hf hR affSp_e8t_8 affDl_e8t affCt_e8t_8 (by decide) rfl
      (by decide) (by decide) (by decide) (by decide) affPatOK_e8t (by decide) hreg hlab
      affBnd_e8t_8 affChk_e8t_8

/-- **Irregular `Ẽ₆, Ẽ₇, Ẽ₈`.** -/
theorem aff_etilde_out (hb : budgetOK s = true) (hf : ffB s = true) (hR : Realizes s fs c)
    (hP : P = e6t ∨ P = e7t ∨ P = e8t) (hreg : ¬ ade_EtReg s P C.vs) : AffOut fs c := by
  rcases hP with hP | hP | hP
  · exact C.aff_out_e6t D hfs hff hb hf hR hP hreg
  · exact C.aff_out_e7t D hfs hff hb hf hR hP hreg
  · exact C.aff_out_e8t D hfs hff hb hf hR hP hreg

end TreeCtx

end N2.HU
