import N2Classification.Higgsless.Affine.Cover

/-!
# The search applied to a realised irregular tree skeleton (`aff_`)

`TreeCtx.aff_main`: let `C : TreeCtx s P` be an irregular (`¬ ade_EtReg`) flavor-free realised
skeleton, `sp` a specification of `P` whose bounds dominate the labels, and suppose the kernel
check `(affRun sp).all (aff_fin sp dl certs) = true`. Then the canonical skeleton of `s` has
`n_h > n_v` (`mecGT`), or `s` realises a witnessed member, an open member, or the dual frame.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- Every vertex has between one and four edges. -/
def AffSpec.ok4 (sp : AffSpec) : Bool :=
  (List.range sp.m).all fun a => !(sp.adj.getD a []).isEmpty && decide ((sp.adj.getD a []).length ≤ 4)

theorem AffSpec.ok4_of {sp : AffSpec} (h : sp.ok4 = true) {a : Nat} (ha : a < sp.m) :
    sp.adj.getD a [] ≠ [] ∧ (sp.adj.getD a []).length ≤ 4 := by
  unfold AffSpec.ok4 at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, decide_eq_true_eq] at h
  exact h a ha

/-- The conclusion of the search. -/
def AffOut (fs : List Factor) (c : List SHyper) : Prop :=
  (∃ T, Realizes T fs c ∧ mecGT T = true) ∨ (∃ t ∈ etIrrSk, Realizes t fs c) ∨
    (∃ t ∈ etOpenSk, Realizes t fs c) ∨ Realizes (skDual1 3) fs c

namespace TreeCtx
variable {s : Skeleton} {P : Pattern} (C : TreeCtx s P)
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
include D hfs hff

theorem aff_valid (sp : AffSpec) (hE : sp.E = P.edges) (hm : sp.m = P.m) (h1 : sp.okB = true)
    (h2 : sp.ok2 = true) (h4 : sp.ok4 = true) {a : Nat} (ha : a < P.m) : AffValid (C.K a) := by
  obtain ⟨hne, -⟩ := AffSpec.ok4_of h4 (by rw [hm]; exact ha)
  obtain ⟨e, he⟩ : ∃ e, e ∈ sp.adj.getD a [] := by
    cases h : sp.adj.getD a [] with
    | nil => exact absurd h hne
    | cons x _ => exact ⟨x, by simp⟩
  obtain ⟨hel, hEn⟩ := C.aff_adj_ends sp hE hm h1 h2 ha he
  exact (C.aff_edge_lab D hfs hff hel hEn).1

/-- **The search finds the true configuration, and the kernel check covers it.** -/
theorem aff_main (hb : budgetOK s = true) (hf : ffB s = true) (hR : Realizes s fs c)
    (sp : AffSpec) (dl : List Nat) (certs : List AffCert)
    (hE : sp.E = P.edges) (hm : sp.m = P.m) (h1 : sp.okB = true) (h2 : sp.ok2 = true)
    (h3 : sp.ok3 = true) (h4 : sp.ok4 = true) (hP : affPatOK P = true)
    (hdl : ∀ a < P.m, dl.getD a 0 = P.δ a) (hreg : ¬ ade_EtReg s P C.vs)
    (hbnd : ∀ v < P.m, aff_lab (C.K v) ≤ sp.bnd.getD v 0)
    (hchk : (affRun sp).all (aff_fin sp dl certs) = true) : AffOut fs c := by
  have hends' : ∀ k < s.edges.length,
      (s.edges.getD k dE).a < s.nodes.length ∧ (s.edges.getD k dE).b < s.nodes.length := by
    intro k hk; apply D.ends
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem _
  obtain ⟨l1, -, -, hnew, hpar, -, -⟩ := sp.ok_of h1
  obtain ⟨-, -, -, hord, hall⟩ := AffSpec.ok2_of h2
  have hee : ∀ e, sp.eE e = pE P e := fun e => by unfold AffSpec.eE pE; rw [hE]
  have hlen : sp.E.length = P.edges.length := by rw [hE]
  have hordm : ∀ k < sp.m, sp.ord.getD k 0 < P.m := fun k hk => by
    rw [← hm]; apply hord
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  -- the search finds the true configuration
  have hmem : affProj sp sp.m C.affXK C.affXR ∈ affRun sp := by
    refine aff_run_complete sp h1 C.affXK C.affXR (fun k hk => ?_) (fun k hk hk0 => ?_)
      (fun a ha => ?_) hord sp.m (Nat.le_refl _)
    · have hv := hordm k hk
      exact aff_kinds_of (hbnd _ hv) (C.aff_valid D hfs hff sp hE hm h1 h2 h4 hv)
    · obtain ⟨hp, -, hends, -⟩ := hpar k hk hk0
      have hv := hordm k hk
      have hpm : sp.par.getD k 0 < P.m := by
        rw [← hm]; exact hord _ (List.mem_of_mem_take hp)
      have hvp : sp.ord.getD k 0 ≠ sp.par.getD k 0 := fun h => hnew k hk (h ▸ hp)
      rw [hee] at hends
      dsimp only
      generalize sp.pe.getD k 0 = e at hends ⊢
      generalize sp.ord.getD k 0 = v at hends hv hvp ⊢
      generalize sp.par.getD k 0 = p at hends hpm hvp ⊢
      have he : e < P.edges.length := Classical.byContradiction fun hc => by
        have : pE P e = (0, 0) := by
          unfold pE; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rcases hends with h | h <;> rw [this] at h <;> simp at h <;> omega
      have hok := C.aff_eok_pat D hfs hff he
      rw [hee]
      rcases hends with h | h
      · rw [h] at hok ⊢
        simp only [if_true]
        have hEv : C.Ends e v p := Or.inr ⟨by rw [h], by rw [h]⟩
        have hEp : C.Ends e p v := Or.inl ⟨by rw [h], by rw [h]⟩
        refine ⟨?_, ?_, ?_⟩
        · unfold affXR; rw [h]; exact (C.aff_edge_lab D hfs hff he hEv).2.1
        · unfold affXR; rw [h]; exact (C.aff_edge_lab D hfs hff he hEp).2.1
        · unfold affXR affXK; rw [h]; exact hok
      · rw [h] at hok ⊢
        simp only [if_neg (Ne.symm hvp)]
        have hEv : C.Ends e v p := Or.inl ⟨by rw [h], by rw [h]⟩
        have hEp : C.Ends e p v := Or.inr ⟨by rw [h], by rw [h]⟩
        refine ⟨?_, ?_, ?_⟩
        · unfold affXR; rw [h]; exact (C.aff_edge_lab D hfs hff he hEv).2.1
        · unfold affXR; rw [h]; exact (C.aff_edge_lab D hfs hff he hEp).2.1
        · unfold affXR affXK; rw [h]; exact hok
    · have ha' : a < P.m := by rw [← hm]; exact ha
      rw [← C.aff_load_exact sp hE hm h1 h2 hP hends' ha']
      exact C.load_le_budget hb ha'
  have hfin := List.all_eq_true.mp hchk _ hmem
  -- irregular and flavor-free
  obtain ⟨-, -, -, hirr⟩ := C.aff_irreg sp D hfs hff hE hm h1 h2 dl hdl hP hreg
  have hres : aff_resAll sp (affProj sp sp.m C.affXK C.affXR) = true := by
    unfold aff_resAll
    refine List.all_eq_true.mpr fun a ha => ?_
    have ha : a < sp.m := List.mem_range.mp ha
    have ha' : a < P.m := by rw [← hm]; exact ha
    rw [C.aff_K_X sp h1 h2 hm ha', aff_pl_full h1 h2 h3 _ _ ha,
      ← C.aff_load_exact sp hE hm h1 h2 hP hends' ha']
    have := ade_budget_eq hb (C.vx_lt ha')
    have hr := ade_resok hf (C.vx_lt ha')
    unfold K
    rw [show budget (kindAt s (C.vx a)) - load s (C.vx a) =
      (s.nodes.getD (C.vx a) dfltNode).residual by omega]
    exact hr
  unfold aff_fin at hfin
  rw [hirr, hres] at hfin
  simp only [Bool.not_true, Bool.false_or] at hfin
  obtain ⟨σ, τ, fl, hmap⟩ := C.aff_skmap sp D hfs hff hb hE hm h1 h2 h3 hP
  have hRT := N2.Catalogue.realizes_map hmap hR
  rcases aff_cov_sound hfin hRT with h | h | h | h
  · exact Or.inl ⟨_, hRT, h⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

end TreeCtx

end N2.HU
