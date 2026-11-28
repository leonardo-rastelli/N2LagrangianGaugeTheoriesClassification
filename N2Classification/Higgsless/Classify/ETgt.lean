import N2Classification.Higgsless.Classify.Search
import N2Classification.Higgsless.Classify.Large
import N2Classification.Higgsless.Classify.NhLarge
import N2Classification.Higgsless.Affine.Cover
import N2Classification.Higgsless.Cover.FinIrrFam
import N2Classification.Higgsless.Upper.Paper

/-!
# Targets of the finite-shape searches (`cl_`)

`clTgt = fa_spSk ++ [skE7, skE8, pdDual1 2] ++ clDtSk`: the open finite members, the paper's
`E₇`, `E₈`, the `SO(5) ≅ USp(4)` dual frame of shape `E₆`, and six skeleta carrying a placed
`D̃` of the extended graph (`clDt0 … clDt5`: `D̃₄` stars and `D̃₆` chains with a residual `½□`).

`cl_fin`: every configuration found has `n_h > n_v` (`clGT`, with the large-rank leaves) or is
isomorphic (after `B₂ → C₂`) to a target; `cl_cov_sound`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

def clDt0 : Skeleton :=
  ⟨[⟨.fac (.C 5), 0, 1⟩, ⟨.fac (.B 3), 0, 0⟩, ⟨.fac (.D 4), 0, 0⟩, ⟨.fac (.A 1), 0, 0⟩, ⟨.fac (.D 4), 0, 0⟩, ⟨.fac (.A 1), 0, 0⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨0, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩]⟩
def clDt1 : Skeleton :=
  ⟨[⟨.fac (.C 13), 0, 0⟩, ⟨.fac (.B 7), 0, 0⟩, ⟨.fac (.B 9), 0, 0⟩, ⟨.fac (.C 4), 0, 1⟩, ⟨.fac (.D 11), 0, 0⟩, ⟨.fac (.C 7), 0, 1⟩, ⟨.fac (.B 4), 0, 0⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨0, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩]⟩
def clDt2 : Skeleton :=
  ⟨[⟨.fac (.C 11), 0, 0⟩, ⟨.fac (.B 6), 0, 0⟩, ⟨.fac (.D 8), 0, 0⟩, ⟨.fac (.C 3), 0, 0⟩, ⟨.fac (.B 9), 0, 0⟩, ⟨.fac (.C 6), 0, 1⟩, ⟨.fac (.D 4), 0, 0⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨0, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩]⟩
def clDt3 : Skeleton :=
  ⟨[⟨.fac (.C 14), 0, 1⟩, ⟨.fac (.D 8), 0, 0⟩, ⟨.fac (.D 10), 0, 0⟩, ⟨.fac (.C 4), 0, 0⟩, ⟨.fac (.B 11), 0, 0⟩, ⟨.fac (.C 7), 0, 0⟩, ⟨.fac (.B 4), 0, 0⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨0, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩]⟩
def clDt4 : Skeleton :=
  ⟨[⟨.fac (.C 23), 0, 0⟩, ⟨.fac (.B 12), 0, 0⟩, ⟨.fac (.D 16), 0, 0⟩, ⟨.fac (.C 7), 0, 0⟩, ⟨.fac (.B 19), 0, 0⟩, ⟨.fac (.C 14), 0, 1⟩, ⟨.fac (.D 10), 0, 0⟩, ⟨.fac (.C 4), 0, 0⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨0, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .V, .F, true⟩]⟩
def clDt5 : Skeleton :=
  ⟨[⟨.fac (.C 26), 0, 0⟩, ⟨.fac (.D 14), 0, 0⟩, ⟨.fac (.D 18), 0, 0⟩, ⟨.fac (.C 8), 0, 0⟩, ⟨.fac (.D 22), 0, 0⟩, ⟨.fac (.C 16), 0, 1⟩, ⟨.fac (.B 11), 0, 0⟩, ⟨.fac (.C 5), 0, 1⟩],
   [⟨0, 1, .F, .V, true⟩, ⟨0, 2, .F, .V, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨0, 4, .F, .V, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨5, 6, .F, .V, true⟩, ⟨6, 7, .V, .F, true⟩]⟩

/-- The six `D̃`-placed skeleta (`0–2`: the `½□` at `USp(2n)`, `n ≤ 10`; `3–5`: `n ≥ 11`). -/
def clDtSk : List Skeleton := [clDt0, clDt1, clDt2, clDt3, clDt4, clDt5]

def clTgt : List Skeleton := fa_spSk ++ [skE7, skE8, pdDual1 2] ++ clDtSk

def cl_cov (certs : List AffCert) (T : Skeleton) : Bool :=
  clGT T || certs.any (fun c => decide (c.1 < clTgt.length) &&
    aff_skB (aff_b2c2 T) (clTgt.getD c.1 ⟨[], []⟩) c.2.1 c.2.2.1 c.2.2.2)

def cl_fin (sp : AffSpec) (certs : List AffCert) (st : AffSt) : Bool := cl_cov certs (aff_tsk sp st)

/-- The conclusion of a covered configuration. -/
def ClOut (fs : List Factor) (c : List SHyper) : Prop :=
  (∃ T, Realizes T fs c ∧ clGT T = true) ∨ ∃ t ∈ clTgt, Realizes t fs c

theorem cl_cov_sound {certs : List AffCert} {T : Skeleton} {fs : List Factor} {c : List SHyper}
    (h : cl_cov certs T = true) (hR : Realizes T fs c) : ClOut fs c := by
  unfold cl_cov at h
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨cc, -, hlt, hsk⟩
  · exact Or.inl ⟨T, hR, h⟩
  · have hR' := N2.Catalogue.realizes_map (aff_skB_sound hsk) (aff_realizes_b2c2 hR)
    have hmem : clTgt.getD cc.1 ⟨[], []⟩ ∈ clTgt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem _
    exact Or.inr ⟨_, hmem, hR'⟩

namespace TreeCtx
variable {s : Skeleton} {P : Pattern} (C : TreeCtx s P)
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
include D hfs hff

/-- **The search with completion checks finds the configuration, and the kernel check covers
it.** -/
theorem cl_main (hb : budgetOK s = true) (hf : ffB s = true) (hR : Realizes s fs c)
    (sp : AffSpec) (dn : List (List Nat)) (certs : List AffCert)
    (hE : sp.E = P.edges) (hm : sp.m = P.m) (h1 : sp.okB = true) (h2 : sp.ok2 = true)
    (h3 : sp.ok3 = true) (h4 : sp.ok4 = true) (hP : affPatOK P = true) (hdn : clDnOK sp dn = true)
    (hbnd : ∀ v < P.m, aff_lab (C.K v) ≤ sp.bnd.getD v 0)
    (hchk : (clRun sp dn).all (cl_fin sp certs) = true) : ClOut fs c := by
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
  have hmem : affProj sp sp.m C.affXK C.affXR ∈ clRun sp dn := by
    refine cl_run_complete sp dn h1 hdn C.affXK C.affXR (fun k hk => ?_) (fun k hk hk0 => ?_)
      (fun a ha => ?_) hord (fun a ha => ?_) sp.m (Nat.le_refl _)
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
    · have ha' : a < P.m := by rw [← hm]; exact ha
      rw [← C.aff_load_exact sp hE hm h1 h2 hP hends' ha']
      have hbe := ade_budget_eq hb (C.vx_lt ha')
      have hr := ade_resok hf (C.vx_lt ha')
      have hL := cl_res_large hfs hR hff hb (C.vx_lt ha')
      show clResOK (kindAt s (C.vx a)) (budget (kindAt s (C.vx a)) - load s (C.vx a)) = true
      rw [show budget (kindAt s (C.vx a)) - load s (C.vx a) =
        (s.nodes.getD (C.vx a) dfltNode).residual by omega]
      unfold clResOK
      rw [hr, Bool.true_and]
      generalize kindAt s (C.vx a) = K at hL
      rcases K with (n | n | n | n | _ | _ | _ | _ | _) | _ <;> simp only [] <;>
        (try rfl)
      · by_cases hn : n < 11
        · simp [hn]
        · have := hL.2 n (by omega) (Or.inl rfl); simp only [hn, decide_false, Bool.false_or, this]; rfl
      · by_cases hn : n < 11
        · simp [hn]
        · have := hL.1 n (by omega) rfl; simp only [hn, decide_false, Bool.false_or]; exact decide_eq_true this
      · by_cases hn : n < 11
        · simp [hn]
        · have := hL.2 n (by omega) (Or.inr rfl); simp only [hn, decide_false, Bool.false_or, this]; rfl
  have hfin := List.all_eq_true.mp hchk _ hmem
  obtain ⟨σ, τ, fl, hmap⟩ := C.aff_skmap sp D hfs hff hb hE hm h1 h2 h3 hP
  have hRT := N2.Catalogue.realizes_map hmap hR
  exact cl_cov_sound hfin hRT

end TreeCtx

end N2.HU
