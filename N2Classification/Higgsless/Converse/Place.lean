import N2Classification.Higgsless.Converse.Span5
import N2Classification.Higgsless.Cover.TrunkLeaf
import N2Classification.Semisimple.FinalRare
import N2Classification.Higgsless.TreeADE

/-!
# The converse for a pattern that is the whole skeleton (`cvc_`)

`TrkPat.cv_noWitness`: a pattern `P : TrkPat s Γ` that covers the skeleton `s` (injective on the
nodes, onto the edges), with roles `soV N` / `uspF m` (`m ≥ 2`), no `SO(8)` node and zero
residuals, presents every realisation `(fs, c)` of `s` as the quiver `Γ`
(`QModel.cv_noWitness`, `Converse/Content.lean`):
* no local hyper (`cvc_Lc_nil`: a local hyper would contribute to a zero residual), so every
  hyper of `c` is an edge;
* the node models are `vecM N`, `spM m` or the `USp(4)` spinor model (`cvc_role_soV`,
  `cvc_role_uspF`), whose spanning sets detect the moment matrices (`Converse/Span.lean`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- The model of an `SO(N)`-vector role away from `SO(8)`. -/
theorem cvc_role_soV {f : Factor} (hf : f.Adm) {w : List Nat} {N : Nat}
    (h : Role.soV N ∈ roles f w) (h4 : f ≠ .D 4) :
    irrepOf f w = some (vecM N) ∧ ng f = N * N := by
  cases f with
  | A n =>
    simp only [roles, List.mem_append] at h
    rcases h with (((h | h) | h) | h) | h <;> split at h <;> simp at h <;> subst h
    · obtain ⟨rfl, rfl⟩ := ‹n = 1 ∧ w = [2]›; exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := ‹n = 3 ∧ w = [0, 1, 0]›; exact ⟨rfl, rfl⟩
  | B n =>
    simp only [roles, List.mem_append] at h
    rcases h with ((h | h) | h) | h <;> split at h <;> simp at h <;> subst h
    subst ‹w = ω n 0›
    have hn : 1 ≤ n := by simp [Factor.Adm] at hf; omega
    refine ⟨?_, rfl⟩
    unfold irrepOf; rw [cov_omega_ne_zero n hn]; simp
  | C n =>
    simp only [roles, List.mem_append] at h
    rcases h with h | h <;> split at h <;> simp at h <;> subst h
    obtain ⟨rfl, rfl⟩ := ‹n = 2 ∧ w = [0, 1]›; exact ⟨rfl, rfl⟩
  | D n =>
    simp only [roles, List.mem_append] at h
    rcases h with h | h <;> split at h <;> simp at h <;> subst h
    · subst ‹w = ω n 0›
      have hn : 1 ≤ n := by simp [Factor.Adm] at hf; omega
      refine ⟨?_, rfl⟩
      unfold irrepOf; rw [cov_omega_ne_zero n hn]; simp
    · obtain ⟨rfl, -⟩ := ‹n = 4 ∧ (w = [0, 0, 1, 0] ∨ w = [0, 0, 0, 1])›
      exact absurd rfl h4
  | G2 => simp only [roles] at h; split at h <;> simp at h
  | _ => simp [roles] at h

/-- The model of a `USp(2m)`-fundamental role, `m ≥ 2`. -/
theorem cvc_role_uspF {f : Factor} (hf : f.Adm) {w : List Nat} {m : Nat}
    (h : Role.uspF m ∈ roles f w) (hm : 2 ≤ m) :
    (m ≠ 2 ∧ irrepOf f w = some (spM m) ∧ ng f = 2 * m * (2 * m)) ∨
    (m = 2 ∧ irrepOf f w = some (spinM 5 4 gam5 1 Jm true) ∧ ng f = 25) := by
  cases f with
  | A n =>
    simp only [roles, List.mem_append] at h
    rcases h with (((h | h) | h) | h) | h <;> split at h <;> simp at h <;> subst h
    omega
  | B n =>
    simp only [roles, List.mem_append] at h
    rcases h with ((h | h) | h) | h <;> split at h <;> simp at h <;> subst h
    obtain ⟨rfl, rfl⟩ := ‹n = 2 ∧ w = [0, 1]›
    exact Or.inr ⟨rfl, rfl, rfl⟩
  | C n =>
    simp only [roles, List.mem_append] at h
    rcases h with h | h <;> split at h <;> simp at h
    have hnm : n = m := by omega
    subst hnm
    subst ‹w = ω n 0›
    by_cases h2 : n = 2
    · subst h2; exact Or.inr ⟨rfl, rfl, rfl⟩
    · refine Or.inl ⟨h2, ?_, by simp [ng, h2]⟩
      unfold irrepOf; rw [cov_omega_ne_zero n (by omega)]; simp [h2]
  | D n =>
    simp only [roles, List.mem_append] at h
    rcases h with h | h <;> split at h <;> simp at h
  | G2 => simp only [roles] at h; split at h <;> simp at h
  | _ => simp [roles] at h

/-- **Zero residuals: no local hyper.** -/
theorem cvc_Lc_nil {s : Skeleton} {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
    (hD : D.ResEq) (hfs : ∀ f ∈ fs, f.Adm) (hv : ∀ h ∈ c, Valid (gaugeOf fs) h)
    (hc : Conformal (gaugeOf fs) c)
    (hres : ∀ i < s.nodes.length, (s.nodes.getD i dfltNode).residual = 0 ∧
      0 < budget (kindAt s i)) : D.Lc = [] := by
  cases hL : D.Lc with
  | nil => rfl
  | cons h t =>
    exfalso
    have hm : h ∈ D.Lc := by rw [hL]; simp
    obtain ⟨-, a, ha, hnt, -⟩ := D.loc h hm
    have ha' : a < fs.length := by rw [len_gaugeOf] at ha; exact ha
    have hfl : a ∈ facList s D.φ D.ψ := D.perm.mem_iff.mpr (List.mem_range.mpr ha')
    obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp hfl
    have hi' := List.mem_range.mp hi
    have h0 := hD i hi' a hmem
    rw [(hres i hi').1, Nat.zero_mul] at h0
    have hl : lsum (D.Lc.map (contribAt (gaugeOf fs) a)) = 0 := by
      rcases Nat.mul_eq_zero.mp h0 with h' | h'
      · have := (hres i hi').2; omega
      · exact h'
    have hp := contrib_pos hfs hv hc (D.mem_c_of_Lc hm) ha' hnt
    have hle := le_lsum_map (f := contribAt (gaugeOf fs) a) hm
    omega

theorem cvc_idxOf_getElem {l : List SHyper} (h : l.Nodup) (n : Nat) (hn : n < l.length) :
    l.idxOf l[n] = n := by
  have hm : l[n] ∈ l := List.getElem_mem _
  have hlt := idxOf_lt hm
  have hg := getD_idxOf dH l l[n] hm
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hg
  simp only [Option.getD_some] at hg
  refine Decidable.byContradiction (fun hne => ?_)
  unfold List.Nodup at h
  rw [List.pairwise_iff_getElem] at h
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact h _ _ hlt hn h1 hg
  · exact h _ _ hn hlt h1 hg.symm

namespace TrkPat
variable {s : Skeleton} {Γ : OSQ} {fs : List Factor} {c : List SHyper} (P : TrkPat s Γ)
  (D : RealData s fs c)

/-- **A pattern that is the whole skeleton: no Higgs witness**, assuming `CvFFT`
(`QModel.cv_noWitness`). -/
theorem cv_noWitness (hD : D.ResEq) (hfs : ∀ f ∈ fs, f.Adm)
    (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
    (hff : FlavorFree fs c) (hu : P.Uni D)
    (hτ : ∀ v < P.nV, ∀ v' < P.nV, P.τ v = P.τ v' → v = v')
    (hσ : ∀ k < s.edges.length, ∃ e < Γ.ne, P.σ e = k)
    (hres : ∀ i < s.nodes.length, (s.nodes.getD i dfltNode).residual = 0 ∧
      0 < budget (kindAt s i))
    (hρ : ∀ v < P.nV, kindAt s (P.τ v) ≠ .fac (.D 4) ∧
      ((∃ N, P.ρ v = .soV N) ∨ ∃ m, 2 ≤ m ∧ P.ρ v = .uspF m))
    (L : Nat) (hL : ∀ Q : Config GI, FFlat Γ Q → ∀ (p : List Step) (v : Nat), cvWalk Γ v p →
      L ≤ p.length → MEq (Γ.dim v) (Γ.dim (cvEnd Γ v p)) (cvP Γ Q p) zm)
    (hF : CvClassical) : ¬ HasHiggsWitness fs c := by
  suffices hW : (P.cpat D hfs hff hu).toQModel.Whole from
    (P.cpat D hfs hff hu).toQModel.cv_noWitness hW L hL (hF _ _ _ _ hW)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv'
    show D.φ (P.τ v) < fs.length
    exact D.φ_lt (P.nlt v hv')
  · intro v hv1 v' hv2 h
    have h' : D.φ (P.τ v) = D.φ (P.τ v') := h
    exact hτ v hv1 v' hv2 (D.φ_inj (P.nlt v hv1) (P.nlt v' hv2) h')
  · intro n hn
    have hLc := cvc_Lc_nil D hD hfs hv hc hres
    have hmem : c.getD n dH ∈ c := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]; exact List.getElem_mem _
    have hin : c.getD n dH ∈ D.R.flatMap Prod.snd ++ D.Lc := D.hc.mem_iff.mp hmem
    rw [hLc, List.append_nil] at hin
    obtain ⟨p, hp, hin⟩ := List.mem_flatMap.mp hin
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hk' : k < s.edges.length := by rw [← D.R_len]; exact hk
    obtain ⟨e, he, rfl⟩ := hσ k hk'
    have hh := (D.half_edge (P.elt e he) (P.eh e he)).1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] at hh
    simp only [Option.getD_some] at hh
    rw [hh] at hin
    have heq : c.getD n dH = D.hyp (P.σ e) := by simpa using hin
    refine ⟨e, he, ?_⟩
    show c.idxOf ((P.cpat D hfs hff hu).hyp e) = n
    have hhyp : (P.cpat D hfs hff hu).hyp e = D.hyp (P.σ e) :=
      SkPat.hypOf_edge D P.skPat (P.leaves D) rfl
    rw [hhyp, ← heq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
    exact cvc_idxOf_getElem hff.2 n hn
  · intro v hv' X hX hpair
    have r := P.rep_lt v hv'
    have hend : IsEnd (Γ := Γ) (P.rep v) v := by
      rcases r.2 with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    have hrl := (P.at_end D hfs r.1 hend).2
    have hs : D.φ (P.τ v) < fs.length := D.φ_lt (P.nlt v hv')
    have hadm := cov_adm hfs hs
    have sd := P.sd v hv'
    have h4 : fs.getD (D.φ (P.τ v)) .G2 ≠ .D 4 := by
      intro h4
      have hk := D.kind (P.τ v) (P.nlt v hv') (D.φ (P.τ v)) (self_mem_nodeFacs _)
      rw [h4] at hk
      apply (hρ v hv').1
      cases hkv : kindAt s (P.τ v) with
      | so4 => rw [hkv] at hk; exact absurd hk (by simp [KindOK])
      | fac g =>
        rw [hkv] at hk
        obtain ⟨_, h1 | ⟨_, h2⟩⟩ := hk
        · rw [h1]
        · cases h2
    rcases (hρ v hv').2 with ⟨N, hN⟩ | ⟨m, hm, hmρ⟩
    · rw [hN] at hrl sd
      simp only [cov_roleSD, Option.some.injEq, Prod.mk.injEq] at sd
      obtain ⟨hso, hdim⟩ := sd
      obtain ⟨hM, hng⟩ := cvc_role_soV hadm hrl h4
      have hM' : irrepOf (fs.getD ((P.cpat D hfs hff hu).slot v) .G2)
          ((P.cpat D hfs hff hu).wt v) = some (vecM N) := hM
      rw [← hdim]
      refine cvc_span_vec N X (fun i j => ?_) (fun A hA => ?_)
      · have := hX i j; rw [← hso] at this; simpa using this
      · have hng' : ng (fs.getD ((P.cpat D hfs hff hu).toQModel.slot v) .G2) = N * N := hng
        have h1 := hpair A (by rw [hng']; exact hA)
        unfold QModel.Kn at h1
        rw [← hso, ← hdim] at h1
        simp only [if_true] at h1
        rw [show nodeM fs ((P.cpat D hfs hff hu).toQModel.slot v)
          ((P.cpat D hfs hff hu).toQModel.w v) = vecM N from
            (P.cpat D hfs hff hu).nodeM_eq hv' hs hM'] at h1
        exact h1
    · rw [hmρ] at hrl sd
      simp only [cov_roleSD, Option.some.injEq, Prod.mk.injEq] at sd
      obtain ⟨hso, hdim⟩ := sd
      have hsym : ∀ i j, X j i = X i j := fun i j => by
        have := hX i j; rw [← hso] at this; simpa using this
      rw [← hdim]
      rcases cvc_role_uspF hadm hrl hm with ⟨-, hM, hng⟩ | ⟨rfl, hM, hng⟩
      · have hM' : irrepOf (fs.getD ((P.cpat D hfs hff hu).slot v) .G2)
            ((P.cpat D hfs hff hu).wt v) = some (spM m) := hM
        refine cvc_span_sp m X hsym (fun A hA => ?_)
        have hng' : ng (fs.getD ((P.cpat D hfs hff hu).toQModel.slot v) .G2) = 2 * m * (2 * m) := hng
        have h1 := hpair A (by rw [hng']; exact hA)
        unfold QModel.Kn at h1
        rw [← hso, ← hdim] at h1
        simp only [Bool.false_eq_true, if_false] at h1
        rw [show nodeM fs ((P.cpat D hfs hff hu).toQModel.slot v)
          ((P.cpat D hfs hff hu).toQModel.w v) = spM m from
            (P.cpat D hfs hff hu).nodeM_eq hv' hs hM'] at h1
        exact h1
      · have hM' : irrepOf (fs.getD ((P.cpat D hfs hff hu).slot v) .G2)
            ((P.cpat D hfs hff hu).wt v) = some (spinM 5 4 gam5 1 Jm true) := hM
        refine cvc_span_spin5 X hsym (fun A hA => ?_)
        have hng' : ng (fs.getD ((P.cpat D hfs hff hu).toQModel.slot v) .G2) = 25 := hng
        have h1 := hpair A (by rw [hng']; exact hA)
        unfold QModel.Kn at h1
        rw [← hso, ← hdim] at h1
        simp only [Bool.false_eq_true, if_false] at h1
        rw [show nodeM fs ((P.cpat D hfs hff hu).toQModel.slot v)
          ((P.cpat D hfs hff hu).toQModel.w v) = spinM 5 4 gam5 1 Jm true from
            (P.cpat D hfs hff hu).nodeM_eq hv' hs hM'] at h1
        exact h1

end TrkPat

end N2.HU
