import N2Classification.Higgsless.Converse.Content4
import N2Classification.Higgsless.Converse.SpanD4
import N2Classification.Higgsless.Cover.So4Pat

/-!
# The converse for a pattern with `SO(4)` nodes that is the whole skeleton (`LPat4.cv_noWitness`)

The analogue of `TrkPat.cv_noWitness` (`Converse/Place.lean`) for `LPat4` (`Cover/So4Pat.lean`): a
pattern without virtual nodes whose nodes are all the nodes of the skeleton and whose edges are all
its edges, with zero residuals and roles `soV N` / `uspF m` (`m ≥ 2`), presents every realisation
as the quiver `Γ` (`QModel4.Whole`).  An `SO(8)` node may act through the vector or a half-spinor
(`cvc_soV_span`); local uniformity `L.P.Uni D` is a hypothesis.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

namespace LPat4
variable {s : Skeleton} {Γ : OSQ} (L : LPat4 s Γ) {fs : List Factor} {c : List SHyper}
  (D : RealData s fs c)

theorem cv_noWitness (hD : D.ResEq) (hfs : ∀ f ∈ fs, f.Adm)
    (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
    (hff : FlavorFree fs c) (hu : L.P.Uni D)
    (hreal : ∀ v < L.P.nV, L.P.virt v = false)
    (hτ : ∀ v < L.nV, ∀ v' < L.nV, L.τ' v = L.τ' v' → v = v')
    (hσ : ∀ k < s.edges.length, ∃ e < Γ.ne, (if e < L.n₀ then L.P.σ e else L.σ4 e) = k)
    (hres : ∀ i < s.nodes.length, (s.nodes.getD i dfltNode).residual = 0 ∧
      0 < budget (kindAt s i))
    (hρ : ∀ v < L.P.nV, (∃ N, L.P.ρ v = .soV N) ∨ ∃ m, 2 ≤ m ∧ L.P.ρ v = .uspF m)
    (K : Nat) (hK : ∀ Q : Config GI, FFlat Γ Q → ∀ (p : List Step) (v : Nat), cvWalk Γ v p →
      K ≤ p.length → MEq (Γ.dim v) (Γ.dim (cvEnd Γ v p)) (cvP Γ Q p) zm)
    (hF : CvClassical4) : ¬ HasHiggsWitness fs c := by
  suffices hW : (L.qmodel D hfs hff hD hu).Whole from
    (L.qmodel D hfs hff hD hu).cv_noWitness hW K hK (hF _ _ _ _ hW)
  have hr : ∀ v, v < L.P.nV → L.P.virt v = false := hreal
  have hsl : ∀ v, (L.qmodel D hfs hff hD hu).slot v = D.φ (L.τ' v) := fun v =>
    L.slotQ_real D hfs hff hD hu (hr v)
  have hτlt : ∀ v < L.nV, L.τ' v < s.nodes.length := fun v hv' => L.τ'_lt hv' (hr v)
  have hτ4 : ∀ v, L.P.nV ≤ v → L.τ' v = L.τ4 v := fun v h => by
    unfold τ'; rw [if_neg (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv'
    rw [hsl]; exact D.φ_lt (hτlt v hv')
  · intro v hv1 v' hv2 h
    rw [hsl, hsl] at h
    exact hτ v hv1 v' hv2 (D.φ_inj (hτlt v hv1) (hτlt v' hv2) h)
  · intro v hv1 v' hv2 h4 h4' h
    obtain ⟨g1, f1⟩ := L.s4Q_true h4
    obtain ⟨g2, f2⟩ := L.s4Q_true h4'
    obtain ⟨n1, k1⟩ := L.n_4 v hv1 g1 f1
    obtain ⟨n2, k2⟩ := L.n_4 v' hv2 g2 f2
    have h' : D.ψ (L.τ4 v) = D.ψ (L.τ4 v') := h
    have := nodeFacs_disj D.perm n1 n2 (psi_mem_nodeFacs (φ := D.φ) k1)
      (h' ▸ psi_mem_nodeFacs (φ := D.φ) k2)
    exact hτ v hv1 v' hv2 (by rw [hτ4 v g1, hτ4 v' g2, this])
  · intro v hv1 v' hv2 h4' h
    obtain ⟨g2, f2⟩ := L.s4Q_true h4'
    obtain ⟨n2, k2⟩ := L.n_4 v' hv2 g2 f2
    rw [hsl] at h
    have h' : D.φ (L.τ' v) = D.ψ (L.τ4 v') := h
    have e1 := nodeFacs_disj D.perm (hτlt v hv1) n2 (self_mem_nodeFacs (s := s) (ψ := D.ψ) _)
      (h' ▸ psi_mem_nodeFacs (φ := D.φ) k2)
    have hvv : v = v' := hτ v hv1 v' hv2 (by rw [e1, hτ4 v' g2])
    subst hvv
    rw [hτ4 v g2] at h'
    exact so4_ne D.perm n2 k2 h'
  · intro n hn
    have hLc := cvc_Lc_nil D hD hfs hv hc hres
    have hmem : c.getD n dH ∈ c := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]; exact List.getElem_mem _
    have hin : c.getD n dH ∈ D.R.flatMap Prod.snd ++ D.Lc := D.hc.mem_iff.mp hmem
    rw [hLc, List.append_nil] at hin
    obtain ⟨p, hp, hin⟩ := List.mem_flatMap.mp hin
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hk' : k < s.edges.length := by rw [← D.R_len]; exact hk
    obtain ⟨e, he, hke⟩ := hσ k hk'
    refine ⟨e, he, ?_⟩
    have hyh : hy c ((L.qmodel D hfs hff hD hu).he e) = c.getD n dH := by
      by_cases h0 : e < L.n₀
      · have he0 : e < (Γ.take L.n₀).ne := by rw [OSQ.take_ne L.n₀_le]; exact h0
        have hvr : L.P.virt ((Γ.take L.n₀).eso e) = false := hr _ (L.P.bnd e he0).1
        rw [if_pos h0] at hke
        subst hke
        have hh := (D.half_edge (L.P.elt e he0 hvr) (L.P.eh e he0 hvr)).1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] at hh
        simp only [Option.getD_some] at hh
        rw [hh] at hin
        have heq : c.getD n dH = D.hyp (L.P.σ e) := by simpa using hin
        show hy c (L.heQ D hfs hff hD hu e) = _
        rw [L.hy_he0 D hfs hff hD hu h0, L.hy_M0 D hfs hff hD hu h0,
          L.P.skPat.hypOf_edge D _ hvr, heq]
        rfl
      · rw [if_neg h0] at hke
        subst hke
        obtain ⟨hk4, hh4, -⟩ := L.e_sk e he (by omega)
        have hh := (D.half_edge hk4 hh4).1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] at hh
        simp only [Option.getD_some] at hh
        rw [hh] at hin
        have heq : c.getD n dH = D.hyp (L.σ4 e) := by simpa using hin
        show hy c (L.heQ D hfs hff hD hu e) = _
        rw [L.hy_he4 D hfs hff hD hu he (by omega), heq]
    have hlt := (L.qmodel D hfs hff hD hu).he_lt e he
    have e1 := cvc_idxOf_getElem hff.2 _ hlt
    have e2 := cvc_idxOf_getElem hff.2 n hn
    have hyh' : c[(L.qmodel D hfs hff hD hu).he e] = c[n] := by
      have := hyh
      unfold hy at this
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn] at this
      simpa using this
    rw [← e1, hyh', e2]
  · intro v hv' h4 X hX hpair
    have hs : D.φ (L.τ' v) < fs.length := D.φ_lt (hτlt v hv')
    have hadm := cov_adm hfs hs
    have hnode : ∀ Mn, irrepOf (fs.getD (D.φ (L.τ' v)) .G2) (L.wQ D v) = some Mn →
        nodeM fs ((L.qmodel D hfs hff hD hu).slot v) ((L.qmodel D hfs hff hD hu).w v) = Mn := by
      intro Mn hM
      unfold nodeM
      rw [hsl, if_pos hs]
      show (irrepOf (fs.getD (D.φ (L.τ' v)) .G2) (L.wQ D v)).getD trivM = Mn
      rw [hM]; rfl
    have hKn : ∀ A, (L.qmodel D hfs hff hD hu).Kn v A =
        if Γ.so v then (nodeM fs ((L.qmodel D hfs hff hD hu).slot v)
          ((L.qmodel D hfs hff hD hu).w v)).gen A
        else mmul (Γ.dim v) Jm ((nodeM fs ((L.qmodel D hfs hff hD hu).slot v)
          ((L.qmodel D hfs hff hD hu).w v)).gen A) := by
      intro A; unfold QModel4.Kn; rw [h4]; rfl
    have hng : ng (fs.getD ((L.qmodel D hfs hff hD hu).slot v) .G2) =
        ng (fs.getD (D.φ (L.τ' v)) .G2) := by rw [hsl]
    by_cases h0 : v < L.P.nV
    · have hvr := hr v h0
      have r := L.P.rep_lt v h0 hvr
      have hend : TrkPat.IsEnd (Γ := Γ.take L.n₀) (L.P.rep v) v := L.P.rep_end h0 hvr
      have hrl := (L.P.at_end D hfs r.1 r.2.1 hend).2
      have sd := L.P.sd v h0 hvr
      have hτv : L.τ' v = L.P.τ v := by unfold τ'; rw [if_pos h0]
      have hwQ : L.wQ D v = wAt (D.hyp (L.P.σ (L.P.rep v))) (D.φ (L.P.τ v)) := by
        unfold wQ; rw [if_pos h0]; rfl
      rw [← hwQ, ← hτv] at hrl
      have hso' : (Γ.take L.n₀).so v = Γ.so v := rfl
      have hdim' : (Γ.take L.n₀).dim v = Γ.dim v := rfl
      rw [hso', hdim'] at sd
      rcases hρ v h0 with ⟨N, hN⟩ | ⟨m, hm, hmρ⟩
      · rw [hN] at hrl sd
        simp only [cov_roleSD, Option.some.injEq, Prod.mk.injEq] at sd
        obtain ⟨hso, hdim⟩ := sd
        obtain ⟨Mn, hM, hsp⟩ := cvc_soV_span hadm hrl
        rw [← hdim]
        refine hsp X (fun i j => ?_) (fun A hA => ?_)
        · have := hX i j; rw [← hso] at this; simpa using this
        · have h1 := hpair A (by rw [hng]; exact hA)
          rw [hKn, ← hso, ← hdim, hnode Mn hM] at h1
          simpa using h1
      · rw [hmρ] at hrl sd
        simp only [cov_roleSD, Option.some.injEq, Prod.mk.injEq] at sd
        obtain ⟨hso, hdim⟩ := sd
        have hsym : ∀ i j, X j i = X i j := fun i j => by
          have := hX i j; rw [← hso] at this; simpa using this
        rw [← hdim]
        rcases cvc_role_uspF hadm hrl hm with ⟨-, hM, hngm⟩ | ⟨rfl, hM, hngm⟩
        · refine cvc_span_sp m X hsym (fun A hA => ?_)
          have h1 := hpair A (by rw [hng, hngm]; exact hA)
          rw [hKn, ← hso, ← hdim, hnode _ hM] at h1
          exact h1
        · refine cvc_span_spin5 X hsym (fun A hA => ?_)
          have h1 := hpair A (by rw [hng, hngm]; exact hA)
          rw [hKn, ← hso, ← hdim, hnode _ hM] at h1
          exact h1
    · have hF : L.isF v = true := by
        cases hF : L.isF v
        · exfalso
          have : L.s4Q v = true := by unfold s4Q; simp [hF]; omega
          have h4' : L.s4Q v = false := h4
          rw [this] at h4'; cases h4'
        · rfl
      have hrl := (L.F_role D hv' (by omega) hF).1
      have hsd := L.n_sd v hv' (by omega)
      rw [hF] at hsd
      obtain ⟨hso, hdim⟩ := hsd
      have hwQ : L.wQ D v = L.wF D v := by unfold wQ; rw [if_neg h0]
      rw [← hτ4 v (by omega), ← hwQ] at hrl
      have hsym : ∀ i j, X j i = X i j := fun i j => by
        have := hX i j; rw [hso] at this; simpa using this
      rw [hdim]
      rcases cvc_role_uspF hadm hrl (Nat.le_refl 2) with ⟨h2, -, -⟩ | ⟨-, hM, hngm⟩
      · exact absurd rfl h2
      · refine cvc_span_spin5 X hsym (fun A hA => ?_)
        have h1 := hpair A (by rw [hng, hngm]; exact hA)
        rw [hKn, hso, hdim, hnode _ hM] at h1
        exact h1

end LPat4

end N2.HU
