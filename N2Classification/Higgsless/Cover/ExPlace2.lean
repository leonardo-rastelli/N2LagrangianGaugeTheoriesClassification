import N2Classification.Higgsless.Cover.ExPlace
import N2Classification.Higgsless.Upper.Local2

/-!
# Placing a certificate with two local half-hypers (`ex_`)

`ex_place_loc2`: the analogue of `ex_place_loc` (`Cover/ExPlace.lean`) for a `LocWitness2`: two
special pattern nodes `v₁ ≠ v₂`, each with a node-local half-hyper `hᵢ ∈ Lc` at its factor whose
F-term matches `Λᵢ`.  The node data are read off the roles for the actual factor of the node
(`hroleᵢ`), so that a `USp(4)` node realised as `C₂` or as `B₂` is covered.

`ex_local_pr`: a node-local half-hyper is pseudoreal at its factor.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- A local half-hyper of a flavor-free content is pseudoreal at its factor. -/
theorem ex_local_pr {s : Skeleton} {fs : List Factor} {c : List SHyper} (hff : FlavorFree fs c)
    (D : RealData s fs c) {h : SHyper} (hm : h ∈ D.Lc) {a : Nat}
    (hl : LocalAt (gaugeOf fs) h a) :
    (fs.getD a .G2).data.pseudoreal (wAt h a) = true := by
  have ha : a < fs.length := by have := hl.1; rwa [len_gaugeOf] at this
  obtain ⟨hv, _⟩ := D.loc h hm
  have hh : h.half = true := hff.1 h (D.mem_c_of_Lc hm)
  have hfac : fac (gaugeOf fs) a = (fs.getD a .G2).data := fac_gaugeOf fs ha
  obtain ⟨_, hodd⟩ := hv.2.2.2 hh
  unfold numPseudo at hodd
  rw [ssum_single (j := a) (by rw [len_gaugeOf]; exact ha) (fun b hb hba => by
    have := hl.2.2 b hb hba
    unfold TrivAt at this; rw [this, pseudoreal_zeroW]; rfl), hfac] at hodd
  revert hodd; cases (fs.getD a .G2).data.pseudoreal (wAt h a) <;> simp

/-- **A certificate with two local half-hypers on a pattern-shaped skeleton.** -/
theorem ex_place_loc2 {s : Skeleton} {Γ : OSQ} {n : Nat} {K : Nat → Kind} {R : Nat → Rep}
    {τ σ : Nat → Nat} {ρ : Nat → Role} {rep : Nat → Nat}
    (S : FbShape s Γ n K R τ σ) (F : FbFacts Γ n K R ρ rep)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (D : RealData s fs c) {v1 v2 : Nat} {Λ1 Λ2 : Mat GI} (W : LocWitness2 Γ v1 Λ1 v2 Λ2)
    (hv1 : v1 < n) (hv2 : v2 < n)
    {h1 h2 : SHyper} (hm1 : h1 ∈ D.Lc) (hm2 : h2 ∈ D.Lc) (hne : h2 ≠ h1)
    (hl1 : LocalAt (gaugeOf fs) h1 (D.φ (τ v1))) (hl2 : LocalAt (gaugeOf fs) h2 (D.φ (τ v2)))
    {Mn1 Mn2 Ml1 Ml2 : IrrepModel} {N1 N2 : Nat}
    (hrole1 : ∀ f w, ρ v1 ∈ roles f w → f = fs.getD (D.φ (τ v1)) .G2 →
      irrepOf f w = some Mn1 ∧ ng f = N1 ∧ irrepOf f (wAt h1 (D.φ (τ v1))) = some Ml1)
    (hrole2 : ∀ f w, ρ v2 ∈ roles f w → f = fs.getD (D.φ (τ v2)) .G2 →
      irrepOf f w = some Mn2 ∧ ng f = N2 ∧ irrepOf f (wAt h2 (D.φ (τ v2))) = some Ml2)
    (hasym1 : Ml1.asym = true) (hasym2 : Ml2.asym = true)
    (y1 y2 : Nat → GI)
    (hmatch1 : ∀ A < N1, fro (Γ.dim v1)
      (if Γ.so v1 then Mn1.gen A else mmul (Γ.dim v1) Jm (Mn1.gen A)) Λ1 = locVal Ml1 y1 A)
    (hmatch2 : ∀ A < N2, fro (Γ.dim v2)
      (if Γ.so v2 then Mn2.gen A else mmul (Γ.dim v2) Jm (Mn2.gen A)) Λ2 = locVal Ml2 y2 A) :
    HasHiggsWitness fs c := by
  let P := S.trk F
  have hu := S.uni F D
  let Pc := P.cpat D hfs hff hu
  let Mq := Pc.toQModel
  -- node data of a special node
  have node : ∀ vs < n, ∀ (Mn Ml : IrrepModel) (N : Nat) (h : SHyper),
      (∀ f w, ρ vs ∈ roles f w → f = fs.getD (D.φ (τ vs)) .G2 →
        irrepOf f w = some Mn ∧ ng f = N ∧ irrepOf f (wAt h (D.φ (τ vs))) = some Ml) →
      D.φ (τ vs) < fs.length ∧ ng (fs.getD (D.φ (τ vs)) .G2) = N ∧
        irrepOf (fs.getD (D.φ (τ vs)) .G2) (wAt h (D.φ (τ vs))) = some Ml ∧
        ∀ A < ng (fs.getD (D.φ (τ vs)) .G2), MEq (Γ.dim vs) (Γ.dim vs) (Mq.Kn vs A)
          (if Γ.so vs then Mn.gen A else mmul (Γ.dim vs) Jm (Mn.gen A)) := by
    intro vs hvs Mn Ml N h hrole
    have hvsl : τ vs < s.nodes.length := S.nlen vs hvs
    have ha : D.φ (τ vs) < fs.length := D.φ_lt hvsl
    have r := F.rep vs hvs
    have hend : TrkPat.IsEnd (Γ := Γ) (rep vs) vs := by
      rcases r.2 with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr h'.symm
    have hrl := (P.at_end D hfs r.1 hend).2
    obtain ⟨hMn, hN, hMl⟩ := hrole _ _ hrl rfl
    change irrepOf (fs.getD (D.φ (τ vs)) .G2) (wAt (D.hyp (σ (rep vs))) (D.φ (τ vs))) = some Mn
      at hMn
    refine ⟨ha, hN, hMl, fun A _ => ?_⟩
    have hN' : nodeM fs (Mq.slot vs) (Mq.w vs) = Mn := by
      unfold nodeM
      rw [show Mq.slot vs = D.φ (τ vs) from rfl, if_pos ha]
      show (irrepOf (fs.getD (D.φ (τ vs)) .G2) (P.wt D vs)).getD trivM = Mn
      exact congrArg (fun o => Option.getD o trivM) hMn
    intro i _ j _
    unfold QModel.Kn; rw [hN']
  -- the local hyper at a special node
  have loc : ∀ vs < n, ∀ (Ml : IrrepModel) (h : SHyper) (y : Nat → GI), h ∈ D.Lc →
      LocalAt (gaugeOf fs) h (D.φ (τ vs)) → D.φ (τ vs) < fs.length →
      irrepOf (fs.getD (D.φ (τ vs)) .G2) (wAt h (D.φ (τ vs))) = some Ml → Ml.asym = true →
      ∃ L : LocHyp fs c (D.φ (τ vs)), L.n = c.idxOf h ∧ L.M = Ml ∧ L.y = y ∧
        ∀ e < Γ.ne, Mq.he e ≠ L.n := by
    intro vs hvs Ml h y hm hl ha hml hasym
    have hmc : h ∈ c := D.mem_c_of_Lc hm
    have hyeq : hy c (c.idxOf h) = h := getD_idxOf dH c h hmc
    have hmod_a : hmod fs h (D.φ (τ vs)) = some Ml := by
      unfold hmod; exact hml
    have hmod_b : ∀ b < fs.length, b ≠ D.φ (τ vs) → hmod fs h b = some trivM := by
      intro b hb hba
      have ht := hl.2.2 b (by rw [len_gaugeOf]; exact hb) hba
      unfold hmod; unfold TrivAt at ht; rw [ht]; unfold SimpleData.zeroW
      rw [QModel.trivM_of_zero _ (QModel.replicate_all _)]
    refine ⟨{ n := c.idxOf h
              M := Ml
              y := y
              a_lt := ha
              n_lt := idxOf_lt hmc
              modl := by
                rw [hyeq]
                refine ⟨(D.loc h hm).1, hff.1 h hmc, fun b hb => ?_, ?_⟩
                · by_cases hba : b = D.φ (τ vs)
                  · subst hba; rw [hmod_a]; rfl
                  · rw [hmod_b b hb hba]; rfl
                · unfold nAsym
                  rw [ssum_single (j := D.φ (τ vs)) ha (fun b hb hba => by
                    unfold mdl; rw [hmod_b b hb hba]; rfl)]
                  unfold mdl; rw [hmod_a]; simp [hasym]
              triv := by
                intro b hb hba; rw [hyeq]; exact hl.2.2 b (by rw [len_gaugeOf]; exact hb) hba
              mdl_eq := by rw [hyeq]; unfold mdl; rw [hmod_a]; rfl }, rfl, rfl, rfl, ?_⟩
    intro e he heq
    have hhyp : Pc.hyp e = D.hyp (σ e) := SkPat.hypOf_edge D P.skPat (P.leaves D) rfl
    have hm1 : Pc.hyp e ∈ c := Pc.mem e he
    have heq' : Pc.hyp e = h := ex_idx_inj hm1 hmc heq
    have hg := (SkPat.gon_edge D P.skPat he rfl).2
    have hsk : P.skPat.sk e = σ e := rfl
    rw [hsk, ← hhyp, heq'] at hg
    obtain ⟨hne', h1', h2', ht1, ht2, _⟩ := hg
    have e1 : P.skPat.slot D (Γ.eso e) = D.φ (τ vs) :=
      Decidable.byContradiction fun hc => ht1 (hl.2.2 _ h1' hc)
    have e2 : P.skPat.slot D (Γ.esp e) = D.φ (τ vs) :=
      Decidable.byContradiction fun hc => ht2 (hl.2.2 _ h2' hc)
    exact hne' (e1.trans e2.symm)
  obtain ⟨ha1, hN1, hMl1, hK1⟩ := node v1 hv1 Mn1 Ml1 N1 h1 hrole1
  obtain ⟨ha2, hN2, hMl2, hK2⟩ := node v2 hv2 Mn2 Ml2 N2 h2 hrole2
  obtain ⟨L1, hL1n, hL1M, hL1y, hdis1⟩ := loc v1 hv1 Ml1 h1 y1 hm1 hl1 ha1 hMl1 hasym1
  obtain ⟨L2, hL2n, hL2M, hL2y, hdis2⟩ := loc v2 hv2 Ml2 h2 y2 hm2 hl2 ha2 hMl2 hasym2
  have hn12 : L2.n ≠ L1.n := by
    rw [hL1n, hL2n]
    exact fun he => hne (ex_idx_inj (D.mem_c_of_Lc hm2) (D.mem_c_of_Lc hm1) he)
  refine Mq.ofLocWitness2 W L1 L2 hn12 hdis1 hdis2 hv1 hv2 rfl rfl _ _ hK1 hK2 ?_ ?_
  · intro A hA
    rw [hL1M, hL1y]; rw [hN1] at hA; exact hmatch1 A hA
  · intro A hA
    rw [hL2M, hL2y]; rw [hN2] at hA; exact hmatch2 A hA

end N2.HU
