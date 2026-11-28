import N2Classification.Higgsless.Cover.FbFam
import N2Classification.Higgsless.Cover.ExRes
import N2Classification.Higgsless.Upper.Local
import N2Classification.Higgsless.Witness.ExLocal

/-!
# Placing a certificate with local matter on a pattern-shaped skeleton (`ex_`, branch `ub-exotic`)

`ex_place_loc`: a `LocWitness Γ vs Λ` on a `Γ`-shaped skeleton (`FbShape`, `FbFacts`), and a
node-local half-hyper `h ∈ Lc` at the factor of `vs`, modelled by `Ml` (pseudoreal), with a value
`y` whose F-term matches `Λ` (`fro (K A) Λ = locVal Ml y A` for the node's pairing matrices
`K A`), give `HasHiggsWitness`.  The node's factor and model are read off its role
(`hrole`: e.g. `soV 12` is the vector of `SO(12)`, `uspF 3` the `6` of `USp(6)`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

theorem ex_idx_inj {c : List SHyper} {x y : SHyper} (hx : x ∈ c) (hy' : y ∈ c)
    (h : c.idxOf x = c.idxOf y) : x = y := by
  have := congrArg (fun n => c.getD n dH) h
  try simp only at this
  rwa [getD_idxOf dH c x hx, getD_idxOf dH c y hy'] at this

/-- **A local certificate on a pattern-shaped skeleton.** -/
theorem ex_place_loc {s : Skeleton} {Γ : OSQ} {n : Nat} {K : Nat → Kind} {R : Nat → Rep}
    {τ σ : Nat → Nat} {ρ : Nat → Role} {rep : Nat → Nat}
    (S : FbShape s Γ n K R τ σ) (F : FbFacts Γ n K R ρ rep)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (D : RealData s fs c) {vs : Nat} {Λ : Mat GI} (W : LocWitness Γ vs Λ) (hvs : vs < n)
    {f0 : Factor} {Mn : IrrepModel}
    (hrole : ∀ f w, ρ vs ∈ roles f w → f = f0 ∧ irrepOf f w = some Mn)
    {h : SHyper} (hm : h ∈ D.Lc) (hl : LocalAt (gaugeOf fs) h (D.φ (τ vs)))
    {Ml : IrrepModel} (hml : irrepOf f0 (wAt h (D.φ (τ vs))) = some Ml) (hasym : Ml.asym = true)
    (y : Nat → GI)
    (hmatch : ∀ A < ng f0, fro (Γ.dim vs)
      (if Γ.so vs then Mn.gen A else mmul (Γ.dim vs) Jm (Mn.gen A)) Λ = locVal Ml y A) :
    HasHiggsWitness fs c := by
  let P := S.trk F
  have hu := S.uni F D
  let Pc := P.cpat D hfs hff hu
  let Mq := Pc.toQModel
  have hvsl : τ vs < s.nodes.length := S.nlen vs hvs
  have ha : D.φ (τ vs) < fs.length := D.φ_lt hvsl
  -- the special node's factor and model
  have r := F.rep vs hvs
  have hend : TrkPat.IsEnd (Γ := Γ) (rep vs) vs := by
    rcases r.2 with h' | h'
    · exact Or.inl h'.symm
    · exact Or.inr h'.symm
  have hrl := (P.at_end D hfs r.1 hend).2
  obtain ⟨hf0, hMn⟩ := hrole _ _ hrl
  change fs.getD (D.φ (τ vs)) .G2 = f0 at hf0
  change irrepOf (fs.getD (D.φ (τ vs)) .G2) (wAt (D.hyp (σ (rep vs))) (D.φ (τ vs))) = some Mn at hMn
  -- the local hyper
  have hmc : h ∈ c := D.mem_c_of_Lc hm
  have hyeq : hy c (c.idxOf h) = h := getD_idxOf dH c h hmc
  have hmod_a : hmod fs h (D.φ (τ vs)) = some Ml := by
    unfold hmod; show irrepOf (fs.getD (D.φ (τ vs)) .G2) _ = _; rw [hf0]; exact hml
  have hmod_b : ∀ b < fs.length, b ≠ D.φ (τ vs) → hmod fs h b = some trivM := by
    intro b hb hba
    have ht := hl.2.2 b (by rw [len_gaugeOf]; exact hb) hba
    unfold hmod; unfold TrivAt at ht; rw [ht]; unfold SimpleData.zeroW
    rw [QModel.trivM_of_zero _ (QModel.replicate_all _)]
  let L : LocHyp fs c (D.φ (τ vs)) :=
    { n := c.idxOf h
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
      mdl_eq := by rw [hyeq]; unfold mdl; rw [hmod_a]; rfl }
  have hdis : ∀ e < Γ.ne, Mq.he e ≠ L.n := by
    intro e he heq
    have hhyp : Pc.hyp e = D.hyp (σ e) := SkPat.hypOf_edge D P.skPat (P.leaves D) rfl
    have hm1 : Pc.hyp e ∈ c := Pc.mem e he
    have heq' : Pc.hyp e = h := ex_idx_inj hm1 hmc heq
    have hg := (SkPat.gon_edge D P.skPat he rfl).2
    have hsk : P.skPat.sk e = σ e := rfl
    rw [hsk, ← hhyp, heq'] at hg
    obtain ⟨hne, h1, h2, ht1, ht2, _⟩ := hg
    have e1 : P.skPat.slot D (Γ.eso e) = D.φ (τ vs) :=
      Decidable.byContradiction fun hc => ht1 (hl.2.2 _ h1 hc)
    have e2 : P.skPat.slot D (Γ.esp e) = D.φ (τ vs) :=
      Decidable.byContradiction fun hc => ht2 (hl.2.2 _ h2 hc)
    exact hne (e1.trans e2.symm)
  have hslot : Mq.slot vs = D.φ (τ vs) := rfl
  have hK : ∀ A < ng (fs.getD (D.φ (τ vs)) .G2), MEq (Γ.dim vs) (Γ.dim vs) (Mq.Kn vs A)
      (if Γ.so vs then Mn.gen A else mmul (Γ.dim vs) Jm (Mn.gen A)) := by
    intro A _
    have hN : nodeM fs (Mq.slot vs) (Mq.w vs) = Mn := by
      unfold nodeM; rw [hslot, if_pos ha]
      show (irrepOf (fs.getD (D.φ (τ vs)) .G2) (P.wt D vs)).getD trivM = Mn
      exact congrArg (fun o => Option.getD o trivM) hMn
    intro i _ j _
    unfold QModel.Kn; rw [hN]
  refine Mq.ofLocWitness W L hdis hvs hslot _ hK ?_
  intro A hA
  rw [hf0] at hA
  exact hmatch A hA

end N2.HU
