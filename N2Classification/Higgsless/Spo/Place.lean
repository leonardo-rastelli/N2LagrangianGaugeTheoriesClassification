import N2Classification.Higgsless.Spo.Split
import N2Classification.Higgsless.Mixed.ADE
import N2Classification.Higgsless.Cover.ADEEtW
import N2Classification.Higgsless.Cover.ADEDtW
import N2Classification.Higgsless.Cover.TrunkLeaf
import N2Classification.Higgsless.Cover.ETBasic
import N2Classification.Catalogue.Search.Shape

/-!
# Affine sub-patterns of the sporadic skeleta (`spo_`)

`spo_sub_witness`: an `AdeSub` placement without virtual leaves in which every pattern node at an
`SO(8)` skeleton node carries a single pattern edge gives a Higgs witness of **every** flavor-free
realisation (no `D4Uniform`): the `SO` pattern nodes are then locally uniform (`AdeSub.mx_cpat`).
`spo_sub_witnessU`: the same with several pattern edges at an `SO(8)`, under `D4Uniform`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

instance spo_edgeOK_dec (s : Skeleton) (E : Edge) (fwd : Bool) (i j : Nat) (ρi ρj : Role) :
    Decidable (EdgeOK s E fwd i j ρi ρj) := by
  unfold EdgeOK; infer_instance

theorem spo_kind_D4 {s : Skeleton} {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
    {i : Nat} (hi : i < s.nodes.length) (h4 : fs.getD (D.φ i) .G2 = .D 4) :
    kindAt s i = .fac (.D 4) := by
  have hk := D.kind i hi (D.φ i) (self_mem_nodeFacs i)
  rw [h4] at hk
  exact tk_kindOK_D4 hk

/-- A skeleton without `SO(8)` nodes: every realisation is `D4Uniform`. -/
theorem spo_d4u_of {s : Skeleton} {fs : List Factor} {c : List SHyper}
    (h : ∀ i < s.nodes.length, kindAt s i ≠ .fac (.D 4)) (hR : Realizes s fs c) :
    D4Uniform fs c := by
  obtain ⟨D⟩ := realData_of hR
  intro a ha h4
  have hm : a ∈ facList s D.φ D.ψ := D.perm.symm.mem_iff.mp (List.mem_range.mpr ha)
  obtain ⟨i, hi, hai⟩ := List.mem_flatMap.mp hm
  have hk := D.kind i (List.mem_range.mp hi) a hai
  rw [h4] at hk
  exact absurd (tk_kindOK_D4 hk) (h i (List.mem_range.mp hi))

/-- Transport of a realisation along a checked skeleton isomorphism. -/
theorem spo_iso {s₁ s₂ : Skeleton} {σl τl : List Nat} (h : Search.skMapB s₁ s₂ σl τl = true)
    {fs : List Factor} {c : List SHyper} (hR : Realizes s₁ fs c) : Realizes s₂ fs c :=
  realizes_map (Search.skMapB_sound h) hR

/-- **Placed sub-pattern, single edges at `SO(8)` nodes: every realisation.** -/
theorem spo_sub_witness {s : Skeleton} {P : OSQ} (A : AdeSub s P)
    (hnl : ∀ v < A.nV, A.virt v = false)
    (h4 : ∀ e < P.ne, ∀ e' < P.ne, kindAt s (A.node (P.eso e)) = .fac (.D 4) →
      P.eso e = P.eso e' → e = e')
    (W : Witness GI P) {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes s fs c) : HasHiggsWitness fs c := by
  obtain ⟨D⟩ := realData_of hR
  have hleaf : A.pat.Leaves D (A.wt D) := fun e he hv => by
    have := hnl _ (A.bnd e he).1
    exact absurd (this.symm.trans hv) (by decide)
  have hu : ∀ e < P.ne, A.virt (P.eso e) = false →
      wAt (D.hyp (A.sk e)) (D.φ (A.node (P.eso e))) = A.wt D (P.eso e) := by
    intro e he hv
    have hvn := (A.bnd e he).1
    obtain ⟨hi, hiv, hio⟩ := A.inc_ok _ hvn hv
    have hso : P.so (P.eso e) = true := (A.wf.edge_types e he).1
    have hio' : P.eso (A.inc (P.eso e)) = P.eso e := by
      rcases hio with h | h
      · exact h
      · have := (A.wf.edge_types _ hi).2; rw [h, hso] at this; exact absurd this (by decide)
    by_cases hD : fs.getD (D.φ (A.node (P.eso e))) .G2 = .D 4
    · have hk := spo_kind_D4 D (A.node_lt _ hvn hv).1 hD
      have := h4 e he (A.inc (P.eso e)) hi hk hio'.symm
      show _ = wAt (D.hyp (A.sk (A.inc (P.eso e)))) _
      rw [← this]
    · obtain ⟨m1, l1, t1, r1⟩ := A.endFacts D he hv (v := P.eso e) (Or.inl rfl)
      obtain ⟨m2, _, t2, r2⟩ := A.endFacts D hi hiv (v := P.eso e) (Or.inl hio'.symm)
      exact ade_role_uniq hD r1 r2 (A.sd _ hvn hv).1
  exact (A.mx_cpat D hfs hff hleaf hu).ofWitness (Witness.ofEmb A.wf A.big_wf A.emb W)

/-- **Placed sub-pattern under `D4Uniform`.** -/
theorem spo_sub_witnessU {s : Skeleton} {P : OSQ} (A : AdeSub s P)
    (hnl : ∀ v < A.nV, A.virt v = false) (W : Witness GI P) {fs : List Factor}
    {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hU : D4Uniform fs c)
    (hR : Realizes s fs c) : HasHiggsWitness fs c := by
  obtain ⟨D⟩ := realData_of hR
  exact A.witness_noleaf D hfs hff hU hnl W

/-- **The star** (`mx_ade_star_witness`), stated on `Realizes`. -/
theorem spo_star_witness {s : Skeleton} {i : Nat} {ρ : Role} {ks js : Nat → Nat}
    (H : StarAt s i ρ ks js) (hdim : roleSO ρ = true → 4 ≤ roleDim ρ) {fs : List Factor}
    {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes s fs c) :
    HasHiggsWitness fs c := by
  obtain ⟨D⟩ := realData_of hR
  exact mx_ade_star_witness D hfs hff H hdim

end N2.HU
