import N2Classification.Higgsless.Mixed.StarCover
import N2Classification.Higgsless.Cover.ADEDt0
import N2Classification.Higgsless.Residual

/-!
# `D̃₄` stars and leaves without `D4Uniform` (`mx_`)

* `mx_ade_star_witness`: `ade_star_witness` without `D4Uniform`.  An `SO(8)` centre (any `8`s on
  its four edges) is `mx_star_witness`; any other centre is not at a `D 4` factor, so its four
  hypers use one weight there, and every leaf carries a single pattern edge, so the placement is
  locally uniform (`AdeSub.mx_cpat`).
* `mx_dt0`: the whole `D̃₄` shape (`ade_dt0_of`), with no uniformity hypothesis.
* `mx_noLocal_res0` (the leaf lemma): in a realisation, a node with residual `0` carries no local
  hyper (every hyper of `Lc` is trivial at its factors).  So a leaf `SO(8)` with residual `0` sees
  only its skeleton edges, and a leaf with a single half edge is uniform.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

section
variable {s : Skeleton} {fs : List Factor} {c : List SHyper}

/-- **The `D̃₄` star at every rank, any `8`s.** -/
theorem mx_ade_star_witness (D : RealData s fs c) (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    {i : Nat} {ρ : Role} {ks js : Nat → Nat} (H : StarAt s i ρ ks js)
    (hdim : roleSO ρ = true → 4 ≤ roleDim ρ) : HasHiggsWitness fs c := by
  -- the role at the centre, on each edge
  have hcen : ∀ t < 4, ρ ∈ roles (fs.getD (D.φ i) .G2) (wAt (D.hyp (ks t)) (D.φ i)) := by
    intro t ht
    obtain ⟨hk, hh⟩ := H.hk t ht
    have hbso : kindAt s (s.edges.getD (ks t) dE).b ≠ .so4 := by
      rcases H.hend t ht with ⟨_, hb, _⟩ | ⟨hb, _, _⟩
      · rw [hb]; exact (H.hj t ht).2
      · rw [hb]; exact H.hi.2
    obtain ⟨_, ⟨ρa, ha, ma⟩, ⟨ρb, hb, mb⟩⟩ := cov_edge_roles D hk hh hbso
    rcases H.hend t ht with ⟨e1, _, e3⟩ | ⟨e1, _, e3⟩
    · rw [ha] at e3; cases e3; rw [e1] at ma; exact ma
    · rw [hb] at e3; cases e3; rw [e1] at mb; exact mb
  by_cases h4 : fs.getD (D.φ i) .G2 = .D 4
  · have h0 := hcen 0 (by omega)
    rw [h4] at h0
    have : ρ = .soV 8 := by
      simp only [roles] at h0; revert h0; split <;> split <;> simp
    subst this
    exact mx_star_witness D hfs hff H
  obtain ⟨σ, hσ⟩ := leafRoles_exist D H hfs hff
  have hne := fun t (ht : t < 4) => star_ne D H hfs hff ht
  cases hso : roleSO ρ
  · let A := starSub H σ hσ hne false 2 1 hso (hσ 0 (by omega)).2.2.2.2.2.2.1
      (fun t ht => by have := (hσ t ht).2.2.2.2.2.1; omega) wD4u_wf
    have hu : ∀ e < (ade_starQ false 2 1).ne, A.virt ((ade_starQ false 2 1).eso e) = false →
        wAt (D.hyp (A.sk e)) (D.φ (A.node ((ade_starQ false 2 1).eso e))) =
          A.wt D ((ade_starQ false 2 1).eso e) := by
      intro e he _
      rw [ade_starQ_ne] at he
      have h1 := (ade_starQ_ends false 2 1 he).1
      simp only [Bool.false_eq_true, if_false] at h1
      rw [h1]
      show _ = wAt (D.hyp (A.sk (if e + 1 = 0 then 0 else e + 1 - 1))) _
      rw [if_neg (by omega), Nat.add_sub_cancel]
    exact (A.mx_cpat D hfs hff (fun _ _ h => nomatch h) hu).ofWitness
      (Witness.ofEmb A.wf A.big_wf A.emb wD4u)
  · let A := starSub H σ hσ hne true 4 2 hso (hdim hso)
      (fun t ht => (hσ t ht).2.2.2.2.2.1) wD4o_wf
    have hu : ∀ e < (ade_starQ true 4 2).ne, A.virt ((ade_starQ true 4 2).eso e) = false →
        wAt (D.hyp (A.sk e)) (D.φ (A.node ((ade_starQ true 4 2).eso e))) =
          A.wt D ((ade_starQ true 4 2).eso e) := by
      intro e he _
      rw [ade_starQ_ne] at he
      have h1 := (ade_starQ_ends true 4 2 he).1
      simp only [if_true] at h1
      rw [h1]
      have hn : A.node 0 = i := rfl
      have hw : A.wt D 0 = wAt (D.hyp (ks 0)) (D.φ i) := rfl
      have hs : A.sk e = ks e := rfl
      rw [hn, hw, hs]
      exact ade_role_uniq h4 (hcen e he) (hcen 0 (by omega)) (hσ 0 (by omega)).2.2.2.1
    exact (A.mx_cpat D hfs hff (fun _ _ h => nomatch h) hu).ofWitness
      (Witness.ofEmb A.wf A.big_wf A.emb wD4o)

/-- **The `D̃₄` shape, any `8`s** (no `D4Uniform`). -/
theorem mx_dt0 (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hb : budgetOK s = true) (hf : ffB s = true) (hS : EffShape s (dtilde 0))
    (hR : Realizes s fs c) : HasHiggsWitness fs c :=
  ade_dt0_of hfs hff (fun D _ _ _ _ H hd => mx_ade_star_witness D hfs hff H hd) hb hf hS hR

/-- **Leaf lemma**: a realisation in which every node of residual `0` carries no local hyper
(every hyper of `Lc` is trivial at the factors of such a node). -/
theorem mx_noLocal_res0 (hfs : ∀ f ∈ fs, f.Adm) (hv : ∀ h ∈ c, Valid (gaugeOf fs) h)
    (hc : Conformal (gaugeOf fs) c) (hR : Realizes s fs c) :
    ∃ D : RealData s fs c, ∀ i < s.nodes.length, (s.nodes.getD i dfltNode).residual = 0 →
      ∀ a ∈ nodeFacs s D.φ D.ψ i, ∀ h ∈ D.Lc, TrivAt (gaugeOf fs) h a := by
  obtain ⟨φ, ψ, hp, hk, he, R, Lc, hR', hreal, hcp, hloc, hres⟩ := hR
  refine ⟨⟨φ, ψ, hp, hk, he, R, Lc, hR', hreal, hcp, hloc⟩, fun i hi h0 a ha => ?_⟩
  have hbud := budget_pos_of (hk i hi a ha)
  have heq := hres i hi a ha
  rw [h0, Nat.zero_mul] at heq
  have hz : lsum (Lc.map (contribAt (gaugeOf fs) a)) = 0 := by
    rcases Nat.mul_eq_zero.mp heq with h | h
    · omega
    · exact h
  have hal : a < fs.length := by
    have : a ∈ facList s φ ψ := List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ha⟩
    exact List.mem_range.mp (hp.mem_iff.mp this)
  exact trivial_of_sum_zero hfs hv hc (fun h hh => hcp.mem_iff.mpr (List.mem_append_right _ hh))
    hal hz

/-- **Leaf lemma, `SO(8)` form**: at a node of residual `0` every hyper charged under its factor is
an edge hyper (a skeleton edge at the node). -/
theorem mx_leaf_edges (hfs : ∀ f ∈ fs, f.Adm) (hv : ∀ h ∈ c, Valid (gaugeOf fs) h)
    (hc : Conformal (gaugeOf fs) c) (hR : Realizes s fs c) :
    ∃ D : RealData s fs c, ∀ i < s.nodes.length, (s.nodes.getD i dfltNode).residual = 0 →
      ∀ h ∈ c, ¬ TrivAt (gaugeOf fs) h (D.φ i) → h ∈ D.R.flatMap Prod.snd := by
  obtain ⟨D, hD⟩ := mx_noLocal_res0 hfs hv hc hR
  refine ⟨D, fun i hi h0 h hh hnt => ?_⟩
  rcases List.mem_append.mp (D.hc.mem_iff.mp hh) with h1 | h1
  · exact h1
  · exact absurd (hD i hi h0 (D.φ i) (by unfold nodeFacs; split <;> simp) h h1) hnt

end

end N2.HU
