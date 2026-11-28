import N2Classification.Higgsless.Mixed.DtWit

/-!
# `D̃_{M+4}` with triality-mixed `SO(8)` nodes (`mxd_`)

`mxd_dtilde_witness`: every flavor-free realisation of a `D̃_{M+4}` skeleton (`M ≥ 1`, any rank)
without a mixed `SO(7)` node (`ade_NoMixB3`) has a Higgs witness — **no `D4Uniform`**: the
`SO(8)` nodes may use any `8`s on each of their edges (and any local matter).

Proof.  The local analysis of `Cover/ADEDtilde.lean` gives one role per pattern vertex (for an
`SO(8)` the role `soV 8` does not see the `8`), alternating types `dtT b0 M`, and the `AdeSub`
placement `C.sub` of the canonical pattern at the `2δ` ranks `mxdD M`, padded to the actual
ranks (`big`).  The witness `mxd_dtW` (`Mixed/DtWit.lean`) is padded into `big`; the reference
configuration is `Q₀ = 2 W`, and at every `SO(8)` vertex each edge `e` carries the transport
`G · W e` with `G = mxdG (soC (W e)) l` (`Mixed/DtTrans.lean`).  `TrkPat.mxd_split`
(`Mixed/SplitGen.lean`) splits the `SO(8)` vertices into private copies and concludes.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

theorem mxd_fflat_smul {q : OSQ} {Q : Config GI} (c : GI) (h : FFlat q Q) :
    FFlat q (fun e => msmul c (Q e)) := by
  intro v a ha b hb
  have : mom q (fun e => msmul c (Q e)) v a b = c * c * mom q Q v a b := by
    unfold mom; rw [← HW.fsum_mul_left]; refine fsum_congr _ fun e _ => ?_
    rw [emom_eq, emom_eq, soC_smul, spC_smul]; simp only [msmul]; split <;> split <;> grind
  rw [this, h v a ha b hb]; grind

theorem mxd_gi16 {x : GI} (h : x ≠ 0) : (2 : GI) ^ 4 * x ≠ 0 := by
  intro h0; apply h
  have e : (2 : GI) ^ 4 = ⟨16, 0⟩ := by decide
  rw [e] at h0
  have h1 := congrArg GI.re h0
  have h2 := congrArg GI.im h0
  simp at h1 h2
  ext <;> simp <;> omega

/-- **`D̃_{M+4}`, `M ≥ 1`, any `8`s at the `SO(8)` nodes: a Higgs witness** (no mixed `SO(7)`). -/
theorem mxd_dtilde_witness {s : Skeleton} {M : Nat} {fs : List Factor}
    {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hb : budgetOK s = true) (hf : ffB s = true) (hS : EffShape s (dtilde M)) (hM : 1 ≤ M)
    (hR : Realizes s fs c) (hB3 : ade_NoMixB3 s) : HasHiggsWitness fs c := by
  obtain ⟨D⟩ := realData_of hR
  obtain ⟨vs, hiso⟩ := hS
  obtain ⟨C, -⟩ := treeCtx_of hiso hf (tree_simple (Or.inr (Or.inl ⟨M, rfl⟩))).1
    (tree_simple (Or.inr (Or.inl ⟨M, rfl⟩))).2 (by
      intro e he
      rw [dt_m]
      simp only [dtilde, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (rfl | rfl | rfl | rfl) | h
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · unfold chainEdges at h
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        simp at hi; exact ⟨by omega, by omega⟩)
  generalize hb0 : roleSO (dtRho C 0) = b0
  have hRo := dt_roles C D hfs hff hb hM hB3
  have hso4 : ∀ a < (dtilde M).m, kindAt s (C.vx a) ≠ .so4 :=
    fun a ha => dt_no_so4 C D hfs hff hb hM ha
  -- types along the path and at the leaves
  have hpath : ∀ i ≤ M, roleSO (dtRho C i) = dtT b0 M i := by
    intro i hi
    induction i with
    | zero => rw [dtT_path (by omega)]; simp [hb0]
    | succ i ih =>
      have a := C.alt D hfs hff hRo hso4 (dt_lt (M := M) (e := 4 + i) (by omega))
      rw [dt_pE_path M (by omega)] at a
      simp only at a
      rw [ih (by omega), dtT_path (by omega)] at a
      rw [dtT_path hi]
      revert a
      generalize roleSO (dtRho C (i + 1)) = x
      by_cases hp : i % 2 = 0
      · rw [if_pos hp, if_neg (by omega)]
        cases b0 <;> cases x <;> decide
      · rw [if_neg hp, if_pos (by omega)]
        cases b0 <;> cases x <;> decide
  have hleaf : ∀ j < 4, roleSO (dtRho C (M + 1 + j)) = dtT b0 M (M + 1 + j) := by
    intro j hj
    have a := C.alt D hfs hff hRo hso4 (dt_lt (M := M) (e := j) (by omega))
    rw [dt_pE_leaf M hj] at a
    simp only at a
    by_cases hj2 : j < 2
    · have h0 : (if j < 2 then 0 else M) = 0 := if_pos hj2
      rw [h0] at a
      rw [a, hpath 0 (by omega), dtT_path (by omega), dtT_l0 (by omega) (by omega)]
      simp
    · have h0 : (if j < 2 then 0 else M) = M := if_neg hj2
      rw [h0] at a
      rw [a, hpath M (Nat.le_refl M), dtT_path (Nat.le_refl M), dtT_lM (by omega)]
      by_cases hM2 : M % 2 = 0
      · rw [if_pos hM2, if_pos hM2]
      · rw [if_neg hM2, if_neg hM2]; simp
  have htype : ∀ a < M + 5, roleSO (dtRho C a) = dtT b0 M a := by
    intro a ha
    by_cases hp : a ≤ M
    · exact hpath a hp
    · have := hleaf (a - M - 1) (by omega)
      rwa [show M + 1 + (a - M - 1) = a by omega] at this
  -- the placement at ranks `2δ`
  have hsd : ∀ a < (dtilde M).m, (ade_SD (dtRho C a)).isSome ∧
      roleSO (dtRho C a) = dtT b0 M a ∧ mxdD M a ≤ roleDim (dtRho C a) := by
    intro a ha
    obtain ⟨hfe, b', hb'⟩ := dt_fe C hM ha
    obtain ⟨-, s1, d2, d5, d4⟩ := dt_rho C D hfs hff hb hM hB3 hfe hb'
    refine ⟨s1, htype a ha, ?_⟩
    unfold mxdD
    by_cases hp : a ≤ M
    · rw [if_pos hp]
      cases hso : roleSO (dtRho C a)
      · exact d4 hso hp
      · have := d5 hso; omega
    · rw [if_neg hp]; exact d2
  have hinc : ∀ a < (dtilde M).m, ∃ e < (dtilde M).edges.length,
      (pE (dtilde M) e).1 = a ∨ (pE (dtilde M) e).2 = a := by
    intro a ha
    obtain ⟨hfe, b', hb'⟩ := dt_fe C hM ha
    refine ⟨dtFe M a, hfe, ?_⟩
    rcases hb' with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1.symm
    · exact Or.inr h1.symm
  have hwf : (patQ (dtilde M) (dtT b0 M) (mxdD M)).WF := patQ_wf _ _ _ (fun e he => by
      have h := C.alt D hfs hff hRo hso4 he
      rw [← (hsd _ (C.rng e he).1).2.1, ← (hsd _ (C.rng e he).2).2.1, h]
      cases roleSO (dtRho C (pE (dtilde M) e).2) <;> simp)
    (fun v _ => by unfold mxdD; split <;> rfl)
  let A := C.sub (dtT b0 M) (mxdD M) (dtRho C) hRo hso4 hsd hinc hwf
  have hnv : ∀ v < A.nV, A.virt v = false := fun _ _ => rfl
  let P := A.mxd_trk hnv
  obtain ⟨X⟩ := mxd_dtW b0 M hM
  let Y := MxdW.ofEmb hwf A.big_wf A.emb X
  obtain ⟨e₀, hs0, hss0⟩ := Y.walk
  have hd8 : ∀ e < A.big.ne, P.ρ (A.big.eso e) = .soV 8 → A.big.dim (A.big.eso e) = 8 := by
    intro e he h8
    have := P.sd _ (P.bnd e he).1
    rw [h8] at this
    simp only [cov_roleSD, Option.some.injEq, Prod.mk.injEq] at this
    exact this.2.symm
  have hrows : ∀ e < A.big.ne, ∀ i, 4 ≤ i → ∀ j, Y.W.Q e i j = 0 := by
    intro e he i hi j
    have hx : Y.W.Q e = pad ((patQ (dtilde M) (dtT b0 M) (mxdD M)).dim
        ((patQ (dtilde M) (dtT b0 M) (mxdD M)).eso e))
        ((patQ (dtilde M) (dtT b0 M) (mxdD M)).dim ((patQ (dtilde M) (dtT b0 M) (mxdD M)).esp e))
        (X.W.Q e) := A.emb.ext_at X.W.Q he
    rw [hx]
    have : (patQ (dtilde M) (dtT b0 M) (mxdD M)).dim
        ((patQ (dtilde M) (dtT b0 M) (mxdD M)).eso e) ≤ 4 := by
      show mxdD M _ ≤ 4; unfold mxdD; split <;> omega
    unfold pad
    rw [if_neg (by omega)]
  refine P.mxd_split D hfs hff (fun e => msmul 2 (Y.W.Q e)) (mxd_fflat_smul 2 Y.W.flat)
    (fun e l => mmul 8 (mxdG (soC (A.big.dim (A.big.esp e)) (Y.W.Q e)) l) (Y.W.Q e))
    ?_ ?_ (e₀ := e₀) ?_ ?_
  · intro e he h8 l A' hA
    have hm := Y.mom e he
    rw [hd8 e he h8] at hm
    refine mxd_htr (MomCls_congr (fun i hi j hj => ?_) hm) l hA
    unfold pad
    rw [if_pos ⟨hi, hj⟩]
  · intro e he _ l a _ b _
    exact mxd_hsp (mxdG_iso _ _) (hrows e he) a b
  · have := Y.W.inΓ.1; rw [hs0] at this; exact this
  · rw [wtrace_smul]
    have := Y.W.ne
    rw [hs0, hss0] at this
    exact mxd_gi16 this

end N2.HU
