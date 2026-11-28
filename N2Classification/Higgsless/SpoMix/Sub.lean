import N2Classification.Higgsless.Cover.EtMixT
import N2Classification.Higgsless.Spo.Members

/-!
# Triality-mixed realisations of `AdeSub` placements into `Ẽ` patterns (`smx_`)

`smx_sub_witness`: the analogue of `spo_sub_witnessU` (`Spo/Place.lean`) **without**
`D4Uniform`.  An `AdeSub` placement `A` (no virtual nodes) of the `Ẽ` pattern quiver
`etQ P par b` whose `soV 8` vertices lie in the allowed list `al` of mixed data
`MB : MxeEt P par al b` (`Cover/EtMixW.lean`; instances `mxeD7o`, `mxeD8o` in
`Cover/EtMixT.lean`) has a Higgs witness for every realisation: the reference configuration is
`4 ×` the (padded) certificate, the `SO(8)` blocks are transported exactly to `8₊, 8₋`, every
`SO(8)` edge is split onto a private copy (`AdeSub.mxe_witness`), and the certificate's invariant
walk avoids the split nodes or only bounces there.  Same proof as `mxe_et_witness`, with the
placement given instead of built from a `TreeCtx`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- **Mixed witness for an `AdeSub` placement into an `Ẽ` pattern.** -/
theorem smx_sub_witness {s : Skeleton} {P : Pattern} {par : List Nat} {al : List Nat} {b : Bool}
    (A : AdeSub s (etQ P par b)) (hreal : ∀ v < A.nV, A.virt v = false)
    (MB : MxeEt P par al b) (hsel0 : ∀ v < A.nV, A.ρ v = .soV 8 → v ∈ al)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes s fs c) : HasHiggsWitness fs c := by
  obtain ⟨D⟩ := realData_of hR
  let Γ := etQ P par b
  have hwf : Γ.WF := A.wf
  have hne' : Γ.ne = P.edges.length := patQ_ne _ _ _
  have hsel : ∀ v < A.nV, A.mxeSel v = true → v ∈ al := fun v hv h =>
    hsel0 v hv (by simpa [AdeSub.mxeSel] using h)
  let W := MB.W
  let E := A.emb
  have hext : ∀ e < Γ.ne, E.ext W.Q e = pad (Γ.dim (Γ.eso e)) (Γ.dim (Γ.esp e)) (W.Q e) :=
    fun e he => E.ext_at W.Q he
  let Q0 : Config GI := fun e => msmul 4 (E.ext W.Q e)
  have hflat : FFlat A.big Q0 := mxe_fflat_smul _ _ (E.fflat hwf A.big_wf W.Q W.flat)
  let T : Nat → Nat → Mat GI := fun e l => if l = 0 ∨ e ∉ MB.need then Q0 e else
    pad 8 (Γ.dim (Γ.esp e)) (MB.T (if l = 1 then 1 else 2) e)
  have h16 : (4 : GI) * 4 = 16 := by decide
  have hk2 : ∀ e < Γ.ne, Γ.dim (Γ.esp e) % 2 = 0 := fun e he =>
    hwf.usp_even _ (hwf.edge_types e he).2
  have hkK : ∀ e < Γ.ne, Γ.dim (Γ.esp e) ≤ A.big.dim (Γ.esp e) := fun e _ => E.dim_le _
  have hQ0 : ∀ e < Γ.ne, soC (A.big.dim (Γ.esp e)) (Q0 e) =
      msmul 16 (pad (Γ.dim (Γ.eso e)) (Γ.dim (Γ.eso e)) (soC (Γ.dim (Γ.esp e)) (W.Q e))) := by
    intro e he
    show soC _ (msmul 4 _) = _
    rw [soC_smul, hext e he]
    unfold soC; rw [Emb.so_part_pad (hk2 e he) (hkK e he), h16]
  have hTn : ∀ e < Γ.ne, ∀ l, (l = 0 ∨ e ∉ MB.need) → T e l = Q0 e := fun e _ l h => by
    show (if l = 0 ∨ e ∉ MB.need then Q0 e else _) = _; rw [if_pos h]
  have hTy : ∀ e < Γ.ne, ∀ l, l ≠ 0 → e ∈ MB.need →
      T e l = pad 8 (Γ.dim (Γ.esp e)) (MB.T (if l = 1 then 1 else 2) e) := fun e _ l h0 h => by
    show (if l = 0 ∨ e ∉ MB.need then Q0 e else _) = _
    rw [if_neg (by simp [h0, h])]
  have hGen : ∀ l, l ≠ 0 → ∀ A', ml_so8Gen l A' = ml_so8Gen (if l = 1 then 1 else 2) A' := by
    intro l h0 A'
    by_cases h1 : l = 1
    · subst h1; rfl
    · rw [if_neg h1]; exact ml_so8Gen_ge2 h0 h1 A'
  have htr : ∀ e < Γ.ne, A.mxeSel (Γ.eso e) = true → ∀ l A', A' < 64 →
      tr 8 (mmul 8 (ml_so8Gen l A') (soC (A.big.dim (Γ.esp e)) (T e l))) =
        tr 8 (mmul 8 (ml_so8Gen 0 A') (soC (A.big.dim (Γ.esp e)) (Q0 e))) := by
    intro e he hs l A' hA
    have hes := (A.bnd e he).1
    have hal' : Γ.eso e ∈ al := hsel _ hes hs
    by_cases hl0 : l = 0
    · rw [hTn e he l (Or.inl hl0), hl0]
    by_cases hn : e ∈ MB.need
    · rw [hTy e he l hl0 hn]
      have hT' : ∀ X : Mat GI, soC (A.big.dim (Γ.esp e)) (pad 8 (Γ.dim (Γ.esp e)) X) =
          pad 8 8 (soC (Γ.dim (Γ.esp e)) X) := fun X => by
        unfold soC; exact Emb.so_part_pad (hk2 e he) (hkK e he) X
      rw [hT']
      have := MB.htr e hn (if l = 1 then 1 else 2) (by split <;> simp) A' hA
      have e1 : tr 8 (mmul 8 (ml_so8Gen l A') (pad 8 8 (soC (Γ.dim (Γ.esp e))
          (MB.T (if l = 1 then 1 else 2) e)))) = tr 8 (mmul 8 (ml_so8Gen (if l = 1 then 1 else 2) A')
          (soC (Γ.dim (Γ.esp e)) (MB.T (if l = 1 then 1 else 2) e))) := by
        rw [hGen l hl0]
        exact tr_congr (mmul_congr (MEq.refl _ _ _) (fun i hi j hj => by simp [pad, hi, hj]))
      rw [e1, hQ0 e he]; exact this
    · rw [hTn e he l (Or.inr hn), hQ0 e he]
      have hz : ∀ i < 8, ∀ j < 8, msmul 16 (pad (Γ.dim (Γ.eso e)) (Γ.dim (Γ.eso e))
          (soC (Γ.dim (Γ.esp e)) (W.Q e))) i j = 0 := by
        intro i hi j hj
        have hz0 : pad (Γ.dim (Γ.eso e)) (Γ.dim (Γ.eso e)) (soC (Γ.dim (Γ.esp e)) (W.Q e)) i j = 0 :=
          MB.hzero e (hne' ▸ he) hal' hn i hi j hj
        unfold msmul; rw [hz0]; grind
      rw [mx_tr_zero _ _ _ hz, mx_tr_zero _ _ _ hz]
  have hsp : ∀ e < Γ.ne, A.mxeSel (Γ.eso e) = true → ∀ l, ∀ a < A.big.dim (Γ.esp e),
      ∀ b < A.big.dim (Γ.esp e), spC 8 (T e l) a b = spC 8 (Q0 e) a b := by
    intro e he hs l a ha b hb
    by_cases hl0 : l = 0
    · rw [hTn e he l (Or.inl hl0)]
    by_cases hn : e ∈ MB.need
    · have hes := (A.bnd e he).1
      have h8 := (A.mxe_sel_so hreal hes hs).2
      have hr8 : Γ.dim (Γ.eso e) ≤ 8 := h8 ▸ E.dim_le _
      rw [hTy e he l hl0 hn]
      show spC 8 _ a b = spC 8 (msmul 4 _) a b
      rw [spC_smul, hext e he]
      unfold spC; rw [Emb.sp_part_pad (Nat.le_refl 8), Emb.sp_part_pad hr8, h16]
      have := MB.hsp e hn (if l = 1 then 1 else 2) (by split <;> simp)
      simp only [pad, msmul]
      by_cases hab : a < Γ.dim (Γ.esp e) ∧ b < Γ.dim (Γ.esp e)
      · simp only [hab, and_self, if_true]; exact this a hab.1 b hab.2
      · simp only [hab, if_false]; grind
    · rw [hTn e he l (Or.inr hn)]
  -- the base invariant
  have hbase : wtrace A.big Q0 W.s W.ss ≠ 0 := by
    have hm : E.mapS = id := funext fun t => rfl
    have h := E.wtrace_map hwf A.big_wf W.Q W.s W.ss W.inΓ W.closed
    rw [hm, List.map_id] at h
    show wtrace A.big (fun e => msmul 4 (E.ext W.Q e)) W.s W.ss ≠ 0
    rw [wtrace_smul]
    exact mxe_pow4_ne _ (by rw [show id W.s = W.s from rfl] at h; rw [h]; exact W.ne)
  have hN2 : ∀ e < A.big.ne, A.big.eso e < A.nV ∧ A.big.esp e < A.nV := A.bnd
  refine A.mxe_witness hreal D hfs hff Q0 hflat T htr hsp W.s W.ss W.inΓ ?_ ?_
  · exact mxe_closed A.big A.big_wf A.nV A.mxeSel (fun v => decide (v ∈ al))
      (fun e he => (A.bnd e he).1) (fun v hv h => by simpa using hsel v hv h) W.s W.ss W.inΓ
      (mxe_chain_congr (q := etQ P par b) (q' := A.big) rfl _ _ MB.hchain)
      (mxe_meet_congr (q := etQ P par b) (q' := A.big) rfl (fun _ => rfl) _ _ _ MB.hmeet)
  · intro lab
    rcases MB.hwalk with hag | ⟨e1, es, hs, hss, hesp⟩
    · have hst : ∀ t ∈ W.s :: W.ss, StepAgree A.mxeS A.big
          (fun e => if A.mxeSel (Γ.eso e) then T e (lab e) else Q0 e) Q0 t := by
        intro t ht
        have hte : t.e < Γ.ne := by
          rcases List.mem_cons.mp ht with rfl | h
          · exact W.inΓ.1
          · exact W.inΓ.2 t h
        refine mxe_step_agree A.big A.big_wf A.nV A.mxeSel hN2 hte ?_
        show (if A.mxeSel (Γ.eso t.e) then T t.e (lab t.e) else Q0 t.e) = Q0 t.e
        split
        · rename_i h
          exact hTn _ hte _ (Or.inr (hag t ht (hsel _ (A.bnd _ hte).1 h)))
        · rfl
      rw [wtrace_congr2 _ _ _ _ _ _ hst]; exact hbase
    · have hin1 : ∀ x ∈ e1 :: es, x < Γ.ne := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · have := W.inΓ.1; rw [hs] at this; exact this
        · have := W.inΓ.2 ⟨x, false⟩ (by rw [hss]; exact List.mem_cons_of_mem _ (mxeBw_mem h))
          exact this
      have hwfS : A.mxeS.WF := mxeQ_wf _ _ _ A.big_wf A.bnd
      have he1 := hin1 e1 (by simp)
      have key := mxe_Zw_bw A.mxeS A.big (fun e => if A.mxeSel (Γ.eso e) then T e (lab e) else Q0 e)
        Q0 (A.big.dim (Γ.esp e1)) e1 es (by
          intro x hx
          have hx' := hin1 x hx
          have hxS : x < A.mxeS.ne := by rw [AdeSub.mxeS_ne]; exact hx'
          obtain ⟨q1, q2⟩ := A.mxeS_edge hx'
          have d1 := mxeSo_so_dim A.big A.nV A.mxeSel A.big_wf A.bnd hx'
          have d2 := mxeQ_old A.big A.nV A.mxeSel (A.bnd x hx').2
          have hde : A.big.dim (Γ.esp x) = A.big.dim (Γ.esp e1) := by
            rw [show Γ.esp x = Γ.esp e1 from hesp x hx]
          refine ⟨(hwfS.edge_types x hxS).1, (A.big_wf.edge_types x hx').1,
            (hwfS.edge_types x hxS).2, (A.big_wf.edge_types x hx').2, ?_, hde, ?_⟩
          · rw [q2, d2.2]; exact hde
          · intro a ha b hb
            rw [q1, show A.mxeS.dim (mxeSo A.big A.nV A.mxeSel x) = A.big.dim (Γ.eso x) from d1.2]
            show spC _ (if A.mxeSel (Γ.eso x) then T x (lab x) else Q0 x) a b = _
            split
            · rename_i h
              have h8 : A.big.dim (A.big.eso x) = 8 := (A.mxe_sel_so hreal (A.bnd x hx').1 h).2
              have h8' : A.big.dim (Γ.eso x) = 8 := h8
              rw [h8, h8']
              exact hsp x hx' h _ a (hde ▸ ha) b (hde ▸ hb)
            · rfl)
      rw [hs, hss] at hbase ⊢
      have hsrc : (⟨e1, false⟩ : Step).src A.mxeS = Γ.esp e1 := by
        simp only [Step.src, Bool.false_eq_true, if_false]; exact (A.mxeS_edge he1).2
      have hsrc' : (⟨e1, false⟩ : Step).src A.big = Γ.esp e1 := rfl
      unfold wtrace at hbase ⊢
      rw [hsrc]; rw [hsrc'] at hbase
      have d2 := mxeQ_old A.big A.nV A.mxeSel (A.bnd e1 he1).2
      have hPf : Pf A.mxeS (Γ.esp e1) = (Pf A.big (Γ.esp e1) : Mat GI) := by
        unfold Pf; rw [d2.1]
      unfold pm at hbase ⊢
      rw [d2.2, hPf, tr_congr (mmul_congr (MEq.refl _ _ _) key)]
      exact hbase


/-! ## The thirteen members of `spoUSk2`, every realisation -/

theorem smx_W35 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes spoSk35 fs c) : HasHiggsWitness fs c :=
  smx_sub_witness spoA35 (fun _ _ => rfl) mxeD7o (by decide) hfs hff hR

theorem smx_W38 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes spoSk38 fs c) : HasHiggsWitness fs c :=
  smx_sub_witness spoA38 (fun _ _ => rfl) mxeD7o (by decide) hfs hff hR

theorem smx_W39 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes spoSk39 fs c) : HasHiggsWitness fs c :=
  smx_sub_witness spoA39 (fun _ _ => rfl) mxeD7o (by decide) hfs hff hR

theorem smx_W43 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes spoSk43 fs c) : HasHiggsWitness fs c :=
  smx_sub_witness spoA43 (fun _ _ => rfl) mxeD7o (by decide) hfs hff hR

theorem smx_W45 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes spoSk45 fs c) : HasHiggsWitness fs c :=
  smx_sub_witness spoA45 (fun _ _ => rfl) mxeD7o (by decide) hfs hff hR

theorem smx_W47 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes spoSk47 fs c) : HasHiggsWitness fs c :=
  smx_sub_witness spoA47 (fun _ _ => rfl) mxeD7o (by decide) hfs hff hR

theorem smx_W48 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes spoSk48 fs c) : HasHiggsWitness fs c :=
  smx_sub_witness spoA48 (fun _ _ => rfl) mxeD7o (by decide) hfs hff hR

theorem smx_W49 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes spoSk49 fs c) : HasHiggsWitness fs c :=
  smx_sub_witness spoA49 (fun _ _ => rfl) mxeD8o (by decide) hfs hff hR

theorem smx_W50 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes spoSk50 fs c) : HasHiggsWitness fs c :=
  smx_sub_witness spoA50 (fun _ _ => rfl) mxeD8o (by decide) hfs hff hR

theorem smx_W51 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes spoSk51 fs c) : HasHiggsWitness fs c :=
  smx_sub_witness spoA51 (fun _ _ => rfl) mxeD8o (by decide) hfs hff hR

theorem smx_W53 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes spoSk53 fs c) : HasHiggsWitness fs c :=
  smx_sub_witness spoA53 (fun _ _ => rfl) mxeD7o (by decide) hfs hff hR

theorem smx_W54 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes spoSk54 fs c) : HasHiggsWitness fs c :=
  smx_sub_witness spoA54 (fun _ _ => rfl) mxeD8o (by decide) hfs hff hR

theorem smx_W55 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes spoSk55 fs c) : HasHiggsWitness fs c :=
  smx_sub_witness spoA55 (fun _ _ => rfl) mxeD7o (by decide) hfs hff hR

end N2.HU
