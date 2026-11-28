import N2Classification.Higgsless.Spo3.AdjCert
import N2Classification.Higgsless.Mixed.Split4

/-!
# Frame-converted witnesses on split patterns with `SO(4)` nodes (`sp3_`)

`LPat4.sp3_exWitnessMixAdj` and `LPat4.sp3_split4Mom` are `LPat4.exWitnessMix` and
`LPat4.mx_split4` (`Mixed/Split4.lean`) with the single-edge invariant replaced by the
frame-converted invariant of `Spo3/AdjCert.lean`.  In `sp3_split4Mom` the walks are the moment
walks `e, ē` of edges `e` at one `SO(8)` pattern node `u`; on the split quiver each is closed at
the private copy of `e`, and its converted block `K_l(soC(T e l))` is `K_v(soC(Q₀ e))` by the
transport condition (`htr`).  So the invariant is the label-independent
`tr(K_v(soC Q₀ e₁) ⋯ K_v(soC Q₀ eₙ))` of the reference configuration (`hne0`): one certificate
for **every** choice of `8`s.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- Transport condition from moment tables. -/
theorem sp3_htr_of {d l : Nat} {X Y M N : Mat GI} (hX : MEq 8 8 (soC d X) M)
    (hY : MEq 8 8 (soC d Y) N)
    (h : ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen l A) M) = tr 8 (mmul 8 (ml_so8Gen 0 A) N)) :
    ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen l A) (soC d X)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (soC d Y)) := by
  intro A hA
  rw [tr_congr (mmul_congr (MEq.refl _ _ _) hX), tr_congr (mmul_congr (MEq.refl _ _ _) hY)]
  exact h A hA

namespace LPat4
variable {s : Skeleton} {Γ : OSQ} (L : LPat4 s Γ)

/-- Walk data from real `soV 8` pattern nodes at one factor. -/
theorem sp3_walks4 {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hD : D.ResEq) (hu : L.P.Uni D)
    {a₀ : Nat} {ws : List (Step × List Step)} (hne : ws ≠ [])
    (hin : ∀ w ∈ ws, w.1.e < Γ.ne ∧ ∀ t ∈ w.2, t.e < Γ.ne)
    (hcl : ∀ w ∈ ws, Closed Γ w.1 w.2)
    (hnode : ∀ w ∈ ws, w.1.src Γ < L.P.nV ∧ L.real (w.1.src Γ) = true ∧
      L.P.ρ (w.1.src Γ) = .soV 8 ∧ D.φ (L.τ' (w.1.src Γ)) = a₀) :
    (L.qmodel D hfs hff hD hu).Sp3Walks (fun v => mx_lab (L.wQ D v)) a₀ ws := by
  have facts : ∀ v, v < L.P.nV → L.real v = true → L.P.ρ v = .soV 8 → D.φ (L.τ' v) = a₀ →
      a₀ < fs.length ∧ fs.getD a₀ .G2 = .D 4 ∧ Role.soV 8 ∈ roles (.D 4) (L.wQ D v) ∧
      Γ.so v = true ∧ Γ.dim v = 8 := by
    intro v hP hr hρ hfa
    have hv : v < L.nV := by have := L.nV_le; omega
    have hn := L.τ'_lt hv (L.real_hr hr)
    have hρ' : L.ρ' v = .soV 8 := by unfold ρ'; rw [if_pos hP]; exact hρ
    have m := L.real_role D hfs hv hr
    rw [hρ'] at m
    have h4 := (mx_soV8 m).1
    rw [hfa] at h4 m
    rw [h4] at m
    have hsd := L.P.sd v hP (L.real_hr hr hP)
    rw [hρ] at hsd
    simp only [cov_roleSD, Option.some.injEq, Prod.mk.injEq] at hsd
    exact ⟨hfa ▸ D.φ_lt hn, h4, m, hsd.1.symm, hsd.2.symm⟩
  obtain ⟨w0, ws0, hws⟩ := List.exists_cons_of_ne_nil hne
  have hw0 : w0 ∈ ws := by rw [hws]; exact List.mem_cons_self
  obtain ⟨hP0, hr0, hρ0, hfa0⟩ := hnode w0 hw0
  obtain ⟨hlt0, h40, -, -, -⟩ := facts _ hP0 hr0 hρ0 hfa0
  refine ⟨hne, ⟨hlt0, h40⟩, hin, hcl, fun w hw => ?_⟩
  obtain ⟨hP, hr, hρ, hfa⟩ := hnode w hw
  obtain ⟨hlt, h4, m, hso, hd8⟩ := facts _ hP hr hρ hfa
  have hv : w.1.src Γ < L.nV := by have := L.nV_le; omega
  refine ⟨hv, ?_, hso, hd8, ?_, ?_, fun A r t hr' ht' => ?_⟩
  · show L.s4Q (w.1.src Γ) = false
    simp [s4Q, show ¬ (L.P.nV ≤ w.1.src Γ) by omega]
  · show L.slotQ D hfs hff hD hu (w.1.src Γ) = a₀
    rw [L.slotQ_real D hfs hff hD hu (L.real_hr hr), hfa]
  · show mx_lab (L.wQ D (w.1.src Γ)) < 3
    unfold mx_lab; split <;> (try split) <;> omega
  · exact mx_gen hlt h4 m A r hr' t ht'

/-- **Mixed `ExWitness` adapter, frame-converted invariant**: the non-standard nodes are copies of the special nodes `sns`
or real `soV 8` nodes, whose F-terms (with the generators of the `8` each one uses) vanish
factor by factor (`hmix`). -/
theorem sp3_exWitnessMixAdj {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hD : D.ResEq) (hu : L.P.Uni D)
    {std : Nat → Bool} {sns : List SNode} (Q : Config GI) {a₀ : Nat}
    {ws : List (Step × List Step)}
    (H : (L.qmodel D hfs hff hD hu).Sp3Walks (fun v => mx_lab (L.wQ D v)) a₀ ws)
    (hne : sp3Inv Γ (RHom.id GI) (fun v => mx_lab (L.wQ D v)) ws Q ≠ 0)
    (hstd : ∀ v < L.nV, std v = true → ∀ r < Γ.dim v, ∀ t < Γ.dim v, mom Γ Q v r t = 0)
    (hsflat : ∀ sn ∈ sns, ∀ k < sn.ng, sn.F Γ Q k = 0)
    (hsn : ∀ sn ∈ sns, L.SnOK4 std sn)
    (hcov : ∀ v < L.nV, L.real v = true → std v = false →
      (∃ sn ∈ sns, v ∈ sn.cs) ∨ (v < L.P.nV ∧ L.P.ρ v = .soV 8))
    (h4std : ∀ v < L.nV, L.P.nV ≤ v → L.isF v = false → std v = true)
    (hmix : ∀ a < fs.length, ∀ A < 64, fsum L.nV (fun v =>
      if (L.real v = true ∧ std v = false ∧ v < L.P.nV ∧ L.P.ρ v = .soV 8) ∧ D.φ (L.τ' v) = a then
        tr 8 (mmul 8 (ml_so8Gen (mx_lab (L.wQ D v)) A) (mom Γ Q v)) else 0) = 0) :
    HasHiggsWitness fs c := by
  let M := L.qmodel D hfs hff hD hu
  have hslot : ∀ v, M.slot v = L.slotQ D hfs hff hD hu v := fun _ => rfl
  have hnV : M.nV = L.nV := rfl
  have hw : ∀ v, M.w v = L.wQ D v := fun _ => rfl
  refine M.sp3_hasWitness H Q hne
    (M.nodeFlat_of_tr std (fun v hv h4 => by
      obtain ⟨h0, hF⟩ := L.s4Q_true h4; exact h4std v hv h0 hF) hstd ?_)
  intro a ha A hA
  by_cases hex : ∃ sn ∈ sns, D.φ (L.τ' (sn.c 0)) = a
  · obtain ⟨sn, hm, hsa⟩ := hex
    obtain ⟨hne, hnd, hlt, hiff, hng, hgen⟩ := hsn sn hm
    have hc0 := c0_mem' sn hne
    have hc0r := (hiff _ (hlt _ hc0)).mp hc0
    have hc0n := L.τ'_lt (hlt _ hc0) (L.real_hr hc0r.1)
    have hng' : ng (fs.getD a .G2) ≤ sn.ng := by
      rw [← hsa]; exact hng _ (mem_kindFacs (D.kind _ hc0n _ (self_mem_nodeFacs _)))
    have e1 : (fsum M.nV fun v => if M.slot v = a ∧ std v = false then
          tr (Γ.dim v) (mmul (Γ.dim v) (M.Pi v A) (mom Γ Q v)) else 0) =
        fsum M.nV (fun v => if v ∈ sn.cs then
          tr (Γ.dim v) (mmul (Γ.dim v) (M.Pi v A) (mom Γ Q v)) else 0) := by
      refine fsum_congr _ fun v hv => ?_
      have hiv : (M.slot v = a ∧ std v = false) ↔ v ∈ sn.cs := by
        rw [hslot]
        constructor
        · rintro ⟨hsl, hs⟩
          rcases L.slot_cases D hfs hff hD hu hv with ⟨hr, he, hn⟩ | ⟨_, he⟩ | ⟨h0, hF⟩
          · exact (hiff v hv).mpr ⟨hr, hs, D.φ_inj hn hc0n (by rw [← he, hsl, hsa])⟩
          · rw [he] at hsl; omega
          · rw [h4std v hv h0 hF] at hs; exact absurd hs (by decide)
        · intro hvm
          obtain ⟨hr, hs, hτ⟩ := (hiff v (hlt v hvm)).mp hvm
          exact ⟨by rw [L.slotQ_real D hfs hff hD hu (L.real_hr hr), hτ, hsa], hs⟩
      by_cases h : M.slot v = a ∧ std v = false
      · rw [if_pos h, if_pos (hiv.mp h)]
      · rw [if_neg h, if_neg (fun hm => h (hiv.mpr hm))]
    rw [e1, QModel.fsum_mem_list _ sn.cs M.nV hnd (fun x hx => hlt x hx)]
    rw [← hsflat sn hm A (by omega)]
    unfold SNode.F
    refine fsum_congr _ fun i hi => ?_
    have hci : sn.c i ∈ sn.cs := by
      show sn.cs.getD i 0 ∈ sn.cs
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
    have hcl := hlt _ hci
    have hcr := ((hiff _ hcl).mp hci).1
    have hg := hgen i hi
    have hrole := L.real_role D hfs hcl hcr
    refine tr_congr (mmul_congr ?_ (MEq.refl _ _ _))
    revert hg
    cases hMr : roleM (L.ρ' (sn.c i)) with
    | none => intro hg; exact hg.elim
    | some Mo =>
      intro hg
      have hirr := tk_irrep_role hrole hMr
      have hN : nodeM fs (M.slot (sn.c i)) (M.w (sn.c i)) = Mo := by
        rw [hslot, hw, L.slotQ_real D hfs hff hD hu (L.real_hr hcr)]
        unfold nodeM
        rw [if_pos (D.φ_lt (L.τ'_lt hcl (L.real_hr hcr))), hirr]; rfl
      have hgA : MEq (Γ.dim (sn.c i)) (Γ.dim (sn.c i)) (Mo.gen A) (sn.gen i A) :=
        fun r hr t ht => (hg A (by omega) r hr t ht).symm
      unfold QModel4.Pi SNode.pi
      rw [hN]
      cases Γ.so (sn.c i)
      · simp only [Bool.false_eq_true, if_false]
        exact mmul_congr (fun r hr t ht => hgA t ht r hr) (MEq.refl _ _ _)
      · simp only [if_true]; exact hgA
  · -- only `soV 8` nodes are non-standard at `a`
    have hterm : ∀ v < M.nV, (if M.slot v = a ∧ std v = false then
        tr (Γ.dim v) (mmul (Γ.dim v) (M.Pi v A) (mom Γ Q v)) else 0) =
        if (L.real v = true ∧ std v = false ∧ v < L.P.nV ∧ L.P.ρ v = .soV 8) ∧
          D.φ (L.τ' v) = a then
          tr 8 (mmul 8 (ml_so8Gen (mx_lab (L.wQ D v)) A) (mom Γ Q v)) else 0 := by
      intro v hv
      rw [hslot]
      by_cases hc : (L.real v = true ∧ std v = false ∧ v < L.P.nV ∧ L.P.ρ v = .soV 8) ∧
          D.φ (L.τ' v) = a
      · obtain ⟨⟨hr, hs, hP, hρ⟩, hfa⟩ := hc
        have hsl := L.slotQ_real D hfs hff hD hu (L.real_hr hr)
        rw [if_pos ⟨by rw [hsl, hfa], hs⟩, if_pos ⟨⟨hr, hs, hP, hρ⟩, hfa⟩]
        have hn := L.τ'_lt hv (L.real_hr hr)
        have hρ' : L.ρ' v = .soV 8 := by unfold ρ'; rw [if_pos hP]; exact hρ
        have m := L.real_role D hfs hv hr
        rw [hρ'] at m
        have h4 := (mx_soV8 m).1
        have hA64 : A < 64 := by rw [← hfa, h4] at hA; exact hA
        have hsd := L.P.sd v hP (L.real_hr hr hP)
        rw [hρ] at hsd
        simp only [cov_roleSD, Option.some.injEq, Prod.mk.injEq] at hsd
        have hso : Γ.so v = true := hsd.1.symm
        have hd8 : Γ.dim v = 8 := hsd.2.symm
        rw [hd8]
        refine tr_congr (mmul_congr ?_ (MEq.refl _ _ _))
        unfold QModel4.Pi
        rw [if_pos hso, hslot, hsl, hw]
        rw [h4] at m
        exact mx_gen (D.φ_lt hn) h4 m A
      · rw [if_neg hc]
        refine if_neg ?_
        rintro ⟨hsl, hs⟩
        rcases L.slot_cases D hfs hff hD hu hv with ⟨hr, he, _⟩ | ⟨_, he⟩ | ⟨h0, hF⟩
        · rcases hcov v hv hr hs with ⟨sn, hm, hvm⟩ | ⟨hP, hρ⟩
          · obtain ⟨_, _, _, hiff, _, _⟩ := hsn sn hm
            have hτ := ((hiff v hv).mp hvm).2.2
            exact hex ⟨sn, hm, by rw [← hτ, ← he, hsl]⟩
          · exact hc ⟨⟨hr, hs, hP, hρ⟩, by rw [← he, hsl]⟩
        · rw [he] at hsl; omega
        · rw [h4std v hv h0 hF] at hs; exact absurd hs (by decide)
    rw [fsum_congr _ hterm]
    by_cases h64 : A < 64
    · exact hmix a ha A h64
    · refine fsum_eq_zero _ fun v hv => if_neg ?_
      rintro ⟨⟨hr, _, hP, hρ⟩, hfa⟩
      have hρ' : L.ρ' v = .soV 8 := by unfold ρ'; rw [if_pos hP]; exact hρ
      have m := L.real_role D hfs hv hr
      rw [hρ'] at m
      have h4 := (mx_soV8 m).1
      rw [← hfa, h4] at hA; exact h64 hA

/-- **Split witness with `SO(4)` nodes, frame-converted moment invariant.** -/
theorem sp3_split4Mom {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hD : D.ResEq)
    {std : Nat → Bool} {sns : List SNode} (W : ExWitness Γ std sns)
    (hsn : ∀ sn ∈ sns, L.SnOK4 std sn) (hcsN : ∀ sn ∈ sns, ∀ v ∈ sn.cs, v < L.P.nV)
    (hcov : ∀ v < L.nV, L.real v = true → std v = false → ∃ sn ∈ sns, v ∈ sn.cs)
    (h8 : ∀ v < L.P.nV, L.P.is8 v = true → std v = true)
    (h4std : ∀ v < L.nV, L.P.nV ≤ v → L.isF v = false → std v = true)
    (T : Nat → Nat → Mat GI)
    (htr : ∀ e < Γ.ne, L.s8 e = true → ∀ l A, A < 64 →
      tr 8 (mmul 8 (ml_so8Gen l A) (soC (Γ.dim (Γ.esp e)) (T e l))) =
        tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (Γ.dim (Γ.esp e)) (W.Q e))))
    (hsp : ∀ e < Γ.ne, L.s8 e = true → ∀ l, ∀ a < Γ.dim (Γ.esp e), ∀ b < Γ.dim (Γ.esp e),
      spC 8 (T e l) a b = spC 8 (W.Q e) a b)
    (hT : ∀ e < Γ.ne, L.s8 e = false → ∀ l, T e l = W.Q e)
    {u : Nat} {es : List Nat} (hes : es ≠ [])
    (hesu : ∀ e ∈ es, e < L.n₀ ∧ L.s8 e = true ∧ Γ.eso e = u)
    (hne0 : sp3Inv Γ (RHom.id GI) (fun _ => 0) (es.map fun e => ((⟨e, true⟩ : Step), [(⟨e, false⟩ : Step)]))
      W.Q ≠ 0) :
    HasHiggsWitness fs c := by
  let lab : Nat → Nat := fun e => mx_lab (wAt (D.hyp (L.P.σ e)) (D.φ (L.P.τ (Γ.eso e))))
  let Q : Config GI := fun e => T e (lab e)
  let std' : Nat → Bool := fun v => if v < L.P.nV then std v
    else if v < L.P.nV + L.n₀ then !L.s8 (v - L.P.nV) else std (v - L.n₀)
  have hQ1 : ∀ e < Γ.ne, L.s8 e = false → Q e = W.Q e := fun e he hs => hT e he hs _
  have hQsp : ∀ e < Γ.ne, ∀ a < Γ.dim (Γ.esp e), ∀ b < Γ.dim (Γ.esp e),
      spC (L.sQ.dim (L.sQ.eso e)) (Q e) a b = spC (Γ.dim (Γ.eso e)) (W.Q e) a b := by
    intro e he a ha b hb
    by_cases h0 : e < L.n₀
    · rw [(L.sQ_ord h0).1]
      cases hs : L.s8 e
      · simp only [Bool.false_eq_true, if_false]
        have h8' : L.P.is8 (Γ.eso e) = false := by rw [← L.s8_of h0]; exact hs
        rw [(L.sQ_old (L.P_bnd h0).1).2, h8', hQ1 e he hs]; rfl
      · simp only [if_true]
        rw [(L.sQ_copy e h0).2, hs, (L.is8_so (L.P_bnd h0).1 (L.s8_true hs).2).2]
        exact hsp e he hs _ a ha b hb
    · rw [(L.sQ_four he (by omega)).1, (L.sQ_hi (L.e_so e he (by omega)).1).2,
        hQ1 e he (by simp [s8, h0])]
  have hsP : L.split.P.nV = L.P.nV + L.n₀ := rfl
  have hreal : ∀ v, L.split.real v = if v < L.P.nV + L.n₀ then !L.vS v else L.isF (v - L.n₀) :=
    fun _ => rfl
  have hτ' : ∀ v, L.split.τ' v = if v < L.P.nV + L.n₀ then L.τS v else L.τ4 (v - L.n₀) :=
    fun _ => rfl
  refine L.split.sp3_exWitnessMixAdj D hfs hff hD (L.split_uni D hfs) (std := std') (sns := sns) Q
    (a₀ := D.φ (L.P.τ u)) (ws := es.map fun e => ((⟨e, true⟩ : Step), [(⟨e, false⟩ : Step)]))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the walks
    refine L.split.sp3_walks4 D hfs hff hD (L.split_uni D hfs) (by simpa using hes) ?_ ?_ ?_
    · intro w hw
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
      have h0 := (hesu e he).1
      refine ⟨by rw [sQ_ne]; exact L.take_lt h0, fun t ht => ?_⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
      subst ht; rw [sQ_ne]; exact L.take_lt h0
    · intro w hw
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
      simp [Closed, Chain, Step.src, Step.tgt, lastTgt]
    · intro w hw
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
      obtain ⟨h0, hs8, hu⟩ := hesu e he
      have hl : ¬ (L.P.nV + e < L.P.nV) := by omega
      have hl2 : L.P.nV + e < L.P.nV + L.n₀ := by omega
      have hsrc : Step.src L.sQ (⟨e, true⟩ : Step) = L.P.nV + e := by
        simp only [Step.src, if_true]; rw [(L.sQ_ord h0).1, hs8]; rfl
      rw [hsrc]
      refine ⟨by rw [hsP]; exact hl2, ?_, ?_, ?_⟩
      · rw [hreal, if_pos hl2]; simp [vS, hl, hs8]
      · show L.ρS _ = _; simp [ρS, hl]
      · rw [hτ', if_pos hl2]; simp [τS, hl, hu]
  · -- the invariant
    have hZ : ∀ (q : OSQ) (Q' : Config GI) (e : Nat), q.so (q.esp e) = false →
        Zw q Q' ⟨e, true⟩ [⟨e, false⟩] = soC (q.dim (q.esp e)) (Q' e) := by
      intro q Q' e hsp
      simp only [Zw, X, Step.tgt, if_true, pm, Pf, hsp, Bool.false_eq_true, if_false]
      unfold soC; rw [mmul_assoc]
    have key : sp3Inv L.sQ (RHom.id GI) (fun v => mx_lab (L.split.wQ D v))
        (es.map fun e => ((⟨e, true⟩ : Step), [(⟨e, false⟩ : Step)])) Q =
        sp3Inv Γ (RHom.id GI) (fun _ => 0)
          (es.map fun e => ((⟨e, true⟩ : Step), [(⟨e, false⟩ : Step)])) W.Q := by
      unfold sp3Inv
      rw [List.map_map, List.map_map]
      refine tr_congr (sp3Prod_map_meq es _ _ fun e he => ?_)
      obtain ⟨h0, hs8, hu⟩ := hesu e he
      have hb := L.P_bnd h0
      have hel := L.take_lt h0
      have hspS : L.sQ.so (L.sQ.esp e) = false := by
        rw [(L.sQ_ord h0).2, (L.sQ_old hb.2).1]; exact (L.wf.edge_types e hel).2
      have hdS : L.sQ.dim (L.sQ.esp e) = Γ.dim (Γ.esp e) := by
        rw [(L.sQ_ord h0).2, (L.sQ_old hb.2).2, L.esp_not8 hel hb.2]; rfl
      have hsrc : Step.src L.sQ (⟨e, true⟩ : Step) = L.P.nV + e := by
        simp only [Step.src, if_true]; rw [(L.sQ_ord h0).1, hs8]; rfl
      have hl2 : L.P.nV + e < L.P.nV + L.n₀ := by omega
      have hw : L.split.wQ D (L.P.nV + e) = wAt (D.hyp (L.P.σ e)) (D.φ (L.P.τ (Γ.eso e))) := by
        show (if L.P.nV + e < L.P.nV + L.n₀ then L.splitP.wt D (L.P.nV + e) else _) = _
        rw [if_pos hl2]
        show wAt (D.hyp (L.P.σ (L.repS (L.P.nV + e)))) (D.φ (L.τS (L.P.nV + e))) = _
        simp [repS, τS, show ¬ (L.P.nV + e < L.P.nV) by omega]
      intro p hp q hq
      show sp3K (RHom.id GI) (mx_lab (L.split.wQ D (Step.src L.sQ ⟨e, true⟩)))
          (Zw L.sQ Q ⟨e, true⟩ [⟨e, false⟩]) p q =
        sp3K (RHom.id GI) 0 (Zw Γ W.Q ⟨e, true⟩ [⟨e, false⟩]) p q
      rw [hsrc, hw, hZ _ _ e hspS, hZ _ _ e (L.wf.edge_types e hel).2, hdS]
      exact htr e hel hs8 _ (8 * p + q) (by omega)
    rw [key]; exact hne0
  · -- standard nodes
    intro v hv hs r hr t ht
    change v < L.nV + L.n₀ at hv
    by_cases hl : v < L.P.nV
    · have hs' : std v = true := by simpa [std', hl] using hs
      rw [(L.sQ_old hl).2] at hr ht
      cases h8v : L.P.is8 v
      · rw [h8v] at hr ht
        simp only [Bool.false_eq_true, if_false] at hr ht
        cases hso : Γ.so v
        · rw [L.sQ_mom_sp hQsp hl hso hr ht]; exact W.flat v hs' r hr t ht
        · rw [L.sQ_mom_so hQ1 hl hso h8v]; exact W.flat v hs' r hr t ht
      · exact L.sQ_mom_8 hl h8v r t
    · by_cases hl2 : v < L.P.nV + L.n₀
      · obtain ⟨e, rfl⟩ : ∃ e, v = L.P.nV + e := ⟨v - L.P.nV, by omega⟩
        have he : e < L.n₀ := by omega
        have hs' : L.s8 e = false := by simpa [std', hl, hl2] using hs
        rw [L.sQ_mom_copy he, hs']; rfl
      · obtain ⟨w, rfl⟩ : ∃ w, v = w + L.n₀ := ⟨v - L.n₀, by omega⟩
        have hs' : std w = true := by
          have : std' (w + L.n₀) = std w := by simp [std', hl, hl2]
          rw [← this]; exact hs
        rw [(L.sQ_hi (by omega)).2] at hr ht
        rw [L.sQ_mom_hi hQ1 (by omega)]
        exact W.flat w hs' r hr t ht
  · -- special nodes
    intro sn hm k hk
    rw [← W.sflat sn hm k hk]
    unfold SNode.F
    refine fsum_congr _ fun i hi => ?_
    have hci : sn.c i ∈ sn.cs := by
      show sn.cs.getD i 0 ∈ sn.cs
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
    have hcl := hcsN sn hm _ hci
    have h8i := L.is8_false_of_ρ hcl (L.snOK4_not8 (hsn sn hm) hi)
    have hd : L.sQ.dim (sn.c i) = Γ.dim (sn.c i) := by rw [(L.sQ_old hcl).2, h8i]; rfl
    have hso : L.sQ.so (sn.c i) = Γ.so (sn.c i) := (L.sQ_old hcl).1
    have hpi : sn.pi L.sQ i k = sn.pi Γ i k := by unfold SNode.pi; rw [hso, hd]
    rw [hd, hpi]
    refine tr_congr (mmul_congr (MEq.refl _ _ _) ?_)
    intro r hr t ht
    cases hs : Γ.so (sn.c i)
    · exact L.sQ_mom_sp hQsp hcl hs hr ht
    · exact L.sQ_mom_so hQ1 hcl hs h8i r t
  · -- `SnOK4` for the split
    intro sn hm
    obtain ⟨hne, hnd, hlt, hiff, hng, hgen⟩ := hsn sn hm
    have hc0 := c0_mem' sn hne
    have hc0l := hcsN sn hm _ hc0
    have hτ0 : L.split.τ' (sn.c 0) = L.τ' (sn.c 0) := by
      rw [hτ', if_pos (by omega)]; unfold τS τ'; rw [if_pos hc0l, if_pos hc0l]
    refine ⟨hne, hnd, fun v hv => by have := hlt v hv; change v < L.nV + L.n₀; omega,
      fun v hv => ?_, by rw [hτ0]; exact hng, fun i hi => ?_⟩
    · change v < L.nV + L.n₀ at hv
      rw [hτ0]
      by_cases hl : v < L.P.nV
      · have hr : L.split.real v = (!(L.P.virt v || L.P.is8 v)) := by
          rw [hreal, if_pos (by omega)]; simp [vS, hl]
        have ht : L.split.τ' v = L.τ' v := by rw [hτ', if_pos (by omega)]; simp [τS, τ', hl]
        have hs : std' v = std v := by simp [std', hl]
        have hLr : L.real v = !L.P.virt v := by simp [real, hl]
        rw [hr, ht, hs, hiff v (by have := L.nV_le; omega), hLr]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨?_, h2, h3⟩
          have hvm : v ∈ sn.cs := (hiff v (by have := L.nV_le; omega)).mpr
            ⟨by rw [hLr]; exact h1, h2, h3⟩
          rw [L.is8_false_of_ρ hl (L.snOK4_mem_not8 (hsn sn hm) hvm)]
          simpa using h1
        · rintro ⟨h1, h2, h3⟩
          refine ⟨?_, h2, h3⟩
          revert h1; cases L.P.virt v <;> simp
      · constructor
        · intro hvm; exact absurd (hcsN sn hm v hvm) hl
        · rintro ⟨h1, h2, h3⟩
          exfalso
          by_cases hl2 : v < L.P.nV + L.n₀
          · rw [hreal, if_pos hl2] at h1
            simp only [vS, hl, if_false, Bool.not_not] at h1
            rw [hτ', if_pos hl2] at h3
            simp only [τS, hl, if_false] at h3
            obtain ⟨he, h8e⟩ := L.s8_true h1
            have hb := (L.P_bnd he).1
            have m := L.P.wt_role D hfs hb (L.P_virt_of_is8 h8e)
            rw [(L.P.is8_true h8e).2] at m
            have h4 := (mx_soV8 m).1
            have hc0r := ((hiff _ (hlt _ hc0)).mp hc0).1
            have hn4 := L.real_not_D4 D hfs (hlt _ hc0) hc0r
              (L.snOK4_not8 (hsn sn hm) (List.length_pos_iff.mpr hne))
            have : L.τ' (sn.c 0) = L.P.τ (sn.c 0) := by unfold τ'; rw [if_pos hc0l]
            rw [h3, this] at h4
            exact hn4 (by unfold τ'; rw [if_pos hc0l]; exact h4)
          · rw [hreal, if_neg hl2] at h1
            have hs : std' v = std (v - L.n₀) := by simp [std', hl, hl2]
            rw [hs] at h2
            rw [hτ', if_neg hl2] at h3
            have hw : v - L.n₀ < L.nV := by omega
            have hLr : L.real (v - L.n₀) = true := by
              simp only [real, show ¬ (v - L.n₀ < L.P.nV) by omega, if_false]; exact h1
            have hLt : L.τ' (v - L.n₀) = L.τ4 (v - L.n₀) := by
              simp [τ', show ¬ (v - L.n₀ < L.P.nV) by omega]
            have := (hiff (v - L.n₀) hw).mpr ⟨hLr, h2, by rw [hLt, h3]⟩
            have := hcsN sn hm _ this
            omega
    · have hci : sn.c i ∈ sn.cs := by
        show sn.cs.getD i 0 ∈ sn.cs
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
      have hcl := hcsN sn hm _ hci
      have h8i := L.is8_false_of_ρ hcl (L.snOK4_not8 (hsn sn hm) hi)
      have e1 : L.split.ρ' (sn.c i) = L.ρ' (sn.c i) := by
        show (if sn.c i < L.P.nV + L.n₀ then L.ρS (sn.c i) else .uspF 2) = _
        rw [if_pos (by omega)]; unfold ρS ρ'; rw [if_pos hcl, if_pos hcl]
      have e2 : L.sQ.dim (sn.c i) = Γ.dim (sn.c i) := by rw [(L.sQ_old hcl).2, h8i]; rfl
      have hg := hgen i hi
      show match roleM (L.split.ρ' (sn.c i)) with
        | some M => ∀ A < sn.ng, ∀ r < L.sQ.dim (sn.c i), ∀ t < L.sQ.dim (sn.c i),
            sn.gen i A r t = M.gen A r t
        | none => False
      rw [e1, e2]; exact hg
  · -- coverage
    intro v hv hr hs
    change v < L.nV + L.n₀ at hv
    by_cases hl : v < L.P.nV
    · rw [hreal, if_pos (by omega)] at hr
      simp only [vS, hl, if_true, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true'] at hr
      have hs' : std v = false := by simpa [std', hl] using hs
      exact Or.inl (hcov v (by have := L.nV_le; omega) (by simp [real, hl, hr.1]) hs')
    · by_cases hl2 : v < L.P.nV + L.n₀
      · rw [hreal, if_pos hl2] at hr
        right
        refine ⟨by rw [hsP]; exact hl2, ?_⟩
        show L.ρS v = .soV 8
        simp [ρS, hl]
      · exfalso
        rw [hreal, if_neg hl2] at hr
        have hs' : std (v - L.n₀) = false := by
          have : std' v = std (v - L.n₀) := by simp [std', hl, hl2]
          rw [← this]; exact hs
        obtain ⟨sn, hm, hvm⟩ := hcov (v - L.n₀) (by omega)
          (by simp only [real, show ¬ (v - L.n₀ < L.P.nV) by omega, if_false]; exact hr) hs'
        have := hcsN sn hm _ hvm
        omega
  · -- `SO(4)` nodes
    intro v hv h0 hF
    change v < L.nV + L.n₀ at hv
    change L.P.nV + L.n₀ ≤ v at h0
    change L.isF (v - L.n₀) = false at hF
    have : std' v = std (v - L.n₀) := by
      simp [std', show ¬ (v < L.P.nV) by omega, show ¬ (v < L.P.nV + L.n₀) by omega]
    rw [this]; exact h4std (v - L.n₀) (by omega) (by omega) hF
  · -- the mixed `SO(8)` F-terms
    intro a ha A hA
    let h : Nat → GI := fun e => if L.s8 e = true ∧ D.φ (L.P.τ (Γ.eso e)) = a then
      tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (Γ.dim (Γ.esp e)) (W.Q e))) else 0
    have step1 : ∀ v < L.split.nV, (if (L.split.real v = true ∧ std' v = false ∧
        v < L.split.P.nV ∧ L.split.P.ρ v = .soV 8) ∧ D.φ (L.split.τ' v) = a then
        tr 8 (mmul 8 (ml_so8Gen (mx_lab (L.split.wQ D v)) A) (mom L.sQ Q v)) else 0) =
        fsum Γ.ne (fun e => if v = L.P.nV + e then h e else 0) := by
      intro v _
      by_cases hl : v < L.P.nV
      · rw [if_neg]
        · exact (fsum_eq_zero _ fun e _ => if_neg (by omega)).symm
        rintro ⟨⟨h1, _, _, h4⟩, _⟩
        rw [hreal, if_pos (by omega)] at h1
        simp only [vS, hl, if_true, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true'] at h1
        change L.ρS v = .soV 8 at h4
        simp only [ρS, hl, if_true] at h4
        have : L.P.is8 v = true := by unfold LPat.is8; rw [h1.1, h4]; rfl
        rw [h1.2] at this; exact absurd this (by decide)
      · by_cases hl2 : v < L.P.nV + L.n₀
        · obtain ⟨e, rfl⟩ : ∃ e, v = L.P.nV + e := ⟨v - L.P.nV, by omega⟩
          have he : e < L.n₀ := by omega
          rw [fsum_single (L.take_lt he) (fun e' _ h' => if_neg (by omega)), if_pos rfl]
          have hr : L.split.real (L.P.nV + e) = L.s8 e := by
            rw [hreal, if_pos hl2]; simp [vS, hl]
          have hs : std' (L.P.nV + e) = !L.s8 e := by simp [std', hl, hl2]
          have ht : L.split.τ' (L.P.nV + e) = L.P.τ (Γ.eso e) := by
            rw [hτ', if_pos hl2]; simp [τS, hl]
          have hρ : L.split.P.ρ (L.P.nV + e) = .soV 8 := by
            show L.ρS _ = _; simp [ρS, hl]
          have hw : L.split.wQ D (L.P.nV + e) = wAt (D.hyp (L.P.σ e)) (D.φ (L.P.τ (Γ.eso e))) := by
            show (if L.P.nV + e < L.P.nV + L.n₀ then L.splitP.wt D (L.P.nV + e) else _) = _
            rw [if_pos hl2]
            show wAt (D.hyp (L.P.σ (L.repS (L.P.nV + e)))) (D.φ (L.τS (L.P.nV + e))) = _
            simp [repS, τS, hl]
          rw [hr, hs, ht, hρ, hw]
          cases hse : L.s8 e
          · simp [h, hse]
          · simp only [Bool.not_true, true_and, and_true]
            show _ = h e
            simp only [h, hse, true_and]
            by_cases hfa : D.φ (L.P.τ (Γ.eso e)) = a
            · rw [if_pos ⟨hl2, hfa⟩, if_pos hfa]
              have hmc : mom L.sQ Q (L.P.nV + e) = soC (Γ.dim (Γ.esp e)) (Q e) := by
                funext r t; rw [L.sQ_mom_copy he, hse]; rfl
              rw [hmc]
              exact htr e (L.take_lt he) hse _ A hA
            · rw [if_neg (fun h' => hfa h'.2), if_neg hfa]
        · rw [if_neg]
          · refine (fsum_eq_zero _ fun e he => ?_).symm
            by_cases hv : v = L.P.nV + e
            · rw [if_pos hv]
              show (if L.s8 e = true ∧ _ then _ else _) = 0
              rw [if_neg]; rintro ⟨hs, _⟩; have := (L.s8_true hs).1; omega
            · rw [if_neg hv]
          rintro ⟨⟨_, _, h3, _⟩, _⟩
          rw [hsP] at h3; exact hl2 h3
    rw [fsum_congr _ step1, fsum_comm]
    have step2 : ∀ e < Γ.ne, fsum L.split.nV (fun v => if v = L.P.nV + e then h e else 0) = h e := by
      intro e he
      by_cases hlt : L.P.nV + e < L.split.nV
      · rw [fsum_single hlt (fun v _ hv => if_neg hv), if_pos rfl]
      · rw [fsum_eq_zero _ fun v hv => if_neg (by omega)]
        show 0 = (if L.s8 e = true ∧ _ then _ else _)
        rw [if_neg]
        rintro ⟨hs, _⟩
        have := (L.s8_true hs).1
        change ¬ (L.P.nV + e < L.nV + L.n₀) at hlt
        have := L.nV_le; omega
    rw [fsum_congr _ step2]
    have hz : fsum Γ.ne h = tr 8 (mmul 8 (ml_so8Gen 0 A) (fun r t => fsum Γ.ne (fun e =>
        (if L.s8 e = true ∧ D.φ (L.P.τ (Γ.eso e)) = a then soC (Γ.dim (Γ.esp e)) (W.Q e)
          else fun _ _ => 0) r t))) := by
      rw [mx_tr_fsum]
      refine fsum_congr _ fun e _ => ?_
      show (if _ then _ else _) = _
      split
      · rfl
      · rw [mx_tr_zero _ _ _ (fun _ _ _ _ => rfl)]
    rw [hz]
    refine mx_tr_zero _ _ _ (fun r hr t ht => ?_)
    have step3 : ∀ e < Γ.ne, (if L.s8 e = true ∧ D.φ (L.P.τ (Γ.eso e)) = a then
        soC (Γ.dim (Γ.esp e)) (W.Q e) else fun _ _ => (0 : GI)) r t =
        fsum L.P.nV (fun u => if Γ.eso e = u ∧ (L.P.is8 u = true ∧ D.φ (L.P.τ u) = a) then
          soC (Γ.dim (Γ.esp e)) (W.Q e) r t else 0) := by
      intro e he
      by_cases h0 : e < L.n₀
      · rw [fsum_single (p := Γ.eso e) (L.P_bnd h0).1 (fun u _ hu => if_neg
          (fun (h' : Γ.eso e = u ∧ _) => hu h'.1.symm))]
        rw [L.s8_of h0]
        by_cases hh : L.P.is8 (Γ.eso e) = true ∧ D.φ (L.P.τ (Γ.eso e)) = a
        · rw [if_pos hh, if_pos ⟨rfl, hh⟩]
        · rw [if_neg hh, if_neg (fun h' => hh h'.2)]
      · rw [if_neg (fun h' => by have := (L.s8_true h'.1).1; omega)]
        refine (fsum_eq_zero _ fun u hu => if_neg ?_).symm
        rintro ⟨hu', _⟩
        have := (L.e_so e he (by omega)).1; omega
    rw [fsum_congr _ step3, fsum_comm]
    refine fsum_eq_zero _ fun u hu => ?_
    by_cases hc : L.P.is8 u = true ∧ D.φ (L.P.τ u) = a
    · obtain ⟨hso, hd⟩ := L.is8_so hu hc.1
      have hm := W.flat u (h8 u hu hc.1) r (by rw [hd]; exact hr) t (by rw [hd]; exact ht)
      rw [mx_mom_so L.wf W.Q hso] at hm
      refine Eq.trans ?_ hm
      refine fsum_congr _ fun e _ => ?_
      by_cases hh : Γ.eso e = u
      · rw [if_pos ⟨hh, hc⟩, if_pos hh]
      · rw [if_neg (fun h' => hh h'.1), if_neg hh]
    · exact fsum_eq_zero _ fun e _ => if_neg (fun h' => hc h'.2)

end LPat4

end N2.HU
