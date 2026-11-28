import N2Classification.Higgsless.Mixed.TrunkIns4

/-!
# Split and trunk insertion with special copies at the extra (`SO(4)`-side) nodes (`r6_`)

`LPat4.mx_split4` and `th3_trunk_witness4` ask the special nodes' copies to be ordinary pattern
nodes (`hcsN`).  The `Spin(5)` node `USp(4)_c` of end `#37` has its `USp(4)` copy only on the
`SO(4)` edge, i.e. at an extra node (`isF`).  Here the copies move with the nodes
(`SNode.shc`): `LPat4.mx_split4X`, `th3_trunk_witness4X` (no `hcsN`).
-/

namespace N2.HW

/-- A special node with its copies moved by `f`. -/
def SNode.shc (sn : SNode) (f : Nat → Nat) : SNode := ⟨sn.cs.map f, sn.ng, sn.gen⟩

theorem SNode.shc_len (sn : SNode) (f : Nat → Nat) : (sn.shc f).cs.length = sn.cs.length := by
  simp [SNode.shc]

theorem SNode.shc_c (sn : SNode) (f : Nat → Nat) {i : Nat} (hi : i < sn.cs.length) :
    (sn.shc f).c i = f (sn.c i) := by
  show (sn.cs.map f).getD i 0 = f (sn.cs.getD i 0)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi]; rfl

theorem SNode.shc_F {q q' : OSQ} {Q Q' : Config GI} (sn : SNode) (f : Nat → Nat)
    (h : ∀ i < sn.cs.length, q'.so (f (sn.c i)) = q.so (sn.c i) ∧
      q'.dim (f (sn.c i)) = q.dim (sn.c i) ∧
      ∀ a < q.dim (sn.c i), ∀ b < q.dim (sn.c i), mom q' Q' (f (sn.c i)) a b = mom q Q (sn.c i) a b)
    (k : Nat) : (sn.shc f).F q' Q' k = sn.F q Q k := by
  unfold SNode.F
  rw [SNode.shc_len]
  refine fsum_congr _ fun i hi => ?_
  obtain ⟨h1, h2, h3⟩ := h i hi
  have hc := sn.shc_c f hi
  have hpi : (sn.shc f).pi q' i k = sn.pi q i k := by
    unfold SNode.pi; rw [hc, h1, h2]; try rfl
  rw [hpi, hc, h2]
  refine tr_congr (mmul_congr (MEq.refl _ _ _) ?_)
  intro r hr t ht; exact h3 r hr t ht

end N2.HW

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

namespace LPat4
variable {s : Skeleton} {Γ : OSQ} (L : LPat4 s Γ)

/-- **Split witness with `SO(4)` nodes**, special copies anywhere (the copies at the `SO(4)`/extra
nodes move with them: `SNode.shc L.shN`). -/
theorem mx_split4X {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hD : D.ResEq)
    {std : Nat → Bool} {sns : List SNode} (W : ExWitness Γ std sns)
    (hsn : ∀ sn ∈ sns, L.SnOK4 std sn)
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
    {e₀ : Nat} (he₀ : e₀ < L.n₀) (hT₀ : ∀ l, T e₀ l = W.Q e₀)
    (hinv : wtrace Γ W.Q ⟨e₀, true⟩ [⟨e₀, false⟩, ⟨e₀, true⟩, ⟨e₀, false⟩] ≠ 0) :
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
  refine L.split.exWitnessMix D hfs hff hD (L.split_uni D hfs) (std := std') (sns := sns.map (SNode.shc · L.shN)) Q
    (e₀ := e₀) (by rw [sQ_ne]; exact L.take_lt he₀) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the invariant
    have hq : Q e₀ = W.Q e₀ := hT₀ _
    have hb := L.P_bnd he₀
    have ty := L.wf.edge_types e₀ (L.take_lt he₀)
    have d1 : L.sQ.dim (L.sQ.eso e₀) = Γ.dim (Γ.eso e₀) ∧ L.sQ.so (L.sQ.eso e₀) = Γ.so (Γ.eso e₀) := by
      rw [(L.sQ_ord he₀).1]
      cases hs : L.s8 e₀
      · have h8' : L.P.is8 (Γ.eso e₀) = false := by rw [← L.s8_of he₀]; exact hs
        simp only [Bool.false_eq_true, if_false]
        rw [(L.sQ_old hb.1).2, (L.sQ_old hb.1).1, h8']; exact ⟨rfl, rfl⟩
      · simp only [if_true]
        rw [(L.sQ_copy e₀ he₀).1, (L.sQ_copy e₀ he₀).2, hs,
          (L.is8_so hb.1 (L.s8_true hs).2).2, ty.1]; exact ⟨rfl, rfl⟩
    have d2 : L.sQ.dim (L.sQ.esp e₀) = Γ.dim (Γ.esp e₀) ∧ L.sQ.so (L.sQ.esp e₀) = Γ.so (Γ.esp e₀) := by
      rw [(L.sQ_ord he₀).2, (L.sQ_old hb.2).2, (L.sQ_old hb.2).1,
        L.esp_not8 (L.take_lt he₀) hb.2]; exact ⟨rfl, rfl⟩
    have hag : ∀ t ∈ (⟨e₀, true⟩ : Step) :: [⟨e₀, false⟩, ⟨e₀, true⟩, ⟨e₀, false⟩],
        StepAgree L.sQ Γ Q W.Q t := by
      intro t ht
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;>
        exact ⟨hq, by simp only [Step.src, Step.tgt, if_true, Bool.false_eq_true, if_false,
          d1.1, d1.2, d2.1, d2.2, and_self]⟩
    rw [wtrace_congr2 _ _ _ _ _ _ hag]
    exact hinv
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
    intro sn' hm' k hk
    obtain ⟨sn, hm, rfl⟩ := List.mem_map.mp hm'
    rw [SNode.shc_F (q := Γ) (Q := W.Q) sn L.shN ?_ k]
    · exact W.sflat sn hm k hk
    intro i hi
    have hci : sn.c i ∈ sn.cs := by
      show sn.cs.getD i 0 ∈ sn.cs
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
    by_cases hcl : sn.c i < L.P.nV
    · have h8i := L.is8_false_of_ρ hcl (L.snOK4_not8 (hsn sn hm) hi)
      have hsh : L.shN (sn.c i) = sn.c i := by unfold shN; rw [if_pos hcl]
      rw [hsh]
      refine ⟨(L.sQ_old hcl).1, by rw [(L.sQ_old hcl).2, h8i]; rfl, fun a ha b hb => ?_⟩
      cases hs : Γ.so (sn.c i)
      · exact L.sQ_mom_sp hQsp hcl hs ha hb
      · exact L.sQ_mom_so hQ1 hcl hs h8i a b
    · have hsh : L.shN (sn.c i) = sn.c i + L.n₀ := by unfold shN; rw [if_neg hcl]
      rw [hsh]
      exact ⟨(L.sQ_hi (by omega)).1, (L.sQ_hi (by omega)).2,
        fun a _ b _ => L.sQ_mom_hi hQ1 (by omega)⟩
  · -- `SnOK4` for the split
    intro sn' hm'
    obtain ⟨sn, hm, rfl⟩ := List.mem_map.mp hm'
    obtain ⟨hne, hnd, hlt, hiff, hng, hgen⟩ := hsn sn hm
    have hc0 := c0_mem' sn hne
    have shN_inj : ∀ x y, L.shN x = L.shN y → x = y := by
      intro x y; unfold shN; split <;> split <;> omega
    have hmem : ∀ v, v ∈ (SNode.shc sn L.shN).cs ↔ ∃ u ∈ sn.cs, L.shN u = v := by
      intro v; simp [SNode.shc]
    have hτsh : ∀ v, L.split.τ' (L.shN v) = L.τ' v := by
      intro v; unfold shN; split
      · rename_i hl; rw [hτ', if_pos (by omega)]; unfold τS τ'; rw [if_pos hl, if_pos hl]
      · rename_i hl; rw [hτ', if_neg (by omega)]; unfold τ'; rw [if_neg hl, Nat.add_sub_cancel]
    have hc0' : (SNode.shc sn L.shN).c 0 = L.shN (sn.c 0) :=
      sn.shc_c _ (List.length_pos_iff.mpr hne)
    have hτ0 : L.split.τ' ((SNode.shc sn L.shN).c 0) = L.τ' (sn.c 0) := by rw [hc0', hτsh]
    refine ⟨by simp [SNode.shc, hne], List.Pairwise.map L.shN (fun a b hab h => hab (shN_inj a b h)) hnd,
      fun v hv => ?_, fun v hv => ?_, by rw [hτ0]; exact hng, fun i hi => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := (hmem v).mp hv
      have := hlt u hu; change L.shN u < L.nV + L.n₀; unfold shN; split <;> omega
    · change v < L.nV + L.n₀ at hv
      rw [hτ0]
      by_cases hl : v < L.P.nV
      · have hvm : v ∈ (SNode.shc sn L.shN).cs ↔ v ∈ sn.cs := by
          rw [hmem]; constructor
          · rintro ⟨u, hu, h⟩
            have : u = v := by revert h; unfold shN; split <;> omega
            subst this; exact hu
          · intro h; exact ⟨v, h, by unfold shN; rw [if_pos hl]⟩
        have hr : L.split.real v = (!(L.P.virt v || L.P.is8 v)) := by
          rw [hreal, if_pos (by omega)]; simp [vS, hl]
        have ht : L.split.τ' v = L.τ' v := by rw [hτ', if_pos (by omega)]; simp [τS, τ', hl]
        have hs : std' v = std v := by simp [std', hl]
        have hLr : L.real v = !L.P.virt v := by simp [real, hl]
        rw [hvm, hr, ht, hs, hiff v (by have := L.nV_le; omega), hLr]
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
      · by_cases hl2 : v < L.P.nV + L.n₀
        · constructor
          · intro hvm
            obtain ⟨u, _, h⟩ := (hmem v).mp hvm
            revert h; unfold shN; split <;> omega
          · rintro ⟨h1, h2, h3⟩
            exfalso
            rw [hreal, if_pos hl2] at h1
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
            have : L.P.τ (Γ.eso (v - L.P.nV)) = L.τ' (sn.c 0) := h3
            rw [this] at h4
            exact hn4 h4
        · have hvm : v ∈ (SNode.shc sn L.shN).cs ↔ v - L.n₀ ∈ sn.cs := by
            rw [hmem]; constructor
            · rintro ⟨u, hu, h⟩
              have : u = v - L.n₀ := by revert h; unfold shN; split <;> omega
              subst this; exact hu
            · intro h; exact ⟨v - L.n₀, h, by unfold shN; rw [if_neg (by omega)]; omega⟩
          have hw : v - L.n₀ < L.nV := by omega
          have hr : L.split.real v = L.real (v - L.n₀) := by
            rw [hreal, if_neg hl2]; simp only [real, show ¬ (v - L.n₀ < L.P.nV) by omega, if_false]
          have ht : L.split.τ' v = L.τ' (v - L.n₀) := by
            rw [hτ', if_neg hl2]; simp only [τ', show ¬ (v - L.n₀ < L.P.nV) by omega, if_false]
          have hs : std' v = std (v - L.n₀) := by simp [std', hl, hl2]
          rw [hvm, hr, ht, hs]; exact hiff _ hw
    · have hci : sn.c i ∈ sn.cs := by
        have hi' : i < sn.cs.length := by simpa [SNode.shc] using hi
        show sn.cs.getD i 0 ∈ sn.cs
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; exact List.getElem_mem _
      have hi' : i < sn.cs.length := by simpa [SNode.shc] using hi
      have hci' : (SNode.shc sn L.shN).c i = L.shN (sn.c i) := sn.shc_c _ hi'
      have hg := hgen i hi'
      have hgg : (SNode.shc sn L.shN).gen = sn.gen := rfl
      by_cases hcl : sn.c i < L.P.nV
      · have h8i := L.is8_false_of_ρ hcl (L.snOK4_not8 (hsn sn hm) hi')
        have hsh : L.shN (sn.c i) = sn.c i := by unfold shN; rw [if_pos hcl]
        have e1 : L.split.ρ' (sn.c i) = L.ρ' (sn.c i) := by
          show (if sn.c i < L.P.nV + L.n₀ then L.ρS (sn.c i) else .uspF 2) = _
          rw [if_pos (by omega)]; unfold ρS ρ'; rw [if_pos hcl, if_pos hcl]
        have e2 : L.sQ.dim (sn.c i) = Γ.dim (sn.c i) := by rw [(L.sQ_old hcl).2, h8i]; rfl
        show match roleM (L.split.ρ' ((SNode.shc sn L.shN).c i)) with
          | some M => ∀ A < (SNode.shc sn L.shN).ng, ∀ r < L.sQ.dim ((SNode.shc sn L.shN).c i),
              ∀ t < L.sQ.dim ((SNode.shc sn L.shN).c i), (SNode.shc sn L.shN).gen i A r t = M.gen A r t
          | none => False
        rw [hci', hsh, e1, e2, hgg]; exact hg
      · have hsh : L.shN (sn.c i) = sn.c i + L.n₀ := by unfold shN; rw [if_neg hcl]
        have e1 : L.split.ρ' (sn.c i + L.n₀) = L.ρ' (sn.c i) := by
          show (if sn.c i + L.n₀ < L.P.nV + L.n₀ then L.ρS (sn.c i + L.n₀) else Role.uspF 2) = _
          rw [if_neg (by omega)]; unfold ρ'; rw [if_neg hcl]
        have e2 : L.sQ.dim (sn.c i + L.n₀) = Γ.dim (sn.c i) := (L.sQ_hi (by omega)).2
        show match roleM (L.split.ρ' ((SNode.shc sn L.shN).c i)) with
          | some M => ∀ A < (SNode.shc sn L.shN).ng, ∀ r < L.sQ.dim ((SNode.shc sn L.shN).c i),
              ∀ t < L.sQ.dim ((SNode.shc sn L.shN).c i), (SNode.shc sn L.shN).gen i A r t = M.gen A r t
          | none => False
        rw [hci', hsh, e1, e2, hgg]; exact hg
  · -- coverage
    intro v hv hr hs
    change v < L.nV + L.n₀ at hv
    by_cases hl : v < L.P.nV
    · rw [hreal, if_pos (by omega)] at hr
      simp only [vS, hl, if_true, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true'] at hr
      have hs' : std v = false := by simpa [std', hl] using hs
      obtain ⟨sn, hm, hvm⟩ := hcov v (by have := L.nV_le; omega) (by simp [real, hl, hr.1]) hs'
      exact Or.inl ⟨SNode.shc sn L.shN, List.mem_map_of_mem hm,
        by simp only [SNode.shc, List.mem_map]; exact ⟨v, hvm, by unfold shN; rw [if_pos hl]⟩⟩
    · by_cases hl2 : v < L.P.nV + L.n₀
      · rw [hreal, if_pos hl2] at hr
        right
        refine ⟨by rw [hsP]; exact hl2, ?_⟩
        show L.ρS v = .soV 8
        simp [ρS, hl]
      · rw [hreal, if_neg hl2] at hr
        have hs' : std (v - L.n₀) = false := by
          have : std' v = std (v - L.n₀) := by simp [std', hl, hl2]
          rw [← this]; exact hs
        obtain ⟨sn, hm, hvm⟩ := hcov (v - L.n₀) (by omega)
          (by simp only [real, show ¬ (v - L.n₀ < L.P.nV) by omega, if_false]; exact hr) hs'
        exact Or.inl ⟨SNode.shc sn L.shN, List.mem_map_of_mem hm,
          by simp only [SNode.shc, List.mem_map]
             exact ⟨v - L.n₀, hvm, by unfold shN; rw [if_neg (by omega)]; omega⟩⟩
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

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

section W4X
variable {ea eb : Skeleton} {G : OSQ} {L0 : LPat4 (trunk ea eb 0) G} {e0 : Nat}
  (I : th3_TkIns4 L0 e0) (K : Nat) (hK : 1 ≤ K)

/-- An `ExWitness` without its special nodes. -/
def r6_exDrop {Γ : OSQ} {std : Nat → Bool} {sns : List SNode} (W : ExWitness Γ std sns) :
    ExWitness Γ std [] :=
  ⟨W.Q, W.s, W.ss, W.flat, fun _ h => by simp at h, W.inΓ, W.closed, W.ne⟩

include I hK in
/-- **The lifted `ExWitness`**, special copies moved by `th3_sh4`. -/
def th3_W4X {std : Nat → Bool} {sns : List SNode} (W : ExWitness G std sns)
    (hws : W.s = ⟨e0, true⟩) (hwss : W.ss = [⟨e0, false⟩, ⟨e0, true⟩, ⟨e0, false⟩]) :
    ExWitness (th3_Q4 L0 e0 K) (th3_std4 L0 K std) (sns.map (SNode.shc · (th3_sh4 L0 K))) :=
  let W1 := th3_W4 I K hK (r6_exDrop W) hws hwss (fun _ h => by simp at h)
  { Q := W1.Q, s := W1.s, ss := W1.ss, flat := W1.flat, inΓ := W1.inΓ, closed := W1.closed,
    ne := W1.ne
    sflat := by
      intro sn' hm' k hk
      obtain ⟨sn, hm, rfl⟩ := List.mem_map.mp hm'
      show (SNode.shc sn (th3_sh4 L0 K)).F (th3_Q4 L0 e0 K) (th3_QK L0 e0 K W.Q) k = 0
      rw [SNode.shc_F (q := G) (Q := W.Q) sn (th3_sh4 L0 K) ?_ k]
      · exact W.sflat sn hm k hk
      intro i _
      refine ⟨(th3_sh4_so_dim L0 e0 K _).1, (th3_sh4_so_dim L0 e0 K _).2, fun a _ b _ => ?_⟩
      rw [th3_mom4 I K hK]
      unfold th3_sh4
      by_cases hl : sn.c i < L0.P.nV
      · simp only [hl, if_true]
      · simp only [hl, if_false, show ¬ (sn.c i + 2 * K < L0.P.nV) by omega,
          show ¬ (sn.c i + 2 * K < L0.P.nV + 2 * K) by omega, Nat.add_sub_cancel] }

theorem th3_snOK4X {std : Nat → Bool} {sn : SNode} (h : L0.SnOK4 std sn) :
    (th3_ins4 I K hK).SnOK4 (th3_std4 L0 K std) (SNode.shc sn (th3_sh4 L0 K)) := by
  obtain ⟨hne, hnd, hlt, hiff, hng, hgen⟩ := h
  have hc0 := LPat4.c0_mem' sn hne
  have sh_inj : ∀ x y, th3_sh4 L0 K x = th3_sh4 L0 K y → x = y := by
    intro x y; unfold th3_sh4; split <;> split <;> omega
  have hmem : ∀ v, v ∈ (SNode.shc sn (th3_sh4 L0 K)).cs ↔ ∃ u ∈ sn.cs, th3_sh4 L0 K u = v := by
    intro v; simp [SNode.shc]
  have hτsh : ∀ v, (th3_ins4 I K hK).τ' (th3_sh4 L0 K v) = th3_sh ea.nodes.length (2 * K) (L0.τ' v) := by
    intro v; unfold th3_sh4; split
    · rename_i hl
      show (if v < L0.P.nV + 2 * K then th3_τ L0.P K v else _) = _
      rw [if_pos (by omega), th3_τ_old K hl]; unfold LPat4.τ'; rw [if_pos hl]
    · rename_i hl
      show (if v + 2 * K < L0.P.nV + 2 * K then _ else
        th3_sh ea.nodes.length (2 * K) (L0.τ4 (v + 2 * K - 2 * K))) = _
      rw [if_neg (by omega), Nat.add_sub_cancel]; unfold LPat4.τ'; rw [if_neg hl]
  have hc0' : (SNode.shc sn (th3_sh4 L0 K)).c 0 = th3_sh4 L0 K (sn.c 0) :=
    sn.shc_c _ (List.length_pos_iff.mpr hne)
  have hτ0 : (th3_ins4 I K hK).τ' ((SNode.shc sn (th3_sh4 L0 K)).c 0) =
      th3_sh ea.nodes.length (2 * K) (L0.τ' (sn.c 0)) := by rw [hc0', hτsh]
  refine ⟨by simp [SNode.shc, hne], List.Pairwise.map (th3_sh4 L0 K) (fun a b hab h => hab (sh_inj a b h)) hnd,
    fun v hv => ?_, fun v hv => ?_, ?_, fun i hi => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (hmem v).mp hv
    have := hlt u hu; show th3_sh4 L0 K u < L0.nV + 2 * K; unfold th3_sh4; split <;> omega
  · change v < L0.nV + 2 * K at hv
    rw [hτ0]
    by_cases hl : v < L0.P.nV
    · have hvm : v ∈ (SNode.shc sn (th3_sh4 L0 K)).cs ↔ v ∈ sn.cs := by
        rw [hmem]; constructor
        · rintro ⟨u, hu, h⟩
          have : u = v := by revert h; unfold th3_sh4; split <;> omega
          subst this; exact hu
        · intro h; exact ⟨v, h, by unfold th3_sh4; rw [if_pos hl]⟩
      have hr : (th3_ins4 I K hK).real v = L0.real v := by
        show (if v < L0.P.nV + 2 * K then !th3_virt L0.P v else _) = _
        rw [if_pos (by omega), th3_virt_old hl]; unfold LPat4.real; rw [if_pos hl]
      have ht : (th3_ins4 I K hK).τ' v = th3_sh ea.nodes.length (2 * K) (L0.τ' v) := by
        show (if v < L0.P.nV + 2 * K then th3_τ L0.P K v else _) = _
        rw [if_pos (by omega), th3_τ_old K hl]; unfold LPat4.τ'; rw [if_pos hl]
      have hs : th3_std4 L0 K std v = std v := by simp [th3_std4, hl]
      rw [hvm, hr, ht, hs, hiff v (by have := L0.nV_le; omega)]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [h3]⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, th3_sh_inj h3⟩
    · by_cases hl2 : v < L0.P.nV + 2 * K
      · constructor
        · intro hvm
          obtain ⟨u, _, h⟩ := (hmem v).mp hvm
          revert h; unfold th3_sh4; split <;> omega
        · rintro ⟨_, h2, _⟩
          simp [th3_std4, hl, hl2] at h2
      · have hvm : v ∈ (SNode.shc sn (th3_sh4 L0 K)).cs ↔ v - 2 * K ∈ sn.cs := by
          rw [hmem]; constructor
          · rintro ⟨u, hu, h⟩
            have : u = v - 2 * K := by revert h; unfold th3_sh4; split <;> omega
            subst this; exact hu
          · intro h; exact ⟨v - 2 * K, h, by unfold th3_sh4; rw [if_neg (by omega)]; omega⟩
        have hs : th3_std4 L0 K std v = std (v - 2 * K) := by simp [th3_std4, hl, hl2]
        have hr : (th3_ins4 I K hK).real v = L0.real (v - 2 * K) := by
          show (if v < L0.P.nV + 2 * K then _ else L0.isF (v - 2 * K)) = _
          rw [if_neg hl2]; unfold LPat4.real; rw [if_neg (by omega)]
        have ht : (th3_ins4 I K hK).τ' v = th3_sh ea.nodes.length (2 * K) (L0.τ' (v - 2 * K)) := by
          show (if v < L0.P.nV + 2 * K then _ else _) = _
          rw [if_neg hl2]; unfold LPat4.τ'; rw [if_neg (by omega)]; rfl
        rw [hvm, hs, hr, ht, hiff (v - 2 * K) (by omega)]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [h3]⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, th3_sh_inj h3⟩
  · rw [hτ0]
    show ∀ f ∈ kindFacs (kindAt (trunk ea eb (2 * K)) (th3_sh _ _ _)), ng f ≤ sn.ng
    rw [th3_sh_kind]; exact hng
  · have hi' : i < sn.cs.length := by simpa [SNode.shc] using hi
    have hci' : (SNode.shc sn (th3_sh4 L0 K)).c i = th3_sh4 L0 K (sn.c i) := sn.shc_c _ hi'
    have hg := hgen i hi'
    have e1 : (th3_ins4 I K hK).ρ' (th3_sh4 L0 K (sn.c i)) = L0.ρ' (sn.c i) := by
      unfold th3_sh4; split
      · rename_i hcl
        show (if sn.c i < L0.P.nV + 2 * K then th3_ρ L0.P (sn.c i) else _) = _
        rw [if_pos (by omega), th3_ρ_old hcl]; unfold LPat4.ρ'; rw [if_pos hcl]
      · rename_i hcl
        show (if sn.c i + 2 * K < L0.P.nV + 2 * K then _ else Role.uspF 2) = _
        rw [if_neg (by omega)]; unfold LPat4.ρ'; rw [if_neg hcl]
    have e2 : (th3_Q4 L0 e0 K).dim (th3_sh4 L0 K (sn.c i)) = G.dim (sn.c i) :=
      (th3_sh4_so_dim L0 e0 K _).2
    show match roleM ((th3_ins4 I K hK).ρ' ((SNode.shc sn (th3_sh4 L0 K)).c i)) with
      | some M => ∀ A < (SNode.shc sn (th3_sh4 L0 K)).ng,
          ∀ r < (th3_Q4 L0 e0 K).dim ((SNode.shc sn (th3_sh4 L0 K)).c i),
          ∀ t < (th3_Q4 L0 e0 K).dim ((SNode.shc sn (th3_sh4 L0 K)).c i),
          (SNode.shc sn (th3_sh4 L0 K)).gen i A r t = M.gen A r t
      | none => False
    rw [hci', e1, e2]; exact hg

end W4X

/-- **Every even trunk, patterns with `SO(4)` nodes**, special copies anywhere. -/
theorem th3_trunk_witness4X {ea eb : Skeleton} {G : OSQ} {L0 : LPat4 (trunk ea eb 0) G} {e0 : Nat}
    (I : th3_TkIns4 L0 e0) {std : Nat → Bool} {sns : List SNode} (W : ExWitness G std sns)
    (hws : W.s = ⟨e0, true⟩) (hwss : W.ss = [⟨e0, false⟩, ⟨e0, true⟩, ⟨e0, false⟩])
    (hsn : ∀ sn ∈ sns, L0.SnOK4 std sn)
    (hcov : ∀ v < L0.nV, L0.real v = true → std v = false → ∃ sn ∈ sns, v ∈ sn.cs)
    (h8 : ∀ v < L0.P.nV, L0.P.is8 v = true → std v = true)
    (h4std : ∀ v < L0.nV, L0.P.nV ≤ v → L0.isF v = false → std v = true)
    (T : Nat → Nat → Mat GI)
    (htr : ∀ e < G.ne, L0.s8 e = true → ∀ l A, A < 64 →
      tr 8 (mmul 8 (ml_so8Gen l A) (soC (G.dim (G.esp e)) (T e l))) =
        tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (G.dim (G.esp e)) (W.Q e))))
    (hsp : ∀ e < G.ne, L0.s8 e = true → ∀ l, ∀ a < G.dim (G.esp e), ∀ b < G.dim (G.esp e),
      spC 8 (T e l) a b = spC 8 (W.Q e) a b)
    (hT : ∀ e < G.ne, L0.s8 e = false → ∀ l, T e l = W.Q e)
    (hT0 : ∀ l, T e0 l = W.Q e0)
    (hY : ∀ l A, A < 64 → tr 8 (mmul 8 (ml_so8Gen l A) (soC 6 (W.Q e0))) =
      tr 8 (mmul 8 (ml_so8Gen 0 A) (soC 6 (W.Q e0))))
    {L : Nat} (hL : L % 2 = 0) {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes (trunk ea eb L) fs c) : HasHiggsWitness fs c := by
  obtain ⟨K, rfl⟩ : ∃ K, L = 2 * K := ⟨L / 2, by omega⟩
  obtain ⟨D, hD⟩ := tk_realData hR
  have hinv0 : wtrace G W.Q ⟨e0, true⟩ [⟨e0, false⟩, ⟨e0, true⟩, ⟨e0, false⟩] ≠ 0 := by
    have := W.ne; rw [hws, hwss] at this; exact this
  have he0 := I.he0n
  cases K with
  | zero => exact L0.mx_split4X D hfs hff hD W hsn hcov h8 h4std T htr hsp hT he0 hT0 hinv0
  | succ k =>
    have hK : 1 ≤ k + 1 := by omega
    let W' := th3_W4X I (k + 1) hK W hws hwss
    let L' := th3_ins4 I (k + 1) hK
    have hQ' : W'.Q = th3_QK L0 e0 (k + 1) W.Q := rfl
    have hn := L0.n₀_le
    have htk : (G.take L0.n₀).ne = L0.n₀ := th3_takeG_ne
    let T' : Nat → Nat → Mat GI := fun e l =>
      if e < L0.n₀ + 2 * (k + 1) then mx_insT T W.Q e0 (G.take L0.n₀).ne e l else W.Q (e - 2 * (k + 1))
    have hdesp : ∀ e < L0.n₀ + 2 * (k + 1), (th3_Q4 L0 e0 (k + 1)).dim ((th3_Q4 L0 e0 (k + 1)).esp e) =
        if e < L0.n₀ then G.dim (G.esp e) else G.dim (G.esp e0) := by
      intro e he
      rw [(th3_Q4_lo L0 e0 (k + 1) he).2, (th3_Q4_old L0 e0 (k + 1) (th3_QP_bnd I (k + 1) hK he).2).2,
        mx_ins_dim_esp (k := k + 1) L0.P.wf I.I.he0 L0.P.bnd (by rw [insQ_ne, htk]; exact he), htk]
      by_cases hl : e < L0.n₀
      · rw [if_pos hl, if_pos hl, OSQ.take_esp hl]; rfl
      · rw [if_neg hl, if_neg hl, OSQ.take_esp he0]; rfl
    have hspAll : ∀ e < (G.take L0.n₀).ne, ∀ l, ∀ a < (G.take L0.n₀).dim ((G.take L0.n₀).esp e),
        ∀ b < (G.take L0.n₀).dim ((G.take L0.n₀).esp e), spC 8 (T e l) a b = spC 8 (W.Q e) a b := by
      intro e he l a ha b hb
      rw [htk] at he
      rw [OSQ.take_esp he] at ha hb
      cases hs : L0.s8 e
      · rw [hT e (by omega) hs l]
      · exact hsp e (by omega) hs l a ha b hb
    have hsp' := mx_ins_hsp (k := k + 1) L0.P.wf I.I.he0 L0.P.bnd W.Q T hspAll
    refine L'.mx_split4X D hfs hff hD W' (fun sn' hm' => by
        obtain ⟨sn, hm, rfl⟩ := List.mem_map.mp hm'
        exact th3_snOK4X I (k + 1) hK (hsn sn hm))
      ?_ ?_ ?_ T' ?_ ?_ ?_ (e₀ := e0) (show e0 < L0.n₀ + 2 * (k + 1) by omega) ?_ ?_
    · -- coverage
      intro v hv hr hs
      change v < L0.nV + 2 * (k + 1) at hv
      by_cases hl : v < L0.P.nV
      · have hr' : L0.real v = true := by
          have : L'.real v = L0.real v := by
            show (if v < L0.P.nV + 2 * (k + 1) then !th3_virt L0.P v else _) = _
            rw [if_pos (by omega), th3_virt_old hl]; unfold LPat4.real; rw [if_pos hl]
          rw [← this]; exact hr
        obtain ⟨sn, hm, hvm⟩ := hcov v (by have := L0.nV_le; omega) hr' (by simpa [th3_std4, hl] using hs)
        exact ⟨SNode.shc sn (th3_sh4 L0 (k + 1)), List.mem_map_of_mem hm,
          by simp only [SNode.shc, List.mem_map]; exact ⟨v, hvm, by unfold th3_sh4; rw [if_pos hl]⟩⟩
      · by_cases hl2 : v < L0.P.nV + 2 * (k + 1)
        · exfalso; simp [th3_std4, hl, hl2] at hs
        · have hs' : std (v - 2 * (k + 1)) = false := by simpa [th3_std4, hl, hl2] using hs
          have hr' : L0.real (v - 2 * (k + 1)) = true := by
            have : L'.real v = L0.isF (v - 2 * (k + 1)) := by
              show (if v < L0.P.nV + 2 * (k + 1) then _ else _) = _; rw [if_neg hl2]; rfl
            unfold LPat4.real; rw [if_neg (by omega), ← this]; exact hr
          obtain ⟨sn, hm, hvm⟩ := hcov _ (by omega) hr' hs'
          exact ⟨SNode.shc sn (th3_sh4 L0 (k + 1)), List.mem_map_of_mem hm,
            by simp only [SNode.shc, List.mem_map]
               exact ⟨v - 2 * (k + 1), hvm, by unfold th3_sh4; rw [if_neg (by omega)]; omega⟩⟩
    · -- `soV 8` nodes are standard
      intro v hv h8v
      change v < L0.P.nV + 2 * (k + 1) at hv
      by_cases hl : v < L0.P.nV
      · have : L'.P.is8 v = L0.P.is8 v := th3_is8_old I.I (k + 1) hK hl
        simp only [th3_std4, hl, if_true]; rw [this] at h8v; exact h8 v hl h8v
      · simp [th3_std4, hl, hv]
    · -- `SO(4)` nodes are standard
      intro v hv h0 hF
      change v < L0.nV + 2 * (k + 1) at hv
      change L0.P.nV + 2 * (k + 1) ≤ v at h0
      change L0.isF (v - 2 * (k + 1)) = false at hF
      simp only [th3_std4, show ¬ (v < L0.P.nV) by omega, show ¬ (v < L0.P.nV + 2 * (k + 1)) by omega,
        if_false]
      exact h4std _ (by omega) (by omega) hF
    · -- transports
      intro e he hs l A hA
      rw [th3_Q4_ne] at he
      have hl2 : e < L0.n₀ + 2 * (k + 1) := by
        by_cases h : e < L0.n₀ + 2 * (k + 1)
        · exact h
        · rw [th3_s8_hi I (k + 1) hK (by omega)] at hs; exact absurd hs (by decide)
      rw [hdesp e hl2, hQ']
      simp only [T', th3_QK, hl2, if_true]
      unfold mx_insT
      by_cases hl : e < L0.n₀
      · have hl' : e < (G.take L0.n₀).ne := by rw [htk]; exact hl
        rw [if_pos hl', if_pos hl, insC_old (q := G.take L0.n₀) W.Q hl']
        exact htr e (by omega) (by rw [← th3_s8_old I (k + 1) hK hl]; exact hs) l A hA
      · have hl' : ¬ e < (G.take L0.n₀).ne := by rw [htk]; exact hl
        rw [if_neg hl', if_neg hl]
        have hd6 : G.dim (G.esp e0) = 6 := by
          have := I.I.hd.2; rw [OSQ.take_esp he0] at this; exact this
        rw [hd6]
        obtain ⟨j, rfl⟩ : ∃ j, e = (G.take L0.n₀).ne + j := ⟨e - (G.take L0.n₀).ne, by omega⟩
        rw [insC_new (q := G.take L0.n₀) W.Q j]
        split
        · rw [soC_smul, mmul_smul_right, mmul_smul_right, QModel.tr_msmul, QModel.tr_msmul,
            hY l A hA]
        · exact hY l A hA
    · -- `USp` sides
      intro e he hs l a ha b hb
      rw [th3_Q4_ne] at he
      have hl2 : e < L0.n₀ + 2 * (k + 1) := by
        by_cases h : e < L0.n₀ + 2 * (k + 1)
        · exact h
        · rw [th3_s8_hi I (k + 1) hK (by omega)] at hs; exact absurd hs (by decide)
      have hd := hdesp e hl2
      rw [hQ']
      simp only [T', th3_QK, hl2, if_true]
      have hd2 : (insQ (G.take L0.n₀) e0 L0.P.nV (k + 1)).dim
          ((insQ (G.take L0.n₀) e0 L0.P.nV (k + 1)).esp e) =
          (th3_Q4 L0 e0 (k + 1)).dim ((th3_Q4 L0 e0 (k + 1)).esp e) := by
        rw [(th3_Q4_lo L0 e0 (k + 1) hl2).2,
          (th3_Q4_old L0 e0 (k + 1) (th3_QP_bnd I (k + 1) hK hl2).2).2]
      exact hsp' e (by rw [insQ_ne, htk]; exact hl2) l a (by rw [hd2]; exact ha) b
        (by rw [hd2]; exact hb)
    · -- unchanged edges
      intro e he hs l
      rw [th3_Q4_ne] at he
      rw [hQ']
      by_cases hl2 : e < L0.n₀ + 2 * (k + 1)
      · have hl : e < L0.n₀ := by
          by_cases h : e < L0.n₀
          · exact h
          · obtain ⟨j, rfl⟩ : ∃ j, e = L0.n₀ + j := ⟨e - L0.n₀, by omega⟩
            rw [th3_s8_new I (k + 1) hK (by omega)] at hs; exact absurd hs (by decide)
        rw [th3_s8_old I (k + 1) hK hl] at hs
        simp only [T', th3_QK, hl2, if_true]
        unfold mx_insT
        have hl' : e < (G.take L0.n₀).ne := by rw [htk]; exact hl
        rw [if_pos hl', insC_old (q := G.take L0.n₀) W.Q hl']
        exact hT e (by omega) hs l
      · simp only [T', th3_QK, hl2, if_false]
    · intro l
      rw [hQ']
      simp only [T', th3_QK, show e0 < L0.n₀ + 2 * (k + 1) by omega, if_true]
      unfold mx_insT
      have hl' : e0 < (G.take L0.n₀).ne := by rw [htk]; exact he0
      rw [if_pos hl', insC_old (q := G.take L0.n₀) W.Q hl']
      exact hT0 l
    · have := W'.ne
      exact this


end N2.HU
