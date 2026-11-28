import N2Classification.Higgsless.Cover.ChTrunk6

/-!
# Mixed trunk insertion along a weak embedding (`chm_`)

`chm_trunk_witness4X`: the mixed analogue of `ch_trunk_witness4X` (`Cover/ChTrunk4.lean`).  A base
pattern (`LPat4`) on `trunk ea eb 0` with the insertion edge `e₀`, an `ExWitness` whose walk runs
along `e₀`, standard `soV 8` nodes, transports of the `SO(8)` edges and `Q₀ e₀` in the common
equaliser of the three `8`s give a Higgs witness of **every** realisation (any `8`s at every
`SO(8)` factor) of every skeleton `t` receiving `trunk ea eb (2K)` through a weak embedding.
The proof is that of `th3_trunk_witness4X` (`Mixed/Split4X.lean`) with the lifted pattern
transported by `LPat4.fbmap4`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxHeartbeats 4000000

/-- **Split witness along a weak embedding.** -/
theorem LPat4.mx_split4X_fb {s t : Skeleton} {Γ : OSQ} (L : LPat4 s Γ) (M : FbEmb s t)
    (hfl : ∀ e < Γ.ne, L.n₀ ≤ e → M.fl (L.σ4 e) = false)
    {fs : List Factor} {c : List SHyper} (D : RealData t fs c)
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
    HasHiggsWitness fs c :=
  (L.fbmap4 M hfl).mx_split4X D hfs hff hD W (fun sn h => LPat4.fbmap4_snOK (hsn sn h)) hcov h8
    h4std T htr hsp hT he₀ hT₀ hinv

/-- **Mixed trunk insertion along a weak embedding**, patterns with `SO(4)` nodes, special copies
anywhere. -/
theorem chm_trunk_witness4X {ea eb t : Skeleton} {G : OSQ} {L0 : LPat4 (trunk ea eb 0) G} {e0 : Nat}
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
    (K : Nat) (M : FbEmb (trunk ea eb (2 * K)) t)
    (hfl : ∀ e < G.ne, L0.n₀ ≤ e → M.fl (th3_shE ea.edges.length (2 * K) (L0.σ4 e)) = false)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes t fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  have hinv0 : wtrace G W.Q ⟨e0, true⟩ [⟨e0, false⟩, ⟨e0, true⟩, ⟨e0, false⟩] ≠ 0 := by
    have := W.ne; rw [hws, hwss] at this; exact this
  have he0 := I.he0n
  cases K with
  | zero =>
    let M0 : FbEmb (trunk ea eb 0) t := M
    have hfl0 : ∀ e < G.ne, L0.n₀ ≤ e → M0.fl (L0.σ4 e) = false := by
      intro e he h0; have := hfl e he h0; rwa [ch_shE0] at this
    exact L0.mx_split4X_fb M0 hfl0 D hfs hff hD W hsn hcov h8 h4std T htr hsp hT he0 hT0 hinv0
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
    have hfl' : ∀ e < (th3_Q4 L0 e0 (k + 1)).ne, L'.n₀ ≤ e → M.fl (L'.σ4 e) = false := by
      intro e he h0
      rw [th3_Q4_ne] at he
      change L0.n₀ + 2 * (k + 1) ≤ e at h0
      show M.fl (th3_shE ea.edges.length (2 * (k + 1)) (L0.σ4 (e - 2 * (k + 1)))) = false
      exact hfl _ (by omega) (by omega)
    refine L'.mx_split4X_fb M hfl' D hfs hff hD W' (fun sn' hm' => by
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
