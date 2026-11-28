import N2Classification.Higgsless.Cover.ADEDtilde
import N2Classification.Higgsless.Mixed.Insert

/-!
# Placement data of split `D̃` chain quivers, and trunk insertion (`dlf_`)

`DPl M b0 mx sp Γ std prs N φ ψ cp`: the quiver `Γ` (nodes `< N`) sits on `D̃_{M+4}`
(canonical numbering, `Cover/ADEDtilde.lean`): node `v ↦` pattern vertex `φ v`, edge `e ↦`
pattern edge `ψ e` (a bijection onto its image, ends respected), types `dtT b0 M`.  Node `v` is
ordinary (`cp v = 0`) or a copy of a mixed `SO(7)` pattern vertex (`mx`): the `7` (`cp v = 1`,
dimension `7`) or the `8_s` (`cp v = 2`, dimension `8`); the pairs `prs` are the special nodes
`⟨[7-copy, 8-copy], 49, ex_spin7mGen⟩`.  At a mixed vertex the edges on the `8`-copy are exactly
the pattern edges marked `sp`.  Ordinary nodes have dimension `≤ 4` on the path and `≤ 2` on
the leaves (padding into the actual ranks).

`dlf_DPl_ins`: trunk insertion (`insQ`) on an ordinary path edge `(i, i+1)` gives `DPl` on
`D̃_{M+2k+4}` (vertices beyond `i` shift by `2k`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- The mixed `SO(7)` special nodes of a list of copy pairs. -/
def dlf_sns (prs : List (Nat × Nat)) : List SNode := prs.map fun p => ⟨[p.1, p.2], 49, ex_spin7mGen⟩

/-- **Placement data** of a split `D̃` chain quiver. -/
structure DPl (M : Nat) (b0 : Bool) (mx sp : Nat → Bool) (Γ : OSQ) (std : Nat → Bool)
    (prs : List (Nat × Nat)) (N : Nat) (φ ψ cp : Nat → Nat) : Prop where
  wf : Γ.WF
  bnd : ∀ e < Γ.ne, Γ.eso e < N ∧ Γ.esp e < N
  ψlt : ∀ e < Γ.ne, ψ e < M + 4
  ψinj : ∀ e < Γ.ne, ∀ e' < Γ.ne, ψ e = ψ e' → e = e'
  ends : ∀ e < Γ.ne, pE (dtilde M) (ψ e) = (φ (Γ.eso e), φ (Γ.esp e)) ∨
    pE (dtilde M) (ψ e) = (φ (Γ.esp e), φ (Γ.eso e))
  ty : ∀ e < Γ.ne, dtT b0 M (φ (Γ.eso e)) = true ∧ dtT b0 M (φ (Γ.esp e)) = false
  φlt : ∀ v < N, φ v < M + 5
  inc : ∀ v < N, ∃ e < Γ.ne, Γ.eso e = v ∨ Γ.esp e = v
  std : ∀ v < N, std v = (cp v == 0)
  cpmx : ∀ v < N, cp v ≠ 0 → mx (φ v) = true
  mxcp : ∀ e < Γ.ne, mx (φ (Γ.eso e)) = true →
    cp (Γ.eso e) ≠ 0 ∧ (cp (Γ.eso e) = 2 ↔ sp (ψ e) = true)
  dim : ∀ v < N, (cp v = 0 → Γ.dim v ≤ if φ v ≤ M then 4 else 2) ∧
    (cp v = 1 → Γ.dim v = 7) ∧ (cp v = 2 → Γ.dim v = 8) ∧ cp v ≤ 2
  prOK : ∀ p ∈ prs, p.1 < N ∧ p.2 < N ∧ cp p.1 = 1 ∧ cp p.2 = 2 ∧
    ∀ w < N, (w = p.1 ∨ w = p.2) ↔ (cp w ≠ 0 ∧ φ w = φ p.1)
  cov : ∀ v < N, cp v ≠ 0 → ∃ p ∈ prs, v = p.1 ∨ v = p.2

/-! ## Trunk insertion -/

/-- Pattern vertex shift. -/
def dlf_sh (i k a : Nat) : Nat := if a ≤ i then a else a + 2 * k
/-- Pattern edge shift. -/
def dlf_shE (i k p : Nat) : Nat := if p < 4 + i then p else p + 2 * k

def dlf_iφ (φ : Nat → Nat) (N i k : Nat) (o : Bool) (v : Nat) : Nat :=
  if v < N then dlf_sh i k (φ v) else if o then i + 1 + (v - N) else i + 2 * k - (v - N)
def dlf_iψ (ψ : Nat → Nat) (n e0 i k : Nat) (o : Bool) (e : Nat) : Nat :=
  if e < n then (if e = e0 then (if o then 4 + i else 4 + i + 2 * k) else dlf_shE i k (ψ e))
  else if o then 5 + i + (e - n) else 3 + i + 2 * k - (e - n)
def dlf_icp (cp : Nat → Nat) (N v : Nat) : Nat := if v < N then cp v else 0
def dlf_imx (mx : Nat → Bool) (i k a : Nat) : Bool :=
  if a ≤ i then mx a else if a ≤ i + 2 * k then false else mx (a - 2 * k)
def dlf_isp (sp : Nat → Bool) (i k p : Nat) : Bool :=
  if p < 4 + i then sp p else if p ≤ 4 + i + 2 * k then false else sp (p - 2 * k)

theorem dlf_pE_sh {M i k p : Nat} (hi : i < M) (hp : p < M + 4) (hpi : p ≠ 4 + i) :
    pE (dtilde (M + 2 * k)) (dlf_shE i k p) =
      (dlf_sh i k (pE (dtilde M) p).1, dlf_sh i k (pE (dtilde M) p).2) := by
  by_cases h4 : p < 4
  · rw [dt_pE_leaf M h4, show dlf_shE i k p = p by unfold dlf_shE; rw [if_pos (by omega)],
      dt_pE_leaf (M + 2 * k) h4]
    unfold dlf_sh
    by_cases h2 : p < 2
    · simp only [h2, if_true, Prod.mk.injEq]; constructor <;> (split <;> omega)
    · simp only [h2, if_false, Prod.mk.injEq]; constructor <;> (split <;> omega)
  · obtain ⟨j, rfl⟩ : ∃ j, p = 4 + j := ⟨p - 4, by omega⟩
    rw [dt_pE_path M (by omega)]
    unfold dlf_shE dlf_sh
    by_cases hj : j < i
    · rw [if_pos (by omega), dt_pE_path _ (by omega)]
      simp only; rw [if_pos (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), show 4 + j + 2 * k = 4 + (j + 2 * k) by omega,
        dt_pE_path _ (by omega)]
      simp only; rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega

theorem dlf_dtT_eq {b0 : Bool} {M M' a a' : Nat} (ha : a ≤ M) (ha' : a' ≤ M') (hp : a % 2 = a' % 2) :
    dtT b0 M' a' = dtT b0 M a := by
  rw [dtT_path ha, dtT_path ha']
  by_cases h : a % 2 = 0
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem dlf_dtT_ne {b0 : Bool} {M M' a a' : Nat} (ha : a ≤ M) (ha' : a' ≤ M') (hp : a % 2 ≠ a' % 2) :
    dtT b0 M' a' = !dtT b0 M a := by
  rw [dtT_path ha, dtT_path ha']
  by_cases h : a % 2 = 0
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]; simp

theorem dlf_dtT_sh {b0 : Bool} {M i k a : Nat} (hi : i < M) (ha : a < M + 5) :
    dtT b0 (M + 2 * k) (dlf_sh i k a) = dtT b0 M a := by
  unfold dlf_sh
  by_cases hp : a ≤ M
  · split
    · exact dlf_dtT_eq hp (by omega) rfl
    · exact dlf_dtT_eq hp (by omega) (by omega)
  · rw [if_neg (by omega)]
    by_cases h2 : a ≤ M + 2
    · rw [dtT_l0 (by omega) h2, dtT_l0 (by omega) (by omega)]
    · rw [dtT_lM (by omega), dtT_lM (by omega)]
      by_cases hM : M % 2 = 0
      · rw [if_pos hM, if_pos (by omega)]
      · rw [if_neg hM, if_neg (by omega)]

theorem dlf_imx_sh (mx : Nat → Bool) (i k a : Nat) : dlf_imx mx i k (dlf_sh i k a) = mx a := by
  unfold dlf_imx dlf_sh
  by_cases h : a ≤ i
  · simp only [h, if_true]
  · simp only [h, if_false]; rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]

theorem dlf_isp_shE (sp : Nat → Bool) {i k p : Nat} (hp : p ≠ 4 + i) :
    dlf_isp sp i k (dlf_shE i k p) = sp p := by
  unfold dlf_isp dlf_shE
  by_cases h : p < 4 + i
  · simp only [h, if_true]
  · simp only [h, if_false]; rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]

section Ins
variable {M : Nat} {b0 : Bool} {mx sp : Nat → Bool} {Γ : OSQ} {std : Nat → Bool}
  {prs : List (Nat × Nat)} {N : Nat} {φ ψ cp : Nat → Nat}

theorem dlf_sh_inj {i k a b : Nat} (h : dlf_sh i k a = dlf_sh i k b) : a = b := by
  unfold dlf_sh at h; split at h <;> split at h <;> omega

/-- **Trunk insertion** on the ordinary path edge `e0 ↦ (i, i+1)`. -/
theorem dlf_DPl_ins (H : DPl M b0 mx sp Γ std prs N φ ψ cp) {e0 i k : Nat} (he0 : e0 < Γ.ne)
    (hψ0 : ψ e0 = 4 + i) (hi : i < M) (hk : 1 ≤ k)
    (hc : cp (Γ.eso e0) = 0 ∧ cp (Γ.esp e0) = 0) :
    DPl (M + 2 * k) b0 (dlf_imx mx i k) (dlf_isp sp i k) (insQ Γ e0 N k) (mx_insStd std N) prs
      (N + 2 * k) (dlf_iφ φ N i k (decide (φ (Γ.eso e0) = i)))
      (dlf_iψ ψ Γ.ne e0 i k (decide (φ (Γ.eso e0) = i))) (dlf_icp cp N) := by
  have hN := H.bnd
  have hs := (hN e0 he0).1
  have hu := (hN e0 he0).2
  -- the ends of `e0`
  have he0E := H.ends e0 he0
  rw [hψ0, dt_pE_path M hi] at he0E
  have hsu : (φ (Γ.eso e0) = i ∧ φ (Γ.esp e0) = i + 1) ∨
      (φ (Γ.eso e0) = i + 1 ∧ φ (Γ.esp e0) = i) := by
    rcases he0E with h | h
    · simp only [Prod.mk.injEq] at h; exact Or.inl ⟨h.1.symm, h.2.symm⟩
    · simp only [Prod.mk.injEq] at h; exact Or.inr ⟨h.2.symm, h.1.symm⟩
  generalize ho : decide (φ (Γ.eso e0) = i) = o
  have hty0 := H.ty e0 he0
  -- the new nodes
  have φnew : ∀ v, N ≤ v → dlf_iφ φ N i k o v =
      if o then i + 1 + (v - N) else i + 2 * k - (v - N) := by
    intro v hv; unfold dlf_iφ; rw [if_neg (by omega)]
  have φold : ∀ v, v < N → dlf_iφ φ N i k o v = dlf_sh i k (φ v) := by
    intro v hv; unfold dlf_iφ; rw [if_pos hv]
  have ψold : ∀ e, e < Γ.ne → e ≠ e0 → dlf_iψ ψ Γ.ne e0 i k o e = dlf_shE i k (ψ e) := by
    intro e he h; unfold dlf_iψ; rw [if_pos he, if_neg h]
  have ψe0 : dlf_iψ ψ Γ.ne e0 i k o e0 = if o then 4 + i else 4 + i + 2 * k := by
    unfold dlf_iψ; rw [if_pos he0, if_pos rfl]
  have ψnew : ∀ j, dlf_iψ ψ Γ.ne e0 i k o (Γ.ne + j) =
      if o then 5 + i + j else 3 + i + 2 * k - j := by
    intro j; unfold dlf_iψ; rw [if_neg (by omega), Nat.add_sub_cancel_left]
  have ψne : ∀ e < Γ.ne, e ≠ e0 → ψ e ≠ 4 + i := fun e he h h' =>
    h (H.ψinj e he e0 he0 (by rw [h', hψ0]))
  -- the old ends, shifted
  have oldE : ∀ e < Γ.ne, e ≠ e0 →
      pE (dtilde (M + 2 * k)) (dlf_shE i k (ψ e)) =
        (dlf_sh i k (φ (Γ.eso e)), dlf_sh i k (φ (Γ.esp e))) ∨
      pE (dtilde (M + 2 * k)) (dlf_shE i k (ψ e)) =
        (dlf_sh i k (φ (Γ.esp e)), dlf_sh i k (φ (Γ.eso e))) := by
    intro e he h
    rw [dlf_pE_sh hi (H.ψlt e he) (ψne e he h)]
    rcases H.ends e he with h' | h' <;> rw [h']
    · exact Or.inl rfl
    · exact Or.inr rfl
  -- new edge ends (in node indices `m` along the chain: node `2k` is `u`)
  have dimu : Γ.dim (Γ.esp e0) ≤ 4 := by
    have := (H.dim _ hu).1 hc.2
    rcases hsu with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at this <;> rw [if_pos (by omega)] at this <;> exact this
  have dims : Γ.dim (Γ.eso e0) ≤ 4 := by
    have := (H.dim _ hs).1 hc.1
    rcases hsu with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at this <;> rw [if_pos (by omega)] at this <;> exact this
  have mx_s : mx (φ (Γ.eso e0)) = false := by
    cases h : mx (φ (Γ.eso e0))
    · rfl
    · exact absurd hc.1 (H.mxcp e0 he0 h).1
  refine ⟨insQ_wf H.wf he0 hN, ?bnd, ?ψlt, ?ψinj, ?ends, ?ty, ?φlt, ?inc, ?std, ?cpmx, ?mxcp,
    ?dim, ?prOK, ?cov⟩
  case bnd =>
    intro e he
    rw [insQ_ne] at he
    by_cases hold : e < Γ.ne
    · rw [insQ_eso_old Γ e0 N k hold]
      by_cases h0 : e = e0
      · subst h0; rw [insQ_esp_e0 Γ e N k hold]; exact ⟨by omega, by omega⟩
      · rw [insQ_esp_old Γ e0 N k hold h0]; have := hN e hold; omega
    · obtain ⟨j, rfl⟩ : ∃ j, e = Γ.ne + j := ⟨e - Γ.ne, by omega⟩
      rw [insQ_eso_new Γ e0 N k (by omega), insQ_esp_new Γ e0 N k (by omega), ie_fst, ie_snd]
      constructor
      · split <;> omega
      · split
        · omega
        · split <;> omega
  case ψlt =>
    intro e he
    rw [insQ_ne] at he
    by_cases hold : e < Γ.ne
    · by_cases h0 : e = e0
      · subst h0; rw [ψe0]; split <;> omega
      · rw [ψold e hold h0]; have := H.ψlt e hold; unfold dlf_shE; split <;> omega
    · obtain ⟨j, rfl⟩ : ∃ j, e = Γ.ne + j := ⟨e - Γ.ne, by omega⟩
      rw [ψnew]; split <;> omega
  case ψinj =>
    intro e he e' he' h
    rw [insQ_ne] at he he'
    have cls : ∀ x < Γ.ne + 2 * k, (x < Γ.ne ∧ x ≠ e0) ∨ x = e0 ∨ ∃ j, x = Γ.ne + j ∧ j < 2 * k := by
      intro x hx
      by_cases h1 : x < Γ.ne
      · by_cases h2 : x = e0
        · exact Or.inr (Or.inl h2)
        · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨x - Γ.ne, by omega, by omega⟩)
    rcases cls e he with ⟨a1, a2⟩ | rfl | ⟨j, rfl, hj⟩ <;>
      rcases cls e' he' with ⟨c1, c2⟩ | rfl | ⟨j', rfl, hj'⟩
    · rw [ψold e a1 a2, ψold e' c1 c2] at h
      have := ψne e a1 a2; have := ψne e' c1 c2
      exact H.ψinj e a1 e' c1 (by unfold dlf_shE at h; split at h <;> split at h <;> omega)
    · rw [ψold e a1 a2, ψe0] at h
      have := ψne e a1 a2
      exfalso; unfold dlf_shE at h; cases o <;> simp only [if_true, if_false, Bool.false_eq_true] at h <;>
        split at h <;> omega
    · rw [ψold e a1 a2, ψnew] at h
      have := ψne e a1 a2
      exfalso; unfold dlf_shE at h; cases o <;> simp only [if_true, if_false, Bool.false_eq_true] at h <;>
        split at h <;> omega
    · rw [ψold e' c1 c2, ψe0] at h
      have := ψne e' c1 c2
      exfalso; unfold dlf_shE at h; cases o <;> simp only [if_true, if_false, Bool.false_eq_true] at h <;>
        split at h <;> omega
    · rfl
    · rw [ψe0, ψnew] at h
      exfalso; cases o <;> simp only [if_true, if_false, Bool.false_eq_true] at h <;> omega
    · rw [ψold e' c1 c2, ψnew] at h
      have := ψne e' c1 c2
      exfalso; unfold dlf_shE at h; cases o <;> simp only [if_true, if_false, Bool.false_eq_true] at h <;>
        split at h <;> omega
    · rw [ψe0, ψnew] at h
      exfalso; cases o <;> simp only [if_true, if_false, Bool.false_eq_true] at h <;> omega
    · rw [ψnew, ψnew] at h
      cases o <;> simp only [if_true, if_false, Bool.false_eq_true] at h <;> omega
  case ends =>
    intro e he
    rw [insQ_ne] at he
    by_cases hold : e < Γ.ne
    · rw [insQ_eso_old Γ e0 N k hold]
      by_cases h0 : e = e0
      · subst h0
        rw [insQ_esp_e0 Γ e N k hold, ψe0, φold _ hs, φnew N (Nat.le_refl _), Nat.sub_self]
        rcases hsu with ⟨h1, -⟩ | ⟨h1, -⟩
        · have : o = true := by rw [← ho]; simp [h1]
          subst this; simp only [if_true]; rw [h1, dt_pE_path _ (by omega)]
          left; unfold dlf_sh; rw [if_pos (Nat.le_refl _)]
        · have : o = false := by rw [← ho]; simp [h1]
          subst this; simp only [Bool.false_eq_true, if_false]
          rw [h1, show 4 + i + 2 * k = 4 + (i + 2 * k) by omega, dt_pE_path _ (by omega)]
          right; unfold dlf_sh; rw [if_neg (by omega)]; congr 1 <;> omega
      · rw [insQ_esp_old Γ e0 N k hold h0, ψold e hold h0, φold _ (hN e hold).1,
          φold _ (hN e hold).2]
        exact oldE e hold h0
    · obtain ⟨j, rfl⟩ : ∃ j, e = Γ.ne + j := ⟨e - Γ.ne, by omega⟩
      have hj : j < 2 * k := by omega
      rw [insQ_eso_new Γ e0 N k hj, insQ_esp_new Γ e0 N k hj, ie_fst, ie_snd, ψnew]
      -- node `m` of the chain
      have node : ∀ m, m ≤ 2 * k → dlf_iφ φ N i k o (if m = 2 * k then Γ.esp e0 else N + m) =
          if o then i + 1 + m else i + 2 * k - m := by
        intro m hm
        by_cases h2 : m = 2 * k
        · rw [if_pos h2, φold _ hu]
          rcases hsu with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
          · have : o = true := by rw [← ho]; simp [h1]
            subst this; rw [h2']; unfold dlf_sh; rw [if_neg (by omega)]; simp; omega
          · have : o = false := by rw [← ho]; simp [h1]
            subst this; rw [h2']; unfold dlf_sh; rw [if_pos (Nat.le_refl _)]; simp; omega
        · rw [if_neg h2, φnew _ (by omega), Nat.add_sub_cancel_left]
      have e1 : N + (if j % 2 = 0 then j + 1 else j) =
          if (if j % 2 = 0 then j + 1 else j) = 2 * k then Γ.esp e0
          else N + (if j % 2 = 0 then j + 1 else j) := by
        have : (if j % 2 = 0 then j + 1 else j) ≠ 2 * k := by split <;> omega
        rw [if_neg this]
      have e2 : (if j % 2 = 0 then N + j else if j + 1 = 2 * k then Γ.esp e0 else N + j + 1) =
          if (if j % 2 = 0 then j else j + 1) = 2 * k then Γ.esp e0
          else N + (if j % 2 = 0 then j else j + 1) := by
        by_cases hj2 : j % 2 = 0
        · simp only [hj2, if_true]; rw [if_neg (show j ≠ 2 * k by omega)]
        · simp only [hj2, if_false]
          by_cases h3 : j + 1 = 2 * k
          · simp only [h3, if_true]
          · simp only [h3, if_false]; omega
      rw [e1, e2, node _ (by split <;> omega), node _ (by split <;> omega)]
      cases o
      · simp only [Bool.false_eq_true, if_false]
        rw [show 3 + i + 2 * k - j = 4 + (i + 2 * k - j - 1) by omega, dt_pE_path _ (by omega)]
        by_cases hj2 : j % 2 = 0
        · simp only [hj2, if_true]; left; congr 1 <;> omega
        · simp only [hj2, if_false]; right; congr 1 <;> omega
      · simp only [if_true]
        rw [show 5 + i + j = 4 + (i + 1 + j) by omega, dt_pE_path _ (by omega)]
        by_cases hj2 : j % 2 = 0
        · simp only [hj2, if_true]; right; congr 1 <;> omega
        · simp only [hj2, if_false]; left; congr 1 <;> omega
  case ty =>
    intro e he
    rw [insQ_ne] at he
    by_cases hold : e < Γ.ne
    · rw [insQ_eso_old Γ e0 N k hold]
      by_cases h0 : e = e0
      · subst h0
        rw [insQ_esp_e0 Γ e N k hold, φold _ hs, φnew N (Nat.le_refl _), Nat.sub_self,
          dlf_dtT_sh hi (H.φlt _ hs)]
        refine ⟨hty0.1, ?_⟩
        rcases hsu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : o = true := by rw [← ho]; simp [h1]
          subst this; simp only [if_true]
          rw [← hty0.2, h2]; exact dlf_dtT_eq (by omega) (by omega) (by omega)
        · have : o = false := by rw [← ho]; simp [h1]
          subst this; simp only [Bool.false_eq_true, if_false]
          rw [← hty0.2, h2]; exact dlf_dtT_eq (by omega) (by omega) (by omega)
      · rw [insQ_esp_old Γ e0 N k hold h0, φold _ (hN e hold).1, φold _ (hN e hold).2,
          dlf_dtT_sh hi (H.φlt _ (hN e hold).1), dlf_dtT_sh hi (H.φlt _ (hN e hold).2)]
        exact H.ty e hold
    · obtain ⟨j, rfl⟩ : ∃ j, e = Γ.ne + j := ⟨e - Γ.ne, by omega⟩
      have hj : j < 2 * k := by omega
      rw [insQ_eso_new Γ e0 N k hj, insQ_esp_new Γ e0 N k hj, ie_fst, ie_snd]
      have Ts : dtT b0 M (φ (Γ.eso e0)) = true := hty0.1
      have Tu : dtT b0 M (φ (Γ.esp e0)) = false := hty0.2
      -- type of chain node `m` (`m` odd: as `s`; `m` even: as `u`)
      have tnode : ∀ m, m < 2 * k → dtT b0 (M + 2 * k) (dlf_iφ φ N i k o (N + m)) =
          if m % 2 = 1 then true else false := by
        intro m hm
        rw [φnew _ (by omega), Nat.add_sub_cancel_left]
        rcases hsu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : o = true := by rw [← ho]; simp [h1]
          subst this; simp only [if_true]
          by_cases hm2 : m % 2 = 1
          · rw [if_pos hm2, ← Ts, h1]; exact dlf_dtT_eq (by omega) (by omega) (by omega)
          · rw [if_neg hm2, ← Tu, h2]; exact dlf_dtT_eq (by omega) (by omega) (by omega)
        · have : o = false := by rw [← ho]; simp [h1]
          subst this; simp only [Bool.false_eq_true, if_false]
          by_cases hm2 : m % 2 = 1
          · rw [if_pos hm2, ← Ts, h1]; exact dlf_dtT_eq (by omega) (by omega) (by omega)
          · rw [if_neg hm2, ← Tu, h2]; exact dlf_dtT_eq (by omega) (by omega) (by omega)
      by_cases hj2 : j % 2 = 0
      · simp only [hj2, if_true]
        rw [show N + (j + 1) = N + (j + 1) from rfl, tnode _ (by omega), tnode _ hj,
          if_pos (by omega), if_neg (by omega)]; exact ⟨rfl, rfl⟩
      · simp only [hj2, if_false]
        rw [tnode _ hj, if_pos (by omega)]
        refine ⟨rfl, ?_⟩
        split
        · rw [φold _ hu, dlf_dtT_sh hi (H.φlt _ hu)]; exact Tu
        · rw [show N + j + 1 = N + (j + 1) by omega, tnode _ (by omega), if_neg (by omega)]
  case φlt =>
    intro v hv
    unfold dlf_iφ
    split
    · have := H.φlt v (by omega); unfold dlf_sh; split <;> omega
    · split <;> omega
  case inc =>
    intro v hv
    by_cases hvN : v < N
    · obtain ⟨e, he, hor⟩ := H.inc v hvN
      by_cases h0 : e = e0
      · subst h0
        rcases hor with h | h
        · exact ⟨e, by rw [insQ_ne]; omega, Or.inl (by rw [insQ_eso_old Γ e N k he]; exact h)⟩
        · refine ⟨Γ.ne + (2 * k - 1), by rw [insQ_ne]; omega, Or.inr ?_⟩
          rw [insQ_esp_new Γ e N k (by omega), ie_snd, if_neg (by omega),
            if_pos (by omega), h]
      · refine ⟨e, by rw [insQ_ne]; omega, ?_⟩
        rw [insQ_eso_old Γ e0 N k he, insQ_esp_old Γ e0 N k he h0]; exact hor
    · obtain ⟨m, rfl⟩ : ∃ m, v = N + m := ⟨v - N, by omega⟩
      refine ⟨Γ.ne + m, by rw [insQ_ne]; omega, ?_⟩
      rw [insQ_eso_new Γ e0 N k (by omega), insQ_esp_new Γ e0 N k (by omega), ie_fst, ie_snd]
      by_cases hm : m % 2 = 0
      · right; simp [hm]
      · left; simp [hm]
  case std =>
    intro v hv
    unfold mx_insStd dlf_icp
    split
    · exact H.std v (by assumption)
    · rfl
  case cpmx =>
    intro v hv h
    unfold dlf_icp at h
    split at h
    · rename_i hvN
      rw [φold v hvN]
      rw [dlf_imx_sh]; exact H.cpmx v hvN h
    · exact absurd rfl h
  case mxcp =>
    intro e he hm
    rw [insQ_ne] at he
    by_cases hold : e < Γ.ne
    · rw [insQ_eso_old Γ e0 N k hold] at hm ⊢
      have hsN := (hN e hold).1
      rw [φold _ hsN] at hm
      have hm' : mx (φ (Γ.eso e)) = true := by rw [dlf_imx_sh] at hm; exact hm
      have hcp : dlf_icp cp N (Γ.eso e) = cp (Γ.eso e) := by unfold dlf_icp; rw [if_pos hsN]
      rw [hcp]
      by_cases h0 : e = e0
      · subst h0; rw [mx_s] at hm'; cases hm'
      · rw [ψold e hold h0]
        obtain ⟨a, b⟩ := H.mxcp e hold hm'
        refine ⟨a, ?_⟩
        rw [b, dlf_isp_shE sp (ψne e hold h0)]
    · exfalso
      obtain ⟨j, rfl⟩ : ∃ j, e = Γ.ne + j := ⟨e - Γ.ne, by omega⟩
      rw [insQ_eso_new Γ e0 N k (by omega), ie_fst, φnew _ (by omega),
        Nat.add_sub_cancel_left] at hm
      unfold dlf_imx at hm
      cases o <;> simp only [Bool.false_eq_true, if_false, if_true] at hm <;>
        (rw [if_neg (by split <;> omega), if_pos (by split <;> omega)] at hm; cases hm)
  case dim =>
    intro v hv
    unfold dlf_icp
    by_cases hvN : v < N
    · simp only [hvN, if_true]
      rw [insQ_dim_old Γ e0 N k hvN, φold v hvN]
      obtain ⟨a, b, c, d⟩ := H.dim v hvN
      refine ⟨fun h => ?_, b, c, d⟩
      have := a h
      have hl := H.φlt v hvN
      unfold dlf_sh
      split
      · rw [if_pos (by omega)]; split at this <;> omega
      · by_cases hp : φ v ≤ M
        · rw [if_pos hp] at this; rw [if_pos (by omega)]; exact this
        · rw [if_neg hp] at this; rw [if_neg (by omega)]; exact this
    · simp only [hvN, if_false]
      refine ⟨fun _ => ?_, fun h => absurd h (by omega), fun h => absurd h (by omega), by omega⟩
      rw [φnew v (by omega)]
      rw [if_pos (by split <;> omega)]
      simp only [insQ, hvN, if_false]
      split <;> omega
  case prOK =>
    intro p hp
    obtain ⟨a, b, c, d, f⟩ := H.prOK p hp
    refine ⟨by omega, by omega, by unfold dlf_icp; rw [if_pos a]; exact c,
      by unfold dlf_icp; rw [if_pos b]; exact d, fun w hw => ?_⟩
    rw [φold _ a]
    by_cases hwN : w < N
    · rw [φold _ hwN]
      unfold dlf_icp; rw [if_pos hwN]
      rw [f w hwN]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [h2]⟩, fun ⟨h1, h2⟩ => ⟨h1, dlf_sh_inj h2⟩⟩
    · unfold dlf_icp; rw [if_neg hwN]
      constructor
      · rintro (h | h) <;> omega
      · rintro ⟨h, -⟩; exact absurd rfl h
  case cov =>
    intro v hv h
    unfold dlf_icp at h
    split at h
    · exact H.cov v (by assumption) h
    · exact absurd rfl h

end Ins

end N2.HU
