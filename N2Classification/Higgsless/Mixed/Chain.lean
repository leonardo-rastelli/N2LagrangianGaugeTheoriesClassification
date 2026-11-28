import N2Classification.Higgsless.Mixed.ChainData

/-!
# The `D̃` chain with two `SO(8)` ends, any `8`s at every `SO(8)` (`mx_`)

`SO(8)[SU(2), USp(4)…] – USp(6) – (SO(8) – USp(6))^k – SO(8)[SU(2), USp(4)…]` (the trunks
`trunk ea eb (2k+1)`, `ea, eb ∈ {trkE1, trkE4}`), every `k`, every realisation (`mx_trk_Doo`).

Reference configuration `Q₀` on `trkDooQ k` (TrunkDoo's pattern at actual ranks, `(8; 6, 2, 4)`):
* the trunk carries `Y, iY, −Y, iY, …` (trunk insertion of `iY`), where `Y` (`mxY`, `8 × 6` of
  rank `4`) has `YJYᵀ = 2(e₂∧e₄ − e₀∧e₆)`, which lies in the 2-dimensional common equaliser
  `E` of the three `8`s (`mxY_eq`): every inner `SO(8)` F-term is `−φ_a(M_Y) + φ_b(M_Y) = 0`
  for any labels `a, b`;
* each end `SO(8)` has the leaves `Q₁, Q₂` (`8 × 2`, isotropic, on `e₀, e₂, e₄, e₆`; `mxChT0`)
  with `Q₁JQ₁ᵀ + Q₂JQ₂ᵀ = −YJYᵀ` (right end: `iQ₁, iQ₂` against `iY`).
The leaves are transported to `8₊, 8₋` (`mxChT1`).  Invariant: `tr((YJYᵀ)²) = −256` on the
first trunk edge, which never moves.  `TrkPat.mx_split` then splits every `SO(8)` into private
copies.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- Scaling an edge scales its `SO`-end contribution by `c²`. -/
theorem mx_tr_smul (d n : Nat) (G X : Mat GI) (c : GI) :
    tr d (mmul d G (soC n (msmul c X))) = (c * c) * tr d (mmul d G (soC n X)) := by
  rw [soC_smul, mmul_smul_right, QModel.tr_msmul]

theorem mxY_good (l : Nat) {A : Nat} (hA : A < 64) :
    tr 8 (mmul 8 (ml_so8Gen l A) (soC 6 mxY)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (soC 6 mxY)) := by
  by_cases h0 : l = 0
  · subst h0; rfl
  by_cases h1 : l = 1
  · subst h1; exact mxY_eq1 A hA
  rw [ml_so8Gen_ge2 h0 h1]; exact mxY_eq2 A hA

/-! ## The chain for every `k` -/

/-- The reference configuration on `trkDooQ k`. -/
def mxChQ0 (k : Nat) : Config GI := if k = 0 then mxChC0 else insC mxChC0 1 mxChBQ.ne

theorem mxChQ_eq (k : Nat) (hk : 1 ≤ k) : trkDooQ k = insQ mxChBQ 1 7 k := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  show OSQ.mk (insQ wDtoo3Q 1 7 (k + 1)).so trkDooDim (insQ wDtoo3Q 1 7 (k + 1)).edges =
    insQ mxChBQ 1 7 (k + 1)
  unfold insQ
  congr 1
  funext v
  by_cases h : v < 7
  · simp only [h, if_true]; rfl
  · simp only [h, if_false]
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 7 := ⟨v - 7, by omega⟩
    simp only [Nat.add_sub_cancel, trkDooDim]
    split <;> rfl

theorem mxCh_flat (k : Nat) : FFlat (trkDooQ k) (mxChQ0 k) := by
  by_cases hk : k = 0
  · subst hk; exact mxCh_flat0
  · rw [mxChQ_eq k (by omega)]
    have : mxChQ0 k = insC mxChC0 1 mxChBQ.ne := by simp only [mxChQ0, hk, if_false]
    rw [this]
    exact insQ_fflat (by decide) (by decide) (by omega) mxCh_flat0

theorem mxCh_old (k : Nat) {e : Nat} (he : e < 6) : mxChQ0 k e = mxChC0 e := by
  unfold mxChQ0; split
  · rfl
  · exact insC_old (q := mxChBQ) mxChC0 he

theorem mxCh_new {k j : Nat} (hj : j < 2 * k) : mxChQ0 k (6 + j) =
    if j % 2 = 0 then msmul GI.I (msmul GI.I mxY) else msmul GI.I mxY := by
  unfold mxChQ0
  rw [if_neg (by omega)]
  exact insC_new (q := mxChBQ) mxChC0 j

/-- The transported configuration: the four end leaves move with the label `l`. -/
def mxChT (k e l : Nat) : Mat GI := if e < 6 then mxChTb e l else mxChQ0 k e

theorem mxCh_dim (k : Nat) (x : Nat) : (trkDooQ k).dim x = trkDooDim x := rfl

theorem mxCh_dim_old (k : Nat) {e : Nat} (he : e < 6) :
    (trkDooQ k).dim ((trkDooQ k).esp e) = mxChDs e := by
  rw [mxCh_dim, (trkDoo_old k he).2]
  match e, he with
  | 0, _ => rfl
  | 1, _ => simp only [if_true]; split <;> rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl

theorem mxCh_dim_new {k j : Nat} (hj : j < 2 * k) :
    (trkDooQ k).dim ((trkDooQ k).esp (6 + j)) = 6 := by
  rw [mxCh_dim, (trkDoo_new hj).2]
  by_cases h : j % 2 = 0
  · rw [if_pos h, show 7 + j = j + 7 by omega]; simp [trkDooDim, h]
  · rw [if_neg h]
    by_cases h2 : j + 1 = 2 * k
    · rw [if_pos h2]; rfl
    · rw [if_neg h2, show 7 + j + 1 = (j + 1) + 7 by omega]
      simp only [trkDooDim]; rw [if_pos (by omega)]

theorem mxChTb_tr (e l : Nat) (he : e < 6) {A : Nat} (hA : A < 64) :
    tr 8 (mmul 8 (ml_so8Gen l A) (soC (mxChDs e) (mxChTb e l))) =
      tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (mxChDs e) (mxChC0 e))) := by
  by_cases h0 : l = 0
  · subst h0; rfl
  have hT : mxChTb e l = mxChTb e 1 := by simp [mxChTb, h0]
  rw [hT]
  by_cases h1 : l = 1
  · subst h1; exact mxChTb_tr1 e he A hA
  · rw [ml_so8Gen_ge2 h0 h1]; exact mxChTb_tr2 e he A hA

theorem mxCh_htr (k : Nat) : ∀ e < (trkDooQ k).ne, ∀ l A, A < 64 →
    tr 8 (mmul 8 (ml_so8Gen l A) (soC ((trkDooQ k).dim ((trkDooQ k).esp e)) (mxChT k e l))) =
      tr 8 (mmul 8 (ml_so8Gen 0 A) (soC ((trkDooQ k).dim ((trkDooQ k).esp e)) (mxChQ0 k e))) := by
  intro e he l A hA
  rw [trkDooQ_ne] at he
  by_cases h6 : e < 6
  · rw [mxCh_dim_old k h6, mxCh_old k h6]
    unfold mxChT; rw [if_pos h6]
    exact mxChTb_tr e l h6 hA
  · obtain ⟨j, rfl⟩ : ∃ j, e = 6 + j := ⟨e - 6, by omega⟩
    have hj : j < 2 * k := by omega
    unfold mxChT; rw [if_neg h6, mxCh_dim_new hj, mxCh_new hj]
    split
    · rw [mx_tr_smul, mx_tr_smul, mx_tr_smul, mx_tr_smul, mxY_good l hA]
    · rw [mx_tr_smul, mx_tr_smul, mxY_good l hA]

theorem mxCh_hsp (k : Nat) : ∀ e < (trkDooQ k).ne, ∀ l, ∀ a < (trkDooQ k).dim ((trkDooQ k).esp e),
    ∀ b < (trkDooQ k).dim ((trkDooQ k).esp e), spC 8 (mxChT k e l) a b = spC 8 (mxChQ0 k e) a b := by
  intro e he l a ha b hb
  rw [trkDooQ_ne] at he
  unfold mxChT
  by_cases h6 : e < 6
  · rw [if_pos h6, mxCh_old k h6]
    rw [mxCh_dim_old k h6] at ha hb
    by_cases h0 : l = 0
    · subst h0; rfl
    have hT : mxChTb e l = mxChTb e 1 := by simp [mxChTb, h0]
    rw [hT]; exact mxChTb_sp e h6 a ha b hb
  · rw [if_neg h6]

theorem mxCh_inv (k : Nat) :
    wtrace (trkDooQ k) (mxChQ0 k) ⟨0, true⟩ [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩] ≠ 0 := by
  have h0 := trkDoo_old k (e := 0) (by omega)
  have e0 : (trkDooQ k).eso 0 = 0 := h0.1
  have e1 : (trkDooQ k).esp 0 = 1 := by rw [h0.2]; rfl
  have b0 : mxChBQ.eso 0 = 0 := rfl
  have b1 : mxChBQ.esp 0 = 1 := rfl
  have s0 : (trkDooQ k).so 0 = mxChBQ.so 0 := by rw [trkDooQ_so k (by omega)]; rfl
  have s1 : (trkDooQ k).so 1 = mxChBQ.so 1 := by rw [trkDooQ_so k (by omega)]; rfl
  have d0 : (trkDooQ k).dim 0 = mxChBQ.dim 0 := rfl
  have d1 : (trkDooQ k).dim 1 = mxChBQ.dim 1 := rfl
  have hq : mxChQ0 k 0 = mxChC0 0 := mxCh_old k (by omega)
  have hag : ∀ t ∈ (⟨0, true⟩ : Step) :: [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩],
      StepAgree (trkDooQ k) mxChBQ (mxChQ0 k) mxChC0 t := by
    intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;>
      exact ⟨hq, by simp only [Step.src, Step.tgt, if_true, Bool.false_eq_true, if_false, e0, e1, b0, b1, d0, d1, s0, s1, and_self]⟩
  rw [wtrace_congr2 _ _ _ _ _ _ hag]
  exact mxCh_inv0

theorem mxCh_ρ_old : ∀ e < 6, trkDooρ (([0, 2, 0, 0, 2, 2] : List Nat).getD e 0) = .soV 8 := by
  decide

theorem mxCh_ρ_odd (m : Nat) (hm : m % 2 = 1) : trkDooρ (m + 7) = .soV 8 := by
  simp only [trkDooρ]; rw [if_neg (by omega)]

section
variable {ea eb : Skeleton} (A : TrkDEnd ea) (B : TrkDEnd eb) (k : Nat)

theorem mxCh_h8 : ∀ e < (trkDooQ k).ne, (trk_DooPat A B k).ρ ((trkDooQ k).eso e) = .soV 8 := by
  intro e he
  rw [trkDooQ_ne] at he
  show trkDooρ _ = _
  by_cases h6 : e < 6
  · rw [(trkDoo_old k h6).1]; exact mxCh_ρ_old e h6
  · obtain ⟨j, rfl⟩ : ∃ j, e = 6 + j := ⟨e - 6, by omega⟩
    rw [(trkDoo_new (k := k) (j := j) (by omega)).1]
    by_cases h : j % 2 = 0
    · rw [if_pos h, show 7 + (j + 1) = (j + 1) + 7 by omega]; exact mxCh_ρ_odd _ (by omega)
    · rw [if_neg h, show 7 + j = j + 7 by omega]; exact mxCh_ρ_odd _ (by omega)

include A B in
/-- **The `D̃` chain with `SO(8)` ends, every `k`, any `8`s at every `SO(8)`.** -/
theorem mx_trk_Doo {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (D : RealData (trunk ea eb (2 * k + 1)) fs c) : HasHiggsWitness fs c :=
  (trk_DooPat A B k).mx_split D hfs hff (mxCh_h8 A B k) (mxChQ0 k) (mxCh_flat k) (mxChT k)
    (mxCh_htr k) (mxCh_hsp k) (e₀ := 0) (by rw [trkDooQ_ne]; omega)
    (fun l => by
      unfold mxChT mxChTb; rw [if_pos (by omega), mxCh_old k (by omega)]; split <;> rfl)
    (mxCh_inv k)

end

end N2.HU
