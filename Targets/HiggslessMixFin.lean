import Targets.HiggslessStatus
import N2Classification.Higgsless.Cover.SpJ9
import N2Classification.Higgsless.Cover.SpJ10
import N2Classification.Higgsless.Cover.ChMixJ

/-!
# `adeH_mixFinite` holds (`hl_mixFinite_ok`), and the upper bound without hypothesis (`hl_upper`)

`adeH_mixFinite`: finite Dynkin shapes with a non-uniform `SO(8)` triality frame.  The
classification of the finite shapes (`arm_classifyA'`, `hl_hDk_ok`, `cl_classifyE`) needs no
uniformity: the `D̃` flag of the path automaton does not pass through an `SO(8)`, so every detected
placed `D̃` has no `SO(8)` path vertex and its `δ` witness exists in every triality frame
(`Classify/DtOK.lean`).  A classified member without an `SO(8)` node is uniform
(`dpa_noD4_uniform`); the families `V1, …, V4, W`, the chains with an easy end and all literals
have witnesses without uniformity (`hl_hMixSp_ok`: F030–F033, F068, F069, F072 have no `SO(8)`
node on two pattern edges; F032 with the witness of `Cover/SpJ9.lean`); the `c = 6` chains with
an end `5` or `14` have witnesses local to that end (`Cover/SpJ10.lean`), and those with both ends
in `{7, 8, 16, 17}` carry a flow in the common equaliser of the three `8`s (`hl_hMixC_ok`,
`Cover/ChMixJ.lean`).

`hl_upper`: **the upper bound, with no hypothesis left.**
-/

namespace N2
namespace Higgsless
open Semisimple Catalogue Quiver HU HW

/-- The ends without a witness local to the end: `T2`, `T2'` through the spinor (`7`, `8`) or the
vector (`16`, `17`). -/
def hlMixHard : List Nat := [7, 8, 16, 17]

/-- Mixed `c = 6` chains with two hard ends (proved: `hl_hMixC_ok`). -/
def hl_hMixC : Prop :=
  HLCover (fun fs c => ¬ D4Uniform fs c ∧ ∃ L a b, fa_cOK L a b ∧ 1 ≤ L ∧ a ∈ hlMixHard ∧
    b ∈ hlMixHard ∧ Realizes (fa_skC L a b) fs c)

theorem hl_mixHard_of {a : Nat} (ha : a < fa_cEnd.length) (he : a ∉ fbEasy) (h5 : a ≠ 5)
    (h14 : a ≠ 14) : a ∈ hlMixHard := by
  have hl : fa_cEnd.length = 19 := by decide
  rw [hl] at ha
  simp only [fbEasy, List.mem_cons, List.not_mem_nil, or_false, not_or] at he
  simp only [hlMixHard, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- **`hl_hMixC` holds**: every realisation of a chain with two hard ends has a Higgs witness
(`Cover/ChMixJ.lean`: the rank-6 flow `r6_Y` in the equaliser, the `r6_` absorber at the vector
ends `16, 17` and the `[5, 1, 1]` absorber at the spinor ends `7, 8`). -/
theorem hl_hMixC_ok : hl_hMixC := by
  intro fs c hfs _ _ _ _ hff _ ⟨_, L, a, b, _, hL, ha, hb, hR⟩
  right
  simp only [hlMixHard, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
  · exact chm_7_7_wit hL hfs hff hR
  · exact chm_7_8_wit hL hfs hff hR
  · exact chm_7_16_wit hL hfs hff hR
  · exact chm_7_17_wit hL hfs hff hR
  · exact chm_8_7_wit hL hfs hff hR
  · exact chm_8_8_wit hL hfs hff hR
  · exact chm_8_16_wit hL hfs hff hR
  · exact chm_8_17_wit hL hfs hff hR
  · exact chm_16_7_wit hL hfs hff hR
  · exact chm_16_8_wit hL hfs hff hR
  · exact chm_16_16_wit hL hfs hff hR
  · exact chm_16_17_wit hL hfs hff hR
  · exact chm_17_7_wit hL hfs hff hR
  · exact chm_17_8_wit hL hfs hff hR
  · exact chm_17_16_wit hL hfs hff hR
  · exact chm_17_17_wit hL hfs hff hR

/-- Literals with a witness that does not use uniformity (`Cover/SpJ.lean`, `SpJ5.lean` …
`SpJ8.lean`). -/
def hlMixFreeJ : List Nat := [59, 60, 61, 62, 63, 64, 65, 66, 67, 70, 71, 44, 45, 46, 47, 49, 50,
  29, 58, 43, 48, 55, 51, 52, 53, 54, 56, 57]

theorem hl_mixFreeJ_wit {i : Nat} (hi : i ∈ hlMixFreeJ) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (fbSp i) fs c) :
    HasHiggsWitness fs c := by
  simp only [hlMixFreeJ, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact spJ59_wit hfs hff hR
  · exact spJ60_wit hfs hff hR
  · exact spJ61_wit hfs hff hR
  · exact spJ62_wit hfs hff hR
  · exact spJ63_wit hfs hff hR
  · exact spJ64_wit hfs hff hR
  · exact spJ65_wit hfs hff hR
  · exact spJ66_wit hfs hff hR
  · exact spJ67_wit hfs hff hR
  · exact spJ70_wit hfs hff hR
  · exact spJ71_wit hfs hff hR
  · exact spJ44_wit hfs hff hR
  · exact spJ45_wit hfs hff hR
  · exact spJ46_wit hfs hff hR
  · exact spJ47_wit hfs hff hR
  · exact spJ49_wit hfs hff hR
  · exact spJ50_wit hfs hff hR
  · exact spJ29_wit hfs hff hR
  · exact spJ58_wit hfs hff hR
  · exact spJ43_wit hfs hff hR
  · exact spJ48_wit hfs hff hR
  · exact spJ55_wit hfs hff hR
  · exact spJ51_wit hfs hff hR
  · exact spJ52_wit hfs hff hR
  · exact spJ53_wit hfs hff hR
  · exact spJ54_wit hfs hff hR
  · exact spJ56_wit hfs hff hR
  · exact spJ57_wit hfs hff hR

/-- **Local uniformity** of a trunk pattern whose `SO(8)` nodes lie on one pattern edge each. -/
theorem hl_trk_uni_single {s : Skeleton} {Γ : OSQ} (P : TrkPat s Γ) {fs : List Factor}
    {c : List SHyper} (D : RealData s fs c)
    (h : ∀ v < P.nV, kindAt s (P.τ v) = .fac (.D 4) → ∀ e < Γ.ne, ∀ e' < Γ.ne,
      (v = Γ.eso e ∨ v = Γ.esp e) → (v = Γ.eso e' ∨ v = Γ.esp e') → e = e') : P.Uni D := by
  intro e he e' he' v hv hv' h4
  have hvn : v < P.nV := P.end_lt he hv
  have hk := D.kind (P.τ v) (P.nlt v hvn) (D.φ (P.τ v)) (self_mem_nodeFacs (P.τ v))
  have h4' : fs.getD (D.φ (P.τ v)) .G2 = .D 4 := h4
  rw [h4'] at hk
  have hK : kindAt s (P.τ v) = .fac (.D 4) := by
    cases hkv : kindAt s (P.τ v) with
    | so4 => rw [hkv] at hk; exact absurd hk (by simp [KindOK])
    | fac g =>
      rw [hkv] at hk
      obtain ⟨_, h1 | ⟨_, h2⟩⟩ := hk
      · rw [h1]
      · cases h2
  rw [h v hvn hK e he e' he' hv hv']

/-- Literals whose pattern has no `SO(8)` node on two pattern edges (`fbSpCov`; F030, F031 with
the patterns of `Cover/ChSp.lean`; F032 with the new witness of `Cover/SpJ9.lean`). -/
def hlMixFreeB : List Nat := [33, 68, 69, 72, 30, 31, 32]

theorem hl_mixFreeB_wit {i : Nat} (hi : i ∈ hlMixFreeB) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (fbSp i) fs c) :
    HasHiggsWitness fs c := by
  simp only [hlMixFreeB, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨D⟩ := realData_of hR
    exact fbP33.spinWitness D hfs hff (fbP33.uni_of_noD4 D (by decide)) wU6P3 (by decide) (by decide)
  · obtain ⟨D, hD⟩ := tk_realData hR
    refine fir_dt_witness' fbDt68.toPl hfs hff D hD (fbDt68.toPl.uni_single D ?_)
    intro v hv _ hk e he e' he' h1 h2
    have hv5 : v < 5 := hv
    have he4 : e < 4 := he
    have he4' : e' < 4 := he'
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show e' = 0 ∨ e' = 1 ∨ e' = 2 ∨ e' = 3 by omega) with rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | exact absurd hk (by decide)
      | exact absurd h1 (by decide)
      | exact absurd h2 (by decide)
  · obtain ⟨D⟩ := realData_of hR
    exact fbP69.spinWitness D hfs hff (fbP69.uni_of_noD4 D (by decide)) wSpinA (by decide) (by decide)
  · obtain ⟨D⟩ := realData_of hR
    refine fbP72.spinWitness D hfs hff (hl_trk_uni_single fbP72 D ?_) wSpinB (by decide)
      (by decide)
    intro v hv hk e he e' he' h1 h2
    have hv4 : v < 4 := hv
    have he3 : e < 3 := he
    have he3' : e' < 3 := he'
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show e' = 0 ∨ e' = 1 ∨ e' = 2 by omega) with rfl | rfl | rfl <;>
    first
      | rfl
      | exact absurd hk (by decide)
      | exact absurd h1 (by decide)
      | exact absurd h2 (by decide)
  · exact spJ30m_wit hfs hff hR
  · exact tkE39.fbWitness chM31 hfs hff hR
  · exact spJ32m_wit hfs hff hR

/-- The literals with an `SO(8)` node whose present witness uses uniformity (none). -/
def hlMixSp : List Skeleton :=
  fa_spSk.filter fun s => dpa_hasD4 s && !(hlMixFreeJ.any fun i => s == fbSp i) &&
    !(exLitCov.any fun i => s == fbSp i) && !(hlMixFreeB.any fun i => s == fbSp i)

theorem hlMixSp_eq : hlMixSp = [] := by decide +kernel

/-- Mixed realisations of the literals of `hlMixSp`. -/
def hl_hMixSp : Prop :=
  HLCover (fun fs c => ¬ D4Uniform fs c ∧ ∃ s ∈ hlMixSp, Realizes s fs c)

/-- **Every literal has a witness in every realisation.** -/
theorem hl_hMixSp_ok : hl_hMixSp := by
  intro fs c _ _ _ _ _ _ _ ⟨_, s, hs, _⟩
  rw [hlMixSp_eq] at hs
  exact absurd hs (by simp)

/-- The chains without trunk `SO(8)` have no `SO(8)` node. -/
theorem hl_skC0_noD4 : ∀ a < 19, ∀ b < 19, dpa_hasD4 (fa_skC 0 a b) = false := by decide +kernel

/-- **`fa_skV3`** in every realisation (a placed `D̃` without `SO(8)` path vertex). -/
theorem hl_V3_wit {k : Nat} (hk : 3 ≤ k) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes (fa_skV3 k) fs c) : HasHiggsWitness fs c := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  exact fb_g2_shape0 j (by omega) (fb_V3_shape j (by omega)) hfs hff hR

/-- **`adeH_mixFinite` holds.** -/
theorem hl_mixFinite_ok : adeH_mixFinite := by
  have hS := hl_hMixSp_ok
  have hC := hl_hMixC_ok
  intro fs c hfs hconn hpos hv hc hff hn ⟨⟨s, hb, hf, ⟨P, hP, hSh⟩, hR⟩, hU⟩
  by_cases hd : IsDualFrameV fs c
  · exact Or.inl (isDualFrameV_paper hd)
  by_cases hreg : fin_Reg s
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (fin_reg_paper hfs hff hb hf hP hSh hR hreg))))))
  by_cases hdt : fir_DtPlaced fs c
  · exact Or.inr (fir_DtPlaced_wit hfs hff hdt)
  by_cases het : fa_EtPlaced fs c
  · exact Or.inr (fa_EtPlaced_wit hfs hff het)
  have hout : cl_Out fs c := by
    rcases hP with h | h | h | h | h
    · exact arm_classifyA' fs c s P hfs hconn hpos hv hc hff hn hb hf h hSh hR hreg hd hdt het
    · exact hl_hDk_ok fs c s P hfs hconn hpos hv hc hff hn hb hf h hSh hR hreg hd hdt het
    · exact cl_classifyE fs c s P hfs hconn hpos hv hc hff hn hb hf (Or.inl h) hSh hR hreg
        hd hdt het
    · exact cl_classifyE fs c s P hfs hconn hpos hv hc hff hn hb hf (Or.inr (Or.inl h)) hSh
        hR hreg hd hdt het
    · exact cl_classifyE fs c s P hfs hconn hpos hv hc hff hn hb hf (Or.inr (Or.inr h)) hSh
        hR hreg hd hdt het
  rcases hout with hfam | hpl | hw
  · rcases hfam with ⟨k, hk, hR'⟩ | ⟨k, hk, hR'⟩ | ⟨k, hk, hR'⟩ | ⟨k, b, hk, hR'⟩ | ⟨k, hk, hR'⟩ |
      ⟨L, a, b, hab, hR'⟩ | ⟨t, ht, hR'⟩
    · exact Or.inr (ex_V1_wit hk hfs hff hR')
    · exact Or.inr (ex_V2_wit hk hfs hff hR')
    · exact Or.inr (hl_V3_wit hk hfs hff hR')
    · exact Or.inr (fb_V4_wit hk b hfs hff hR')
    · exact Or.inr (ex_W_wit hk hfs hff hR')
    · rcases Nat.eq_zero_or_pos L with rfl | hL
      · exact absurd (dpa_noD4_uniform hR' (dpa_hasD4_of (hl_skC0_noD4 a hab.1 b hab.2.1))) hU
      by_cases he : a ∈ fbEasy ∨ b ∈ fbEasy
      · exact Or.inr (fb_C_wit hL he hfs hff hR')
      by_cases ha5 : a = 5
      · subst ha5; exact Or.inr (spJc5_A hL hfs hff hR')
      by_cases hb5 : b = 5
      · subst hb5; exact Or.inr (spJc5_B hL hfs hff hR')
      by_cases ha14 : a = 14
      · subst ha14; exact Or.inr (spJc14_A hL hfs hff hR')
      by_cases hb14 : b = 14
      · subst hb14; exact Or.inr (spJc14_B hL hfs hff hR')
      exact hC fs c hfs hconn hpos hv hc hff hn
        ⟨hU, L, a, b, hab, hL, hl_mixHard_of hab.1 (fun h' => he (Or.inl h')) ha5 ha14,
          hl_mixHard_of hab.2.1 (fun h' => he (Or.inr h')) hb5 hb14, hR'⟩
    · by_cases h4 : dpa_hasD4 t = false
      · exact absurd (dpa_noD4_uniform hR' (dpa_hasD4_of h4)) hU
      by_cases hj : ∃ i ∈ hlMixFreeJ, t = fbSp i
      · obtain ⟨i, hi, rfl⟩ := hj
        exact Or.inr (hl_mixFreeJ_wit hi hfs hff hR')
      by_cases hx : ∃ i ∈ exLitCov, t = fbSp i
      · obtain ⟨i, hi, rfl⟩ := hx
        exact Or.inr (ex_lit_wit hi hfs hff hR')
      by_cases hy : ∃ i ∈ hlMixFreeB, t = fbSp i
      · obtain ⟨i, hi, rfl⟩ := hy
        exact Or.inr (hl_mixFreeB_wit hi hfs hff hR')
      refine hS fs c hfs hconn hpos hv hc hff hn ⟨hU, t, List.mem_filter.mpr ⟨ht, ?_⟩, hR'⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      exact ⟨⟨⟨by simpa using h4, fun i hi he => hj ⟨i, hi, he⟩⟩, fun i hi he => hx ⟨i, hi, he⟩⟩,
        fun i hi he => hy ⟨i, hi, he⟩⟩
  · exact Or.inl hpl
  · exact Or.inr hw

/-- **The rigorous Higgsless upper bound**: every admissible, charge-connected, valid, conformal,
flavor-free content with `n_h ≤ n_v` (`NoMoreHypers`) is on the paper's list (`InPaperList`, which
includes the triality-twisted and the `SO(5) ≅ USp(4)` dual frames) or has a certified Higgs
branch witness.  No hypothesis is left. -/
theorem hl_upper {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hconn : ChargeConnected fs c) (hpos : 0 < fs.length)
    (h : (∀ h ∈ c, Valid (gaugeOf fs) h) ∧ Conformal (gaugeOf fs) c ∧ FlavorFree fs c ∧
      NoMoreHypers fs c) :
    InPaperList fs c ∨ HasHiggsWitness fs c :=
  hl_upper_open1 hl_mixFinite_ok hfs hconn hpos h

end Higgsless
end N2
