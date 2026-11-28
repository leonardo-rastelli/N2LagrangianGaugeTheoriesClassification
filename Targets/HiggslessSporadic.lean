import Targets.HiggslessUpper
import N2Classification.Higgsless.Spo.Members
import N2Classification.Higgsless.Spo2.Open
import N2Classification.Higgsless.Spo3.Star
import N2Classification.Higgsless.Spo3.Chain
import N2Classification.Higgsless.SpoMix.Sub
import N2Classification.Higgsless.Spo4.SO11
import N2Classification.Higgsless.Spo4.SO12
import N2Classification.Higgsless.Spo4.SO12X
import N2Classification.Higgsless.Spo4.SO12S

/-!
# `HL_sporadic_cover` (`spo_`)

The 128 flavor-free sporadic skeleta (`ffSporadic`):
* 59 have `n_h > n_v` in every flavor-free realisation (`spo_gtB`, `Spo/Count.lean`: `2 n_v` from
  the node kinds, `2 n_h` bounded below by the edge irreps and the smallest flavor-free fills of the
  residuals), so `NoMoreHypers` excludes them (`spo_le_of`);
* the other 69 (`spoLE`, none of them on the paper's list) are split by `spoLE_split`
  (`Spo/Members.lean`):
  - `spoAllSk`: a Higgs witness for every realisation (a `D̃₄` star, any `8`s at an `SO(8)` centre;
    or a `D̃`/`Ẽ` sub-pattern whose `SO(8)` nodes carry a single pattern edge);
  - `spoUSk`: a `D̃`/`Ẽ` sub-pattern through an `SO(8)` node with two pattern edges: a witness for
    every `D4Uniform` realisation;
  - `spoOpenSk`: no witness here.

`spo_cover`: `HL_sporadic_cover` from the two remaining hypotheses `SpoHOpen` (the open members)
and `SpoHMix` (the triality-mixed realisations of `spoUSk`).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue HU

/-- **Hypothesis: the sporadic members without a witness here** (`spoOpenSk`). -/
def SpoHOpen : Prop := HLCover (fun fs c => ∃ s ∈ spoOpenSk, Realizes s fs c)

/-- **Hypothesis: triality-mixed realisations of the members of `spoUSk`.** -/
def SpoHMix : Prop := HLCover (fun fs c => (∃ s ∈ spoUSk, Realizes s fs c) ∧ ¬ D4Uniform fs c)

/-- **`HL_sporadic_cover`** from `SpoHOpen` and `SpoHMix`. -/
theorem spo_cover (hO : SpoHOpen) (hM : SpoHMix) : HL_sporadic_cover := by
  intro fs c hfs hconn hpos hv hc hff hn hF
  obtain ⟨s, hs, hR⟩ := spo_le_of hfs hff hn hF
  rcases spoLE_split s hs with h | h | h
  · exact Or.inr (spoAll_wit s h hfs hff hR)
  · by_cases hU : D4Uniform fs c
    · exact Or.inr (spoU_wit s h hfs hff hU hR)
    · exact hM fs c hfs hconn hpos hv hc hff hn ⟨⟨s, h, hR⟩, hU⟩
  · exact hO fs c hfs hconn hpos hv hc hff hn ⟨s, h, hR⟩


/-! ## Branch `ub-spo2` (`sp2_`): exact witnesses for open members

`Spo2/Open.lean`: S061, S066, S069, S070 (`spoSk9, spoSk12, spoSk14, spoSk15`) in every
realisation (no `SO(8)` node), S105 (`spoSk23`) in every `D4Uniform` realisation. -/

/-- The open members still without a witness. -/
def spoOpen2Sk : List Skeleton :=
  [spoSk26, spoSk28, spoSk29, spoSk30, spoSk31, spoSk32, spoSk36, spoSk37, spoSk40, spoSk44]

/-- **Hypothesis (refines `SpoHOpen`)**: the members of `spoOpen2Sk`, and the triality-mixed
realisations of `spoSk20, spoSk22, spoSk23` (S098, S103, S105). -/
def SpoHOpen2 : Prop := HLCover (fun fs c => (∃ s ∈ spoOpen2Sk, Realizes s fs c) ∨
  ((∃ s ∈ [spoSk20, spoSk22, spoSk23], Realizes s fs c) ∧ ¬ D4Uniform fs c))

theorem sp2_open (h : SpoHOpen2) : SpoHOpen := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨s, hs, hR⟩
  have hw : ∀ s' ∈ spoOpen2Sk, s = s' → InPaperList fs c ∨ HasHiggsWitness fs c := by
    intro s' hs' he; subst he
    exact h fs c hfs hconn hpos hv hc hff hn (Or.inl ⟨s, hs', hR⟩)
  simp only [spoOpenSk, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact Or.inr (sp2W9 hfs hff hR)
  · exact Or.inr (sp2W12 hfs hff hR)
  · exact Or.inr (sp2W14 hfs hff hR)
  · exact Or.inr (sp2W15 hfs hff hR)
  · by_cases hU : D4Uniform fs c
    · exact Or.inr (sp2S098_wit hfs hff hU hR)
    · exact h fs c hfs hconn hpos hv hc hff hn (Or.inr ⟨⟨_, by simp, hR⟩, hU⟩)
  · by_cases hU : D4Uniform fs c
    · exact Or.inr (sp2S103_wit hfs hff hU hR)
    · exact h fs c hfs hconn hpos hv hc hff hn (Or.inr ⟨⟨_, by simp, hR⟩, hU⟩)
  · by_cases hU : D4Uniform fs c
    · exact Or.inr (sp2S105_wit hfs hff hU hR)
    · exact h fs c hfs hconn hpos hv hc hff hn (Or.inr ⟨⟨_, by simp, hR⟩, hU⟩)
  all_goals exact hw _ (by simp [spoOpen2Sk]) rfl

/-- **`HL_sporadic_cover`** from `SpoHOpen2` and `SpoHMix`. -/
theorem spo_cover2 (hO : SpoHOpen2) (hM : SpoHMix) : HL_sporadic_cover :=
  spo_cover (sp2_open hO) hM


/-! ## Branch `ub-spo3` (`sp3_`): every realisation of S098, S103, S105

`Spo3/Star.lean`: the triality-mixed realisations of `spoSk20, spoSk22, spoSk23` (three arms at
the `SO(8)` centre, any `8`s) by the frame-converted invariant `tr(K(M₁)K(M₂)K(M₁)K(M₂))`
(`Spo3/AdjCore.lean`, `Spo3/AdjCert.lean`, `Spo3/MixMom.lean`) and exact `O(8, ℚ(i))`
transports of the arms. -/

/-- **Hypothesis (refines `SpoHOpen2`)**: the members of `spoOpen2Sk`. -/
def SpoHOpen3 : Prop := HLCover (fun fs c => ∃ s ∈ spoOpen2Sk, Realizes s fs c)

theorem sp3_open (h : SpoHOpen3) : SpoHOpen2 := by
  intro fs c hfs hconn hpos hv hc hff hn hX
  rcases hX with hX | ⟨⟨s, hs, hR⟩, -⟩
  · exact h fs c hfs hconn hpos hv hc hff hn hX
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact Or.inr (sp3S098_wit hfs hff hR)
    · exact Or.inr (sp3S103_wit hfs hff hR)
    · exact Or.inr (sp3S105_wit hfs hff hR)

/-- **`HL_sporadic_cover`** from `SpoHOpen3` and `SpoHMix`. -/
theorem spo_cover3 (hO : SpoHOpen3) (hM : SpoHMix) : HL_sporadic_cover :=
  spo_cover2 (sp3_open hO) hM

/-! `Spo3/Chain.lean`: S174, S176, S188, S227 (`spoSk41, 42, 46, 52`) in every realisation (an
`SO(8)` node with two `SU(2)` leaves; fork–chain–fork pattern, invariant `tr(K(M_a)K(M_b))`). -/

/-- The members of `spoUSk` whose triality-mixed realisations are still open. -/
def spoUSk2 : List Skeleton := [spoSk35, spoSk38, spoSk39, spoSk43, spoSk45, spoSk47, spoSk48, spoSk49, spoSk50, spoSk51, spoSk53, spoSk54, spoSk55]

/-- **Hypothesis (refines `SpoHMix`)**: triality-mixed realisations of `spoUSk2`. -/
def SpoHMix2 : Prop := HLCover (fun fs c => (∃ s ∈ spoUSk2, Realizes s fs c) ∧ ¬ D4Uniform fs c)

theorem sp3_mix (h : SpoHMix2) : SpoHMix := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨⟨s, hs, hR⟩, hU⟩
  simp only [spoUSk, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h fs c hfs hconn hpos hv hc hff hn ⟨⟨_, by simp [spoUSk2], hR⟩, hU⟩
  · exact h fs c hfs hconn hpos hv hc hff hn ⟨⟨_, by simp [spoUSk2], hR⟩, hU⟩
  · exact h fs c hfs hconn hpos hv hc hff hn ⟨⟨_, by simp [spoUSk2], hR⟩, hU⟩
  · exact Or.inr (sp3S174_wit hfs hff hR)
  · exact Or.inr (sp3S176_wit hfs hff hR)
  · exact h fs c hfs hconn hpos hv hc hff hn ⟨⟨_, by simp [spoUSk2], hR⟩, hU⟩
  · exact h fs c hfs hconn hpos hv hc hff hn ⟨⟨_, by simp [spoUSk2], hR⟩, hU⟩
  · exact Or.inr (sp3S188_wit hfs hff hR)
  · exact h fs c hfs hconn hpos hv hc hff hn ⟨⟨_, by simp [spoUSk2], hR⟩, hU⟩
  · exact h fs c hfs hconn hpos hv hc hff hn ⟨⟨_, by simp [spoUSk2], hR⟩, hU⟩
  · exact h fs c hfs hconn hpos hv hc hff hn ⟨⟨_, by simp [spoUSk2], hR⟩, hU⟩
  · exact h fs c hfs hconn hpos hv hc hff hn ⟨⟨_, by simp [spoUSk2], hR⟩, hU⟩
  · exact h fs c hfs hconn hpos hv hc hff hn ⟨⟨_, by simp [spoUSk2], hR⟩, hU⟩
  · exact Or.inr (sp3S227_wit hfs hff hR)
  · exact h fs c hfs hconn hpos hv hc hff hn ⟨⟨_, by simp [spoUSk2], hR⟩, hU⟩
  · exact h fs c hfs hconn hpos hv hc hff hn ⟨⟨_, by simp [spoUSk2], hR⟩, hU⟩
  · exact h fs c hfs hconn hpos hv hc hff hn ⟨⟨_, by simp [spoUSk2], hR⟩, hU⟩

/-- **`HL_sporadic_cover`** from `SpoHOpen3` and `SpoHMix2`. -/
theorem spo_cover4 (hO : SpoHOpen3) (hM : SpoHMix2) : HL_sporadic_cover :=
  spo_cover3 hO (sp3_mix hM)

/-! ## Branch `ub-spomix` (`smx_`): `SpoHMix2` holds

`SpoMix/Sub.lean`: the `Ẽ₇`/`Ẽ₈` placements `spoA35, …, spoA55` of the members of `spoUSk2` put
their `SO(8)` nodes at vertices allowed by the mixed `Ẽ` data `mxeD7o`/`mxeD8o`
(`Cover/EtMixT.lean`: exact triality transports of the certificate blocks); `smx_sub_witness`
(`AdeSub.mxe_witness`) gives a Higgs witness of **every** realisation. -/

/-- **`SpoHMix2` holds.** -/
theorem smx_spoHMix2 : SpoHMix2 := by
  intro fs c hfs _ _ _ _ hff _ ⟨⟨s, hs, hR⟩, _⟩
  refine Or.inr ?_
  simp only [spoUSk2, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact smx_W35 hfs hff hR
  · exact smx_W38 hfs hff hR
  · exact smx_W39 hfs hff hR
  · exact smx_W43 hfs hff hR
  · exact smx_W45 hfs hff hR
  · exact smx_W47 hfs hff hR
  · exact smx_W48 hfs hff hR
  · exact smx_W49 hfs hff hR
  · exact smx_W50 hfs hff hR
  · exact smx_W51 hfs hff hR
  · exact smx_W53 hfs hff hR
  · exact smx_W54 hfs hff hR
  · exact smx_W55 hfs hff hR

/-- **`HL_sporadic_cover`** from `SpoHOpen3` alone. -/
theorem spo_cover5 (hO : SpoHOpen3) : HL_sporadic_cover :=
  spo_cover4 hO smx_spoHMix2

/-! ## Branch `ub-spo11` (`s11_`): the `SO(11)` family

`Spo4/SO11.lean`: S111, S116, S118, S120, S122, S123 (`spoSk26, 28, 29, 30, 31, 32`) in every
realisation (no `SO(8)` node): an exact `so(7)` gluing of the three arms over `ℚ(i)`. -/

/-- The `SO(12)` open members still without a witness (S154, S166, S173, S185). -/
def spoOpen4Sk : List Skeleton := [spoSk36, spoSk37, spoSk40, spoSk44]

/-- **Hypothesis (refines `SpoHOpen3`)**: the members of `spoOpen4Sk`. -/
def SpoHOpen4 : Prop := HLCover (fun fs c => ∃ s ∈ spoOpen4Sk, Realizes s fs c)

theorem s11_open (h : SpoHOpen4) : SpoHOpen3 := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨s, hs, hR⟩
  simp only [spoOpen2Sk, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (s11S111W' hfs hff hR)
  · exact Or.inr (s11S116W' hfs hff hR)
  · exact Or.inr (s11S118W' hfs hff hR)
  · exact Or.inr (s11S120W' hfs hff hR)
  · exact Or.inr (s11S122W' hfs hff hR)
  · exact Or.inr (s11S123W' hfs hff hR)
  all_goals exact h fs c hfs hconn hpos hv hc hff hn ⟨_, by simp [spoOpen4Sk], hR⟩

/-- **`HL_sporadic_cover`** from `SpoHOpen4` and `SpoHMix2`. -/
theorem s11_cover5 (hO : SpoHOpen4) (hM : SpoHMix2) : HL_sporadic_cover :=
  spo_cover4 (s11_open hO) hM

/-! `Spo4/SO12S.lean`: S154, S173 (`spoSk36, spoSk40`) in every realisation (no `SO(8)` pattern
node; spinor-only `Spin(7)` arm with moment in `spin(7)^⊥`); `Spo4/SO12.lean`: S166, S185 (`spoSk37, spoSk44`) in
every `D4Uniform` realisation (the `Ẽ₇` certificate with a `Spin(7)`-gadget leg). -/

/-- **Hypothesis (refines `SpoHOpen4`)**: the triality-mixed realisations of S166, S185. -/
def SpoHOpen5 : Prop :=
  HLCover (fun fs c => (∃ s ∈ [spoSk37, spoSk44], Realizes s fs c) ∧ ¬ D4Uniform fs c)

theorem s11_open4 (h : SpoHOpen5) : SpoHOpen4 := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨s, hs, hR⟩
  simp only [spoOpen4Sk, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact Or.inr (s11S154_wit hfs hff hR)
  · by_cases hU : D4Uniform fs c
    · exact Or.inr (s11S166_wit hfs hff hU hR)
    · exact h fs c hfs hconn hpos hv hc hff hn ⟨⟨_, by simp, hR⟩, hU⟩
  · exact Or.inr (s11S173_wit hfs hff hR)
  · by_cases hU : D4Uniform fs c
    · exact Or.inr (s11S185_wit hfs hff hU hR)
    · exact h fs c hfs hconn hpos hv hc hff hn ⟨⟨_, by simp, hR⟩, hU⟩

/-- **`HL_sporadic_cover`** from `SpoHOpen5` and `SpoHMix2`. -/
theorem spo_cover6 (hO : SpoHOpen5) (hM : SpoHMix2) : HL_sporadic_cover :=
  s11_cover5 (s11_open4 hO) hM

/-- **`HL_sporadic_cover`** from `SpoHOpen5` alone (mixed realisations of S166, S185). -/
theorem spo_cover7 (hO : SpoHOpen5) : HL_sporadic_cover :=
  spo_cover6 hO smx_spoHMix2

/-- **`SpoHOpen5` holds**: S166 and S185 have a Higgs witness in every realisation
(`s11S166X_wit`, `s11S185X_wit`, `Spo4/SO12X.lean`): a witness in which the `SO(8)` node carries
one pattern edge, so the `8`s used on its two skeleton edges are irrelevant. -/
theorem spo_hOpen5 : SpoHOpen5 := by
  intro fs c hfs _ _ _ _ hff _ ⟨⟨s, hs, hR⟩, _⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact Or.inr (s11S166X_wit hfs hff hR)
  · exact Or.inr (s11S185X_wit hfs hff hR)

/-- **`HL_sporadic_cover`.** -/
theorem spo_cover8 : HL_sporadic_cover := spo_cover7 spo_hOpen5

end Higgsless
end N2
