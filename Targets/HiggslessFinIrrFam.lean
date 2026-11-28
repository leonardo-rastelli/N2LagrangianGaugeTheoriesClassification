import Targets.HiggslessFinIrr
import N2Classification.Higgsless.Cover.FinIrrFam
import N2Classification.Higgsless.Cover.FinIrrStar

/-!
# `adeH_finIrrOpen` reduced to the families (branch `ub-finA`, `fa_`)

The open irregular finite-shape members are split into the explicit families of
`Cover/FinIrrFam.lean` (`docs/HIGGSLESS_FINIRR.md`):

* `fa_hV1`, `fa_hV2`, `fa_hV3`, `fa_hV4`: the `D_n`-type families with modified ends, `k ≥ 3`;
* `fa_hW`: the `m ≡ 2 (4)` family, `k ≥ 2`;
* `fa_hC`: the `c = 6` chains `E_a – USp(6) – (SO(8) – USp(6))^L – E_b`, all `L`;
* `fa_hSp`: the 86 skeleta of `fa_spSk`.

Each is an `HLCover` statement restricted to `D4Uniform` (mixed `SO(8)` nodes go to
`MixedSO8ADE`).  The combinatorial half is the single statement **`fa_classify`**: a
`D4Uniform` member with no placed `D̃` (`fir_DtPlaced`, including the `D̃₄` star) and no placed
`Ẽ` (`fa_EtPlaced`, proved to give a witness) realises one of the family skeleta
(`fa_InFam`).

* `fa_finIrrOpen` (**proved**): `MixedSO8ADE`, `fa_classify` and the seven family hypotheses
  imply `adeH_finIrrOpen`.
* `fa_ade_cover` (**proved**): `HL_ADE_cover` from these and the other named `ADE` hypotheses.
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue Quiver HU

/-! ## The family hypotheses (witnesses: branch `ub-finB`) -/

def fa_hV1 : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ ∃ k, 3 ≤ k ∧ Realizes (fa_skV1 k) fs c)
def fa_hV2 : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ ∃ k, 3 ≤ k ∧ Realizes (fa_skV2 k) fs c)
def fa_hV3 : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ ∃ k, 3 ≤ k ∧ Realizes (fa_skV3 k) fs c)
def fa_hV4 : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ ∃ k b, 3 ≤ k ∧ Realizes (fa_skV4 k b) fs c)
def fa_hW : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ ∃ k, 2 ≤ k ∧ Realizes (fa_skW k) fs c)
def fa_hC : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ ∃ L a b, fa_cOK L a b ∧ Realizes (fa_skC L a b) fs c)
def fa_hSp : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ ∃ s ∈ fa_spSk, Realizes s fs c)

/-! ## The combinatorial statement -/

/-- **The classification of the open irregular finite-shape members** (the combinatorial half
of `adeH_finIrrOpen`). -/
def fa_classify : Prop :=
  ∀ (fs : List Factor) (c : List SHyper) (s : Skeleton) (P : Pattern),
    (∀ f ∈ fs, f.Adm) → ChargeConnected fs c → 0 < fs.length →
    (∀ h ∈ c, Valid (gaugeOf fs) h) → Conformal (gaugeOf fs) c → FlavorFree fs c →
    NoMoreHypers fs c → D4Uniform fs c →
    budgetOK s = true → ffB s = true → IsFiniteADE P → EffShape s P → Realizes s fs c →
    ¬ fin_Reg s → ¬ IsDualFrameV fs c → ¬ fir_DtPlaced fs c → ¬ fa_EtPlaced fs c →
    fa_InFam fs c

/-- `fa_classify` restricted to the effective shapes `Q`. -/
def fa_classifyShape (Q : Pattern → Prop) : Prop :=
  ∀ (fs : List Factor) (c : List SHyper) (s : Skeleton) (P : Pattern),
    (∀ f ∈ fs, f.Adm) → ChargeConnected fs c → 0 < fs.length →
    (∀ h ∈ c, Valid (gaugeOf fs) h) → Conformal (gaugeOf fs) c → FlavorFree fs c →
    NoMoreHypers fs c → D4Uniform fs c →
    budgetOK s = true → ffB s = true → Q P → EffShape s P → Realizes s fs c →
    ¬ fin_Reg s → ¬ IsDualFrameV fs c → ¬ fir_DtPlaced fs c → ¬ fa_EtPlaced fs c →
    fa_InFam fs c

/-- **`fa_classify` by shape**: paths `A_k`, `D_k = tri 1 1 (k − 3)`, `E₆, E₇, E₈`. -/
theorem fa_classify_of (hA : fa_classifyShape (fun P => ∃ k, 0 < k ∧ P = path k))
    (hD : fa_classifyShape (fun P => ∃ k, 4 ≤ k ∧ P = tri 1 1 (k - 3)))
    (hE : fa_classifyShape (fun P => P = tri 1 2 2 ∨ P = tri 1 2 3 ∨ P = tri 1 2 4)) :
    fa_classify := by
  intro fs c s P a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 hP
  rcases hP with h | h | h | h | h
  · exact hA fs c s P a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 h
  · exact hD fs c s P a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 h
  · exact hE fs c s P a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 (Or.inl h)
  · exact hE fs c s P a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 (Or.inr (Or.inl h))
  · exact hE fs c s P a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 (Or.inr (Or.inr h))

/-- **`adeH_finIrrOpen` from the classification and the family hypotheses.** -/
theorem fa_finIrrOpen (hM : MixedSO8ADE) (hcl : fa_classify) (h1 : fa_hV1) (h2 : fa_hV2)
    (h3 : fa_hV3) (h4 : fa_hV4) (hW : fa_hW) (hC : fa_hC) (hS : fa_hSp) : adeH_finIrrOpen := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨hd, ⟨s, P, hb, hf, hP, hSh, hR, hreg⟩, hdt⟩
  by_cases hU : D4Uniform fs c
  · by_cases het : fa_EtPlaced fs c
    · exact Or.inr (fa_EtPlaced_wit hfs hff het)
    have hfam := hcl fs c s P hfs hconn hpos hv hc hff hn hU hb hf hP hSh hR hreg hd hdt het
    rcases hfam with h | h | h | h | h | h | h
    · exact h1 fs c hfs hconn hpos hv hc hff hn ⟨hU, h⟩
    · exact h2 fs c hfs hconn hpos hv hc hff hn ⟨hU, h⟩
    · exact h3 fs c hfs hconn hpos hv hc hff hn ⟨hU, h⟩
    · exact h4 fs c hfs hconn hpos hv hc hff hn ⟨hU, h⟩
    · exact hW fs c hfs hconn hpos hv hc hff hn ⟨hU, h⟩
    · exact hC fs c hfs hconn hpos hv hc hff hn ⟨hU, h⟩
    · exact hS fs c hfs hconn hpos hv hc hff hn ⟨hU, h⟩
  · exact hM fs c hfs hconn hpos hv hc hff hn ⟨⟨s, hb, hf, ⟨P, Or.inl hP, hSh⟩, hR⟩, hU⟩

/-! ## Instantiation lemmas for `fa_classify` -/

/-- **A trivalent `USp(2n)` node (`n ≥ 3`) with a leaf `½□` is a placed `D̃₄` star**: such
members are not in `adeH_finIrrOpen`. -/
theorem fa_star_placed {fs : List Factor} {c : List SHyper} {s : Skeleton}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes s fs c)
    (hU : D4Uniform fs c) (T : FaStar s) : fir_DtPlaced fs c := by
  obtain ⟨D⟩ := realData_of hR
  exact fir_DtPlaced_of hR hU (FaStar.toDt (T := T) D hfs hff).toPl

/-- **`HL_ADE_cover`** with the finite irregular shapes reduced to the families. -/
theorem fa_ade_cover (hM : MixedSO8ADE) (hB3 : adeH_dtB3) (hE : adeH_etIrr) (hcl : fa_classify)
    (h1 : fa_hV1) (h2 : fa_hV2) (h3 : fa_hV3) (h4 : fa_hV4) (hW : fa_hW) (hC : fa_hC)
    (hS : fa_hSp) : HL_ADE_cover :=
  cov_ade_cover_finOpen hM hB3 hE (fa_finIrrOpen hM hcl h1 h2 h3 h4 hW hC hS)

end Higgsless
end N2
