import N2Classification.Higgsless.Upper.DualFrames
import Targets.HiggslessCover
import N2Classification.Higgsless.Cover.ADEDt0
import N2Classification.Higgsless.Cover.ADEDual
import N2Classification.Higgsless.Cover.ADEDualV
import N2Classification.Higgsless.Cover.ADEDtW
import N2Classification.Higgsless.Cover.ADEEtilde
import N2Classification.Higgsless.Cover.ETList
import N2Classification.Higgsless.Cover.FinReg

/-!
# `HL_ADE_cover`: split by effective shape (`ade_`)

`ade_FFShape Q fs c`: a flavor-free Dynkin/affine tree (`FFADE`) whose effective shape satisfies
`Q`. `FFADE` is the union of the shapes `D̃₄` (`dtilde 0`), `D̃_{L+5}` (`dtilde (L+1)`),
`Ẽ₆, Ẽ₇, Ẽ₈` and the finite `A, D, E` (`ade_ffade_split`).

* `ade_dt0_cover` (**proved**): the `D̃₄` shape with uniform `SO(8)` nodes has a Higgs witness at
  every rank (`ade_dt0`).
* The other uniform shapes are the named hypotheses `adeH_dtilde`, `adeH_etilde`, `adeH_finite`.
  **`adeH_finite` is false as stated** if the paper's `SO(5) ≅ USp(4)` class S duality holds:
  `ade_skD5dual_ffade` exhibits `USp(4)[SO(4), SO(4), SO(5)–USp(2)–SO(3)]`, a frame of (v) at
  `m = 4` (expected Higgsless) which is `FFADE`, finite `D₅`, and not of the form of any
  `InPaperList` skeleton. The fix is to add these frames to `InPaperList` (as was done for the
  triality frames with `InPaperListTwisted`).
* Mixed `SO(8)` nodes: `MixedSO8ADE` is split by shape into `adeH_mixDt0`, `adeH_mixDtilde`,
  `adeH_mixEtilde`, `adeH_mixFinite` (`ade_mixed_of`). The pattern lemma that would give
  `adeH_mixDt0` is `adeH_so8MixStar` (an `SO(8)` centre of a `D̃₄` star whose four half edges use
  `8`s that are not all equal).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue Quiver HU

/-- Flavor-free trees of a given effective shape. -/
def ade_FFShape (Q : Pattern → Prop) (fs : List Factor) (c : List SHyper) : Prop :=
  ∃ s, budgetOK s = true ∧ ffB s = true ∧ (∃ P, Q P ∧ EffShape s P) ∧ Realizes s fs c

theorem ade_ffade_split {fs : List Factor} {c : List SHyper} (h : FFADE fs c) :
    ade_FFShape (· = dtilde 0) fs c ∨ ade_FFShape (fun P => ∃ L, P = dtilde (L + 1)) fs c ∨
    ade_FFShape (fun P => P = e6t ∨ P = e7t ∨ P = e8t) fs c ∨ ade_FFShape IsFiniteADE fs c := by
  obtain ⟨s, hb, hf, ⟨P, hP, hS⟩, hR⟩ := h
  rcases hP with hP | ⟨L, rfl⟩ | hP | hP | hP
  · exact Or.inr (Or.inr (Or.inr ⟨s, hb, hf, ⟨P, hP, hS⟩, hR⟩))
  · cases L with
    | zero => exact Or.inl ⟨s, hb, hf, ⟨_, rfl, hS⟩, hR⟩
    | succ L => exact Or.inr (Or.inl ⟨s, hb, hf, ⟨_, ⟨L, rfl⟩, hS⟩, hR⟩)
  all_goals exact Or.inr (Or.inr (Or.inl ⟨s, hb, hf, ⟨P, by simp [hP], hS⟩, hR⟩))

theorem ade_FFShape.ffade {Q : Pattern → Prop} (hQ : ∀ P, Q P → IsTreeADE P)
    {fs : List Factor} {c : List SHyper} (h : ade_FFShape Q fs c) : FFADE fs c := by
  obtain ⟨s, hb, hf, ⟨P, hP, hS⟩, hR⟩ := h
  exact ⟨s, hb, hf, ⟨P, hQ P hP, hS⟩, hR⟩

/-- **The `D̃₄` shape, uniform `SO(8)` nodes: proved at every rank.** -/
theorem ade_dt0_cover :
    HLCover (fun fs c => ade_FFShape (· = dtilde 0) fs c ∧ D4Uniform fs c) := by
  intro fs c hfs _ _ _ _ hff _ ⟨⟨s, hb, hf, ⟨P, hP, hS⟩, hR⟩, hU⟩
  subst hP
  exact Or.inr (ade_dt0 hfs hff hU hb hf hS hR)

/-! ## Remaining uniform shapes (named hypotheses) -/

/-- `D̃_{L+5}`, `L ≥ 0`, uniform `SO(8)` nodes. -/
def adeH_dtilde : Prop :=
  HLCover (fun fs c => ade_FFShape (fun P => ∃ L, P = dtilde (L + 1)) fs c ∧ D4Uniform fs c)
/-- `Ẽ₆, Ẽ₇, Ẽ₈`, uniform `SO(8)` nodes. -/
def adeH_etilde : Prop :=
  HLCover (fun fs c => ade_FFShape (fun P => P = e6t ∨ P = e7t ∨ P = e8t) fs c ∧ D4Uniform fs c)
/-- Finite `A, D, E`, uniform `SO(8)` nodes. **False as stated** (dual frames, `ADEDual.lean`)
unless `InPaperList` is extended by the `SO(5) ≅ USp(4)` frames of (v). -/
def adeH_finite : Prop :=
  HLCover (fun fs c => ade_FFShape IsFiniteADE fs c ∧ D4Uniform fs c)

/-! ## Mixed `SO(8)` nodes (named hypotheses) -/

def adeH_mixDt0 : Prop :=
  HLCover (fun fs c => ade_FFShape (· = dtilde 0) fs c ∧ ¬ D4Uniform fs c)
def adeH_mixDtilde : Prop :=
  HLCover (fun fs c => ade_FFShape (fun P => ∃ L, P = dtilde (L + 1)) fs c ∧ ¬ D4Uniform fs c)
def adeH_mixEtilde : Prop :=
  HLCover (fun fs c => ade_FFShape (fun P => P = e6t ∨ P = e7t ∨ P = e8t) fs c ∧
    ¬ D4Uniform fs c)
def adeH_mixFinite : Prop :=
  HLCover (fun fs c => ade_FFShape IsFiniteADE fs c ∧ ¬ D4Uniform fs c)

/-- Pattern lemma for `hl-exact`: a `D̃₄` star at an `SO(8)` node (four half edges into four
distinct non-`so4` nodes, all through the role `soV 8`, i.e. any of `8_v, 8_s, 8_c` on each
edge) has a Higgs witness, for every flavor-free realisation. With it, the only change in
`ade_star_witness` is the weight of the centre (`AdeSub.wt_eq`). -/
def adeH_so8MixStar : Prop :=
  ∀ (s : Skeleton) (fs : List Factor) (c : List SHyper), (∀ f ∈ fs, f.Adm) → FlavorFree fs c →
    Realizes s fs c → ∀ (i : Nat) (ks js : Nat → Nat), StarAt s i (.soV 8) ks js →
    kindAt s i = .fac (.D 4) → HasHiggsWitness fs c

theorem ade_mixed_of (h0 : adeH_mixDt0) (h1 : adeH_mixDtilde) (h2 : adeH_mixEtilde)
    (h3 : adeH_mixFinite) : MixedSO8ADE := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨hF, hU⟩
  rcases ade_ffade_split hF with h | h | h | h
  · exact h0 fs c hfs hconn hpos hv hc hff hn ⟨h, hU⟩
  · exact h1 fs c hfs hconn hpos hv hc hff hn ⟨h, hU⟩
  · exact h2 fs c hfs hconn hpos hv hc hff hn ⟨h, hU⟩
  · exact h3 fs c hfs hconn hpos hv hc hff hn ⟨h, hU⟩

/-- **`HL_ADE_cover` from the shape hypotheses** (`D̃₄` uniform: proved). -/
theorem cov_ade_cover (hM : MixedSO8ADE) (hD : adeH_dtilde) (hE : adeH_etilde)
    (hF : adeH_finite) : HL_ADE_cover := by
  intro fs c hfs hconn hpos hv hc hff hn hA
  by_cases hU : D4Uniform fs c
  · rcases ade_ffade_split hA with h | h | h | h
    · exact ade_dt0_cover fs c hfs hconn hpos hv hc hff hn ⟨h, hU⟩
    · exact hD fs c hfs hconn hpos hv hc hff hn ⟨h, hU⟩
    · exact hE fs c hfs hconn hpos hv hc hff hn ⟨h, hU⟩
    · exact hF fs c hfs hconn hpos hv hc hff hn ⟨h, hU⟩
  · exact hM fs c hfs hconn hpos hv hc hff hn ⟨hA, hU⟩

/-! ## Reductions of the uniform shape hypotheses (branch `hl-ade2`) -/

/-- Cover up to the `SO(5) ≅ USp(4)` dual frames of (v). -/
def HLCoverD (F : List Factor → List SHyper → Prop) : Prop :=
  ∀ (fs : List Factor) (c : List SHyper), (∀ f ∈ fs, f.Adm) → ChargeConnected fs c →
    0 < fs.length → (∀ h ∈ c, Valid (gaugeOf fs) h) → Conformal (gaugeOf fs) c →
    FlavorFree fs c → NoMoreHypers fs c → F fs c →
    InPaperList fs c ∨ IsDualFrameV fs c ∨ HasHiggsWitness fs c

theorem HLCover.toD {F : List Factor → List SHyper → Prop} (h : HLCover F) : HLCoverD F := by
  intro fs c hfs hconn hpos hv hc hff hn hF
  rcases h fs c hfs hconn hpos hv hc hff hn hF with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

theorem HLCoverD.toCover {F : List Factor → List SHyper → Prop}
    (hd : ∀ fs c, IsDualFrameV fs c → InPaperList fs c) (h : HLCoverD F) : HLCover F := by
  intro fs c hfs hconn hpos hv hc hff hn hF
  rcases h fs c hfs hconn hpos hv hc hff hn hF with h | h | h
  · exact Or.inl h
  · exact Or.inl (hd fs c h)
  · exact Or.inr h

/-- **Hypothesis: `D̃_{L+5}` with a mixed `SO(7)` node** (an `SO(7)` acting through `7` on some
edges and `8_s` on others; e.g. the `m ≤ 2` spinor-trade frames
`USp(6)[SO(7)[SU(2)+½□, SU(2)_S], SO(7)_S[SU(2)_S, SU(2)_S]]`). -/
def adeH_dtB3 : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ ∃ s L, budgetOK s = true ∧ ffB s = true ∧
    EffShape s (dtilde (L + 1)) ∧ Realizes s fs c ∧ ¬ ade_NoMixB3 s)

/-- **`adeH_dtilde` from the mixed-`SO(7)` hypothesis**: every other uniform `D̃_{L+5}` member has
a witness (`ade_dtilde_witness`, all `L`, all ranks). -/
theorem ade_dtilde_cover (h : adeH_dtB3) : adeH_dtilde := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨⟨s, hb, hf, ⟨P, ⟨L, hP⟩, hS⟩, hR⟩, hU⟩
  subst hP
  by_cases hB : ade_NoMixB3 s
  · exact Or.inr (ade_dtilde_witness ade_dtW hfs hff hU hb hf hS (by omega) hR hB)
  · exact h fs c hfs hconn hpos hv hc hff hn ⟨hU, s, L, hb, hf, hS, hR, hB⟩

/-- **Hypothesis: irregular `Ẽ` members** (an `so4` node, a node acting through two roles, or a
role dimension below `2δ`), other than the dual frames. -/
def adeH_etIrr : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ ¬ IsDualFrameV fs c ∧ ∃ s P vs,
    (P = e6t ∨ P = e7t ∨ P = e8t) ∧ budgetOK s = true ∧ ffB s = true ∧
    IsoTo s.nodes.length (effAdj s) P vs ∧ Realizes s fs c ∧ ¬ ade_EtReg s P vs)

/-- **`Ẽ₆, Ẽ₇, Ẽ₈`, uniform: covered up to the dual frames**, given `adeH_etIrr`. -/
theorem ade_etilde_coverD (h : adeH_etIrr) :
    HLCoverD (fun fs c => ade_FFShape (fun P => P = e6t ∨ P = e7t ∨ P = e8t) fs c ∧
      D4Uniform fs c) := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨⟨s, hb, hf, ⟨P, hP, ⟨vs, hiso⟩⟩, hR⟩, hU⟩
  by_cases hreg : ade_EtReg s P vs
  · exact Or.inr (Or.inr (ade_etilde_witness hP hfs hff hU hf hiso hR hreg))
  · by_cases hd : IsDualFrameV fs c
    · exact Or.inr (Or.inl hd)
    · rcases h fs c hfs hconn hpos hv hc hff hn ⟨hU, hd, s, P, vs, hP, hb, hf, hiso, hR, hreg⟩
        with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

theorem ade_etilde_of (hd : ∀ fs c, IsDualFrameV fs c → InPaperList fs c) (h : adeH_etIrr) :
    adeH_etilde := (ade_etilde_coverD h).toCover hd

/-- **Hypothesis: finite shapes, uniform, other than the dual frames** (the paper's §3.6
uniqueness: `D_n` with `m ∈ 4ℤ`, `E₇`, `E₈` bifundamental quivers, or a witness). -/
def adeH_finiteD : Prop :=
  HLCover (fun fs c => ade_FFShape IsFiniteADE fs c ∧ D4Uniform fs c ∧ ¬ IsDualFrameV fs c)

theorem ade_finite_coverD (h : adeH_finiteD) :
    HLCoverD (fun fs c => ade_FFShape IsFiniteADE fs c ∧ D4Uniform fs c) := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨hA, hU⟩
  by_cases hd : IsDualFrameV fs c
  · exact Or.inr (Or.inl hd)
  · rcases h fs c hfs hconn hpos hv hc hff hn ⟨hA, hU, hd⟩ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- **`HL_ADE_cover` up to the dual frames**, from the remaining hypotheses. -/
theorem cov_ade_coverD (hM : MixedSO8ADE) (hB3 : adeH_dtB3) (hE : adeH_etIrr)
    (hF : adeH_finiteD) : HLCoverD FFADE := by
  intro fs c hfs hconn hpos hv hc hff hn hA
  by_cases hU : D4Uniform fs c
  · rcases ade_ffade_split hA with h | h | h | h
    · exact ade_dt0_cover.toD fs c hfs hconn hpos hv hc hff hn ⟨h, hU⟩
    · exact (ade_dtilde_cover hB3).toD fs c hfs hconn hpos hv hc hff hn ⟨h, hU⟩
    · exact ade_etilde_coverD hE fs c hfs hconn hpos hv hc hff hn ⟨h, hU⟩
    · exact ade_finite_coverD hF fs c hfs hconn hpos hv hc hff hn ⟨h, hU⟩
  · exact hM.toD fs c hfs hconn hpos hv hc hff hn ⟨hA, hU⟩

/-- **`HL_ADE_cover`** once the dual frames are on the list (`InPaperListDual`). -/
theorem cov_ade_cover' (hd : ∀ fs c, IsDualFrameV fs c → InPaperList fs c) (hM : MixedSO8ADE)
    (hB3 : adeH_dtB3) (hE : adeH_etIrr) (hF : adeH_finiteD) : HL_ADE_cover :=
  (cov_ade_coverD hM hB3 hE hF).toCover hd

/-! ## Narrowing `adeH_etIrr` and `adeH_dtB3` (branch `hl-etirr`)

The two hypotheses are split into a **combinatorial** part (every skeleton of the class is
isomorphic, `Catalogue.SkMap`, to a listed literal; the lists are the Python enumeration
`scripts/higgsless_etirr/members.json`) and a **physics** part restricted to the listed members
that have no kernel witness yet (`etOpenSk`, `dtOpenSk`; all of them have a Higgs branch
numerically, Kempf–Ness on the full Lagrangian, `scripts/higgsless_etirr/hk_*.txt`). -/

/-- Combinatorial: every irregular uniform `Ẽ` skeleton (other than the dual frames) is a listed one. -/
def adeH_etIso : Prop :=
  ∀ (fs : List Factor) (c : List SHyper), (∀ f ∈ fs, f.Adm) → FlavorFree fs c →
    D4Uniform fs c → ¬ IsDualFrameV fs c → ∀ s P vs,
    (P = e6t ∨ P = e7t ∨ P = e8t) → budgetOK s = true → ffB s = true →
    IsoTo s.nodes.length (effAdj s) P vs → Realizes s fs c → ¬ ade_EtReg s P vs →
    ∃ t ∈ etIrrSk ++ etOpenSk, ∃ σ τ fl, N2.Catalogue.SkMap s t σ τ fl

/-- Physics, restricted to the listed irregular `Ẽ` members without a kernel witness. -/
def adeH_etOpen : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ ∃ t ∈ etOpenSk, Realizes t fs c)

/-- **`adeH_etIrr` from the combinatorial list and the open members.** -/
theorem adeH_etIrr_of (hI : adeH_etIso) (hO : adeH_etOpen) : adeH_etIrr := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨hU, hd, s, P, vs, hP, hb, hf, hiso, hR, hreg⟩
  obtain ⟨t, ht, σ, τ, fl, hm⟩ := hI fs c hfs hff hU hd s P vs hP hb hf hiso hR hreg
  have hRt := N2.Catalogue.realizes_map hm hR
  rcases List.mem_append.mp ht with ht | ht
  · exact Or.inr (etIrr_wit t ht hfs hff hU hRt)
  · exact hO fs c hfs hconn hpos hv hc hff hn ⟨hU, t, ht, hRt⟩

/-- Combinatorial: every uniform `D̃_{L+5}` skeleton with a mixed `SO(7)` is a listed one or a
chain `trunk (tkX A) B L'` with a mixed end `B ∈ dtMixEnds`. -/
def adeH_dtIso : Prop :=
  ∀ (fs : List Factor) (c : List SHyper), (∀ f ∈ fs, f.Adm) → FlavorFree fs c →
    D4Uniform fs c → ∀ s L, budgetOK s = true → ffB s = true → EffShape s (dtilde (L + 1)) →
    Realizes s fs c → ¬ ade_NoMixB3 s →
    (∃ t ∈ dtB3Sk0 ++ dtOpenSk, ∃ σ τ fl, N2.Catalogue.SkMap s t σ τ fl) ∨
    ∃ A ∈ usp6Ends, ∃ B ∈ dtMixEnds, ∃ L', L' % 2 = 0 ∧
      ∃ σ τ fl, N2.Catalogue.SkMap s (trunk (tkX A) B L') σ τ fl

/-- Physics, restricted to the listed mixed-`SO(7)` `D̃` members without a kernel witness. -/
def adeH_dtOpen : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ ∃ t ∈ dtOpenSk, Realizes t fs c)

/-- **`adeH_dtB3` from the combinatorial list and the open members.** -/
theorem adeH_dtB3_of (hI : adeH_dtIso) (hO : adeH_dtOpen) : adeH_dtB3 := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨hU, s, L, hb, hf, hS, hR, hB⟩
  rcases hI fs c hfs hff hU s L hb hf hS hR hB with ⟨t, ht, σ, τ, fl, hm⟩ | ⟨A, _, B, hB', L', hL, σ, τ, fl, hm⟩
  · have hRt := N2.Catalogue.realizes_map hm hR
    rcases List.mem_append.mp ht with ht | ht
    · exact Or.inr (dtB3_wit0 t ht hfs hff hU hRt)
    · exact hO fs c hfs hconn hpos hv hc hff hn ⟨hU, t, ht, hRt⟩
  · exact Or.inr (dtB3_witK A hB' hL hfs hff (N2.Catalogue.realizes_map hm hR))

end Higgsless
end N2

/-! ## The dual frames are on the list (`InPaperListDual`, `Upper/DualFrames.lean`) -/

namespace N2
namespace Higgsless

/-- `ade_etilde_of` with the dual-frame hypothesis discharged. -/
theorem ade_etilde (h : adeH_etIrr) : adeH_etilde :=
  ade_etilde_of (fun _ _ => isDualFrameV_paper) h

/-- **`HL_ADE_cover`** from the remaining hypotheses (dual frames discharged). -/
theorem cov_ade_cover_d (hM : MixedSO8ADE) (hB3 : adeH_dtB3) (hE : adeH_etIrr)
    (hF : adeH_finiteD) : HL_ADE_cover :=
  cov_ade_cover' (fun _ _ => isDualFrameV_paper) hM hB3 hE hF

end Higgsless
end N2

/-! ## Finite shapes: regular members are on the list (branch `ub-finite`)

`fin_reg_paper` (`Cover/FinReg.lean`, all arm lengths, no `D4Uniform` needed): a flavor-free
finite-`ADE` tree with no local matter, standard irreps and one irrep per node (`fin_Reg`) realises
`skDn k`, `skE7` or `skE8` (the paper's §3.6 uniqueness: balance + alternation on a finite Dynkin
diagram force (v) on `D_{2k+2}`, (iii) on `E₇`, (iv) on `E₈`; no solution on `A_n`, `D_odd`, `E₆`,
or with an `SO` centre).  What remains is the **irregular** finite members: local matter (a
non-zero residual), an `SO(7)` spinor or `G₂` edge, or a node using two irreps (mixed `USp(4)`,
`SO(7)`). -/

namespace N2
namespace Higgsless

open Semisimple Catalogue Quiver HU

/-- **Hypothesis: irregular finite-shape members** (both `D4Uniform` and mixed), other than the
`SO(5) ≅ USp(4)` dual frames. -/
def adeH_finIrr : Prop :=
  HLCover (fun fs c => ¬ IsDualFrameV fs c ∧ ∃ s P, budgetOK s = true ∧ ffB s = true ∧
    IsFiniteADE P ∧ EffShape s P ∧ Realizes s fs c ∧ ¬ fin_Reg s)

/-- **`adeH_finiteD` from the irregular hypothesis.** -/
theorem adeH_finiteD_of (h : adeH_finIrr) : adeH_finiteD := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨⟨s, hb, hf, ⟨P, hP, hS⟩, hR⟩, hU, hd⟩
  by_cases hreg : fin_Reg s
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hU, fin_reg_paper hfs hff hb hf hP hS hR hreg⟩)))
  · exact h fs c hfs hconn hpos hv hc hff hn ⟨hd, s, P, hb, hf, hP, hS, hR, hreg⟩

/-- **`adeH_mixFinite` from the irregular hypothesis** (regular mixed members are the triality
frames `InPaperListTwisted`). -/
theorem adeH_mixFinite_of (h : adeH_finIrr) : adeH_mixFinite := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨⟨s, hb, hf, ⟨P, hP, hS⟩, hR⟩, _⟩
  by_cases hd : IsDualFrameV fs c
  · exact Or.inl (isDualFrameV_paper hd)
  by_cases hreg : fin_Reg s
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fin_reg_paper hfs hff hb hf hP hS hR hreg))))))
  · exact h fs c hfs hconn hpos hv hc hff hn ⟨hd, s, P, hb, hf, hP, hS, hR, hreg⟩

/-- **`HL_ADE_cover`** with the finite shapes reduced to `adeH_finIrr`. -/
theorem cov_ade_cover_fin (hM : MixedSO8ADE) (hB3 : adeH_dtB3) (hE : adeH_etIrr)
    (hF : adeH_finIrr) : HL_ADE_cover :=
  cov_ade_cover_d hM hB3 hE (adeH_finiteD_of hF)

end Higgsless
end N2
