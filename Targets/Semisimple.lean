import N2Classification.Semisimple.FixedTriples
import N2Classification.Semisimple.SUSporadic
import N2Classification.Semisimple.MultiGons

/-!
# Phase 3 targets: multi-charged matter at arbitrary rank ([BT] Tables 3–4) — proved

The four statements below are proved (axioms `propext`, `Classical.choice`, `Quot.sound`); the
proofs live in the main library (`N2Classification/Semisimple/Multi*.lean`). They stay in the
`Targets` library as the reference statements.

The model is that of `N2Classification/Semisimple/Defs.lean`; factors are named by `Factor`, and
[BT]'s tables are the decidable predicates `btPairOK`, `btTripleOK` of
`N2Classification/Semisimple/BTList.lean`.

**Proved special cases** (main library):
* `pair_bound`, `triple_bound` (`Semisimple/Bounds.lean`): the basic inequality
  `(1|2) · indₐ(Rₐ) · ∏ dim_b(R_b) ≤ targetₐ`, for arbitrary factors (`WF`);
* `multi_fixed_pair`, `multi_fixed_triple` (`Semisimple/FixedPairs.lean`, `FixedTriples.lean`):
  the two statements below when all the charged factors are of fixed rank
  (`A₁…A₁₂, B₂…B₁₀, C₂…C₁₀, D₄…D₁₀, G₂, F₄, E₆, E₇, E₈`);
* `exceptional_isolated`: `F₄, E₆, E₇, E₈` never share a hyper with a fixed-rank factor.
* **`SU` factors at all ranks** (`Semisimple/SUMulti.lean`): `su_multi_charged_pair`,
  `su_multi_charged_triple` (the two statements below when the charged factors are `A n`, any
  `n ≥ 1`, the other factors being merely well formed), and `su_no_four_gons`.
* **All-`SU` gauge algebras** (`Semisimple/SULift.lean`, `SUSporadic.lean`): `su_classify_explicit`
  (every hyper is decorated quiver matter or sporadic), `su_shifted_balance` (the content as a
  decorated quiver with a sporadic remainder), `sud_quiver_classification`.


**Proof outline** (see `BLUEPRINT.md`, §3, Q6):
* `MultiWF.lean`: `WF` and `fundDimsB` for `A n, B n, C n, D n` at every rank (explicit coroots,
  simple coroots `⇒ dim ωᵢ ≥ 2`);
* `MultiLarge.lean`: for `SU(N ≥ 14)`, `USp(2m ≥ 22)`, `SO(N ≥ 22)` every `R` with
  `2·ind R ≤ T` is the defining representation (exact `T/ind`, `dim`, reality, [BT] role) or
  *big* (`T < 5·ind`, `dim ≥ 14`), from the Phase 2 reductions `forb_*`;
* `MultiCheck.lean`: kernel checks on the 42 fixed-rank tables (`T ≤ 4·dim·ind`, `T < 53·ind`,
  small-dimension entries, and the defining representations of `SU(14…52)`, `USp(22…52)`,
  `SO(22…52)` against every fixed-rank entry);
* `MultiPair.lean`: [BT] Table 3 (`multi_charged_pair'`); `MultiGons.lean`: Table 4 and no
  4-gons (`multi_charged_triple'`, `no_four_gons'`).
-/

namespace N2
namespace Semisimple

/-- **[BT] Table 3 (2-gons), arbitrary rank.** In a conformal content of admissible simple
factors, a hyper charged under exactly two factors is one of [BT]'s 2-gons. -/
theorem multi_charged_pair (fs : List Factor) (hfs : ∀ f ∈ fs, f.Adm) (c : List SHyper)
    (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
    {h : SHyper} (hh : h ∈ c) {a b : Nat} (ha : a < fs.length) (hb : b < fs.length)
    (hab : a ≠ b) (hnta : ¬ TrivAt (gaugeOf fs) h a) (hntb : ¬ TrivAt (gaugeOf fs) h b)
    (hrest : ∀ d < fs.length, d ≠ a → d ≠ b → TrivAt (gaugeOf fs) h d) :
    btPairOK (fs.getD a .G2) (wAt h a) (fs.getD b .G2) (wAt h b) h.half = true := by
  exact multi_charged_pair' fs hfs c hv hc hh ha hb hab hnta hntb hrest

/-- **[BT] Table 4 (3-gons), arbitrary rank.** A hyper charged under three distinct factors is
the `SU(2)³` trifundamental or the half-hyper of `SU(2)² × USp(4)`. -/
theorem multi_charged_triple (fs : List Factor) (hfs : ∀ f ∈ fs, f.Adm) (c : List SHyper)
    (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
    {h : SHyper} (hh : h ∈ c) {a b d : Nat} (ha : a < fs.length) (hb : b < fs.length)
    (hd : d < fs.length) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hnta : ¬ TrivAt (gaugeOf fs) h a) (hntb : ¬ TrivAt (gaugeOf fs) h b)
    (hntd : ¬ TrivAt (gaugeOf fs) h d) :
    btTripleOK (fs.getD a .G2) (wAt h a) (fs.getD b .G2) (wAt h b) (fs.getD d .G2) (wAt h d)
      h.half = true := by
  exact multi_charged_triple' hfs hv hc hh ha hb hd hab had hbd hnta hntb hntd

/-- **No 4-gons** ([BT] §3.2): a hyper is charged under at most three factors. -/
theorem no_four_gons (fs : List Factor) (hfs : ∀ f ∈ fs, f.Adm) (c : List SHyper)
    (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
    {h : SHyper} (hh : h ∈ c) : (charged (gaugeOf fs) h).length ≤ 3 := by
  exact no_four_gons' hfs hv hc hh

/-- Every admissible factor is well formed (`MultiWF.lean`: explicit coroots of `A n, B n, C n,
D n` at every rank; the exceptional factors by the kernel). -/
theorem wf_factor (f : Factor) (hf : f.Adm) : WF f.data := by
  exact wf_factor' f hf

/-! The former target `su_sporadic_load` (load of the sporadic hypers of all-`SU` contents)
is proved in `N2Classification/Semisimple/SUFinalLoad.lean`; the complete classification of
conformal all-`SU` contents is `su_classification` (`N2Classification/Semisimple/SUFinal.lean`). -/

end Semisimple
end N2

