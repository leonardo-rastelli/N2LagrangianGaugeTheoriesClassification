import Targets.HiggslessADE
import N2Classification.Higgsless.DTilde.Counter
import N2Classification.Higgsless.DTilde.Spin7Leaf
import N2Classification.Higgsless.DTilde.Leaf

/-!
# Branch `ub-dtilde` (`dtl_`): `adeH_dtIso` is false; the corrected split of `adeH_dtB3`

**`dtl_dtIso_false`.**  The combinatorial hypothesis `adeH_dtIso` (every mixed-`SO(7)` `D̃`
skeleton is a listed one or a chain `trunk (tkX A) B L'` through the `SO(8) – USp(6)` plateau) is
**false**: the skeleton `dtl_cex` (`Higgsless/DTilde/Counter.lean`)

  `[SU(2)_S, SU(2)_S] SO(7) – USp(6) – SO(9) – USp(8)+½𝟖 – (SO(10) – USp(8))⁴ ⋯ (mirror)`

is a flavor-free (`budgetOK`, `ffB`) `D̃₁₈` with a mixed `SO(7)` and skeleton count
`n_h = n_v = 528`, but it has an `SO(10)` node, which no listed skeleton and no such trunk has
(`SkMap` preserves kinds).  It is one member of an infinite two-parameter family: a ramp
`SO(7) – USp(6) – SO(9) – USp(8) – ⋯` of slope 1 up to a plateau `SO(c+2) – USp(c)` of any height
`c = 8, 10, 12, …` and any length (the `½□` sit at the two bends); the far end is any regular
`D̃` end.  `hl-etirr`'s enumeration missed them because it searched plateaus only at `c = 6`
(`scripts/higgsless_etirr/plateau.py`) and plateau-free trees only up to `M ≤ 44`.
Numerically (`scripts/higgsless_dtilde/`): the transfer-matrix search `dtdp3.py` finds members
with `n_h ≤ n_v` at every `c ≤ 24` tried; Kempf–Ness on the full Lagrangian finds a Higgs-branch
zero for `dtl_cex` and for the smallest unlisted members tried (`hk_c8.py`, `hk_t1.py`).

**The corrected split.**  A mixed `SO(7)` is *leaf-type* if every `8_s` edge at it goes to a leaf
(`dtl_LeafMix`); otherwise some mixed `SO(7)` uses `8_s` towards a path node.

* Path-type (`¬ dtl_LeafMix`): the transfer-matrix search (`t2check.py`, all `M ≤ 14`, labels
  `≤ 10`) finds labels `≤ 6` only, and every member is a `dtB3Sk0` member or a plateau chain of
  `hl-etirr`'s list.  Local argument: an `SO(7)` with `8_s` towards a path `USp(2n)` has
  `∑ N_USp = 10` at the `SO(7)`, so `n = 3`, and that `USp(6)` sees the `8_s` as an `SO(8)`, so by
  concavity every label is `≤ 6`.  This is `adeH_dtPathIso` (combinatorial, the old statement
  restricted to path-type members; `dtOpenSk` is not needed: its two members are leaf-type).
* Leaf-type (`dtl_LeafMix`): all the new families (and `dtOpenSk`).  Hypothesis
  `adeH_dtLeafMix` (physics).  Proposed proof: transport, as in `Mixed/Core.lean` for `SO(8)`.
  A leaf edge of the regular `D̃` witness at an `SO`-type fork is an isotropic `USp(2)` block
  (`QᵀQ = 0`, rank 2), so its `so(7)` moment is a minimal nilpotent; `Spin(7) ⊂ SO(8)` through
  `8_s` is the triality image of the standard `SO(7)`, and `O_min(so(8))` is triality invariant,
  so there is an `8 × 2` block `Q'` with `φ_S(soC Q') = φ_V(soC Q)` and `spC Q' = spC Q`.  The
  path edges at the fork stay in the `7`.  This gives a witness for every leaf-type member, every
  length and height, without any enumeration.
  **Done** (`Higgsless/DTilde/Spin7Leaf.lean`): the four leaf blocks of `wDtoo3` have exact
  Gaussian-integer transports (`dtl_tr_A … dtl_tr_D`, scale 2), and `dtl_pmDtooS k` is an
  `ExWitness` of the `D̃` chain (both ends `SO`, path `3 + 2k`, every `k`) whose end `0` is a
  mixed `SO(7)` (`7` on the path, `8_s` on both leaves).  **Missing**: the other end/leaf
  variants (one `8_s` leaf; both ends mixed; the `wDtuo2` family) and the generic placement of
  such split patterns from a `TreeCtx` of `dtilde M` (an `AdeSub`/`LPat` with two pattern nodes,
  roles `soV 7` and `so7S`, at the mixed fork, as `TreeCtx.sub` does for one role per vertex).

`dtl_adeH_dtB3`: `adeH_dtB3` from `adeH_dtLeafMix` and `adeH_dtPathIso`.

**Branch `ub-dleaf` (`dlf_`): `adeH_dtLeafMix` is proved** (`dlf_adeH_dtLeafMix`, no hypothesis),
hence `dlf_adeH_dtB3 : adeH_dtPathIso → adeH_dtB3`.  Proof (`Higgsless/DTilde/`):
* `LeafW.lean`: base witnesses for every split variant (one or both ends mixed, one or two `8_s`
  leaves; `SO/SO` and `USp/SO` chains), exact Gaussian-integer certificates, with trunk insertion;
* `Place.lean`, `Variants.lean`, `VarData.lean`: placement data `DPl` on the canonical `D̃`
  numbering, preserved by trunk insertion (`dlf_DPl_ins`); all `(M, b0, end configurations)`
  (`dlf_DVar_all`, 36 placements checked by `decide`);
* `PlaceSk.lean`: `dlf_place`, the generic placement on a `TreeCtx` (padding to the actual ranks,
  `LPat.exWitness`, mixed `SO(7)` copies `tk_sn7m`);
* `Leaf.lean`: the case analysis `dlf_leafmix_witness` (a mixed `SO(7)` is an end, its path edge
  is a `7`, every other node has one role, types alternate).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue Quiver HU

/-- **`adeH_dtIso` is false** (for any realisation of `dtl_cex`, which exists: it is a
conformal flavor-free Lagrangian). -/
theorem dtl_dtIso_false (h : adeH_dtIso) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hU : D4Uniform fs c)
    (hR : Realizes dtl_cex fs c) : False := by
  rcases h fs c hfs hff hU dtl_cex 13 dtl_cex_ok.1 dtl_cex_ok.2 dtl_cex_shape hR dtl_cex_mix with
    ⟨t, ht, σ, τ, fl, hm⟩ | ⟨A, hA, B, hB, L', -, σ, τ, fl, hm⟩
  · exact dtl_cex_noMap (dtl_noD5_lists t ht) hm
  · exact dtl_cex_noMap (dtl_noD5_trunk (dtl_noD5_ends A hA) (dtl_noD5_mix B hB) L') hm

/-- Number of edges at a node. -/
def dtl_deg (s : Skeleton) (v : Nat) : Nat := (s.edges.filter fun e => e.a == v || e.b == v).length

/-- **Leaf-type mixed `SO(7)`s**: at every `SO(7)` that uses `8_s` on an edge and another irrep on
another edge, every `8_s` edge goes to a leaf. -/
def dtl_LeafMix (s : Skeleton) : Prop :=
  ∀ x k k', k < s.edges.length → k' < s.edges.length →
    ((s.edges.getD k dE).a = x ∨ (s.edges.getD k dE).b = x) →
    ((s.edges.getD k' dE).a = x ∨ (s.edges.getD k' dE).b = x) → kindAt s x = .fac (.B 3) →
    ade_crep x (s.edges.getD k dE) = .S → ade_crep x (s.edges.getD k' dE) ≠ .S →
    dtl_deg s (ade_oend x (s.edges.getD k dE)) = 1

theorem dtl_cex_leaf : dtl_LeafMix dtl_cex := by
  intro x k k' hk hk' hx hx' hB hS hV
  have : ∀ k < 18, ∀ x < 19, ((dtl_cex.edges.getD k dE).a = x ∨ (dtl_cex.edges.getD k dE).b = x) →
      kindAt dtl_cex x = .fac (.B 3) → ade_crep x (dtl_cex.edges.getD k dE) = .S →
      dtl_deg dtl_cex (ade_oend x (dtl_cex.edges.getD k dE)) = 1 := by decide +kernel
  have hk18 : k < 18 := hk
  have hends : ∀ k < 18, (dtl_cex.edges.getD k dE).a < 19 ∧ (dtl_cex.edges.getD k dE).b < 19 := by
    decide +kernel
  have hx19 : x < 19 := by
    rcases hx with hx | hx
    · rw [← hx]; exact (hends k hk18).1
    · rw [← hx]; exact (hends k hk18).2
  exact this k hk18 x hx19 hx hB hS

/-- **Physics hypothesis: leaf-type mixed `SO(7)`** (every length and height; proposed proof by
the minimal-nilpotent transport `7 → 8_s`). -/
def adeH_dtLeafMix : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ ∃ s L, budgetOK s = true ∧ ffB s = true ∧
    EffShape s (dtilde (L + 1)) ∧ Realizes s fs c ∧ ¬ ade_NoMixB3 s ∧ dtl_LeafMix s)

/-- **Combinatorial hypothesis: path-type mixed `SO(7)`** (labels `≤ 6`): a listed member or a
plateau chain `trunk (tkX A) B L'` with a mixed end. -/
def adeH_dtPathIso : Prop :=
  ∀ (fs : List Factor) (c : List SHyper), (∀ f ∈ fs, f.Adm) → FlavorFree fs c →
    D4Uniform fs c → ∀ s L, budgetOK s = true → ffB s = true → EffShape s (dtilde (L + 1)) →
    Realizes s fs c → ¬ ade_NoMixB3 s → ¬ dtl_LeafMix s →
    (∃ t ∈ dtB3Sk0, ∃ σ τ fl, N2.Catalogue.SkMap s t σ τ fl) ∨
    ∃ A ∈ usp6Ends, ∃ B ∈ dtMixEnds, ∃ L', L' % 2 = 0 ∧
      ∃ σ τ fl, N2.Catalogue.SkMap s (trunk (tkX A) B L') σ τ fl

/-- **`adeH_dtB3` from the corrected split.** -/
theorem dtl_adeH_dtB3 (hL : adeH_dtLeafMix) (hP : adeH_dtPathIso) : adeH_dtB3 := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨hU, s, L, hb, hf, hS, hR, hB⟩
  by_cases hlm : dtl_LeafMix s
  · exact hL fs c hfs hconn hpos hv hc hff hn ⟨hU, s, L, hb, hf, hS, hR, hB, hlm⟩
  · rcases hP fs c hfs hff hU s L hb hf hS hR hB hlm with ⟨t, ht, σ, τ, fl, hm⟩ |
      ⟨A, _, B, hB', L', hL', σ, τ, fl, hm⟩
    · exact Or.inr (dtB3_wit0 t ht hfs hff hU (N2.Catalogue.realizes_map hm hR))
    · exact Or.inr (dtB3_witK A hB' hL' hfs hff (N2.Catalogue.realizes_map hm hR))

/-- **`adeH_dtLeafMix` holds** (branch `ub-dleaf`). -/
theorem dlf_adeH_dtLeafMix : adeH_dtLeafMix := by
  intro fs c hfs _ _ _ _ hff _ ⟨hU, s, L, hb, hf, hS, hR, hB, hlm⟩
  exact Or.inr (N2.HU.dlf_leafmix_witness hfs hff hU hb hf hS (by omega) hR hB hlm)

/-- **`adeH_dtB3` from `adeH_dtPathIso` alone.** -/
theorem dlf_adeH_dtB3 (hP : adeH_dtPathIso) : adeH_dtB3 := dtl_adeH_dtB3 dlf_adeH_dtLeafMix hP

end Higgsless
end N2
