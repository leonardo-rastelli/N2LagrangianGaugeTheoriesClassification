import N2Classification.Higgsless.Upper.Paper

/-!
# `SO(5) ≅ USp(4)` dual frames inside `FFADE` (`ade_`)

The paper (`new_ver2.tex`, App. "`SO(5) ≅ USp(4)` duality", and the footnote on
`SO(5) – (USp(2) – SO(3))³`) identifies the branch `– USp(4)_{Λ²} – SU(2) – SU(2)_{adj}`
(`– SO(5) – USp(2) – SO(3)`) with `– USp(4) – SO(4)` by class S duality. Replacing an `SO(4)`
end of the `D_n` family (v) by it gives flavor-free Dynkin/affine trees with the same `n_h, n_v`
that are **not** on `InPaperList` and are expected to be Higgsless (a duality frame of (v)).

`ade_skD5dual`: `USp(4)[SO(4), SO(4), SO(5)–USp(2)–SO(3)]` (frame of (v) at `m = 4`), effective
graph `D₅`, passes `budgetOK` and `ffB`; so every realisation of it is an `FFADE` member.
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue Quiver

/-- `USp(4)[SO(4), SO(4), USp(4)_{Λ²}–SU(2)–SU(2)_{adj}]`. -/
def ade_skD5dual : Skeleton :=
  ⟨[spN 4, soN 4, soN 4, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [bfe 4 1 0, bfe 4 2 0, ⟨0, 3, .L2, .F, true⟩, ⟨3, 4, .F, .adj, true⟩]⟩

theorem ade_skD5dual_ok : budgetOK ade_skD5dual = true ∧ ffB ade_skD5dual = true := by
  decide +kernel

theorem ade_skD5dual_shape : EffShape ade_skD5dual (tri 1 1 2) := by
  refine ⟨[0, 1, 2, 3, 4], ?_⟩
  unfold IsoTo
  refine ⟨rfl, by decide, by decide, by decide, ?_⟩
  have key : ∀ a < 5, ∀ b < 5, effAdj ade_skD5dual ([0, 1, 2, 3, 4].getD a 0)
      ([0, 1, 2, 3, 4].getD b 0) = (tri 1 1 2).adj a b := by decide +kernel
  intro a b ha hb
  exact key a ha b hb

/-- Every realisation of the dual frame is a flavor-free Dynkin tree. -/
theorem ade_skD5dual_ffade {fs : List Factor} {c : List SHyper}
    (hR : Realizes ade_skD5dual fs c) : FFADE fs c :=
  ⟨_, ade_skD5dual_ok.1, ade_skD5dual_ok.2,
    ⟨_, Or.inl (Or.inr (Or.inl ⟨5, by omega, rfl⟩)), ade_skD5dual_shape⟩, hR⟩

end Higgsless
end N2
