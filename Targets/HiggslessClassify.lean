import N2Classification.Higgsless.Classify.DtOK
import Targets.HiggslessFinIrrFam
import N2Classification.Higgsless.Classify.EShape
import N2Classification.Higgsless.Classify.DtLit
import N2Classification.Higgsless.Classify.BigPl

/-!
# `fa_classify`: the finite `E` shapes (branch `ub-classify`, `cl_`)

**Restatement.**  `fa_classify` as stated (conclusion `fa_InFam`) does not hold literally:
three `E`-shape members with `n_h ≤ n_v` carry a placed `D̃` of the extended graph whose residual
`½□` sits at a `USp(2n)` with `n ≥ 11`, where the table-based leaf test `tk_leafOK` of `FirPl`
does not apply, so they are neither `fir_DtPlaced` nor in a family (`clDt3, clDt4, clDt5`:
`USp(28)+½□[SO(16), SO(20)[USp(8)], SO(23)[USp(14)[SO(9)]]]` (`D̃₄` star),
`USp(46)[SO(25), SO(32)[USp(14)], SO(39)[USp(28)+½□[SO(20)[USp(8)]]]]` and
`USp(52)[SO(28), SO(36)[USp(16)], SO(44)[USp(32)+½□[SO(23)[USp(10)+½□]]]]` (`D̃₆`)).
They have a Higgs witness through `ClPl` (`Classify/BigPl.lean`: `FirPl` with the large-rank
leaves, `cl_dtBig_wit`).  The restated per-shape statement `cl_classifyShape` has the conclusion
`fa_InFam ∨ InPaperList ∨ HasHiggsWitness` (`cl_Out`).

* `cl_classifyE` (**proved**, all ranks): the `E₆, E₇, E₈` shapes.
* The per-shape statements need **no uniformity hypothesis**: every placed `D̃` that the
  classification detects has no `SO(8)` path vertex (`ArmDt.witness'`, `cl_dt_wit0`,
  `cl_dtBig_wit0`), so its `δ` witness exists in every triality frame.
* `cl_finIrrOpen` (**proved**): `adeH_finIrrOpen` from `MixedSO8ADE`, the path and `D_k`
  statements and the seven family hypotheses.
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue Quiver HU

/-- The conclusion of the restated classification. -/
def cl_Out (fs : List Factor) (c : List SHyper) : Prop :=
  fa_InFam fs c ∨ InPaperList fs c ∨ HasHiggsWitness fs c

/-- **The restated classification**, by shape. -/
def cl_classifyShape (Q : Pattern → Prop) : Prop :=
  ∀ (fs : List Factor) (c : List SHyper) (s : Skeleton) (P : Pattern),
    (∀ f ∈ fs, f.Adm) → ChargeConnected fs c → 0 < fs.length →
    (∀ h ∈ c, Valid (gaugeOf fs) h) → Conformal (gaugeOf fs) c → FlavorFree fs c →
    NoMoreHypers fs c →
    budgetOK s = true → ffB s = true → Q P → EffShape s P → Realizes s fs c →
    ¬ fin_Reg s → ¬ IsDualFrameV fs c → ¬ fir_DtPlaced fs c → ¬ fa_EtPlaced fs c →
    cl_Out fs c

/-- **The `E₆, E₇, E₈` shapes** (no hypothesis). -/
theorem cl_classifyE :
    cl_classifyShape (fun P => P = tri 1 2 2 ∨ P = tri 1 2 3 ∨ P = tri 1 2 4) := by
  intro fs c s P hfs _ _ _ _ hff hn hb hf hQ hS hR _ _ _ _
  rcases cl_eshape_out hfs hff hb hf hS hR hQ with ⟨T, hT, hgt⟩ | ⟨t, ht, hRt⟩
  · exact absurd hn (cl_not_nmh_of hgt hfs hff hT)
  · have ht' : t ∈ fa_spSk ∨ t = skE7 ∨ t = skE8 ∨ t = pdDual1 2 ∨
        (t = clDt0 ∨ t = clDt1 ∨ t = clDt2) ∨ (t = clDt3 ∨ t = clDt4 ∨ t = clDt5) := by
      unfold clTgt clDtSk at ht
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with (h | h | h | h) | h | h | h | h | h | h <;> simp [h]
    rcases ht' with h | h | h | h | h | h
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, h, hRt⟩))))))
    · subst h
      exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hRt)))))))
    · subst h
      exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hRt))))))))
    · subst h
      exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, by omega,
        by omega, hRt⟩)))))))
    · exact Or.inr (Or.inr (cl_dt_wit0 hfs hff h hRt))
    · exact Or.inr (Or.inr (cl_dtBig_wit0 hfs hff h hRt))

/-- **`adeH_finIrrOpen` from the restated path and `D_k` statements** (the `E` shapes are
proved). -/
theorem cl_finIrrOpen (hM : MixedSO8ADE)
    (hA : cl_classifyShape (fun P => ∃ k, 0 < k ∧ P = path k))
    (hD : cl_classifyShape (fun P => ∃ k, 4 ≤ k ∧ P = tri 1 1 (k - 3)))
    (h1 : fa_hV1) (h2 : fa_hV2) (h3 : fa_hV3) (h4 : fa_hV4) (hW : fa_hW)
    (hC : fa_hC) (hS : fa_hSp) : adeH_finIrrOpen := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨hd, ⟨s, P, hb, hf, hP, hSh, hR, hreg⟩, hdt⟩
  by_cases hU : D4Uniform fs c
  · by_cases het : fa_EtPlaced fs c
    · exact Or.inr (fa_EtPlaced_wit hfs hff het)
    have hout : cl_Out fs c := by
      rcases hP with h | h | h | h | h
      · exact hA fs c s P hfs hconn hpos hv hc hff hn hb hf h hSh hR hreg hd hdt het
      · exact hD fs c s P hfs hconn hpos hv hc hff hn hb hf h hSh hR hreg hd hdt het
      · exact cl_classifyE fs c s P hfs hconn hpos hv hc hff hn hb hf (Or.inl h) hSh hR hreg
          hd hdt het
      · exact cl_classifyE fs c s P hfs hconn hpos hv hc hff hn hb hf (Or.inr (Or.inl h)) hSh
          hR hreg hd hdt het
      · exact cl_classifyE fs c s P hfs hconn hpos hv hc hff hn hb hf (Or.inr (Or.inr h)) hSh
          hR hreg hd hdt het
    rcases hout with hfam | hpl | hw
    · rcases hfam with h | h | h | h | h | h | h
      · exact h1 fs c hfs hconn hpos hv hc hff hn ⟨hU, h⟩
      · exact h2 fs c hfs hconn hpos hv hc hff hn ⟨hU, h⟩
      · exact h3 fs c hfs hconn hpos hv hc hff hn ⟨hU, h⟩
      · exact h4 fs c hfs hconn hpos hv hc hff hn ⟨hU, h⟩
      · exact hW fs c hfs hconn hpos hv hc hff hn ⟨hU, h⟩
      · exact hC fs c hfs hconn hpos hv hc hff hn ⟨hU, h⟩
      · exact hS fs c hfs hconn hpos hv hc hff hn ⟨hU, h⟩
    · exact Or.inl hpl
    · exact Or.inr hw
  · exact hM fs c hfs hconn hpos hv hc hff hn ⟨⟨s, hb, hf, ⟨P, Or.inl hP, hSh⟩, hR⟩, hU⟩

/-- **`HL_ADE_cover`** with the `E` shapes proved. -/
theorem cl_ade_cover (hM : MixedSO8ADE) (hB3 : adeH_dtB3) (hE : adeH_etIrr)
    (hA : cl_classifyShape (fun P => ∃ k, 0 < k ∧ P = path k))
    (hD : cl_classifyShape (fun P => ∃ k, 4 ≤ k ∧ P = tri 1 1 (k - 3)))
    (h1 : fa_hV1) (h2 : fa_hV2) (h3 : fa_hV3) (h4 : fa_hV4) (hW : fa_hW)
    (hC : fa_hC) (hS : fa_hSp) : HL_ADE_cover :=
  cov_ade_cover_finOpen hM hB3 hE (cl_finIrrOpen hM hA hD h1 h2 h3 h4 hW hC hS)

end Higgsless
end N2
