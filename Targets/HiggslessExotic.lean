import Targets.HiggslessFinB
import N2Classification.Higgsless.Cover.ExFam
import N2Classification.Higgsless.Upper.Checks.ExLam3
import N2Classification.Higgsless.Cover.ExLit

/-!
# Branch `ub-exotic` (`ex_`): the families with exotic local half-hypers

Discharges three of `ub-finA`'s family hypotheses (`Targets/HiggslessFinIrrFam.lean`), whose
witnesses must use the exotic local matter (the bifundamental part alone is a Higgsless (v)-type
quiver):

* `ex_hV1 : fa_hV1` — `fa_skV1 k` (`… USp(12) – SO(12) + ½S + ½C`, `m = 4k`, `k ≥ 3`);
* `ex_hV2 : fa_hV2` — `fa_skV2 k` (`… USp(12) – SO(12) + ½S[USp(4)]`, `½S` or `½C`);
* `ex_hW : fa_hW` — `fa_skW k` (`… SO(10) – USp(6) + ½□ + ½14′`, `m = 4k + 2`, `k ≥ 2`);
* `ex_hSpRest_of : ex_hSpRest → fb_hSpRest` — `F034` is the paper's (vi) (`ex_F034_paper`:
  `realizes skVI` and the `½48`), and the nine `SO(12) + ½32` literals `F073–F079`, `F081`, `F082`
  have witnesses (`Cover/ExLit.lean`); `ex_hSpRest` is the remaining 69 literals.

Ingredients (no `sorry`, no new axioms, no `native_decide`):
* models `32_s`, `32_c` of `SO(12)`, `32` of `SO(11)` (Fock spinors) and `14′` of `USp(6)` in
  `irrepOf` (`Upper/Irrep.lean`, `Upper/TablesEx.lean`), kernel checks `Upper/Checks/Ex*.lean`;
* the local-hyper bridge `QModel.ofLocWitness` (`Upper/Local.lean`) and `LocWitness`
  (`Witness/Local.lean`, trunk insertion and padding);
* the residual lemma `ex_local` (`Cover/ExRes.lean`): the residual of the special node is filled
  by the exotic irrep;
* the certificates `exV χ`, `exW` and their trunk extensions (`Witness/ExLocal.lean`), placed by
  `ex_place_loc` (`Cover/ExPlace.lean`, `Cover/ExFam.lean`).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue HU

/-- **`fa_hV1` holds.** -/
theorem ex_hV1 : fa_hV1 := by
  intro fs c hfs _ _ _ _ hff _ ⟨_, k, hk, hR⟩
  exact Or.inr (ex_V1_wit hk hfs hff hR)

/-- **`fa_hV2` holds.** -/
theorem ex_hV2 : fa_hV2 := by
  intro fs c hfs _ _ _ _ hff _ ⟨_, k, hk, hR⟩
  exact Or.inr (ex_V2_wit hk hfs hff hR)

/-- **`fa_hW` holds.** -/
theorem ex_hW : fa_hW := by
  intro fs c hfs _ _ _ _ hff _ ⟨_, k, hk, hR⟩
  exact Or.inr (ex_W_wit hk hfs hff hR)

end Higgsless
end N2

/-! ## `F034` is the paper's theory (vi) -/

namespace N2
namespace Higgsless

open Semisimple Catalogue HU

/-- The literal `F034`: `USp(8) + ½48 [SU(4)]` (residual `14` at `USp(8)`). -/
def exF034 : Skeleton := fa_spSk.getD 34 ⟨[], []⟩

theorem exF034_eq : exF034 = ⟨[⟨.fac (.C 4), 8, 14⟩, ⟨.fac (.A 3), 4, 0⟩], [⟨0, 1, .F, .L2, true⟩]⟩ := by
  decide +kernel

/-- `F034` is `skVI` with its edge written the other way. -/
theorem exF034_map : N2.Catalogue.SkMap exF034 skVI id id (fun _ => true) := by
  rw [exF034_eq]; constructor <;> decide

theorem exF034_ok : ex_locOK (.fac (.C 4)) 14 [[0, 0, 1, 0]] (some [1, 0, 0, 0]) = true := by
  decide +kernel

/-- **A realisation of `F034` is in the paper's list (vi)**: it realises `skVI`, and the residual `14`
of `USp(8)` contains the `½48 = ½Λ³₀` (`ex_local`; the `½8` cannot fill it alone). -/
theorem ex_F034_paper {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes exF034 fs c) : InPaperList fs c := by
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨realizes_map exF034_map hR, ?_⟩)))
  obtain ⟨D, hD⟩ := tk_realData hR
  have h0 : 0 < exF034.nodes.length := by rw [exF034_eq]; decide
  have hok : ex_locOK (kindAt exF034 0) (exF034.nodes.getD 0 dfltNode).residual [[0, 0, 1, 0]]
      (some [1, 0, 0, 0]) = true := by
    rw [exF034_eq]; exact exF034_ok
  obtain ⟨h, hm, hl, hw⟩ := ex_local hfs hff D hD h0 hok
    (Or.inr fun f hf => by rw [exF034_eq] at hf; simp [kindAt, kindFacs] at hf; subst hf; exact ex_prComplete_C4)
  have hK := D.kind 0 h0 (D.φ 0) (self_mem_nodeFacs 0)
  have hk0 : kindAt exF034 0 = .fac (.C 4) := by rw [exF034_eq]; rfl
  rw [hk0] at hK
  have hf : fs.getD (D.φ 0) .G2 = .C 4 := by
    rcases hK.2 with h' | ⟨h', _⟩
    · exact h'
    · cases h'
  refine ⟨h, D.mem_c_of_Lc hm, D.φ 0, D.φ_lt h0, hf, ?_⟩
  simpa using hw

/-- The literals of `fbSpRest` other than `F034` and the `SO(12) + ½32` literals of `exLitCov`
(`F073–F079`, `F081`, `F082`, `Cover/ExLit.lean`). -/
def exSpRest : List Skeleton :=
  fbSpRest.filter fun s => s != exF034 && !(exLitCov.any fun i => s == fbSp i)

theorem ex_spRest_length : exSpRest.length = 69 := by decide +kernel

/-- **Remaining literals** (`fbSpRest` without `F034` and `exLitCov`). -/
def ex_hSpRest : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ ∃ s ∈ exSpRest, Realizes s fs c)

/-- **`fb_hSpRest` from the literals other than `F034`.** -/
theorem ex_hSpRest_of (h : ex_hSpRest) : fb_hSpRest := by
  intro fs c hfs hconn hpos hv hcf hff hn ⟨hU, s, hs, hR⟩
  by_cases h34 : s = exF034
  · subst h34; exact Or.inl (ex_F034_paper hfs hff hR)
  by_cases hl : ∃ i ∈ exLitCov, s = fbSp i
  · obtain ⟨i, hi, rfl⟩ := hl
    exact Or.inr (ex_lit_wit hi hfs hff hR)
  · refine h fs c hfs hconn hpos hv hcf hff hn ⟨hU, s, List.mem_filter.mpr ⟨hs, ?_⟩, hR⟩
    have hl' : ∀ i ∈ exLitCov, ¬ s = fbSp i := fun i hi he => hl ⟨i, hi, he⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq]
    exact ⟨h34, fun i hi => hl' i hi⟩

end Higgsless
end N2
