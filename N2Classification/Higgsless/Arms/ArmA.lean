import N2Classification.Higgsless.Arms.ChkClosed
import N2Classification.Higgsless.Arms.ChkDfs

/-!
# The path shapes `A_k`: covering lemmas (`arm_`)

Used by `arm_classifyA` (`Targets/HiggslessArms.lean`).  For `k ≥ 2`: labels are `≤ 21` or there is a placed `D̃` (`arm_large`); the automaton
(`Arms/Auto.lean`) runs along the path; a detected `D̃` is placed (`armRun_dt`); otherwise the run
stays in the good states (`armRun_good`, kernel check `armClosed_ok`) and is a walk of the check
`armDfs` (kernel check `armDfs_ok`): it enters the plateau through a listed prefix, or its
canonical skeleton (`arm_skmap`) has `n_h > n_v` (`clGT`) or is a target (`fa_spSk`, `fa_skC 0 a b`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

theorem arm_cov_sound {certs : List AffCert} {T : Skeleton} {fs : List Factor} {c : List SHyper}
    (h : arm_cov certs T = true) (hR : Realizes T fs c) :
    (∃ T, Realizes T fs c ∧ clGT T = true) ∨ ∃ t ∈ armTgt, Realizes t fs c := by
  unfold arm_cov at h
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨cc, -, hlt, hsk⟩
  · exact Or.inl ⟨T, hR, h⟩
  · have hR' := N2.Catalogue.realizes_map (aff_skB_sound hsk) (aff_realizes_b2c2 hR)
    have hmem : armTgt.getD cc.1 ⟨[], []⟩ ∈ armTgt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem _
    exact Or.inr ⟨_, hmem, hR'⟩

theorem armTgtC_ok : ∀ p ∈ armTgtC, fa_cOK 0 p.1 p.2 := by unfold fa_cOK; decide

theorem arm_tgt_fam {t : Skeleton} (ht : t ∈ armTgt) {fs : List Factor} {c : List SHyper}
    (hR : Realizes t fs c) : fa_InFam fs c := by
  unfold armTgt at ht
  rcases List.mem_append.mp ht with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, h, hR⟩)))))
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, p.1, p.2, armTgtC_ok p hp, hR⟩)))))

/-- The first transition with a detected `D̃`. -/
theorem arm_first {P : Nat → Prop} : ∀ n, P n → ∃ m, m ≤ n ∧ P m ∧ ∀ j < m, ¬ P j
  | 0, h => ⟨0, Nat.le_refl _, h, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, h => by
    by_cases h' : ∃ j, j ≤ n ∧ P j
    · obtain ⟨j, hj, hPj⟩ := h'
      obtain ⟨m, hm, hPm, hmin⟩ := arm_first j hPj
      exact ⟨m, by omega, hPm, hmin⟩
    · exact ⟨n + 1, Nat.le_refl _, h, fun j hj hPj => h' ⟨j, by omega, hPj⟩⟩

end N2.HU
