import N2Classification.Catalogue.Defs

/-!
# Role data without a conformality hypothesis

`role_facts` (`Semisimple/FinalRoles.lean`) needs `2·ind w ≤ T`, which holds for every
multi-charged hyper of a *conformal* content. For soundness of the catalogue we need the role
data of the role weights unconditionally: `role_facts_any`. Fixed rank: the role weights are
entries of the Phase 1 tables with `2·ind ≤ T` (kernel check `roleWsChk_ok`). Large rank:
`T = κ·ind` for the defining representations (`T_A_first`, …).

Then `roleOf_facts`: for the skeleton roles, `budget = ℓ · κ` and `dim = dimR`.
-/

namespace N2
namespace Catalogue

open Semisimple

/-- Candidate weights of the roles of a factor. -/
def cands : Factor → List (List Nat)
  | .A n => [ω n 0, ω n (n - 1), [1], [2], [0, 1, 0], [1, 1]]
  | .B n => [ω n 0, [0, 1], [0, 0, 1], [0, 0, 0, 1]]
  | .C n => [ω n 0, [0, 1]]
  | .D n => [ω n 0, [0, 0, 1, 0], [0, 0, 0, 1]]
  | .G2 => [[1, 0]]
  | _ => []

theorem w_mem_cands {f : Factor} {w : List Nat} {r : Role} (h : r ∈ roles f w) :
    w ∈ cands f := by
  cases f with
  | A n =>
    simp only [roles, List.mem_append] at h
    rcases h with (((h | h) | h) | h) | h <;> split at h <;> simp_all [cands] <;>
      (rename_i hw; rcases hw with hw | hw <;> simp [hw])
  | B n => simp only [roles, List.mem_append] at h
           rcases h with ((h | h) | h) | h <;> split at h <;> simp_all [cands]
  | C n => simp only [roles, List.mem_append] at h
           rcases h with h | h <;> split at h <;> simp_all [cands]
  | D n => simp only [roles, List.mem_append] at h
           rcases h with h | h <;> split at h <;> simp_all [cands] <;>
      (rename_i hw; rcases hw with ⟨-, hw | hw⟩ <;> simp [hw])
  | G2 => simp only [roles] at h; split at h <;> simp_all [cands]
  | _ => simp [roles] at h

/-- Every role weight of a fixed-rank factor is a table entry with `2·ind ≤ T`. -/
def roleWsChk : Bool :=
  fixedTabs.all fun p => (cands p.1).all fun w =>
    (roles p.1 w).isEmpty || p.2.ents.any fun e => e.w == w && decide (2 * e.ind ≤ p.2.T)

theorem roleWsChk_ok : roleWsChk = true := by decide +kernel

theorem fixed_role_h2 {f : Factor} {t : Tab} (ht : tabOf f = some t) {w : List Nat} {r : Role}
    (hr : r ∈ roles f w) : w ≠ f.data.zeroW ∧ 2 * f.data.ind w ≤ f.data.target := by
  have hc := roleWsChk_ok
  unfold roleWsChk at hc
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hc _ (tabOf_mem ht)) w (w_mem_cands hr)
  simp only [Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h1
  rcases h1 with h1 | ⟨e, he, hew, h2⟩
  · rw [h1] at hr; simp at hr
  · have hok := tabOf_ok ht
    obtain ⟨hi, hd, -, -⟩ := hok.ents_ok e he
    rw [hew] at hi hd
    refine ⟨fun hz => ?_, by rw [hi, ← hok.T_eq]; exact h2⟩
    have := hok.dim2 e he
    rw [← hd, hz, dim_zeroW hok.wf] at this
    omega

theorem h2_of_T {f : Factor} (hf : f.Adm) {w : List Nat} {k : Nat} (hk : 2 ≤ k)
    (hT : f.data.target = k * f.data.ind w) :
    w ≠ f.data.zeroW ∧ 2 * f.data.ind w ≤ f.data.target := by
  have hpos := target_pos hf
  refine ⟨fun hz => ?_, by rw [hT]; exact Nat.mul_le_mul_right _ hk⟩
  rw [hz, SimpleData.ind_zeroW, Nat.mul_zero] at hT; omega

/-- **Role data of a role weight, at every rank, without conformality.** -/
theorem role_facts_any {f : Factor} (hf : f.Adm) {w : List Nat} {r : Role} (hr : r ∈ roles f w)
    (hlen : w.length = f.data.rank) : RoleFacts f w r := by
  have toEx : ∀ {g : Factor}, (tabOf g).isSome = true → ∃ t, tabOf g = some t :=
    fun h => Option.isSome_iff_exists.mp h
  suffices H : w ≠ f.data.zeroW ∧ 2 * f.data.ind w ≤ f.data.target from
    role_facts hf hr hlen H.1 H.2
  cases f with
  | A n =>
    simp only [Factor.Adm] at hf
    by_cases hn : n < 13
    · obtain ⟨t, ht⟩ := toEx (tab_A_small n hn hf); exact fixed_role_h2 ht hr
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
      simp only [roles, List.mem_append] at hr
      by_cases hw : w = ω (j + 4) 0 ∨ w = ω (j + 4) (j + 4 - 1)
      · rcases hw with rfl | rfl
        · rw [ω_eq_w1]; exact h2_of_T (f := .A (j + 4)) hf (by omega) (T_A_first j)
        · rw [ω_eq_w1, show j + 4 - 1 = j + 3 by omega]
          exact h2_of_T (f := .A (j + 4)) hf (by omega) (T_A_last j)
      · rw [if_neg hw, if_neg (fun h => absurd h.1 (by omega)),
          if_neg (fun h => absurd h.1 (by omega)), if_neg (fun h => absurd h.1 (by omega)),
          if_neg (fun h => absurd h.1 (by omega))] at hr
        simp at hr
  | B n =>
    simp only [Factor.Adm] at hf
    by_cases hn : n < 11
    · obtain ⟨t, ht⟩ := toEx (tab_B_small n hn hf); exact fixed_role_h2 ht hr
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
      simp only [roles, List.mem_append] at hr
      by_cases hw : w = ω (j + 4) 0
      · subst hw; rw [ω_eq_w1]; exact h2_of_T (f := .B (j + 4)) hf (by omega) (T_B_first j (by omega))
      · rw [if_neg hw, if_neg (fun h => absurd h.1 (by omega)),
          if_neg (fun h => absurd h.1 (by omega)), if_neg (fun h => absurd h.1 (by omega))] at hr
        simp at hr
  | C n =>
    simp only [Factor.Adm] at hf
    by_cases hn : n < 11
    · obtain ⟨t, ht⟩ := toEx (tab_C_small n hn hf); exact fixed_role_h2 ht hr
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      simp only [roles, List.mem_append] at hr
      by_cases hw : w = ω (k + 3) 0
      · subst hw; rw [ω_eq_w1]; exact h2_of_T (f := .C (k + 3)) hf (by omega) (T_C_first k)
      · rw [if_neg hw, if_neg (fun h => absurd h.1 (by omega))] at hr
        simp at hr
  | D n =>
    simp only [Factor.Adm] at hf
    by_cases hn : n < 11
    · obtain ⟨t, ht⟩ := toEx (tab_D_small n hn hf); exact fixed_role_h2 ht hr
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
      simp only [roles, List.mem_append] at hr
      by_cases hw : w = ω (j + 5) 0
      · subst hw; rw [ω_eq_w1]; exact h2_of_T (f := .D (j + 5)) hf (by omega) (T_D_first j)
      · rw [if_neg hw, if_neg (fun h => absurd h.1 (by omega))] at hr
        simp at hr
  | G2 => exact fixed_role_h2 (toEx (tab_exc _ (by simp))).choose_spec hr
  | F4 => exact fixed_role_h2 (toEx (tab_exc _ (by simp))).choose_spec hr
  | E6 => exact fixed_role_h2 (toEx (tab_exc _ (by simp))).choose_spec hr
  | E7 => exact fixed_role_h2 (toEx (tab_exc _ (by simp))).choose_spec hr
  | E8 => exact fixed_role_h2 (toEx (tab_exc _ (by simp))).choose_spec hr

/-- The skeleton roles: `budget = ℓ · κ` and `dim = dimR`. -/
theorem roleOf_facts {k : Kind} {r : Rep} {ρ : Role} (h : roleOf k r = some ρ) :
    budget k = ell k r * ρ.κ ∧ dim k r = ρ.dimR := by
  unfold roleOf at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [budget, ell, dim, Role.κ, Role.dimR] <;> omega

end Catalogue
end N2
