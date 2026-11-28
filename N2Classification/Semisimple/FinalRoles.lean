import N2Classification.Semisimple.FinalCases

/-!
# Q7: the numerical data of the [BT] roles at all ranks

For a role `r` (`BTList.lean`) let `κ r = target / ind`, `dimR r`, and the reality `sdR`, `prR`:

| role | `κ` | `dim` | self-dual | pseudoreal |
|---|---|---|---|---|
| `suF N` | `4N` | `N` | `N = 2` | `N = 2` |
| `uspF m` | `4m+4` | `2m` | yes | yes |
| `soV N` | `2N−4` | `N` | yes | no |
| `so7S` | `10` | `8` | yes | no |
| `so9S` | `7` | `16` | yes | no |
| `g2F` | `8` | `7` | yes | no |
| `su3Adj` | `2` | `8` | yes | no |

**`role_facts`**: for every admissible factor `f` and every irrep `w` (with `2·ind w ≤ T`, as
for every multi-charged hyper) playing the role `r`, `T = κ r · ind w`, `dim w = dimR r`, and the
reality is that of the role. Fixed rank: the kernel check `rolesChk_ok` over the 42 tables
(it covers `SU(2) = USp(2) = SO(3)`, `SU(4) = SO(6)`, `SO(5) = USp(4)`, `SO(8)` triality and the
spinor/`G₂`/adjoint roles). Large rank: `LargeOK` and the index of the defining representation.

Consequence (`contrib_role`): the contribution of a 2-gon at its end `a` is
`κ(rₐ) · contribAt = mulH · Tₐ · dimR(r_b)` — the budget of [BT]'s §4.
-/

namespace N2
namespace Semisimple

namespace Role

def κ : Role → Nat
  | suF N => 4 * N | uspF m => 4 * m + 4 | soV N => 2 * N - 4
  | so7S => 10 | so9S => 7 | g2F => 8 | su3Adj => 2

def dimR : Role → Nat
  | suF N => N | uspF m => 2 * m | soV N => N
  | so7S => 8 | so9S => 16 | g2F => 7 | su3Adj => 8

def sdR : Role → Bool
  | suF N => N == 2 | _ => true

def prR : Role → Bool
  | suF N => N == 2 | uspF _ => true | _ => false

end Role

/-- Kernel check of the role data on the fixed-rank tables. -/
def rolesChk : Bool :=
  fixedTabs.all fun p => p.2.ents.all fun e => (roles p.1 e.w).all fun r =>
    p.2.T == r.κ * e.ind && e.dim == r.dimR && e.sd == r.sdR && e.pr == r.prR

theorem rolesChk_ok : rolesChk = true := by decide +kernel

/-- The facts of a role. -/
def RoleFacts (f : Factor) (w : List Nat) (r : Role) : Prop :=
  f.data.target = r.κ * f.data.ind w ∧ f.data.dim w = r.dimR ∧ f.data.selfDual w = r.sdR ∧
    f.data.pseudoreal w = r.prR

theorem role_facts_fixed {f : Factor} {t : Tab} (ht : tabOf f = some t) {w : List Nat} {r : Role}
    (hr : r ∈ roles f w) (hlen : w.length = f.data.rank) (hne : w ≠ f.data.zeroW)
    (h2 : 2 * f.data.ind w ≤ f.data.target) : RoleFacts f w r := by
  obtain ⟨e, he, hew, hi, hd, hs, hp, hT, _, _⟩ := tab_entry ht hlen hne h2
  have hc := rolesChk_ok
  unfold rolesChk at hc
  have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc _ (tabOf_mem ht)) e he)
    r (hew ▸ hr)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := this
  exact ⟨by rw [← hT, hi, e1], by rw [hd, e2], by rw [hs, e3], by rw [hp, e4]⟩

/-- At large rank, a role weight is not big, so it is the defining representation. -/
theorem role_facts_large {f : Factor} {L : LData} (hL : LargeOK f L) {w : List Nat} {r : Role}
    (hr : r ∈ roles f w) (hlen : w.length = f.data.rank) (hne : w ≠ f.data.zeroW)
    (h2 : 2 * f.data.ind w ≤ f.data.target) (hnb : ¬ f.data.target < 5 * f.data.ind w) :
    RoleFacts f w r := by
  rcases hL.cls w hlen hne h2 with ⟨e1, e2, e3, e4, e5⟩ | ⟨e1, _⟩
  · rw [e5] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    have hb := hL.big
    rcases L with ⟨fam, N⟩
    cases fam <;> simp only [LData.Big] at hb <;>
      refine ⟨by rw [e1]; rfl, by rw [e2]; rfl, ?_, ?_⟩ <;>
      simp only [e3, e4, LData.sd, LData.pr, LData.role, Role.sdR, Role.prR] <;>
      (try rw [beq_false_of_ne (show N ≠ 2 by omega)])
  · exact absurd e1 hnb

section Large
variable (j : Nat)

theorem T_A_first : (A (j + 4)).target = 4 * (j + 5) * (A (j + 4)).ind (w1 (j + 4) 0 1) := by
  rw [target_SU, ind_first1]; grind

theorem T_A_last : (A (j + 4)).target = 4 * (j + 5) * (A (j + 4)).ind (w1 (j + 4) (j + 3) 1) := by
  rw [target_SU, ind_last1]; grind

theorem T_C_first : (C (j + 3)).target = (4 * (j + 3) + 4) * (C (j + 3)).ind (w1 (j + 3) 0 1) := by
  rw [target_USp, ind_fundC]; grind

theorem T_B_first (hj : 7 ≤ j) :
    (B (j + 4)).target = (2 * (2 * j + 9) - 4) * (B (j + 4)).ind (w1 (j + 4) 0 1) := by
  have hY := dnB_om2 j
  have hT := target_B' j
  have h1 : (B (j + 4)).ind (w1 (j + 4) 0 1) = ddB (j + 4) * (2 * j + 9) * (8 * j + 32) := by
    rw [ind_B _ _ (w1_length _ _ _), casB_om1, ← dnB_om1 j, Nat.mul_one]
  rw [hT, h1]
  have e : 2 * (dnB (w1 (j + 4) 1 1) * (16 * j + 56)) =
      (dnB (w1 (j + 4) 1 1) * 2) * (16 * j + 56) := by grind
  rw [e, hY, show 2 * (2 * j + 9) - 4 = 4 * j + 14 by omega]; grind

theorem T_D_first :
    (D (j + 5)).target = (2 * (2 * j + 10) - 4) * (D (j + 5)).ind (w1 (j + 5) 0 1) := by
  have hY := dnD_om2 j
  have hT := target_D' j
  have h1 : (D (j + 5)).ind (w1 (j + 5) 0 1) = ddD (j + 5) * (2 * j + 10) * (8 * j + 36) := by
    rw [ind_D _ _ (w1_length _ _ _), casD_om1, ← dnD_om1 j, Nat.mul_one]
  rw [hT, h1]
  have e : 2 * (dnD (w1 (j + 5) 1 1) * (16 * j + 64)) =
      (dnD (w1 (j + 5) 1 1) * 2) * (16 * j + 64) := by grind
  rw [e, hY, show 2 * (2 * j + 10) - 4 = 4 * j + 16 by omega]; grind

end Large

theorem not_lt_of_eq {T i k : Nat} (h : T = k * i) (hk : 5 ≤ k) : ¬ T < 5 * i := by
  rw [h]; intro h'; have := Nat.mul_le_mul_right i hk; omega

/-- **Role data at all ranks.** -/
theorem role_facts {f : Factor} (hf : f.Adm) {w : List Nat} {r : Role} (hr : r ∈ roles f w)
    (hlen : w.length = f.data.rank) (hne : w ≠ f.data.zeroW)
    (h2 : 2 * f.data.ind w ≤ f.data.target) : RoleFacts f w r := by
  have toEx : ∀ {g : Factor}, (tabOf g).isSome = true → ∃ t, tabOf g = some t :=
    fun h => Option.isSome_iff_exists.mp h
  cases f with
  | A n =>
    simp only [Factor.Adm] at hf
    by_cases hn : n < 13
    · obtain ⟨t, ht⟩ := toEx (tab_A_small n hn hf)
      exact role_facts_fixed ht hr hlen hne h2
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
      refine role_facts_large (largeOK_A j (by omega)) hr hlen hne h2 ?_
      simp only [roles, List.mem_append] at hr
      by_cases hw : w = ω (j + 4) 0 ∨ w = ω (j + 4) (j + 4 - 1)
      · rcases hw with rfl | rfl
        · rw [ω_eq_w1]; exact not_lt_of_eq (T_A_first j) (by omega)
        · rw [ω_eq_w1, show j + 4 - 1 = j + 3 by omega]
          exact not_lt_of_eq (T_A_last j) (by omega)
      · rw [if_neg hw, if_neg (fun h => absurd h.1 (by omega)),
          if_neg (fun h => absurd h.1 (by omega)), if_neg (fun h => absurd h.1 (by omega)),
          if_neg (fun h => absurd h.1 (by omega))] at hr
        simp at hr
  | B n =>
    simp only [Factor.Adm] at hf
    by_cases hn : n < 11
    · obtain ⟨t, ht⟩ := toEx (tab_B_small n hn hf)
      exact role_facts_fixed ht hr hlen hne h2
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
      refine role_facts_large (largeOK_B j (by omega)) hr hlen hne h2 ?_
      simp only [roles, List.mem_append] at hr
      by_cases hw : w = ω (j + 4) 0
      · subst hw; rw [ω_eq_w1]; exact not_lt_of_eq (T_B_first j (by omega)) (by omega)
      · rw [if_neg hw, if_neg (fun h => absurd h.1 (by omega)),
          if_neg (fun h => absurd h.1 (by omega)), if_neg (fun h => absurd h.1 (by omega))] at hr
        simp at hr
  | C n =>
    simp only [Factor.Adm] at hf
    by_cases hn : n < 11
    · obtain ⟨t, ht⟩ := toEx (tab_C_small n hn hf)
      exact role_facts_fixed ht hr hlen hne h2
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      refine role_facts_large (largeOK_C k (by omega)) hr hlen hne h2 ?_
      simp only [roles, List.mem_append] at hr
      by_cases hw : w = ω (k + 3) 0
      · subst hw; rw [ω_eq_w1]; exact not_lt_of_eq (T_C_first k) (by omega)
      · rw [if_neg hw, if_neg (fun h => absurd h.1 (by omega))] at hr
        simp at hr
  | D n =>
    simp only [Factor.Adm] at hf
    by_cases hn : n < 11
    · obtain ⟨t, ht⟩ := toEx (tab_D_small n hn hf)
      exact role_facts_fixed ht hr hlen hne h2
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
      refine role_facts_large (largeOK_D j (by omega)) hr hlen hne h2 ?_
      simp only [roles, List.mem_append] at hr
      by_cases hw : w = ω (j + 5) 0
      · subst hw; rw [ω_eq_w1]; exact not_lt_of_eq (T_D_first j) (by omega)
      · rw [if_neg hw, if_neg (fun h => absurd h.1 (by omega))] at hr
        simp at hr
  | G2 => exact role_facts_fixed (toEx (tab_exc _ (by simp))).choose_spec hr hlen hne h2
  | F4 => exact role_facts_fixed (toEx (tab_exc _ (by simp))).choose_spec hr hlen hne h2
  | E6 => exact role_facts_fixed (toEx (tab_exc _ (by simp))).choose_spec hr hlen hne h2
  | E7 => exact role_facts_fixed (toEx (tab_exc _ (by simp))).choose_spec hr hlen hne h2
  | E8 => exact role_facts_fixed (toEx (tab_exc _ (by simp))).choose_spec hr hlen hne h2

end Semisimple
end N2
