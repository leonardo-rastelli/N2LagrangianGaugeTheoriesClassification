import N2Classification.Catalogue.Search.Bound.Defs

/-!
# Edges at a generic vertex of label `≥ 11`

A kind of clean label `≥ 11` is `SU(N ≥ 11)`, `SO(N ≥ 13)` or `USp(2n ≥ 12)` and plays only its
defining role. Every tree edge at such a vertex goes to a partner whose role is "big"
(`suF M`, `M ≥ 3`; `uspF m`, `m ≥ 3`; `soV N`, `N ≥ 7`), whose clean label `rlab` is then fixed
(`M`, `2m`, `N − 2`), and the cost at the generic vertex is bounded below in clean units
(`bnd_edge_gen`):
* at `SU`: `2 y ≤ cost`;
* at `SO`: `2 y ≤ cost`, the partner is not `SO`, and `4 y ≤ cost` for an `SU` partner;
* at `USp`: `y + 2 ≤ cost`, and `2 y ≤ cost` for a non-`SO` partner.
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

/-- A big role. -/
def rbig : Role → Bool
  | .suF M => 3 ≤ M
  | .uspF m => 3 ≤ m
  | .soV N => 7 ≤ N
  | _ => false

/-- The clean label of a big role. -/
def rlab : Role → Nat
  | .suF M => M
  | .uspF m => 2 * m
  | .soV N => N - 2
  | _ => 0

/-- The type of a big role. -/
def rty : Role → Nat
  | .suF _ => 0
  | .soV _ => 1
  | .uspF _ => 2
  | _ => 3

/-- The dimension of a role. -/
def rdim : Role → Nat
  | .suF M => M
  | .uspF m => 2 * m
  | .soV N => N
  | _ => 0

theorem bnd_role_facts {k : Kind} {r : Rep} {ρ : Role} (hρ : ρ ∈ repRoles k r)
    (hb : rbig ρ = true) (u : List (Rep × Kind × Rep)) :
    labelOf k u = rlab ρ ∧ dim k r = rdim ρ ∧ bnd_ty k = rty ρ ∧ ell k r = (if rty ρ = 1 then 2 else 1) ∧
      KAdm k = true ∧ minLabel k = rlab ρ := by
  rcases k with ⟨f⟩ | _
  · cases f with
    | A n =>
      by_cases e : n = 1
      · subst e
        cases r <;> simp [repRoles] at hρ <;>
          first
          | (rcases hρ with rfl | rfl <;> simp [rbig] at hb)
          | (subst hρ; simp [rbig] at hb)
      · cases r <;> simp [repRoles, e] at hρ <;>
          first
          | (rcases hρ with ⟨-, rfl⟩; simp [rbig] at hb; done)
          | skip
        subst hρ; simp [rbig] at hb
        have : labelOf (.fac (.A n)) u = n + 1 := by unfold labelOf; split <;> simp_all
        simp [this, rlab, dim, bnd_ty, rty, ell, rdim, KAdm, minLabel, e]; omega
    | B n =>
      cases r <;> simp [repRoles] at hρ <;>
        first
        | (rcases hρ with ⟨-, rfl⟩; simp [rbig] at hb; done)
        | skip
      subst hρ; simp [rbig] at hb
      simp [labelOf, rlab, dim, bnd_ty, rty, ell, rdim, KAdm, minLabel]; omega
    | C n =>
      cases r <;> simp [repRoles] at hρ <;>
        first
        | (rcases hρ with ⟨-, rfl⟩; simp [rbig] at hb; done)
        | skip
      subst hρ; simp [rbig] at hb
      have e : n ≠ 2 := by omega
      have : labelOf (.fac (.C n)) u = 2 * n := by unfold labelOf; split <;> simp_all
      simp [this, rlab, dim, bnd_ty, rty, ell, rdim, KAdm, minLabel, e]; omega
    | D n =>
      cases r <;> simp [repRoles] at hρ
      subst hρ; simp [rbig] at hb
      simp [labelOf, rlab, dim, bnd_ty, rty, ell, rdim, KAdm, minLabel]; omega
    | G2 => cases r <;> simp [repRoles] at hρ; subst hρ; simp [rbig] at hb
    | F4 => cases r <;> simp [repRoles] at hρ
    | E6 => cases r <;> simp [repRoles] at hρ
    | E7 => cases r <;> simp [repRoles] at hρ
    | E8 => cases r <;> simp [repRoles] at hρ
  · cases r <;> simp [repRoles] at hρ

/-- The defining role of a generic kind. -/
theorem bnd_gen_role {k : Kind} (ha : KAdm k = true) (hg : 11 ≤ minLabel k) {r : Rep} {ρ : Role}
    (hρ : ρ ∈ repRoles k r) :
    rbig ρ = true ∧ ((∃ N, ρ = .suF N ∧ 11 ≤ N) ∨ (∃ N, ρ = .soV N ∧ 13 ≤ N) ∨
      (∃ m, ρ = .uspF m ∧ 6 ≤ m)) := by
  rcases k with ⟨f⟩ | _
  · cases f with
    | A n =>
      have e : n ≠ 1 := by intro e; subst e; simp [minLabel] at hg
      simp only [minLabel, e, if_false] at hg
      cases r <;> simp only [repRoles, e, if_false] at hρ <;> (try simp at hρ)
      · subst hρ; simp [rbig]; omega
      · obtain ⟨rfl, -⟩ := hρ; omega
    | B n =>
      simp only [minLabel] at hg
      cases r <;> simp only [repRoles] at hρ <;> (try simp at hρ)
      · subst hρ; simp [rbig]; omega
      · obtain ⟨rfl, -⟩ := hρ; omega
    | C n =>
      have e : n ≠ 2 := by intro e; subst e; simp [minLabel] at hg
      simp only [minLabel, e, if_false] at hg
      cases r <;> simp only [repRoles, e, if_false] at hρ <;> (try simp at hρ)
      subst hρ; simp [rbig]; omega
    | D n =>
      simp only [minLabel] at hg
      cases r <;> simp only [repRoles] at hρ <;> (try simp at hρ)
      subst hρ; simp [rbig]; omega
    | G2 => simp [minLabel] at hg
    | F4 => simp [KAdm] at ha
    | E6 => simp [KAdm] at ha
    | E7 => simp [KAdm] at ha
    | E8 => simp [KAdm] at ha
  · simp [minLabel] at hg

theorem bnd_pairOK_symm (a b : Role) (h : Bool) : pairOK a b h = pairOK b a h := by
  unfold pairOK
  cases h <;> simp [Bool.or_comm, Bool.and_comm, Bool.and_left_comm]

theorem bnd_edgeOK_symm {ka kb : Kind} {ra rb : Rep} {h : Bool} (he : edgeOK ka kb ra rb h = true) :
    edgeOK kb ka rb ra h = true := by
  unfold edgeOK at he ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := he
  refine ⟨⟨⟨⟨h2, h1⟩, h4⟩, h3⟩, ?_⟩
  by_cases e : (ka == .so4 || kb == .so4) = true
  · rw [if_pos e] at h5
    rw [if_pos (by rw [Bool.or_comm]; exact e)]
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h5 ⊢
    rcases h5 with ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ | ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩
    · exact Or.inr ⟨⟨⟨⟨a3, a4⟩, a1⟩, a2⟩, a5⟩
    · exact Or.inl ⟨⟨⟨⟨a3, a4⟩, a1⟩, a2⟩, a5⟩
  · rw [if_neg e] at h5
    rw [if_neg (by rw [Bool.or_comm]; exact e)]
    simp only [List.any_eq_true] at h5 ⊢
    obtain ⟨a, ha, b, hb, hp⟩ := h5
    exact ⟨b, hb, a, ha, by rw [bnd_pairOK_symm]; exact hp⟩

/-- The partner role of a tree edge at a generic vertex. -/
theorem bnd_edge_role {kc kd : Kind} {ra rb : Rep} {h : Bool} (ha : KAdm kc = true)
    (hg : 11 ≤ minLabel kc) (he : edgeOK kc kd ra rb h = true) :
    ∃ ρa ∈ repRoles kc ra, ∃ ρb ∈ repRoles kd rb, pairOK ρa ρb h = true := by
  unfold edgeOK at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨-, h5⟩ := he
  have hn : kc ≠ .so4 := by intro e; subst e; simp [minLabel] at hg
  by_cases e : (kc == .so4 || kd == .so4) = true
  · rw [if_pos e] at h5
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h5
    rcases h5 with ⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, -⟩ | ⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, -⟩
    · subst h1; simp [minLabel] at hg
    · exact absurd h1 hn
  · rw [if_neg e] at h5
    simp only [List.any_eq_true] at h5
    exact h5

/-- **Edges at a generic vertex.** -/
theorem bnd_edge_gen {kc kd : Kind} {ra rb : Rep} {h : Bool} (ha : KAdm kc = true)
    (hg : 11 ≤ minLabel kc) (he : edgeOK kc kd ra rb h = true) :
    ∃ rl : Nat, 3 ≤ rl ∧ KAdm kd = true ∧ minLabel kd = rl ∧ (∀ u, labelOf kd u = rl) ∧
      bnd_ty kd < 3 ∧
      (bnd_ty kc = 0 → 2 * rl ≤ cost kc ra kd rb h) ∧
      (bnd_ty kc = 1 → 2 * rl ≤ cost kc ra kd rb h ∧ bnd_ty kd ≠ 1 ∧
        (bnd_ty kd = 0 → 4 * rl ≤ cost kc ra kd rb h)) ∧
      (bnd_ty kc = 2 → rl + 2 ≤ cost kc ra kd rb h ∧
        (bnd_ty kd ≠ 1 → 2 * rl ≤ cost kc ra kd rb h)) ∧
      bnd_ty kc < 3 := by
  obtain ⟨ρa, hρa, ρb, hρb, hp⟩ := bnd_edge_role ha hg he
  obtain ⟨hba, hga⟩ := bnd_gen_role ha hg hρa
  have Fa := fun u => bnd_role_facts hρa hba u
  obtain ⟨-, hda, hta, hea, -, -⟩ := Fa []
  -- the partner role is big
  have key : rbig ρb = true ∧
      ((rty ρa = 0 → h = false) ∧ (rty ρa = 1 → rty ρb ≠ 1 ∧ (rty ρb = 0 → h = false))) ∧
      (rty ρa = 2 → (h = true → rty ρb = 1) ∧ (h = false → rty ρb ≠ 1)) := by
    rcases hga with ⟨N, rfl, hN⟩ | ⟨N, rfl, hN⟩ | ⟨m, rfl, hm⟩
    · cases ρb <;> cases h <;> simp_all [pairOK, btHalf, btFull, rbig, rty] <;> omega
    · cases ρb <;> cases h <;> simp_all [pairOK, btHalf, btFull, rbig, rty] <;> omega
    · cases ρb <;> cases h <;> simp_all [pairOK, btHalf, btFull, rbig, rty] <;> omega
  obtain ⟨hbb, k1, k2⟩ := key
  obtain ⟨hlb, hdb, htb, -, hab, hmb⟩ := bnd_role_facts hρb hbb []
  refine ⟨rlab ρb, ?_, hab, hmb, fun u => (bnd_role_facts hρb hbb u).1, ?_, ?_, ?_, ?_, ?_⟩
  · revert hbb; cases ρb <;> simp [rbig, rlab] <;> omega
  · rw [htb]; revert hbb; cases ρb <;> simp [rbig, rty]
  all_goals
    simp only [cost, hdb, hea, hta, htb]
    revert hbb k1 k2
    rcases hga with ⟨N, rfl, hN⟩ | ⟨N, rfl, hN⟩ | ⟨m, rfl, hm⟩ <;>
      cases ρb <;> cases h <;> simp [rbig, rlab, rdim, rty] <;> omega

end Search
end Catalogue
end N2
