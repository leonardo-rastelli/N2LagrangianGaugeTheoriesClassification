import N2Classification.Higgsless.Cover.Models
import N2Classification.Higgsless.Upper.RealizeSk
import N2Classification.Higgsless.Upper.Paper

/-!
# Generic glue for the cover statements (`cov_`)

* `cov_role_model`: a [BT] orthosymplectic role `ρ ∈ roles f w` gives `RoleModel f w so d`
  (`cov_roleSD ρ = some (so, d)`).
* `cov_role_uniq`: away from `SO(8)`, an orthosymplectic role determines the weight.
* `cov_edge_roles`: a half skeleton edge (not into an `so4` node) is realised by a 2-gon whose
  weights play the roles of the edge's irreps.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- Orthosymplectic roles: `SO` type and dimension. -/
def cov_roleSD : Role → Option (Bool × Nat)
  | .soV N => some (true, N)
  | .uspF m => some (false, 2 * m)
  | .so7S => some (true, 8)
  | .g2F => some (true, 7)
  | _ => none

theorem cov_role_model {f : Factor} (hf : f.Adm) {w : List Nat} {ρ : Role} (hρ : ρ ∈ roles f w)
    {so : Bool} {d : Nat} (hsd : cov_roleSD ρ = some (so, d)) : RoleModel f w so d := by
  cases f with
  | A n =>
    simp only [roles, List.mem_append] at hρ
    rcases hρ with (((h | h) | h) | h) | h <;> split at h <;> simp at h <;> subst h <;>
      simp [cov_roleSD] at hsd
    · obtain ⟨rfl, rfl⟩ := ‹n = 1 ∧ w = [1]›; obtain ⟨rfl, rfl⟩ := hsd; exact rm_A1_fund
    · obtain ⟨rfl, rfl⟩ := ‹n = 1 ∧ w = [2]›; obtain ⟨rfl, rfl⟩ := hsd; exact rm_A1_adj
    · obtain ⟨rfl, rfl⟩ := ‹n = 3 ∧ w = [0, 1, 0]›; obtain ⟨rfl, rfl⟩ := hsd; exact rm_A3_L2
  | B n =>
    simp only [roles, List.mem_append] at hρ
    rcases hρ with ((h | h) | h) | h <;> split at h <;> simp at h <;> subst h <;>
      simp [cov_roleSD] at hsd
    · subst ‹w = ω n 0›; obtain ⟨rfl, rfl⟩ := hsd; exact rm_B_vec n (by simp [Factor.Adm] at hf; omega)
    · obtain ⟨rfl, rfl⟩ := ‹n = 2 ∧ w = [0, 1]›; obtain ⟨rfl, rfl⟩ := hsd; exact rm_B2_spin
    · obtain ⟨rfl, rfl⟩ := ‹n = 3 ∧ w = [0, 0, 1]›; obtain ⟨rfl, rfl⟩ := hsd; exact rm_B3_spin
  | C n =>
    simp only [roles, List.mem_append] at hρ
    rcases hρ with h | h <;> split at h <;> simp at h <;> subst h <;>
      simp [cov_roleSD] at hsd
    · subst ‹w = ω n 0›; obtain ⟨rfl, rfl⟩ := hsd
      have hn : 2 ≤ n := by simpa [Factor.Adm] using hf
      by_cases h2 : n = 2
      · subst h2; exact rm_C2_fund
      · exact rm_C_fund n (by omega) h2
    · obtain ⟨rfl, rfl⟩ := ‹n = 2 ∧ w = [0, 1]›; obtain ⟨rfl, rfl⟩ := hsd; exact rm_C2_vec
  | D n =>
    simp only [roles, List.mem_append] at hρ
    rcases hρ with h | h <;> split at h <;> simp at h <;> subst h <;>
      simp [cov_roleSD] at hsd
    · subst ‹w = ω n 0›; obtain ⟨rfl, rfl⟩ := hsd; exact rm_D_vec n (by simp [Factor.Adm] at hf; omega)
    · obtain ⟨rfl, h⟩ := ‹n = 4 ∧ (w = [0, 0, 1, 0] ∨ w = [0, 0, 0, 1])›
      obtain ⟨rfl, rfl⟩ := hsd
      rcases h with rfl | rfl
      · exact rm_D4_m
      · exact rm_D4_p
  | G2 =>
    simp only [roles] at hρ; split at hρ <;> simp at hρ; subst hρ; simp [cov_roleSD] at hsd
    obtain ⟨rfl, rfl⟩ := hsd; subst ‹w = [1, 0]›; exact rm_G2
  | _ => simp [roles] at hρ

/-- **Away from `SO(8)`, an orthosymplectic role determines the weight.** -/
theorem cov_role_uniq {f : Factor} (h4 : f ≠ .D 4) {w w' : List Nat} {ρ : Role}
    (h1 : ρ ∈ roles f w) (h2 : ρ ∈ roles f w') (hsd : (cov_roleSD ρ).isSome) : w = w' := by
  cases f <;> simp [roles] at h1 h2
  all_goals (rcases h1 with h1 | h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 | h2 <;>
    simp_all [cov_roleSD])

/-- **Roles at the ends of a half skeleton edge** (not into an `so4` node). -/
theorem cov_edge_roles {s : Skeleton} {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
    {k : Nat} (hk : k < s.edges.length) (hh : (s.edges.getD k dE).half = true)
    (hb : kindAt s (s.edges.getD k dE).b ≠ .so4) :
    Gon2 (gaugeOf fs) (D.hyp k) (D.φ (s.edges.getD k dE).a) (D.φ (s.edges.getD k dE).b) ∧
    (∃ ρ, roleOf (kindAt s (s.edges.getD k dE).a) (s.edges.getD k dE).ra = some ρ ∧
      ρ ∈ roles (fs.getD (D.φ (s.edges.getD k dE).a) .G2) (wAt (D.hyp k) (D.φ (s.edges.getD k dE).a))) ∧
    (∃ ρ, roleOf (kindAt s (s.edges.getD k dE).b) (s.edges.getD k dE).rb = some ρ ∧
      ρ ∈ roles (fs.getD (D.φ (s.edges.getD k dE).b) .G2) (wAt (D.hyp k) (D.φ (s.edges.getD k dE).b))) := by
  obtain ⟨_, hE⟩ := D.half_edge hk hh
  obtain ⟨_, hE⟩ := hE
  rw [if_neg hb] at hE
  exact hE

/-- **Same role at the same factor ⇒ same weight** (with `D4Uniform` at `SO(8)` factors). -/
theorem cov_same_w {fs : List Factor} {c : List SHyper} (hU : D4Uniform fs c) {a : Nat}
    (ha : a < fs.length) {h h' : SHyper} (hm : h ∈ c) (hm' : h' ∈ c)
    (ht : ¬ TrivAt (gaugeOf fs) h a) (ht' : ¬ TrivAt (gaugeOf fs) h' a) {ρ : Role}
    (h1 : ρ ∈ roles (fs.getD a .G2) (wAt h a)) (h2 : ρ ∈ roles (fs.getD a .G2) (wAt h' a))
    (hsd : (cov_roleSD ρ).isSome) : wAt h a = wAt h' a := by
  by_cases h4 : fs.getD a .G2 = .D 4
  · exact hU a ha h4 h hm h' hm' ht ht'
  · exact cov_role_uniq h4 h1 h2 hsd

theorem cov_adm {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {a : Nat} (ha : a < fs.length) :
    (fs.getD a .G2).Adm := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]; exact hfs _ (List.getElem_mem ha)

end N2.HU
