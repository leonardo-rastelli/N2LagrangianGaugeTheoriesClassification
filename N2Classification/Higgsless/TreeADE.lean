import N2Classification.Higgsless.Trees
import N2Classification.Semisimple.SUFinal

/-!
# Flavor-free Dynkin and affine trees (`InADE`)

The tree patterns (`A_k`, `D_k`, `E_{6,7,8}`, `D̃_k`, `Ẽ_{6,7,8}`) are simple graphs: every edge
`(u, v)` has `u ≠ v`, and the larger endpoints `max u v` of the edges are distinct
(`adj_le_one_of`). So the effective graph of an `InADE` skeleton has no double edge, and a
flavor-free realisation of it has only half edges and flavor-free residuals (`ff_ade`).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue Quiver

/-- The larger endpoint of an edge. -/
def maxE (e : Nat × Nat) : Nat := max e.1 e.2

theorem adj_le_one_of (P : Pattern) (hne : ∀ e ∈ P.edges, e.1 ≠ e.2)
    (hnd : (P.edges.map maxE).Nodup) (a b : Nat) : P.adj a b ≤ 1 := by
  unfold Pattern.adj
  generalize P.edges = E at hne hnd
  induction E with
  | nil => simp [lsum]
  | cons e es ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd ⊢
    simp only [lsum]
    have ih' := ih (fun x hx => hne x (List.mem_cons_of_mem _ hx)) hnd.2
    have he := hne e (List.mem_cons_self ..)
    by_cases h1 : e.1 = a ∧ e.2 = b
    · have h2 : ¬ (e.2 = a ∧ e.1 = b) := fun h => he (by omega)
      rw [if_pos h1, if_neg h2]
      have : ∀ x ∈ es, ((if x.1 = a ∧ x.2 = b then 1 else 0) +
          (if x.2 = a ∧ x.1 = b then 1 else 0)) = 0 := by
        intro x hx
        have hm : maxE x ≠ maxE e := fun h => hnd.1 (h ▸ List.mem_map_of_mem hx)
        unfold maxE at hm
        split <;> split <;> first | rfl | (exfalso; apply hm; omega)
      rw [lsum_zero_of this]; omega
    · by_cases h2 : e.2 = a ∧ e.1 = b
      · rw [if_neg h1, if_pos h2]
        have : ∀ x ∈ es, ((if x.1 = a ∧ x.2 = b then 1 else 0) +
            (if x.2 = a ∧ x.1 = b then 1 else 0)) = 0 := by
          intro x hx
          have hm : maxE x ≠ maxE e := fun h => hnd.1 (h ▸ List.mem_map_of_mem hx)
          unfold maxE at hm
          split <;> split <;> first | rfl | (exfalso; apply hm; omega)
        rw [lsum_zero_of this]; omega
      · rw [if_neg h1, if_neg h2]; omega

/-! ## The tree patterns are simple -/

theorem chain_maxE (s ℓ : Nat) : (chainEdges s ℓ).map maxE = List.range' (s + 1) (ℓ - 1) := by
  unfold chainEdges
  rw [List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro i _
  simp [maxE]; omega

theorem chain_ne (s ℓ : Nat) : ∀ e ∈ chainEdges s ℓ, e.1 ≠ e.2 := by
  intro e he
  unfold chainEdges at he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  simp

/-- One arm `(0, st) :: chain st p`, `st ≥ 1`. -/
def arm (st p : Nat) : List (Nat × Nat) := if p = 0 then [] else (0, st) :: chainEdges st p

theorem arm_maxE {st p : Nat} (hst : 1 ≤ st) : (arm st p).map maxE = List.range' st p := by
  unfold arm
  split
  · subst_vars; rfl
  · rename_i hp
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [List.map_cons, chain_maxE, List.range'_succ]
    simp [maxE]

theorem arm_ne {st p : Nat} (hst : 1 ≤ st) : ∀ e ∈ arm st p, e.1 ≠ e.2 := by
  intro e he
  unfold arm at he
  split at he
  · simp at he
  · rcases List.mem_cons.mp he with rfl | h
    · simp; omega
    · exact chain_ne _ _ e h

theorem triEdges_eq (p q r : Nat) : triEdges p q r = arm 1 p ++ arm (p + 1) q ++ arm (p + q + 1) r :=
  rfl

theorem tri_simple (p q r : Nat) (δ : Nat → Nat) :
    (∀ e ∈ (tri p q r δ).edges, e.1 ≠ e.2) ∧ ((tri p q r δ).edges.map maxE).Nodup := by
  simp only [tri, triEdges_eq]
  refine ⟨fun e he => ?_, ?_⟩
  · simp only [List.mem_append] at he
    rcases he with (h | h) | h
    · exact arm_ne (by omega) e h
    · exact arm_ne (by omega) e h
    · exact arm_ne (by omega) e h
  · rw [List.map_append, List.map_append, arm_maxE (by omega), arm_maxE (by omega),
      arm_maxE (by omega), show p + 1 = 1 + p by omega, List.range'_append_1,
      show p + q + 1 = 1 + (p + q) by omega, List.range'_append_1]
    exact List.nodup_range'

theorem path_simple (k : Nat) :
    (∀ e ∈ (path k).edges, e.1 ≠ e.2) ∧ ((path k).edges.map maxE).Nodup := by
  refine ⟨chain_ne 0 k, ?_⟩
  simp only [path]; rw [chain_maxE]; exact List.nodup_range'

theorem dtilde_simple (L : Nat) :
    (∀ e ∈ (dtilde L).edges, e.1 ≠ e.2) ∧ ((dtilde L).edges.map maxE).Nodup := by
  simp only [dtilde]
  refine ⟨fun e he => ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (rfl | rfl | rfl | rfl) | h
    · simp
    · simp
    · simp
    · simp
    · exact chain_ne _ _ e h
  · rw [List.map_append, chain_maxE]
    have : [(L + 1, 0), (L + 2, 0), (L + 3, L), (L + 4, L)].map maxE = List.range' (L + 1) 4 := by
      simp [maxE, List.range'_succ]
    rw [this]
    have hp := List.perm_append_comm (l₁ := List.range' (L + 1) 4) (l₂ := List.range' (0 + 1) (L + 1 - 1))
    rw [hp.nodup_iff, show L + 1 - 1 = L by omega, show L + 1 = 0 + 1 + L by omega,
      List.range'_append_1]
    exact List.nodup_range'

theorem tree_simple {P : Pattern} (hP : IsTreeADE P) :
    (∀ e ∈ P.edges, e.1 ≠ e.2) ∧ (P.edges.map maxE).Nodup := by
  rcases hP with ((⟨k, _, rfl⟩ | ⟨k, _, rfl⟩ | rfl | rfl | rfl) | ⟨L, rfl⟩ | rfl | rfl | rfl)
  · exact path_simple k
  all_goals first | exact tri_simple _ _ _ _ | exact dtilde_simple _

/-! ## No double edges in an `InADE` skeleton -/

theorem le_lsum_map {α : Type} {f : α → Nat} : ∀ {l : List α} {x : α}, x ∈ l → f x ≤ lsum (l.map f)
  | _ :: _, _, .head _ => by simp [lsum]
  | y :: ys, x, .tail _ h => by
    have := le_lsum_map (f := f) h
    simp only [List.map_cons, lsum]; omega

theorem skEffW_le_effAdj {s : Skeleton} {e : Edge} (he : e ∈ s.edges) :
    skEffW s e ≤ effAdj s e.a e.b := by
  unfold effAdj
  have := le_lsum_map (f := fun e' : Edge =>
    if (e'.a = e.a ∧ e'.b = e.b) ∨ (e'.a = e.b ∧ e'.b = e.a) then skEffW s e' else 0) he
  simp only [true_and, true_or, if_true] at this
  exact this

theorem ade_simple {s : Skeleton} {P : Pattern} (hP : IsTreeADE P) (hS : EffShape s P)
    (hrange : ∀ e ∈ s.edges, e.a < s.nodes.length ∧ e.b < s.nodes.length) :
    ∀ e ∈ s.edges, skEffW s e ≠ 2 := by
  intro e he h2
  obtain ⟨vs, hlen, _, _, hall, hadj⟩ := hS
  have pos : ∀ j < s.nodes.length, ∃ x < P.m, vs.getD x 0 = j := by
    intro j hj
    obtain ⟨x, hx, hxj⟩ := List.getElem_of_mem (hall j hj)
    exact ⟨x, hlen ▸ hx, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]; simpa⟩
  obtain ⟨x, hx, hxa⟩ := pos _ (hrange e he).1
  obtain ⟨y, hy, hyb⟩ := pos _ (hrange e he).2
  have h1 := skEffW_le_effAdj he
  rw [← hxa, ← hyb, hadj x y hx hy] at h1
  have := adj_le_one_of P (tree_simple hP).1 (tree_simple hP).2 x y
  omega

/-! ## Flavor-free trees -/

/-- **Flavor-free Dynkin/affine trees**: `InADE` with only half edges and flavor-free
residuals. -/
def FFADE (fs : List Factor) (c : List SHyper) : Prop :=
  ∃ s, budgetOK s = true ∧ ffB s = true ∧ (∃ P, IsTreeADE P ∧ EffShape s P) ∧ Realizes s fs c

theorem FFADE.inADE {fs : List Factor} {c : List SHyper} (h : FFADE fs c) : InADE fs c := by
  obtain ⟨s, hb, _, hP, hR⟩ := h
  exact ⟨s, hb, hP, hR⟩

theorem ff_ade {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (h : InADE fs c) (hff : FlavorFree fs c) : FFADE fs c := by
  obtain ⟨s, hb, ⟨P, hP, hS⟩, hR⟩ := h
  have hrange := hR.choose_spec.choose_spec.2.2.1
  have hsimp : simpleB s = true := by
    unfold simpleB; rw [List.all_eq_true]; intro e he
    simpa using ade_simple hP hS hrange e he
  exact ⟨s, hb, ffB_of hfs hR hff hsimp, ⟨P, hP, hS⟩, hR⟩

end Higgsless
end N2
