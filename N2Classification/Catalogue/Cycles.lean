import N2Classification.Catalogue.TrunkSound

/-!
# The cycle families are budget-balanced

`load_cyc`: in a skeleton whose edges are `E j : j — (j+1) mod m`, the load of node `i` is the
cost of its outgoing edge `E i` plus that of its incoming edge `E (prev i)`. Hence
`suLoop_budget`, `soUspLoop_budget`, `mixLoop_budget`, and `cycle_sound`.
-/

namespace N2
namespace Catalogue

open Semisimple

theorem sum_ite_none' (f : Nat → Nat) (P : Nat → Prop) [DecidablePred P] :
    ∀ N, (∀ k < N, ¬ P k) → ((List.range N).map fun k => if P k then f k else 0).sum = 0
  | 0, _ => by simp
  | N + 1, hP => by
    rw [List.range_succ, List.map_append, List.sum_append,
      sum_ite_none' f P N fun k hk => hP k (by omega)]
    simp [hP N (by omega)]

theorem sum_ite_eq' (f : Nat → Nat) (P : Nat → Prop) [DecidablePred P] (k₀ : Nat) :
    ∀ N, k₀ < N → (∀ k < N, P k ↔ k = k₀) →
      ((List.range N).map fun k => if P k then f k else 0).sum = f k₀
  | 0, h, _ => absurd h (by omega)
  | N + 1, h, hP => by
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases hN : N = k₀
    · subst hN
      rw [sum_ite_none' f P _ fun k hk hp => by have := (hP k (by omega)).mp hp; omega]
      simp [(hP N (by omega)).mpr rfl]
    · rw [sum_ite_eq' f P k₀ N (by omega) fun k hk => hP k (by omega)]
      simp [show ¬ P N from fun hp => hN ((hP N (by omega)).mp hp)]

theorem sum_map_add' {α : Type} (f g : α → Nat) :
    ∀ l : List α, (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum
  | [] => rfl
  | x :: l => by simp only [List.map_cons, List.sum_cons, sum_map_add' f g l]; omega

/-- The predecessor on a cycle of length `m`. -/
def prv (m i : Nat) : Nat := if i = 0 then m - 1 else i - 1

theorem succ_mod {m j : Nat} (hj : j < m) : (j + 1) % m = if j + 1 = m then 0 else j + 1 := by
  split
  · rename_i h; rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem succ_mod_lt {m j : Nat} (hm : 0 < m) : (j + 1) % m < m := Nat.mod_lt _ hm

theorem succ_prv {m i : Nat} (hm : 2 ≤ m) (hi : i < m) : (prv m i + 1) % m = i := by
  unfold prv; split
  · rename_i h; subst h; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
  · rw [show i - 1 + 1 = i by omega]; exact Nat.mod_eq_of_lt hi

/-- **Loads on a cycle.** -/
theorem load_cyc {s : Skeleton} {m : Nat} (hm : 2 ≤ m) {E : Nat → Edge}
    (hE : s.edges = (List.range m).map E) (ha : ∀ j, (E j).a = j)
    (hb : ∀ j, (E j).b = (j + 1) % m) {i : Nat} (hi : i < m) :
    load s i =
      (if (E i).half then 1 else 2) * ell (kindAt s i) (E i).ra *
        dim (kindAt s ((i + 1) % m)) (E i).rb +
      (if (E (prv m i)).half then 1 else 2) * ell (kindAt s i) (E (prv m i)).rb *
        dim (kindAt s (prv m i)) (E (prv m i)).ra := by
  rw [load_eq, hE, List.map_map]
  have : ∀ j, (term s i ∘ E) j =
      (if j = i then (if (E j).half then 1 else 2) * ell (kindAt s i) (E j).ra *
        dim (kindAt s ((j + 1) % m)) (E j).rb else 0) +
      (if (j + 1) % m = i then (if (E j).half then 1 else 2) * ell (kindAt s i) (E j).rb *
        dim (kindAt s j) (E j).ra else 0) := by
    intro j; simp only [Function.comp, term, ha, hb]
  rw [List.map_congr_left (fun j _ => this j), sum_map_add',
    sum_ite_eq' _ (fun j => j = i) i m hi (fun _ _ => Iff.rfl),
    sum_ite_eq' (fun j => (if (E j).half then 1 else 2) * ell (kindAt s i) (E j).rb *
      dim (kindAt s j) (E j).ra) (fun j => (j + 1) % m = i) (prv m i) m
      (by unfold prv; split <;> omega)
      (fun j hj => by
        show (j + 1) % m = i ↔ j = prv m i
        rw [succ_mod hj]; unfold prv
        constructor
        · intro h; split at h <;> split <;> omega
        · intro h; split at h <;> subst h <;> split <;> omega)]

theorem budgetOK_of {s : Skeleton}
    (h : ∀ i < s.nodes.length, load s i + (s.nodes.getD i ⟨.so4, 0, 0⟩).residual =
      budget (kindAt s i)) : budgetOK s = true := by
  unfold budgetOK
  apply List.all_eq_true.mpr
  intro i hi
  simpa using h i (List.mem_range.mp hi)

/-! ## `SU(N)` loops -/

theorem suLoop_node (n k i : Nat) (hi : i < k) :
    (suLoop n k).nodes.getD i ⟨.so4, 0, 0⟩ = ⟨.fac (.A n), n + 1, 0⟩ := by
  simp [suLoop, List.getD_eq_getElem?_getD, hi]

theorem suLoop_budget {n k : Nat} (hk : 2 ≤ k) : budgetOK (suLoop n k) = true := by
  apply budgetOK_of
  intro i hi
  have hl : (suLoop n k).nodes.length = k := by simp [suLoop]
  rw [hl] at hi
  have hK : ∀ x < k, kindAt (suLoop n k) x = .fac (.A n) := fun x hx => by
    rw [kindAt_eq, suLoop_node n k x hx]
  rw [load_cyc (E := fun i => ⟨i, (i + 1) % k, .F, .F, false⟩) hk rfl (fun _ => rfl)
    (fun _ => rfl) hi, suLoop_node n k i hi, kindAt_eq, suLoop_node n k i hi,
    hK _ (succ_mod_lt (by omega)), hK _ (by unfold prv; split <;> omega)]
  simp [ell, dim, budget]; omega

/-! ## `SO(2n+2) – USp(2n)` loops -/

theorem soNode_facts {n : Nat} (hn : 2 ≤ n) :
    ell (soNode n).k (soRep n) = 2 ∧ dim (soNode n).k (soRep n) = 2 * n + 2 ∧
      budget (soNode n).k = 8 * n ∧ (soNode n).residual = 0 := by
  unfold soNode soRep
  by_cases h : n = 2
  · subst h; decide
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h, ell, dim, budget] <;> omega

theorem soUsp_node (n k i : Nat) (hi : i < 2 * k) :
    (soUspLoop n k).nodes.getD i ⟨.so4, 0, 0⟩ =
      if i % 2 = 0 then soNode n else ⟨.fac (.C n), 2 * n, 0⟩ := by
  simp [soUspLoop, List.getD_eq_getElem?_getD, hi]

theorem parity_succ {k j : Nat} (hk : 0 < k) : (j + 1) % (2 * k) % 2 = (j + 1) % 2 :=
  Nat.mod_mod_of_dvd _ ⟨k, rfl⟩

theorem soUspLoop_budget {n k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    budgetOK (soUspLoop n k) = true := by
  obtain ⟨E1, E2, E3, E4⟩ := soNode_facts hn
  apply budgetOK_of
  intro i hi
  have hl : (soUspLoop n k).nodes.length = 2 * k := by simp [soUspLoop]
  rw [hl] at hi
  have hK : ∀ x < 2 * k, kindAt (soUspLoop n k) x =
      if x % 2 = 0 then (soNode n).k else .fac (.C n) := fun x hx => by
    rw [kindAt_eq, soUsp_node n k x hx]; split <;> rfl
  by_cases hk1 : k = 1
  · subst hk1
    have e : (soUspLoop n 1).edges = [⟨0, 1, soRep n, .F, false⟩] := by simp [soUspLoop]
    have hi' : i = 0 ∨ i = 1 := by omega
    rw [load_eq, e]
    have k0 : kindAt (soUspLoop n 1) 0 = (soNode n).k := by rw [hK 0 (by omega)]; rfl
    have k1 : kindAt (soUspLoop n 1) 1 = .fac (.C n) := by rw [hK 1 (by omega)]; rfl
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term, k0, k1]
    rcases hi' with rfl | rfl
    · rw [soUsp_node n 1 0 (by omega)]
      simp only [k0, k1]
      simp only [if_true, Nat.zero_mod, Bool.false_eq_true, if_false, E1, E4,
        show (1 : Nat) ≠ 0 by omega, Nat.add_zero, Nat.zero_add]
      rw [E3]; simp [dim]; omega
    · rw [soUsp_node n 1 1 (by omega)]
      simp only [k0, k1]
      simp only [if_true, Bool.false_eq_true, if_false, show (0 : Nat) ≠ 1 by omega,
        show 1 % 2 = 1 by rfl, show (1 : Nat) ≠ 0 by omega, Nat.add_zero, Nat.zero_add, E2]
      simp [ell, budget]; omega
  · have hE : (soUspLoop n k).edges = (List.range (2 * k)).map fun i =>
        if i % 2 = 0 then (⟨i, (i + 1) % (2 * k), soRep n, .F, true⟩ : Edge)
        else ⟨i, (i + 1) % (2 * k), .F, soRep n, true⟩ := by simp [soUspLoop, hk1]
    rw [load_cyc (by omega) hE (fun j => by split <;> rfl) (fun j => by split <;> rfl) hi,
      kindAt_eq, soUsp_node n k i hi, hK _ (succ_mod_lt (by omega)),
      hK _ (by unfold prv; split <;> omega), parity_succ (by omega)]
    have hp : prv (2 * k) i % 2 = (i + 1) % 2 := by unfold prv; split <;> omega
    rw [hp]
    by_cases hpar : i % 2 = 0
    · have hq : (i + 1) % 2 = 1 := by omega
      simp only [hpar, hq, if_true, show (1 : Nat) ≠ 0 by omega, if_false, Bool.true_eq_false,
        E1, E3, E4]
      simp [dim]; omega
    · have hq : (i + 1) % 2 = 0 := by omega
      simp only [hpar, hq, if_true, if_false, Bool.true_eq_false, E2]
      simp [ell, budget]; omega

/-! ## Mixed label-4 loops -/

theorem mix_node (w : List Bool) (i : Nat) (hi : i < w.length) :
    (mixLoop w).nodes.getD i ⟨.so4, 0, 0⟩ =
      if w.getD i true then ⟨.fac (.A 3), 4, 0⟩ else ⟨.fac (.C 2), 4, 0⟩ := by
  simp [mixLoop, List.getD_eq_getElem?_getD, hi]

theorem mixLoop_budget {w : List Bool} (h2 : 2 ≤ w.length) (hw : MixOK w) :
    budgetOK (mixLoop w) = true := by
  by_cases hsp : w.length = 2 ∧ w ≠ [true, true]
  · match w, h2, hsp, hw with
    | [true, false], _, _, _ => decide
    | [false, true], _, _, _ => decide
    | [false, false], _, _, hw => exact absurd (hw 0 (by decide)) (by decide)
    | [true, true], _, hsp, _ => exact absurd rfl hsp.2
  · apply budgetOK_of
    intro i hi
    have hl : (mixLoop w).nodes.length = w.length := by simp [mixLoop]
    rw [hl] at hi
    have hK : ∀ x < w.length, kindAt (mixLoop w) x =
        if w.getD x true then .fac (.A 3) else .fac (.C 2) := fun x hx => by
      rw [kindAt_eq, mix_node w x hx]; split <;> rfl
    have hE : (mixLoop w).edges = (List.range w.length).map fun i =>
        mixEdge (w.getD i true) (w.getD ((i + 1) % w.length) true) i ((i + 1) % w.length) true := by
      simp [mixLoop, hsp]
    have mA : ∀ x y i j h, (mixEdge x y i j h).a = i := by
      intro x y i j h; cases x <;> cases y <;> rfl
    have mB : ∀ x y i j h, (mixEdge x y i j h).b = j := by
      intro x y i j h; cases x <;> cases y <;> rfl
    have hpl : prv w.length i < w.length := by unfold prv; split <;> omega
    rw [load_cyc h2 hE (fun j => mA ..) (fun j => mB ..) hi, kindAt_eq, mix_node w i hi,
      hK _ (succ_mod_lt (by omega)), hK _ hpl, succ_prv h2 hi]
    have o1 := hw i hi
    have o2 := hw _ hpl
    rw [succ_prv h2 hi] at o2
    revert o1 o2
    cases w.getD i true <;> cases w.getD ((i + 1) % w.length) true <;>
      cases w.getD (prv w.length i) true <;> simp [mixEdge, ell, dim, budget]

/-- **Soundness of the cycle families.** -/
theorem cycle_sound {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
    (h : InCycle fs c) : Sound fs c := by
  obtain ⟨s, hs, hR⟩ := h
  refine realizes_sound hfs ?_ hR
  rcases hs with ⟨n, k, -, hk, rfl⟩ | ⟨n, k, hn, hk, rfl⟩ | ⟨w, h2, hw, rfl⟩
  · exact suLoop_budget hk
  · exact soUspLoop_budget hn hk
  · exact mixLoop_budget h2 hw

end Catalogue
end N2
