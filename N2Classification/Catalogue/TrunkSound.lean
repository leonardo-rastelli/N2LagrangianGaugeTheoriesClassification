import N2Classification.Catalogue.Families

/-!
# The trunk families are budget-balanced at every length

`trunk_budget`: for an `SO(8)` end `ea` and an end `eb` of the right parity, every member
`trunk ea eb L` satisfies `budgetOK`. The trunk edges form a chain through the nodes
`cpos 0 = 0` (the `SO(8)` vertex of `ea`), `cpos k = n + k − 1` (`1 ≤ k ≤ L`, the interior
vertices) and `cpos (L+1) = n + L` (the end vertex of `eb`); a chain edge costs `12` at its
`SO(8)` end and `8` at its `USp(6)` end, so interior vertices are exactly balanced and the ends
receive the extra load of `endOK` (`ends_budget`). Hence `trunk_sound`.
-/

namespace N2
namespace Catalogue

open Semisimple

/-! ## Lists -/

theorem getD_app_left {α : Type} (l m : List α) (d : α) {i : Nat} (h : i < l.length) :
    (l ++ m).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right {α : Type} (l m : List α) (d : α) (i : Nat) :
    (l ++ m).getD (l.length + i) d = m.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem sum_ite_eq (f : Nat → Nat) (P : Nat → Prop) [DecidablePred P] (k₀ : Nat)
    (hP : ∀ k, P k ↔ k = k₀) :
    ∀ N, ((List.range N).map fun k => if P k then f k else 0).sum = if k₀ < N then f k₀ else 0
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_ite_eq f P k₀ hP N]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases h : N = k₀
    · subst h; rw [if_pos ((hP N).mpr rfl)]; simp
    · rw [if_neg (fun hp => h ((hP N).mp hp))]
      by_cases h' : k₀ < N
      · rw [if_pos h', if_pos (by omega)]; omega
      · rw [if_neg h', if_neg (by omega)]

theorem sum_ite_none (f : Nat → Nat) (P : Nat → Prop) [DecidablePred P] (hP : ∀ k, ¬ P k) :
    ∀ N, ((List.range N).map fun k => if P k then f k else 0).sum = 0
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_ite_none f P hP N]
    simp [hP N]

theorem sum_zero_of {α : Type} (f : α → Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x = 0) → (l.map f).sum = 0
  | [], _ => rfl
  | x :: l, h => by
    rw [List.map_cons, List.sum_cons, h x (List.mem_cons_self ..),
      sum_zero_of f l fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem sum_congr' {α : Type} {f g : α → Nat} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → (l.map f).sum = (l.map g).sum
  | [], _ => rfl
  | x :: l, h => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, h x (List.mem_cons_self ..),
      sum_congr' fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-! ## The chain -/

/-- Position of the `k`-th chain vertex. -/
def cpos (n k : Nat) : Nat := if k = 0 then 0 else n + k - 1

/-- The kind of the `k`-th chain vertex. -/
def kc (k : Nat) : Kind := if k % 2 = 0 then .fac (.D 4) else .fac (.C 3)

/-- The load of a chain edge at its `k`-th vertex. -/
def wgt (k : Nat) : Nat := if k % 2 = 0 then 12 else 8

/-- The `k`-th chain edge. -/
def chainE (n k : Nat) : Edge :=
  if k % 2 = 0 then ⟨cpos n k, cpos n (k + 1), .V, .F, true⟩
  else ⟨cpos n k, cpos n (k + 1), .F, .V, true⟩

/-- The shift of an edge of `eb`. -/
def shiftE (off : Nat) (e : Edge) : Edge := { e with a := e.a + off, b := e.b + off }

theorem cpos_inj {n : Nat} (hn : 0 < n) {k k' : Nat} : cpos n k = cpos n k' ↔ k = k' := by
  unfold cpos; constructor
  · intro h; split at h <;> split at h <;> omega
  · intro h; rw [h]

theorem trunk_edges (ea eb : Skeleton) (L : Nat) :
    (trunk ea eb L).edges = ea.edges ++ (List.range (L + 1)).map (chainE ea.nodes.length) ++
      eb.edges.map (shiftE (ea.nodes.length + L)) := by
  simp only [trunk]
  rw [List.range_succ, List.map_append, ← List.append_assoc]
  congr 3

theorem trunk_nodes (ea eb : Skeleton) (L : Nat) :
    (trunk ea eb L).nodes = ea.nodes ++ ((List.range L).map fun j =>
      if j % 2 = 0 then (⟨.fac (.C 3), 6, 0⟩ : Node) else ⟨.fac (.D 4), 6, 0⟩) ++ eb.nodes := rfl

section T
variable (ea eb : Skeleton) (L : Nat)

theorem node_left {i : Nat} (hi : i < ea.nodes.length) :
    (trunk ea eb L).nodes.getD i (⟨.so4, 0, 0⟩ : Node) = ea.nodes.getD i (⟨.so4, 0, 0⟩ : Node) := by
  rw [trunk_nodes, List.append_assoc, getD_app_left _ _ _ hi]

theorem node_mid {j : Nat} (hj : j < L) :
    (trunk ea eb L).nodes.getD (ea.nodes.length + j) (⟨.so4, 0, 0⟩ : Node) =
      if j % 2 = 0 then ⟨.fac (.C 3), 6, 0⟩ else ⟨.fac (.D 4), 6, 0⟩ := by
  rw [trunk_nodes, List.append_assoc, getD_app_right,
    getD_app_left _ _ _ (by simpa using hj)]
  simp [List.getD_eq_getElem?_getD, hj]

theorem node_right (j : Nat) :
    (trunk ea eb L).nodes.getD (ea.nodes.length + L + j) (⟨.so4, 0, 0⟩ : Node) = eb.nodes.getD j (⟨.so4, 0, 0⟩ : Node) := by
  have : ea.nodes.length + L = (ea.nodes ++ ((List.range L).map fun j =>
      if j % 2 = 0 then (⟨.fac (.C 3), 6, 0⟩ : Node) else ⟨.fac (.D 4), 6, 0⟩)).length := by simp
  rw [trunk_nodes, this, getD_app_right]

theorem kindAt_eq (s : Skeleton) (i : Nat) : kindAt s i = (s.nodes.getD i (⟨.so4, 0, 0⟩ : Node)).k := rfl

theorem trunk_length :
    (trunk ea eb L).nodes.length = ea.nodes.length + L + eb.nodes.length := by
  rw [trunk_nodes]; simp; omega

variable {ea eb L}

theorem kind_c (hA0 : kindAt ea 0 = .fac (.D 4)) (hn : 0 < ea.nodes.length)
    (hB0 : kindAt eb 0 = kc (L + 1)) {k : Nat} (hk : k ≤ L + 1) :
    kindAt (trunk ea eb L) (cpos ea.nodes.length k) = kc k := by
  rw [kindAt_eq]
  unfold cpos
  by_cases h0 : k = 0
  · subst h0; rw [if_pos rfl, node_left ea eb L hn]; rw [kindAt_eq] at hA0; rw [hA0]; rfl
  · rw [if_neg h0]
    by_cases hL : k = L + 1
    · subst hL
      rw [show ea.nodes.length + (L + 1) - 1 = ea.nodes.length + L + 0 by omega, node_right]
      exact hB0
    · rw [show ea.nodes.length + k - 1 = ea.nodes.length + (k - 1) by omega,
        node_mid ea eb L (by omega)]
      unfold kc
      by_cases hp : (k - 1) % 2 = 0
      · rw [if_pos hp, if_neg (by omega)]
      · rw [if_neg hp, if_pos (by omega)]

theorem term_chain (hA0 : kindAt ea 0 = .fac (.D 4)) (hn : 0 < ea.nodes.length)
    (hB0 : kindAt eb 0 = kc (L + 1)) {k : Nat} (hk : k ≤ L) (i : Nat) :
    term (trunk ea eb L) i (chainE ea.nodes.length k) =
      (if cpos ea.nodes.length k = i then wgt k else 0) +
      (if cpos ea.nodes.length (k + 1) = i then wgt (k + 1) else 0) := by
  have K0 := kind_c hA0 hn hB0 (k := k) (by omega)
  have K1 := kind_c hA0 hn hB0 (k := k + 1) (by omega)
  unfold term chainE
  by_cases hp : k % 2 = 0
  · rw [if_pos hp]
    simp only [Bool.true_eq_false, if_true]
    congr 1
    · split
      · rename_i h; rw [← h, K0, K1]; simp [kc, wgt, hp, ell, dim, show (k + 1) % 2 ≠ 0 by omega]
      · rfl
    · split
      · rename_i h; rw [← h, K0, K1]; simp [kc, wgt, hp, ell, dim, show (k + 1) % 2 ≠ 0 by omega]
      · rfl
  · rw [if_neg hp]
    simp only [Bool.true_eq_false, if_true]
    congr 1
    · split
      · rename_i h; rw [← h, K0, K1]; simp [kc, wgt, hp, ell, dim, show (k + 1) % 2 = 0 by omega]
      · rfl
    · split
      · rename_i h; rw [← h, K0, K1]; simp [kc, wgt, hp, ell, dim, show (k + 1) % 2 = 0 by omega]
      · rfl

theorem term_left (hAw : ∀ e ∈ ea.edges, e.a < ea.nodes.length ∧ e.b < ea.nodes.length)
    {e : Edge} (he : e ∈ ea.edges) (i : Nat) :
    term (trunk ea eb L) i e = if i < ea.nodes.length then term ea i e else 0 := by
  obtain ⟨h1, h2⟩ := hAw e he
  have kk : ∀ x < ea.nodes.length, kindAt (trunk ea eb L) x = kindAt ea x := fun x hx => by
    rw [kindAt_eq, kindAt_eq, node_left ea eb L hx]
  split
  · rename_i hi; unfold term; simp only; rw [kk i hi, kk e.a h1, kk e.b h2]
  · unfold term; simp only; rw [if_neg (by omega), if_neg (by omega)]

theorem term_right (hBw : ∀ e ∈ eb.edges, e.a < eb.nodes.length ∧ e.b < eb.nodes.length)
    {e : Edge} (he : e ∈ eb.edges) (i : Nat) :
    term (trunk ea eb L) i (shiftE (ea.nodes.length + L) e) =
      if ea.nodes.length + L ≤ i then term eb (i - (ea.nodes.length + L)) e else 0 := by
  have kk : ∀ x, kindAt (trunk ea eb L) (ea.nodes.length + L + x) = kindAt eb x := fun x => by
    rw [kindAt_eq, kindAt_eq, node_right]
  split
  · rename_i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = ea.nodes.length + L + j := ⟨i - (ea.nodes.length + L), by omega⟩
    unfold term shiftE
    simp only
    rw [kk j, show e.a + (ea.nodes.length + L) = ea.nodes.length + L + e.a by omega,
      show e.b + (ea.nodes.length + L) = ea.nodes.length + L + e.b by omega, kk e.a, kk e.b,
      show ea.nodes.length + L + j - (ea.nodes.length + L) = j by omega]
    simp only [Nat.add_left_cancel_iff]
  · unfold term shiftE; simp only; rw [if_neg (by omega), if_neg (by omega)]

/-- **The trunk is budget-balanced at every length.** -/
theorem trunk_budget_gen (hA0 : kindAt ea 0 = .fac (.D 4)) (hn : 0 < ea.nodes.length)
    (hAw : ∀ e ∈ ea.edges, e.a < ea.nodes.length ∧ e.b < ea.nodes.length)
    (hAok : endOK 12 ea = true)
    (hB0 : kindAt eb 0 = kc (L + 1))
    (hBw : ∀ e ∈ eb.edges, e.a < eb.nodes.length ∧ e.b < eb.nodes.length)
    (hBok : endOK (wgt (L + 1)) eb = true) :
    budgetOK (trunk ea eb L) = true := by
  unfold budgetOK
  apply List.all_eq_true.mpr
  intro i hi
  rw [List.mem_range, trunk_length] at hi
  simp only [beq_iff_eq]
  rw [load_eq, trunk_edges, List.map_append, List.map_append, List.sum_append, List.sum_append,
    List.map_map, List.map_map]
  -- the three parts
  have pA : (ea.edges.map (term (trunk ea eb L) i)).sum =
      if i < ea.nodes.length then load ea i else 0 := by
    rw [sum_congr' (g := fun e => if i < ea.nodes.length then term ea i e else 0)
      fun e he => term_left hAw he i]
    split
    · rfl
    · exact sum_zero_of _ _ fun _ _ => rfl
  have pB : (eb.edges.map (term (trunk ea eb L) i ∘ shiftE (ea.nodes.length + L))).sum =
      if ea.nodes.length + L ≤ i then load eb (i - (ea.nodes.length + L)) else 0 := by
    refine (sum_congr' (g := fun e => if ea.nodes.length + L ≤ i then
      term eb (i - (ea.nodes.length + L)) e else 0) fun e he => term_right hBw he i).trans ?_
    split
    · rfl
    · exact sum_zero_of _ _ fun _ _ => rfl
  have pC : ((List.range (L + 1)).map (term (trunk ea eb L) i ∘ chainE ea.nodes.length)).sum =
      ((List.range (L + 1)).map fun k => if cpos ea.nodes.length k = i then wgt k else 0).sum +
      ((List.range (L + 1)).map fun k => if cpos ea.nodes.length (k + 1) = i then wgt (k + 1) else 0).sum := by
    rw [← List.sum_append]
    have : ∀ (l : List Nat), (∀ k ∈ l, k ≤ L) →
        (l.map (term (trunk ea eb L) i ∘ chainE ea.nodes.length)).sum =
        (l.map fun k => if cpos ea.nodes.length k = i then wgt k else 0).sum +
        (l.map fun k => if cpos ea.nodes.length (k + 1) = i then wgt (k + 1) else 0).sum := by
      intro l hl
      induction l with
      | nil => rfl
      | cons k l ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp]
        rw [term_chain hA0 hn hB0 (hl k (List.mem_cons_self ..)) i,
          ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
        omega
    rw [this _ fun k hk => by have := List.mem_range.mp hk; omega, List.sum_append]
  rw [pA, pB, pC]
  have eA := hAok; unfold endOK at eA
  have eB := hBok; unfold endOK at eB
  by_cases h1 : i < ea.nodes.length
  · -- left end
    have := List.all_eq_true.mp eA i (List.mem_range.mpr h1)
    simp only [beq_iff_eq] at this
    rw [if_pos h1, if_neg (by omega), kindAt_eq, node_left ea eb L h1, ← kindAt_eq]
    by_cases h0 : i = 0
    · subst h0
      rw [sum_ite_eq _ _ 0 (fun k => by unfold cpos; split <;> (constructor <;> intro _ <;> omega))
          (L + 1),
        sum_ite_none _ _ (fun k => by unfold cpos; split <;> (first | omega | (constructor <;> intro _ <;> omega))) (L + 1)]
      simp only [if_pos (show 0 < L + 1 by omega), wgt, Nat.zero_mod, if_true] at this ⊢
      omega
    · rw [sum_ite_none _ _ (fun k => by unfold cpos; split <;> (first | omega | (constructor <;> intro _ <;> omega))) (L + 1),
        sum_ite_none _ _ (fun k => by unfold cpos; split <;> (first | omega | (constructor <;> intro _ <;> omega))) (L + 1)]
      rw [if_neg h0] at this; omega
  · by_cases h2 : i < ea.nodes.length + L
    · -- interior vertex `cpos (j + 1)`
      obtain ⟨j, rfl⟩ : ∃ j, i = ea.nodes.length + j := ⟨i - ea.nodes.length, by omega⟩
      have s1 : ((List.range (L + 1)).map fun k =>
          if cpos ea.nodes.length k = ea.nodes.length + j then wgt k else 0).sum = wgt (j + 1) := by
        rw [sum_ite_eq _ _ (j + 1) (fun k => by
          unfold cpos; split <;> (constructor <;> intro _ <;> omega)), if_pos (by omega)]
      have s2 : ((List.range (L + 1)).map fun k =>
          if cpos ea.nodes.length (k + 1) = ea.nodes.length + j then wgt (k + 1) else 0).sum =
          wgt (j + 1) := by
        rw [sum_ite_eq (fun k => wgt (k + 1)) _ j (fun k => by
          unfold cpos; split <;> (constructor <;> intro _ <;> omega)), if_pos (by omega)]
      rw [s1, s2, if_neg h1, if_neg (by omega), kindAt_eq, node_mid ea eb L (by omega)]
      unfold wgt
      by_cases hp : j % 2 = 0
      · rw [if_pos hp, if_neg (by omega)]; simp [budget]
      · rw [if_neg hp, if_pos (by omega)]; simp [budget]
    · -- right end
      obtain ⟨j, rfl⟩ : ∃ j, i = ea.nodes.length + L + j := ⟨i - (ea.nodes.length + L), by omega⟩
      have hj : j < eb.nodes.length := by omega
      have := List.all_eq_true.mp eB j (List.mem_range.mpr hj)
      simp only [beq_iff_eq] at this
      have s1 : ((List.range (L + 1)).map fun k =>
          if cpos ea.nodes.length k = ea.nodes.length + L + j then wgt k else 0).sum = 0 := by
        rw [sum_ite_eq _ _ (L + 1 + j) (fun k => by
          unfold cpos; split <;> (constructor <;> intro _ <;> omega)), if_neg (by omega)]
      have s2 : ((List.range (L + 1)).map fun k =>
          if cpos ea.nodes.length (k + 1) = ea.nodes.length + L + j then wgt (k + 1) else 0).sum =
          if j = 0 then wgt (L + 1) else 0 := by
        rw [sum_ite_eq (fun k => wgt (k + 1)) _ (L + j) (fun k => by
          unfold cpos; split <;> (constructor <;> intro _ <;> omega))]
        by_cases h0 : j = 0
        · subst h0; simp
        · rw [if_neg (show ¬ (L + j < L + 1) by omega), if_neg h0]
      rw [s1, s2, if_neg h1, if_pos (show ea.nodes.length + L ≤ ea.nodes.length + L + j by omega),
        show ea.nodes.length + L + j - (ea.nodes.length + L) = j by omega,
        kindAt_eq, node_right, ← kindAt_eq]
      omega

end T

/-! ## The census ends -/

/-- Shape facts of an end: nonempty, edges in range, kind of the end vertex. -/
def endShape (k : Kind) (s : Skeleton) : Bool :=
  decide (0 < s.nodes.length) && kindAt s 0 == k &&
    s.edges.all fun e => decide (e.a < s.nodes.length) && decide (e.b < s.nodes.length)

theorem ends_shape : so8Ends.all (endShape (.fac (.D 4))) = true ∧
    usp6Ends.all (endShape (.fac (.C 3))) = true := by decide +kernel

theorem endShape_facts {k : Kind} {s : Skeleton} (h : endShape k s = true) :
    0 < s.nodes.length ∧ kindAt s 0 = k ∧
      ∀ e ∈ s.edges, e.a < s.nodes.length ∧ e.b < s.nodes.length := by
  unfold endShape at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **Every trunk family member is budget-balanced.** -/
theorem trunk_budget {ea eb : Skeleton} {L : Nat} (hea : ea ∈ so8Ends)
    (heb : (eb ∈ so8Ends ∧ L % 2 = 1) ∨ (eb ∈ usp6Ends ∧ L % 2 = 0)) :
    budgetOK (trunk ea eb L) = true := by
  obtain ⟨hn, hA0, hAw⟩ := endShape_facts (List.all_eq_true.mp ends_shape.1 ea hea)
  have hAok := List.all_eq_true.mp ends_budget.1 ea hea
  rcases heb with ⟨heb, hL⟩ | ⟨heb, hL⟩
  · obtain ⟨-, hB0, hBw⟩ := endShape_facts (List.all_eq_true.mp ends_shape.1 eb heb)
    refine trunk_budget_gen hA0 hn hAw hAok ?_ hBw ?_
    · rw [hB0]; unfold kc; rw [if_pos (by omega)]
    · unfold wgt; rw [if_pos (by omega)]; exact List.all_eq_true.mp ends_budget.1 eb heb
  · obtain ⟨-, hB0, hBw⟩ := endShape_facts (List.all_eq_true.mp ends_shape.2 eb heb)
    refine trunk_budget_gen hA0 hn hAw hAok ?_ hBw ?_
    · rw [hB0]; unfold kc; rw [if_neg (by omega)]
    · unfold wgt; rw [if_neg (by omega)]; exact List.all_eq_true.mp ends_budget.2 eb heb

/-- **Soundness of the trunk families.** -/
theorem trunk_sound {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
    (h : InTrunk fs c) : Sound fs c := by
  obtain ⟨ea, hea, L, ⟨eb, heb, hL, hR⟩ | ⟨eb, heb, hL, hR⟩⟩ := h
  · exact realizes_sound hfs (trunk_budget (List.mem_of_mem_take hea) (.inl ⟨heb, hL⟩)) hR
  · exact realizes_sound hfs (trunk_budget (List.mem_of_mem_take hea) (.inr ⟨heb, hL⟩)) hR

end Catalogue
end N2
