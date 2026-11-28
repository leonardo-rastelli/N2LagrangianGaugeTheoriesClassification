import N2Classification.Catalogue.Search.Extract
import N2Classification.Catalogue.Search.Ends

/-!
# Trunks as rooted trees, and the census trunk ends

* `trk_spine A L W`: the rooted tree of a trunk: the end tree `A` (rooted at its `SO(8)` end
  vertex) gets one more child, a chain of `L` trunk vertices `USp(6), SO(8), …` (half-hypers
  `½(8, 6)`) ending in the end tree `W`. **`trk_toSkel_spine`**: its skeleton is literally
  `trunk (toSkel A) (toSkel W) L` (`Catalogue/Data.lean`).
* `trk_simF_spine`: `SimF` is compatible with the spine.
* `trk_fromSkel`: the rooted tree of a census end literal; `trk_simB` a Boolean test of `SimF`
  (sound: `trk_simB_sound`).
* **`trk_so8_ends`**, **`trk_usp6_ends`** (kernel): every end produced by the enumerator
  (`Search/Ends.lean`) is, up to the order of children, one of the census ends `so8Ends`,
  `usp6Ends`, and the `SO(8)` ends with three children or with two children one of which is
  not a leaf (`trk_exoB`) are among the five exotic ones.
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

/-! ## The spine of a trunk -/

def trk_rr (k : Nat) : Rep × Rep := if k % 2 = 0 then (.V, .F) else (.F, .V)
def trk_midK (j : Nat) : Kind := if j % 2 = 0 then .fac (.C 3) else .fac (.D 4)

/-- `m` trunk vertices `j, j+1, …` followed by `W`. -/
def trk_chain (W : RT) : Nat → Nat → RT
  | 0, _ => W
  | m + 1, j => .node (trk_midK j) 6 0
      [((trk_rr (j + 1)).1, (trk_rr (j + 1)).2, true, trk_chain W m (j + 1))]

/-- The trunk with end trees `A` and `W` and `L` interior vertices. -/
def trk_spine (A : RT) (L : Nat) (W : RT) : RT :=
  match A with
  | .node k y r ch => .node k y r (ch ++ [((trk_rr 0).1, (trk_rr 0).2, true, trk_chain W L 0)])

theorem trk_flatF_append (pa : Nat) : ∀ (l₁ l₂ : List CE) (s : Nat),
    flatF pa (l₁ ++ l₂) s = ((flatF pa l₁ s).1 ++ (flatF pa l₂ (s + (flatF pa l₁ s).1.length)).1,
      (flatF pa l₁ s).2 ++ (flatF pa l₂ (s + (flatF pa l₁ s).1.length)).2)
  | [], l₂, s => by simp [flatF]
  | (ra, rb, h, t) :: l₁, l₂, s => by
    rw [List.cons_append, flatF_cons, flatF_cons, trk_flatF_append pa l₁ l₂]
    simp only [List.length_append, List.append_assoc, List.cons_append, Nat.add_assoc]

theorem trk_flatT_chain (W : RT) : ∀ (m j b : Nat),
    flatT (trk_chain W m j) b =
      ((List.range m).map (fun i => (⟨trk_midK (j + i), 6, 0⟩ : Node)) ++ (flatT W 0).1,
       (List.range m).map (fun i => (⟨b + i, b + i + 1, (trk_rr (j + i + 1)).1,
          (trk_rr (j + i + 1)).2, true⟩ : Edge)) ++ (flatT W 0).2.map (shE (b + m)))
  | 0, j, b => by
    simp only [trk_chain, List.range_zero, List.map_nil, List.nil_append, Nat.add_zero]
    have h1 := flatT_nodes W b 0
    have h2 := flatT_shift W 0 b
    rw [Nat.zero_add] at h2
    rw [← h1, ← h2]
  | m + 1, j, b => by
    simp only [trk_chain]
    rw [flatT_cons, flatF_cons]
    simp only [flatF, List.append_nil]
    rw [trk_flatT_chain W m (j + 1) (b + 1)]
    have e1 : ∀ i, j + 1 + i = j + (i + 1) := by intro; omega
    have e2 : ∀ i, b + 1 + i = b + (i + 1) := by intro; omega
    have e3 : b + 1 + m = b + (m + 1) := by omega
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
      List.cons_append, Nat.add_zero, e1, e2]

theorem trk_trunk_nodes (ea eb : Skeleton) (L : Nat) :
    (trunk ea eb L).nodes = ea.nodes ++ (List.range L).map (fun j => (⟨trk_midK j, 6, 0⟩ : Node))
      ++ eb.nodes := by
  simp only [trunk]
  congr 2
  apply List.map_congr_left; intro j _
  simp only [trk_midK]; split <;> rfl

theorem trk_trunk_edges (ea eb : Skeleton) (L : Nat) :
    (trunk ea eb L).edges = ea.edges ++ ((⟨0, ea.nodes.length, .V, .F, true⟩ : Edge) ::
      (List.range L).map (fun i => (⟨ea.nodes.length + i, ea.nodes.length + i + 1,
        (trk_rr (i + 1)).1, (trk_rr (i + 1)).2, true⟩ : Edge))) ++
      eb.edges.map (shE (ea.nodes.length + L)) := by
  simp only [trunk, List.append_assoc]
  congr 1
  have hsh : (eb.edges.map fun e => (⟨e.a + (ea.nodes.length + L), e.b + (ea.nodes.length + L),
      e.ra, e.rb, e.half⟩ : Edge)) = eb.edges.map (shE (ea.nodes.length + L)) := by
    apply List.map_congr_left; intro e _; rfl
  rw [hsh, ← List.append_assoc]
  congr 1
  cases L with
  | zero => simp
  | succ L =>
    conv => lhs; rw [List.range_succ_eq_map]
    conv => rhs; rw [List.range_succ]
    simp only [List.map_cons, List.map_map, List.map_append, List.map_nil, Function.comp_def,
      List.cons_append]
    congr 1
    simp
    refine ⟨fun a _ => ?_, ?_⟩
    · simp only [trk_rr]; by_cases h : (a + 1) % 2 = 0 <;> simp [h] <;> omega
    · simp only [trk_rr]; by_cases h : (L + 1) % 2 = 0 <;> simp [h] <;> omega

/-- **The skeleton of the spine is the trunk.** -/
theorem trk_toSkel_spine (A : RT) (L : Nat) (W : RT) :
    toSkel (trk_spine A L W) = trunk (toSkel A) (toSkel W) L := by
  obtain ⟨k, y, r, ch⟩ := A
  have hn : (toSkel (.node k y r ch)).nodes.length = (flatF 0 ch 1).1.length + 1 := by
    simp [toSkel, flatT_cons]
  have hA : toSkel (.node k y r ch) = ⟨⟨k, y, r⟩ :: (flatF 0 ch 1).1, (flatF 0 ch 1).2⟩ := by
    simp [toSkel, flatT_cons]
  cases hT : trunk (toSkel (.node k y r ch)) (toSkel W) L with
  | mk tn te =>
  have h1 := trk_trunk_nodes (toSkel (.node k y r ch)) (toSkel W) L
  have h2 := trk_trunk_edges (toSkel (.node k y r ch)) (toSkel W) L
  rw [hT] at h1 h2
  simp only at h1 h2
  rw [h1, h2, hn]
  rw [hA]
  simp only [trk_spine, toSkel]
  rw [flatT_cons, trk_flatF_append]
  simp only [flatF, List.append_nil]
  rw [trk_flatT_chain]
  simp only [List.cons_append, List.append_assoc, Skeleton.mk.injEq, List.cons.injEq, true_and]
  have e0 : 1 + (flatF 0 ch 1).1.length = (flatF 0 ch 1).1.length + 1 := Nat.add_comm _ _
  simp only [e0, trk_rr, Nat.zero_mod, if_true]
  simp

/-! ## `SimF` along the spine -/

theorem trk_rel2_append {α β : Type} {R : α → β → Prop} : ∀ {l₁ : List α} {m₁ : List β}
    {l₂ : List α} {m₂ : List β}, Rel2 R l₁ m₁ → Rel2 R l₂ m₂ → Rel2 R (l₁ ++ l₂) (m₁ ++ m₂)
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, h₁, h₂ => ⟨h₁.1, trk_rel2_append h₁.2 h₂⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem trk_simF_chain {f : Nat} {W W' : RT} (h : SimF f W W') :
    ∀ m j, SimF (f + m) (trk_chain W m j) (trk_chain W' m j)
  | 0, _ => h
  | m + 1, j => by
    rw [← Nat.add_assoc]
    exact ⟨rfl, rfl, rfl, _, List.Perm.refl _, ⟨rfl, rfl, rfl, trk_simF_chain h m (j + 1)⟩, trivial⟩

theorem trk_simF_spine {f : Nat} {A A' W W' : RT} (hA : SimF f A A') (hW : SimF f W W') (L : Nat) :
    SimF (f + L + 1) (trk_spine A L W) (trk_spine A' L W') := by
  match f, A, A', hA with
  | f + 1, .node k y r ch, .node k' y' r' ch', hA =>
    obtain ⟨hk, hy, hr, m, hm, hrel⟩ := hA
    simp only [trk_spine]
    refine ⟨hk, hy, hr, m ++ [_], hm.append (List.Perm.refl _), trk_rel2_append ?_
      ⟨⟨rfl, rfl, rfl, ?_⟩, trivial⟩⟩
    · exact rel2_mono (fun c d h => ⟨h.1, h.2.1, h.2.2.1, simF_le h.2.2.2 (by omega)⟩) hrel
    · have := trk_simF_chain hW L 0
      exact simF_le this (by omega)

/-! ## Census ends as rooted trees -/

/-- The rooted tree of a skeleton (children: the edges written from the node). -/
def trk_fromSkel (s : Skeleton) : Nat → Nat → RT
  | 0, _ => default
  | f + 1, x =>
    let n := s.nodes.getD x dfltNode
    .node n.k n.label n.residual
      ((s.edges.filter fun e => e.a == x).map fun e => (e.ra, e.rb, e.half, trk_fromSkel s f e.b))

/-- All ways to pick one element of a list. -/
def trk_picks {α : Type} : List α → List (α × List α)
  | [] => []
  | d :: ds => (d, ds) :: (trk_picks ds).map fun p => (p.1, d :: p.2)

theorem trk_picks_perm {α : Type} : ∀ {ds : List α} {p : α × List α}, p ∈ trk_picks ds →
    (p.1 :: p.2).Perm ds
  | [], _, h => by simp [trk_picks] at h
  | d :: ds, p, h => by
    simp only [trk_picks, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨q, hq, rfl⟩
    · exact List.Perm.refl _
    · exact (List.Perm.swap _ _ _).trans ((trk_picks_perm hq).cons d)

/-- Matching of two child lists. -/
def trk_pickL (R : CE → CE → Bool) : List CE → List CE → Bool
  | [], ds => ds.isEmpty
  | c :: cs, ds => (trk_picks ds).any fun p => R c p.1 && trk_pickL R cs p.2

/-- **Boolean `SimF`.** -/
def trk_simB : Nat → RT → RT → Bool
  | 0, _, _ => false
  | f + 1, .node k y r ch, .node k' y' r' ch' => k == k' && y == y' && r == r' &&
      trk_pickL (fun c d => c.1 == d.1 && c.2.1 == d.2.1 && c.2.2.1 == d.2.2.1 &&
        trk_simB f c.2.2.2 d.2.2.2) ch ch'

theorem trk_pickL_sound {R : CE → CE → Bool} {R' : CE → CE → Prop}
    (hR : ∀ c d, R c d = true → R' c d) : ∀ {cs ds : List CE}, trk_pickL R cs ds = true →
    ∃ m : List CE, m.Perm ds ∧ Rel2 R' cs m
  | [], ds, h => by
    simp only [trk_pickL, List.isEmpty_iff] at h
    subst h; exact ⟨[], List.Perm.refl _, trivial⟩
  | c :: cs, ds, h => by
    simp only [trk_pickL, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨p, hp, h1, h2⟩ := h
    obtain ⟨m, hm, hr⟩ := trk_pickL_sound hR h2
    exact ⟨p.1 :: m, (hm.cons _).trans (trk_picks_perm hp), hR _ _ h1, hr⟩

theorem trk_simB_sound : ∀ {f : Nat} {t t' : RT}, trk_simB f t t' = true → SimF f t t'
  | 0, _, _, h => by simp [trk_simB] at h
  | f + 1, .node k y r ch, .node k' y' r' ch', h => by
    simp only [trk_simB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hk, hy⟩, hr⟩, hp⟩ := h
    obtain ⟨m, hm, hrel⟩ := trk_pickL_sound (R' := fun c d => c.1 = d.1 ∧ c.2.1 = d.2.1 ∧
      c.2.2.1 = d.2.2.1 ∧ SimF f c.2.2.2 d.2.2.2) (fun c d h => by
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨h.1.1.1, h.1.1.2, h.1.2, trk_simB_sound h.2⟩) hp
    exact ⟨hk, hy, hr, m, hm, hrel⟩

/-! ## The census ends (kernel) -/

/-- An `SO(8)` end with three children, or with two children one of which is not a leaf. -/
def trk_exoB : RT → Bool
  | .node _ _ _ ch => 3 ≤ ch.length || (2 ≤ ch.length && ch.any fun c => !c.2.2.2.ch.isEmpty)

theorem trk_rel2_length {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {m : List β},
    Rel2 R l m → l.length = m.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [trk_rel2_length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem trk_simF_ch_empty : ∀ {f : Nat} {t t' : RT}, SimF f t t' → (t.ch.isEmpty = t'.ch.isEmpty)
  | 0, _, _, h => h.elim
  | f + 1, .node _ _ _ ch, .node _ _ _ ch', h => by
    obtain ⟨-, -, -, m, hm, hr⟩ := h
    have hl : ch.length = ch'.length := (trk_rel2_length hr).trans hm.length_eq
    simp only [RT.ch]
    cases ch <;> cases ch' <;> simp_all

theorem trk_simF_exo : ∀ {f : Nat} {t t' : RT}, SimF f t t' → trk_exoB t = true →
    trk_exoB t' = true
  | 0, _, _, h, _ => h.elim
  | f + 1, .node _ _ _ ch, .node _ _ _ ch', h, he => by
    obtain ⟨-, -, -, m, hm, hr⟩ := h
    have hl : ch.length = ch'.length := (trk_rel2_length hr).trans hm.length_eq
    simp only [trk_exoB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      Bool.not_eq_true', List.isEmpty_eq_false_iff] at he ⊢
    rw [← hl]
    rcases he with h3 | ⟨h2, c, hc, hne⟩
    · exact .inl h3
    · refine .inr ⟨h2, ?_⟩
      -- the partner of `c`
      have : ∀ {l : List CE} {m : List CE}, Rel2 (fun c d => c.1 = d.1 ∧ c.2.1 = d.2.1 ∧
          c.2.2.1 = d.2.2.1 ∧ SimF f c.2.2.2 d.2.2.2) l m → c ∈ l →
          ∃ d ∈ m, d.2.2.2.ch ≠ [] := by
        intro l m hr hc
        induction l generalizing m with
        | nil => simp at hc
        | cons a l ih =>
          match m, hr with
          | b :: m, hr =>
            rcases List.mem_cons.mp hc with rfl | hc
            · refine ⟨b, List.mem_cons_self, ?_⟩
              have := trk_simF_ch_empty hr.1.2.2.2
              intro hb; rw [hb] at this; simp at this; exact hne this
            · obtain ⟨d, hd, hd'⟩ := ih hr.2 hc
              exact ⟨d, List.mem_cons_of_mem _ hd, hd'⟩
      obtain ⟨d, hd, hd'⟩ := this hr hc
      exact ⟨d, hm.subset hd, hd'⟩

theorem trk_fromSkel_ok : (so8Ends ++ usp6Ends).all (fun e => toSkel (trk_fromSkel e 8 0) == e) =
    true := by decide +kernel

set_option maxRecDepth 100000 in
theorem trk_so8_check : (enum 16 so8End).all (fun t => if trk_exoB t then
      (so8Ends.take 5).any fun e => trk_simB 16 t (trk_fromSkel e 8 0)
    else so8Ends.any fun e => trk_simB 16 t (trk_fromSkel e 8 0)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem trk_usp6_check : (enum 16 usp6End).all (fun t =>
    usp6Ends.any fun e => trk_simB 16 t (trk_fromSkel e 8 0)) = true := by
  decide +kernel

theorem trk_fromSkel_eq {e : Skeleton} (he : e ∈ so8Ends ∨ e ∈ usp6Ends) :
    toSkel (trk_fromSkel e 8 0) = e := by
  have := List.all_eq_true.mp trk_fromSkel_ok e (List.mem_append.mpr he)
  simpa using this

/-- **The `SO(8)` ends.** -/
theorem trk_so8_end {f : Nat} {t : RT} (h : Br f so8End t) :
    ∃ t' e, e ∈ so8Ends ∧ SimF 16 t t' ∧ SimF 16 t' (trk_fromSkel e 8 0) ∧
      (trk_exoB t = true → e ∈ so8Ends.take 5) := by
  obtain ⟨t', ht', hs⟩ := end_complete (.inl rfl) h
  have hc := List.all_eq_true.mp trk_so8_check t' ht'
  by_cases hx : trk_exoB t' = true
  · rw [if_pos hx] at hc
    obtain ⟨e, he, hb⟩ := List.any_eq_true.mp hc
    exact ⟨t', e, List.mem_of_mem_take he, hs, trk_simB_sound hb, fun _ => he⟩
  · rw [if_neg hx] at hc
    obtain ⟨e, he, hb⟩ := List.any_eq_true.mp hc
    exact ⟨t', e, he, hs, trk_simB_sound hb, fun h' => absurd (trk_simF_exo hs h') hx⟩

/-- **The `USp(6)` ends.** -/
theorem trk_usp6_end {f : Nat} {t : RT} (h : Br f usp6End t) :
    ∃ t' e, e ∈ usp6Ends ∧ SimF 16 t t' ∧ SimF 16 t' (trk_fromSkel e 8 0) := by
  obtain ⟨t', ht', hs⟩ := end_complete (.inr rfl) h
  have hc := List.all_eq_true.mp trk_usp6_check t' ht'
  obtain ⟨e, he, hb⟩ := List.any_eq_true.mp hc
  exact ⟨t', e, he, hs, trk_simB_sound hb⟩

end Search
end Catalogue
end N2
