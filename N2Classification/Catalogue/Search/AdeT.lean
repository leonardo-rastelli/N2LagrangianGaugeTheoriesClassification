import N2Classification.Catalogue.Search.Tree
import N2Classification.Catalogue.Search.Label
import N2Classification.Catalogue.Search.Shape

/-!
# The ADE test on `Br` trees gives `InADE`

**`adeT_inADE`**: if `Br f st t` (root state, `pc = 0`), `adeT g t = true` and the content
realises `toSkel t`, then the content is in `InADE`. The balanced positive labelling of
`adeT_balanced` (`Search/Label.lean`) is transported to the effective graph of `toSkel t`, which
is a tree with simple edges; `Quiver.classification_balanced` then gives a finite or affine
`D̃/Ẽ` pattern (the cycle patterns are excluded: a tree has a leaf, and simple single edges).
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

/-! ## Full edges of the model are simple -/

theorem pr_roles {k : Kind} {r : Rep} (h : repPr k r = true) :
    ∀ ρ ∈ repRoles k r, ρ = .suF 2 ∨ ∃ m, ρ = .uspF m := by
  intro ρ hρ
  match k, r, h with
  | .fac (.A 1), .F, _ =>
    simp [repRoles] at hρ; rcases hρ with rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨1, rfl⟩
  | .fac (.C n), .F, _ => simp [repRoles] at hρ; exact .inr ⟨n, hρ⟩

theorem sd_roles {k : Kind} {r : Rep} (hs : repSd k r = true) (hp : repPr k r = false)
    (ha : KAdm k = true) :
    ∀ ρ ∈ repRoles k r, (∃ N, ρ = .soV N ∧ N ≠ 4) ∨ ρ = .so7S ∨ ρ = .g2F := by
  intro ρ hρ
  match k with
  | .so4 => cases r <;> simp [repRoles] at hρ
  | .fac f =>
    cases f <;> cases r <;> simp [repRoles, repSd, repPr, KAdm] at hρ hs hp ha <;>
      (try split at hρ) <;> simp_all <;> omega

theorem full_simple {ka kb : Kind} {ra rb : Rep} (h : edgeOK ka kb ra rb false = true) :
    (repSd ka ra && repSd kb rb && (repPr ka ra != repPr kb rb)) = false := by
  refine Classical.byContradiction fun hc => ?_
  simp only [Bool.not_eq_false, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨sa, sb⟩, hpr⟩ := hc
  unfold edgeOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨aa, ab⟩, -⟩, -⟩, h⟩ := h
  split at h
  · simp at h
  · rw [List.any_eq_true] at h
    obtain ⟨ρa, hρa, h⟩ := h
    rw [List.any_eq_true] at h
    obtain ⟨ρb, hρb, h⟩ := h
    simp only [pairOK, Bool.false_eq_true, if_false, Bool.and_eq_true, Bool.or_eq_true,
      bne_iff_ne, ne_eq] at h
    obtain ⟨⟨hf, ga⟩, gb⟩ := h
    cases hA : repPr ka ra
    · have hB : repPr kb rb = true := by cases h' : repPr kb rb <;> simp_all
      rcases sd_roles sa hA aa ρa hρa with ⟨N, rfl, hN⟩ | rfl | rfl <;>
      rcases pr_roles hB ρb hρb with rfl | ⟨m, rfl⟩ <;> simp_all [btFull] <;> omega
    · have hB : repPr kb rb = false := by cases h' : repPr kb rb <;> simp_all
      rcases sd_roles sb hB ab ρb hρb with ⟨N, rfl, hN⟩ | rfl | rfl <;>
      rcases pr_roles hA ρa hρa with rfl | ⟨m, rfl⟩ <;> simp_all [btFull] <;> omega

/-! ## Tree structure of `toSkel` -/

mutual
theorem flatT_lt (t : RT) (b : Nat) : ∀ e ∈ (flatT t b).2, e.a < e.b := by
  match t with
  | .node k y r ch =>
    intro e he
    simp only [flatT] at he
    exact flatF_lt b ch (b + 1) (by omega) e he
theorem flatF_lt (pa : Nat) (cs : List CE) (s : Nat) (hs : pa < s) :
    ∀ e ∈ (flatF pa cs s).2, e.a < e.b := by
  match cs with
  | [] => intro e he; simp [flatF] at he
  | (ra, rb, h, t) :: cs =>
    intro e he
    rw [flatF_cons] at he
    rcases List.mem_cons.mp he with rfl | he
    · exact hs
    rcases List.mem_append.mp he with he | he
    · exact flatT_lt t s e he
    · exact flatF_lt pa cs _ (by have := flatT_pos t s; omega) e he
end

mutual
theorem flatT_nd (t : RT) (b : Nat) : ((flatT t b).2.map (·.b)).Nodup := by
  match t with
  | .node k y r ch => simp only [flatT]; exact flatF_nd b ch (b + 1)
theorem flatF_nd (pa : Nat) (cs : List CE) (s : Nat) : ((flatF pa cs s).2.map (·.b)).Nodup := by
  match cs with
  | [] => simp [flatF]
  | (ra, rb, h, t) :: cs =>
    rw [flatF_cons]
    simp only [List.map_cons, List.map_append]
    have WQ := flatT_win t s
    have WP := flatF_win pa cs (s + (flatT t s).1.length)
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, flatT_nd t s, flatF_nd pa cs _, ?_⟩
    · simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and]
      constructor
      · intro e he h'; have := WQ e he; unfold InWin at this; omega
      · intro e he h'; have := WP e he; have := flatT_pos t s; omega
    · intro x hx y hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hy
      have := WQ e he; have := WP e' he'; unfold InWin at *; omega
end

/-- Edges of `toSkel` positive in `effAdj`. -/
theorem effAdj_pos {s : Skeleton} {e : Edge} (he : e ∈ s.edges) : 0 < effAdj s e.a e.b := by
  unfold effAdj
  have hw : 0 < skEffW s e := by unfold skEffW; split <;> (try split) <;> omega
  have : ∀ {l : List Edge}, e ∈ l → 0 < lsum (l.map fun e' =>
      if (e'.a = e.a ∧ e'.b = e.b) ∨ (e'.a = e.b ∧ e'.b = e.a) then skEffW s e' else 0) := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons x l ih =>
      simp only [List.map_cons, lsum]
      rcases List.mem_cons.mp hl with rfl | hl
      · rw [if_pos (.inl ⟨rfl, rfl⟩)]; omega
      · have := ih hl; omega
  exact this he

theorem effAdj_symm (s : Skeleton) (i j : Nat) : effAdj s i j = effAdj s j i := by
  unfold effAdj
  congr 1
  apply List.map_congr_left
  intro e _
  by_cases h : (e.a = i ∧ e.b = j) ∨ (e.a = j ∧ e.b = i)
  · rw [if_pos h, if_pos (h.symm)]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

theorem lsum_pos_mem {α : Type} {l : List α} {g : α → Nat} (h : 0 < lsum (l.map g)) :
    ∃ x ∈ l, 0 < g x := by
  induction l with
  | nil => simp [lsum] at h
  | cons x l ih =>
    simp only [List.map_cons, lsum] at h
    by_cases hx : 0 < g x
    · exact ⟨x, by simp, hx⟩
    · obtain ⟨y, hy, h⟩ := ih (by omega); exact ⟨y, by simp [hy], h⟩

theorem effAdj_edge {s : Skeleton} {i j : Nat} (h : 0 < effAdj s i j) :
    ∃ e ∈ s.edges, (e.a = i ∧ e.b = j) ∨ (e.a = j ∧ e.b = i) := by
  unfold effAdj at h
  obtain ⟨e, he, h⟩ := lsum_pos_mem h
  refine ⟨e, he, ?_⟩
  refine Classical.byContradiction fun hn => ?_
  rw [if_neg hn] at h; omega

-- Every position of a block is reachable from its root.
mutual
theorem flatT_reach (A : Nat → Nat → Nat) (t : RT) (b : Nat)
    (hA : ∀ e ∈ (flatT t b).2, 0 < A e.a e.b) :
    ∀ p, b ≤ p → p < b + (flatT t b).1.length → Quiver.Reach A b p := by
  match t with
  | .node k y r ch =>
    intro p h1 h2
    simp only [flatT, List.length_cons] at hA h2
    by_cases e : p = b
    · subst e; exact .refl _
    · exact flatF_reach A b ch (b + 1) hA p (by omega) (by omega)
theorem flatF_reach (A : Nat → Nat → Nat) (pa : Nat) (cs : List CE) (s : Nat)
    (hA : ∀ e ∈ (flatF pa cs s).2, 0 < A e.a e.b) :
    ∀ p, s ≤ p → p < s + (flatF pa cs s).1.length → Quiver.Reach A pa p := by
  match cs with
  | [] => intro p h1 h2; simp [flatF] at h2; omega
  | (ra, rb, h, t) :: cs =>
    intro p h1 h2
    rw [flatF_cons] at hA h2
    simp only [List.length_append] at h2
    by_cases hq : p < s + (flatT t s).1.length
    · have h0 : 0 < A pa s := hA _ (List.mem_cons_self ..)
      exact Quiver.Large.reach_trans (.step (.refl pa) h0)
        (flatT_reach A t s (fun e he => hA e (by simp [he])) p h1 hq)
    · exact flatF_reach A pa cs (s + (flatT t s).1.length) (fun e he => hA e (by simp [he])) p
        (by omega) (by omega)
end

/-! ## Edges of `Br` trees are `edgeOK` rows -/

theorem forest_edges {f : Nat} {K : Nat → Kind}
    (IH : ∀ st t b, Br f st t → KOn K (flatT t b).1 b →
      ∀ e ∈ (flatT t b).2, edgeOK (K e.a) (K e.b) e.ra e.rb e.half = true)
    (st : St) (y : Nat) (k : Kind) (pa : Nat) (hpa : K pa = k) :
    ∀ (ch : List CE) (s : Nat),
      (∀ c ∈ ch, edgeOK k c.2.2.2.k c.1 c.2.1 c.2.2.1 = true ∧
        Br f (cst st y k c.2.2.2.k c.1 c.2.1 c.2.2.1) c.2.2.2) →
      KOn K (flatF pa ch s).1 s →
      ∀ e ∈ (flatF pa ch s).2, edgeOK (K e.a) (K e.b) e.ra e.rb e.half = true
  | [], _, _, _ => by intro e he; simp [flatF] at he
  | (ra, rb, h, t) :: cs, s, hbr, hK => by
    rw [flatF_cons] at hK ⊢
    have hK1 := hK.app_left
    have hK2 := hK.app_right
    have hn := flatT_pos t s
    have Ks : K s = t.k := by have := hK1 0 hn; rw [Nat.add_zero] at this; rw [this, flatT_head]
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · have := (hbr _ (List.mem_cons_self ..)).1
      simp only at this ⊢; rw [hpa, Ks]; exact this
    rcases List.mem_append.mp he with he | he
    · exact IH _ t s (hbr _ (List.mem_cons_self ..)).2 hK1 e he
    · exact forest_edges IH st y k pa hpa cs _ (fun c hc => hbr c (List.mem_cons_of_mem _ hc))
        hK2 e he

theorem br_edges : ∀ (f : Nat) (st : St) (t : RT) (b : Nat) {K : Nat → Kind}, Br f st t →
    KOn K (flatT t b).1 b → ∀ e ∈ (flatT t b).2, edgeOK (K e.a) (K e.b) e.ra e.rb e.half = true
  | 0, _, _, _, _, h, _ => h.elim
  | f + 1, st, .node k y res ch, b, K, hb, hK => by
    obtain ⟨-, -, -, -, -, -, -, hch⟩ := hb
    rw [flatT_cons] at hK ⊢
    have Kb : K b = k := by have := hK 0 (by simp); simpa using this
    have hK' : KOn K (flatF b ch (b + 1)).1 (b + 1) := by
      intro q hq
      have := hK (q + 1) (by simp; omega)
      rw [show b + (q + 1) = b + 1 + q by omega] at this
      simpa using this
    exact forest_edges (fun st t b hb hK => br_edges f st t b hb hK) st y k b Kb ch (b + 1) hch hK'

theorem kOn_toSkel (t : RT) : KOn (kindAt (toSkel t)) (flatT t 0).1 0 := by
  intro q _; simp [kindAt, toSkel, dfltNode]

theorem br_skEffW {f : Nat} {st : St} {t : RT} (hb : Br f st t) :
    ∀ e ∈ (toSkel t).edges, skEffW (toSkel t) e = 1 := by
  intro e he
  have := br_edges f st t 0 hb (kOn_toSkel t) e he
  unfold skEffW
  cases hh : e.half
  · simp only [Bool.false_eq_true, if_false]
    rw [hh] at this
    rw [full_simple this]; rfl
  · rfl

/-! ## Same shape -/

theorem sameSh_flat : ∀ (f : Nat) (t t' : RT) (b : Nat), SameSh f t t' →
    (flatT t b).2 = (flatT t' b).2 ∧ (flatT t b).1.map Node.k = (flatT t' b).1.map Node.k
  | 0, _, _, _, h => h.elim
  | f + 1, .node k y r ch, .node k' y' r' ch', b, h => by
    obtain ⟨rfl, rfl, hr⟩ := h
    have F : ∀ (ch ch' : List CE) (s : Nat), Rel2 (ShR f) ch ch' →
        (flatF b ch s).2 = (flatF b ch' s).2 ∧
          (flatF b ch s).1.map Node.k = (flatF b ch' s).1.map Node.k := by
      intro ch
      induction ch with
      | nil => intro ch' s h; cases ch' with
        | nil => exact ⟨rfl, rfl⟩
        | cons _ _ => exact h.elim
      | cons c cs ih =>
        intro ch' s h
        cases ch' with
        | nil => exact h.elim
        | cons d ds =>
          obtain ⟨⟨e1, e2, e3, hs⟩, hr⟩ := h
          obtain ⟨ra, rb, hh, t⟩ := c
          obtain ⟨ra', rb', hh', t'⟩ := d
          simp only at e1 e2 e3 hs
          subst e1 e2 e3
          obtain ⟨q1, q2⟩ := sameSh_flat f t t' s hs
          have hl : (flatT t s).1.length = (flatT t' s).1.length := by
            rw [← List.length_map (f := Node.k), q2, List.length_map]
          rw [flatF_cons, flatF_cons, ← hl]
          obtain ⟨p1, p2⟩ := ih ds (s + (flatT t s).1.length) hr
          simp only [List.map_append, q1, q2, p1, p2]
          exact ⟨trivial, trivial⟩
    obtain ⟨p1, p2⟩ := F ch ch' (b + 1) hr
    simp only [flatT, List.map_cons, p1, p2]
    exact ⟨trivial, trivial⟩

/-! ## The balanced labelling on `toSkel` -/

/-- The neighbour-label term of an edge at `p`. -/
def nterm (N : Nat → Nat) (p : Nat) (e : Edge) : Nat :=
  (if e.a = p then N e.b else 0) + (if e.b = p then N e.a else 0)

/-- Labels along a block. -/
def NOn (N : Nat → Nat) (ns : List Node) (b : Nat) : Prop :=
  ∀ q < ns.length, N (b + q) = (ns.getD q dfltNode).label

theorem NOn.app_left {N : Nat → Nat} {A B : List Node} {b : Nat} (h : NOn N (A ++ B) b) :
    NOn N A b := by
  intro q hq
  have := h q (by simp; omega)
  rwa [getD_append', if_pos hq] at this

theorem NOn.app_right {N : Nat → Nat} {A B : List Node} {b : Nat} (h : NOn N (A ++ B) b) :
    NOn N B (b + A.length) := by
  intro q hq
  have := h (A.length + q) (by simp; omega)
  rw [getD_append', if_neg (by omega), show A.length + q - A.length = q by omega] at this
  rw [← this]; congr 1; omega

theorem flatT_head_y (t : RT) (b : Nat) : ((flatT t b).1.getD 0 dfltNode).label = t.y := by
  match t with
  | .node k y r ch => simp [flatT_cons, RT.y]

theorem nterm_zero {N : Nat → Nat} {p : Nat} {e : Edge} (ha : e.a ≠ p) (hb : e.b ≠ p) :
    nterm N p e = 0 := by
  unfold nterm; rw [if_neg ha, if_neg hb]

theorem forest_bal {f : Nat} {N : Nat → Nat}
    (IH : ∀ yp t b, BalT f yp t → NOn N (flatT t b).1 b → ∀ p, b ≤ p →
      p < b + (flatT t b).1.length →
      0 < N p ∧ ((flatT t b).2.map (nterm N p)).sum + (if p = b then yp else 0) ≤ 2 * N p)
    (y pa : Nat) (hpa : N pa = y) :
    ∀ (ch : List CE) (s : Nat), pa < s → (∀ c ∈ ch, BalT f y c.2.2.2) →
      NOn N (flatF pa ch s).1 s →
      (((flatF pa ch s).2.map (nterm N pa)).sum = lsum (ch.map fun c => c.2.2.2.y)) ∧
      ∀ p, s ≤ p → p < s + (flatF pa ch s).1.length →
        0 < N p ∧ ((flatF pa ch s).2.map (nterm N p)).sum ≤ 2 * N p
  | [], s, _, _, _ => by
    refine ⟨rfl, fun p h1 h2 => ?_⟩
    simp [flatF] at h2; omega
  | (ra, rb, h, t) :: cs, s, hs, hbr, hN => by
    rw [flatF_cons] at hN ⊢
    have hN1 := hN.app_left
    have hN2 := hN.app_right
    have hn := flatT_pos t s
    have hbt := hbr _ (List.mem_cons_self ..)
    obtain ⟨r1, r2⟩ := forest_bal IH y pa hpa cs _ (by omega)
      (fun c hc => hbr c (List.mem_cons_of_mem _ hc)) hN2
    have Ns : N s = t.y := by
      have := hN1 0 hn; rw [Nat.add_zero] at this; rw [this, flatT_head_y]
    have WQ := flatT_win t s
    have WP := flatF_win pa cs (s + (flatT t s).1.length)
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
    refine ⟨?_, fun p h1 h2 => ?_⟩
    · rw [sum_zero (E := (flatT t s).2) (fun e he => by
          have := WQ e he; unfold InWin at this; exact nterm_zero (by omega) (by omega)), r1]
      simp only [nterm, if_pos, if_neg (show s ≠ pa by omega), Ns, lsum]
      simp
    · simp only [List.length_append] at h2
      by_cases hq : p < s + (flatT t s).1.length
      · have e1 := IH _ t s hbt hN1 p h1 hq
        rw [sum_zero (E := (flatF pa cs (s + (flatT t s).1.length)).2) (fun e he => by
            have := WP e he
            exact nterm_zero (by rcases this.1 with h | h <;> omega) (by omega))]
        have e0 : nterm N p ⟨pa, s, ra, rb, h⟩ = (if p = s then y else 0) := by
          unfold nterm
          simp only [if_neg (show pa ≠ p by omega)]
          by_cases e : p = s
          · subst e; simp [hpa]
          · rw [if_neg (Ne.symm e), if_neg e]
        rw [e0]; refine ⟨e1.1, ?_⟩; omega
      · have e2 := r2 p (by omega) (by omega)
        rw [sum_zero (E := (flatT t s).2) (fun e he => by
            have := WQ e he; unfold InWin at this; exact nterm_zero (by omega) (by omega)),
          nterm_zero (by simp; omega) (by simp; omega)]
        exact ⟨e2.1, by omega⟩

theorem bal_flat : ∀ (f yp : Nat) (t : RT) (b : Nat) {N : Nat → Nat}, BalT f yp t →
    NOn N (flatT t b).1 b → ∀ p, b ≤ p → p < b + (flatT t b).1.length →
      0 < N p ∧ ((flatT t b).2.map (nterm N p)).sum + (if p = b then yp else 0) ≤ 2 * N p
  | 0, _, _, _, _, h, _, _, _, _ => h.elim
  | f + 1, yp, .node k y res ch, b, N, hb, hN, p, h1, h2 => by
    obtain ⟨hy, hsum, hch⟩ := hb
    rw [flatT_cons] at hN h2 ⊢
    have Nb : N b = y := by have := hN 0 (by simp); simpa using this
    have hN' : NOn N (flatF b ch (b + 1)).1 (b + 1) := by
      intro q hq
      have := hN (q + 1) (by simp; omega)
      rw [show b + (q + 1) = b + 1 + q by omega] at this
      simpa using this
    obtain ⟨r1, r2⟩ := forest_bal (fun yp t b hb hN p => bal_flat f yp t b hb hN p) y b Nb
      ch (b + 1) (by omega) hch hN'
    simp only [List.length_cons] at h2
    by_cases e : p = b
    · subst e
      rw [r1, if_pos rfl, Nb]; exact ⟨hy, by rw [Nat.add_comm]; exact hsum⟩
    · rw [if_neg e]
      have := r2 p (by omega) (by omega)
      exact ⟨this.1, by simpa using this.2⟩

theorem lsum_sum' : ∀ l : List Nat, lsum l = l.sum
  | [] => rfl
  | x :: l => by simp [lsum, lsum_sum' l]

/-- `∑_j A_{pj} N_j` as a sum over edges (simple edges, no loops, endpoints in range). -/
theorem fsum_effAdj {s : Skeleton} (N : Nat → Nat)
    (hs : ∀ e ∈ s.edges, skEffW s e = 1 ∧ e.a ≠ e.b ∧ e.a < s.nodes.length ∧ e.b < s.nodes.length)
    (p : Nat) :
    Quiver.fsum s.nodes.length (fun j => effAdj s p j * N j) = (s.edges.map (nterm N p)).sum := by
  unfold effAdj
  have e1 : ∀ j, lsum (s.edges.map fun e =>
        if (e.a = p ∧ e.b = j) ∨ (e.a = j ∧ e.b = p) then skEffW s e else 0) * N j =
      lsum (s.edges.map fun e =>
        (if e.b = j then (if e.a = p then N j else 0) else 0) +
        (if e.a = j then (if e.b = p then N j else 0) else 0)) := by
    intro j
    rw [Quiver.lsum_map_mul_right]
    apply lsum_congr_mem
    intro e he
    obtain ⟨w, hab, -, -⟩ := hs e he
    rw [w]
    by_cases c1 : e.a = p ∧ e.b = j
    · rw [if_pos (.inl c1), if_pos c1.2, if_pos c1.1, if_neg (by omega)]; omega
    · by_cases c2 : e.a = j ∧ e.b = p
      · rw [if_pos (.inr c2), if_pos c2.1, if_pos c2.2]
        rw [if_neg (show ¬ e.b = j by omega)]; omega
      · rw [if_neg (by omega), Nat.zero_mul]
        by_cases d1 : e.b = j
        · rw [if_pos d1, if_neg (by omega)]
          by_cases d2 : e.a = j
          · rw [if_pos d2, if_neg (by omega)]
          · rw [if_neg d2]
        · rw [if_neg d1]
          by_cases d2 : e.a = j
          · rw [if_pos d2, if_neg (by omega)]
          · rw [if_neg d2]
  rw [Quiver.fsum_congr _ (fun j _ => e1 j), Quiver.fsum_lsum, ← lsum_sum']
  apply lsum_congr_mem
  intro e he
  obtain ⟨-, -, ha, hb⟩ := hs e he
  rw [Quiver.fsum_add, Quiver.fsum_ite_eq _ _ _ hb, Quiver.fsum_ite_eq _ _ _ ha]
  unfold nterm; omega

/-! ## No cycle pattern on a tree -/

theorem inj_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => by simp at hx
  | z :: l, h, x, y, hx, hy, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with h1 | h1 <;> rcases List.mem_cons.mp hy with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd (e ▸ List.mem_map_of_mem h2) h.1
    · subst h2; exact absurd (e.symm ▸ List.mem_map_of_mem h1) h.1
    · exact inj_of_nodup_map h.2 h1 h2 e

theorem lsum_le_one {E : List Edge} (hnd : (E.map (·.b)).Nodup) {g : Edge → Nat} {c : Nat}
    (hg : ∀ e ∈ E, g e ≤ 1) (hc : ∀ e ∈ E, 0 < g e → e.b = c) : lsum (E.map g) ≤ 1 := by
  induction E with
  | nil => simp [lsum]
  | cons e E ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, lsum]
    have ih' := ih hnd.2 (fun x hx => hg x (by simp [hx])) (fun x hx => hc x (by simp [hx]))
    by_cases h0 : g e = 0
    · omega
    · have hb := hc e (by simp) (by omega)
      have : lsum (E.map g) = 0 := by
        rw [lsum_sum']
        apply sum_zero
        intro x hx
        refine Classical.byContradiction fun hn => ?_
        have := hc x (by simp [hx]) (by omega)
        exact hnd.1 (List.mem_map.mpr ⟨x, hx, by rw [this, hb]⟩)
      have := hg e (by simp); omega

section TreeFacts
variable {t : RT}

theorem toSkel_lt {e : Edge} (he : e ∈ (toSkel t).edges) :
    e.a < e.b ∧ e.b < (toSkel t).nodes.length := by
  have h1 := flatT_lt t 0 e he
  have h2 := flatT_win t 0 e he
  unfold InWin at h2
  simp only [toSkel]; omega

theorem effAdj_le_one (hw : ∀ e ∈ (toSkel t).edges, skEffW (toSkel t) e = 1) (i j : Nat) :
    effAdj (toSkel t) i j ≤ 1 := by
  unfold effAdj
  refine lsum_le_one (c := if i ≤ j then j else i) (flatT_nd t 0) ?_ ?_
  · intro e he; split <;> simp [hw e he]
  · intro e he hp
    have := toSkel_lt he
    by_cases h : (e.a = i ∧ e.b = j) ∨ (e.a = j ∧ e.b = i)
    · split <;> omega
    · rw [if_neg h] at hp; omega

theorem cycle_edge_mem {m i : Nat} (hi : i < m) :
    (i, if i + 1 < m then i + 1 else 0) ∈ (Quiver.cycle m).edges := by
  unfold Quiver.cycle
  simp only [List.mem_map, List.mem_range]
  refine ⟨i, hi, ?_⟩
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
  · rw [show i + 1 = m by omega, Nat.mod_self]

theorem adj_ge_of_mem {P : Quiver.Pattern} {a b : Nat} (h : (a, b) ∈ P.edges ∨ (b, a) ∈ P.edges) :
    1 ≤ P.adj a b := by
  unfold Quiver.Pattern.adj
  rcases h with h | h
  · have := lsum_le_of_mem (List.mem_map_of_mem (f := fun e : Nat × Nat =>
      (if e.1 = a ∧ e.2 = b then 1 else 0) + (if e.2 = a ∧ e.1 = b then 1 else 0)) h)
    simp at this; omega
  · have := lsum_le_of_mem (List.mem_map_of_mem (f := fun e : Nat × Nat =>
      (if e.1 = a ∧ e.2 = b then 1 else 0) + (if e.2 = a ∧ e.1 = b then 1 else 0)) h)
    simp at this; omega

theorem no_cycle (hw : ∀ e ∈ (toSkel t).edges, skEffW (toSkel t) e = 1) {m : Nat} (hm : 0 < m)
    {vs : List Nat} (hiso : Quiver.IsoTo (toSkel t).nodes.length (effAdj (toSkel t))
      (Quiver.cycle m) vs) : False := by
  obtain ⟨hlen, hnd, hlt, hcov, hadj⟩ := hiso
  have hm' : (Quiver.cycle m).m = m := rfl
  rw [hm'] at hlen hadj
  have le1 := effAdj_le_one hw
  by_cases m1 : m = 1
  · subst m1
    have := hadj 0 0 (by omega) (by omega)
    have h2 : (Quiver.cycle 1).adj 0 0 = 2 := by decide
    have := le1 (vs.getD 0 0) (vs.getD 0 0); omega
  by_cases m2 : m = 2
  · subst m2
    have := hadj 0 1 (by omega) (by omega)
    have h2 : (Quiver.cycle 2).adj 0 1 = 2 := by decide
    have := le1 (vs.getD 0 0) (vs.getD 1 0); omega
  -- `m ≥ 3`: the last node is a leaf
  have hpos : 0 < (toSkel t).nodes.length := by have := flatT_pos t 0; simp [toSkel] <;> omega
  obtain ⟨a, ha, hL⟩ := Quiver.Large.exists_index (hcov _ (show (toSkel t).nodes.length - 1 < _ by omega))
  rw [hlen] at ha
  let nx := if a + 1 < m then a + 1 else 0
  let pv := if a = 0 then m - 1 else a - 1
  have hnx : nx < m := by simp only [nx]; split <;> omega
  have hpv : pv < m := by simp only [pv]; split <;> omega
  have e1 : 1 ≤ (Quiver.cycle m).adj a nx := adj_ge_of_mem (.inl (cycle_edge_mem ha))
  have e2 : 1 ≤ (Quiver.cycle m).adj a pv := by
    apply adj_ge_of_mem; right
    have := cycle_edge_mem (m := m) hpv
    have hq : (if pv + 1 < m then pv + 1 else 0) = a := by
      simp only [pv]; split <;> split <;> omega
    rwa [hq] at this
  rw [← hadj a nx ha hnx, hL] at e1
  rw [← hadj a pv ha hpv, hL] at e2
  have leaf : ∀ j, 1 ≤ effAdj (toSkel t) ((toSkel t).nodes.length - 1) j →
      ∃ e ∈ (toSkel t).edges, e.b = (toSkel t).nodes.length - 1 ∧ e.a = j := by
    intro j hj
    obtain ⟨e, he, h⟩ := effAdj_edge (s := toSkel t) (i := (toSkel t).nodes.length - 1) (j := j)
      (by omega)
    have := toSkel_lt he
    exact ⟨e, he, by omega, by omega⟩
  obtain ⟨f1, hf1, b1, a1⟩ := leaf _ e1
  obtain ⟨f2, hf2, b2, a2⟩ := leaf _ e2
  have := inj_of_nodup_map (flatT_nd t 0) hf1 hf2 (show f1.b = f2.b by rw [b1, b2])
  subst this
  rw [a1] at a2
  have := (List.getD_inj (by omega) (by omega) hnd).mp a2
  simp only [nx, pv] at this
  split at this <;> split at this <;> omega

end TreeFacts

/-! ## Assembly -/

/-- **The ADE test on a `Br` tree realised by a content gives `InADE`.** -/
theorem adeT_inADE {f g : Nat} {st : St} {t : RT} (hb : Br f st t) (hpc : st.pc = 0)
    (ha : adeT g t = true) {fs : List Factor} {c : List SHyper}
    (hR : Realizes (toSkel t) fs c) : InADE fs c := by
  obtain ⟨hsh, hbal⟩ := adeT_balanced ha
  obtain ⟨hE, hK⟩ := sameSh_flat g t (labT g t).1 0 hsh
  have hlen : (flatT (labT g t).1 0).1.length = (toSkel t).nodes.length := by
    rw [← List.length_map (f := Node.k), ← hK, List.length_map]; rfl
  let N : Nat → Nat := fun p => ((flatT (labT g t).1 0).1.getD p dfltNode).label
  have hNOn : NOn N (flatT (labT g t).1 0).1 0 := by intro q _; simp [N]
  have hw := br_skEffW hb
  have hs : ∀ e ∈ (toSkel t).edges, skEffW (toSkel t) e = 1 ∧ e.a ≠ e.b ∧
      e.a < (toSkel t).nodes.length ∧ e.b < (toSkel t).nodes.length := by
    intro e he
    have := toSkel_lt he
    exact ⟨hw e he, by omega, by omega, this.2⟩
  have hsymm := effAdj_symm (toSkel t)
  have hsupp : Quiver.Supported (toSkel t).nodes.length (effAdj (toSkel t)) := by
    intro i j h
    obtain ⟨e, he, h⟩ := effAdj_edge h
    have := toSkel_lt he
    omega
  have hreach : ∀ p < (toSkel t).nodes.length, Quiver.Reach (effAdj (toSkel t)) 0 p := by
    intro p hp
    exact flatT_reach (effAdj (toSkel t)) t 0 (fun e he => effAdj_pos he) p (Nat.zero_le p)
      (by simpa [toSkel] using hp)
  have hconn : Quiver.Connected (toSkel t).nodes.length (effAdj (toSkel t)) := fun i j hi hj =>
    Quiver.Large.reach_trans (Quiver.Large.reach_symm hsymm (hreach i hi)) (hreach j hj)
  have hloop : ∀ i < (toSkel t).nodes.length, effAdj (toSkel t) i i % 2 = 0 := by
    intro i _
    have : effAdj (toSkel t) i i = 0 := by
      refine Classical.byContradiction fun hn => ?_
      obtain ⟨e, he, h⟩ := effAdj_edge (show 0 < effAdj (toSkel t) i i by omega)
      have := toSkel_lt he
      omega
    rw [this]
  have hNb : ∀ p < (toSkel t).nodes.length, 0 < N p ∧
      Quiver.fsum (toSkel t).nodes.length (fun j => effAdj (toSkel t) p j * N j) ≤ 2 * N p := by
    intro p hp
    have := bal_flat g 0 (labT g t).1 0 hbal hNOn p (Nat.zero_le p) (by rw [hlen]; simpa using hp)
    refine ⟨this.1, ?_⟩
    rw [fsum_effAdj N hs p]
    have e : (toSkel t).edges = (flatT (labT g t).1 0).2 := hE
    rw [e]
    have := this.2; split at this <;> omega
  have hn : 0 < (toSkel t).nodes.length := by have := flatT_pos t 0; simp [toSkel] <;> omega
  rcases Quiver.classification_balanced _ _ N hn hsymm hsupp hconn hloop
      (fun i hi => (hNb i hi).1) (fun i hi => (hNb i hi).2) with
    ⟨P, vs, hF, hiso⟩ | ⟨P, vs, hA, hiso, -⟩
  · exact ⟨toSkel t, br_budgetOK hb hpc, ⟨P, .inl hF, vs, hiso⟩, hR⟩
  · rcases hA with ⟨m, hm, rfl⟩ | hT
    · exact (no_cycle hw hm hiso).elim
    · exact ⟨toSkel t, br_budgetOK hb hpc, ⟨P, .inr hT, vs, hiso⟩, hR⟩

end Search
end Catalogue
end N2
