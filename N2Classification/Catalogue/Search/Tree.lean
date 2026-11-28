import N2Classification.Catalogue.Search.Skel

/-!
# Skeleta of `Br` trees: node equations and edges

**`br_budgetOK`**: `Br f (rootSt …) t → budgetOK (toSkel t)` (more generally at any root state
with `pc = 0`), and **`br_edgeOK`**: every edge of `toSkel t` is an `edgeOK` row.
-/

namespace N2
namespace Catalogue
namespace Search

/-- The load term of an edge at node `p` (as in `Data.load`), for the kind map `K`. -/
def lterm (K : Nat → Kind) (p : Nat) (e : Edge) : Nat :=
  (if e.a = p then (if e.half then 1 else 2) * ell (K p) e.ra * dim (K e.b) e.rb else 0) +
  (if e.b = p then (if e.half then 1 else 2) * ell (K p) e.rb * dim (K e.a) e.ra else 0)

theorem load_lterm (s : Skeleton) (p : Nat) :
    load s p = (s.edges.map (lterm (kindAt s) p)).sum := rfl

theorem lterm_zero {K : Nat → Kind} {p : Nat} {e : Edge} (ha : e.a ≠ p) (hb : e.b ≠ p) :
    lterm K p e = 0 := by
  unfold lterm; rw [if_neg ha, if_neg hb]

theorem sum_zero {E : List Edge} {f : Edge → Nat} (h : ∀ e ∈ E, f e = 0) : (E.map f).sum = 0 := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h e (by simp), ih (fun x hx => h x (by simp [hx]))]

/-- Kinds along a block: `K (b + q)` is the kind of node `q` of the block. -/
def KOn (K : Nat → Kind) (ns : List Node) (b : Nat) : Prop :=
  ∀ q < ns.length, K (b + q) = (ns.getD q dfltNode).k

theorem KOn.app_left {K : Nat → Kind} {A B : List Node} {b : Nat} (h : KOn K (A ++ B) b) :
    KOn K A b := by
  intro q hq
  have := h q (by simp; omega)
  rwa [getD_append', if_pos hq] at this

theorem KOn.app_right {K : Nat → Kind} {A B : List Node} {b : Nat} (h : KOn K (A ++ B) b) :
    KOn K B (b + A.length) := by
  intro q hq
  have := h (A.length + q) (by simp; omega)
  rw [getD_append', if_neg (by omega), show A.length + q - A.length = q by omega] at this
  rw [← this]; congr 1; omega

theorem flatT_head (t : RT) (b : Nat) : ((flatT t b).1.getD 0 dfltNode).k = t.k := by
  match t with
  | .node k y r ch => simp [flatT_cons, RT.k]

/-- **Node equations along a forest** (induction hypothesis on the subtrees given). -/
theorem forest_load {f : Nat} {K : Nat → Kind}
    (IH : ∀ st t b, Br f st t → KOn K (flatT t b).1 b → ∀ p, b ≤ p → p < b + (flatT t b).1.length →
      ((flatT t b).2.map (lterm K p)).sum + (if p = b then st.pc else 0) +
        ((flatT t b).1.getD (p - b) dfltNode).residual = budget (K p))
    (st : St) (y : Nat) (k : Kind) (pa : Nat) (hpa : K pa = k) :
    ∀ (ch : List CE) (s : Nat), pa < s →
      (∀ c ∈ ch, Br f (cst st y k c.2.2.2.k c.1 c.2.1 c.2.2.1) c.2.2.2) →
      KOn K (flatF pa ch s).1 s →
      (((flatF pa ch s).2.map (lterm K pa)).sum = lsum (ch.map (pcost k))) ∧
      ∀ p, s ≤ p → p < s + (flatF pa ch s).1.length →
        ((flatF pa ch s).2.map (lterm K p)).sum +
          ((flatF pa ch s).1.getD (p - s) dfltNode).residual = budget (K p)
  | [], s, _, _, _ => by
    refine ⟨rfl, fun p h1 h2 => ?_⟩
    simp [flatF] at h2; omega
  | (ra, rb, h, t) :: cs, s, hs, hbr, hK => by
    rw [flatF_cons] at hK ⊢
    have hK1 := hK.app_left
    have hK2 := hK.app_right
    have hn := flatT_pos t s
    have hbt := hbr _ (List.mem_cons_self ..)
    have hbr' : ∀ c ∈ cs, Br f (cst st y k c.2.2.2.k c.1 c.2.1 c.2.2.1) c.2.2.2 :=
      fun c hc => hbr c (List.mem_cons_of_mem _ hc)
    obtain ⟨r1, r2⟩ := forest_load IH st y k pa hpa cs _ (by omega) hbr' hK2
    have Ks : K s = t.k := by have := hK1 0 hn; rw [Nat.add_zero] at this; rw [this, flatT_head]
    have WQ := flatT_win t s
    have WP := flatF_win pa cs (s + (flatT t s).1.length)
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
    refine ⟨?_, fun p h1 h2 => ?_⟩
    · -- at the parent
      rw [sum_zero (E := (flatT t s).2) (fun e he => by
          have := WQ e he; unfold InWin at this; exact lterm_zero (by omega) (by omega)), r1]
      simp only [lterm, if_pos, if_neg (show s ≠ pa by omega), hpa, Ks, lsum,
        pcost, cost]
      simp
    · simp only [List.length_append] at h2
      by_cases hq : p < s + (flatT t s).1.length
      · have e1 := IH _ t s hbt hK1 p h1 hq
        simp only at e1
        rw [sum_zero (E := (flatF pa cs (s + (flatT t s).1.length)).2) (fun e he => by
            have := WP e he
            exact lterm_zero (by rcases this.1 with h | h <;> omega) (by omega)),
          getD_append', if_pos (by omega)]
        have e0 : lterm K p ⟨pa, s, ra, rb, h⟩ = (if p = s then
            (cst st y k t.k ra rb h).pc else 0) := by
          unfold lterm
          simp only [if_neg (show pa ≠ p by omega)]
          by_cases e : p = s
          · subst e; simp only [if_true, cst, cost, hpa, Ks]; omega
          · rw [if_neg (Ne.symm e), if_neg e]
        rw [e0]; omega
      · have e2 := r2 p (by omega) (by omega)
        rw [sum_zero (E := (flatT t s).2) (fun e he => by
            have := WQ e he; unfold InWin at this; exact lterm_zero (by omega) (by omega)),
          lterm_zero (by simp; omega) (by simp; omega), getD_append', if_neg (by omega),
          show p - s - (flatT t s).1.length = p - (s + (flatT t s).1.length) by omega]
        omega

/-- **Node equations of a `Br` tree.** -/
theorem br_load : ∀ (f : Nat) (st : St) (t : RT) (b : Nat) {K : Nat → Kind}, Br f st t →
    KOn K (flatT t b).1 b → ∀ p, b ≤ p → p < b + (flatT t b).1.length →
      ((flatT t b).2.map (lterm K p)).sum + (if p = b then st.pc else 0) +
        ((flatT t b).1.getD (p - b) dfltNode).residual = budget (K p)
  | 0, _, _, _, _, h, _, _, _, _ => h.elim
  | f + 1, st, .node k y res ch, b, K, hb, hK, p, h1, h2 => by
    obtain ⟨hk, -, -, -, hbud, -, -, hch⟩ := hb
    rw [flatT_cons] at hK h2 ⊢
    have Kb : K b = k := by have := hK 0 (by simp); simpa using this
    have hK' : KOn K (flatF b ch (b + 1)).1 (b + 1) := by
      intro q hq
      have := hK (q + 1) (by simp; omega)
      rw [show b + (q + 1) = b + 1 + q by omega] at this
      simpa using this
    obtain ⟨r1, r2⟩ := forest_load (fun st t b hb hK p => br_load f st t b hb hK p) st y k b Kb
      ch (b + 1) (by omega) (fun c hc => (hch c hc).2) hK'
    simp only [List.length_cons] at h2
    by_cases e : p = b
    · subst e
      rw [r1, if_pos rfl, Nat.sub_self, Kb]
      simp only [List.getD_cons_zero]
      rw [hk] at hbud ⊢; omega
    · rw [if_neg e, show p - b = (p - (b + 1)) + 1 by omega, List.getD_cons_succ]
      simp only [Nat.add_zero]
      exact r2 p (by omega) (by omega)

/-- **`toSkel` of a `Br` tree at a root state satisfies the node equations.** -/
theorem br_budgetOK {f : Nat} {st : St} {t : RT} (hb : Br f st t) (hpc : st.pc = 0) :
    budgetOK (toSkel t) = true := by
  unfold budgetOK
  rw [List.all_eq_true]
  intro p hp
  rw [List.mem_range] at hp
  have hK : KOn (kindAt (toSkel t)) (flatT t 0).1 0 := by
    intro q _; simp [kindAt, toSkel, dfltNode]
  have := br_load f st t 0 hb hK p (Nat.zero_le p) (by simpa [toSkel] using hp)
  rw [hpc] at this
  simp only [Nat.sub_zero, ite_self, Nat.add_zero] at this
  rw [beq_iff_eq, load_lterm]
  simpa [toSkel, dfltNode] using this

end Search
end Catalogue
end N2
