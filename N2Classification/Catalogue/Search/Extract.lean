import N2Classification.Catalogue.Search.Skel
import N2Classification.Catalogue.Search.Branch

/-!
# Rooted trees extracted from tree-shaped skeleta

For a skeleton `s` (`Catalogue/Data.lean`) and a node `x` with parent `p`, `trk_ext s f x p` is
the rooted tree (`Search/Model.lean`: `RT`) below `x` away from `p`: the children of `x` are the
edges at `x` whose other end is not `p` (`trk_ch`), each oriented from `x`; the label of a node is
the clean label `labelOf` of all edges at it (`trk_lab`), the residual is copied.

* **`trk_br`**: on a subtree with strictly decreasing labels, budget-balanced, with admissible
  kinds, tree edges (`edgeOK`) and fillable residuals, `trk_ext` satisfies the census relation
  `Br` (any parent edge as state).
* **`trk_skMap`**: if `s` is a tree (`TrkTree`: a rank `rk`, strictly increasing towards the root
  `r`, every other node with exactly one edge going up), then `s` is isomorphic (`SkMap`) to the
  skeleton `toSkel` of `trk_ext s F r n` (`n` = number of nodes, a parent that is not a node).
* `FuelOK`, `simF_refl`, `simF_mono`: fuel bookkeeping for `SimF`.
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

/-! ## Edges seen from a node -/

def trk_oth (x : Nat) (e : Edge) : Nat := if e.a = x then e.b else e.a
def trk_hr (x : Nat) (e : Edge) : Rep := if e.a = x then e.ra else e.rb
def trk_tr (x : Nat) (e : Edge) : Rep := if e.a = x then e.rb else e.ra
def trk_inc (x : Nat) (e : Edge) : Bool := e.a == x || e.b == x

/-- The edges at `x`. -/
def trk_incE (s : Skeleton) (x : Nat) : List Edge := s.edges.filter (trk_inc x)

/-- The 2-gon usage at `x` (irrep here, kind there, irrep there). -/
def trk_use (s : Skeleton) (x : Nat) : List (Rep × Kind × Rep) :=
  (trk_incE s x).map fun e => (trk_hr x e, kindAt s (trk_oth x e), trk_tr x e)

/-- The clean label of `x` from its usage. -/
def trk_lab (s : Skeleton) (x : Nat) : Nat := labelOf (kindAt s x) (trk_use s x)

/-- The child edges of `x` away from `p`. -/
def trk_ch (s : Skeleton) (x p : Nat) : List Edge :=
  s.edges.filter fun e => trk_inc x e && trk_oth x e != p

/-- The cost at `x` of an edge at `x`. -/
def trk_cost (s : Skeleton) (x : Nat) (e : Edge) : Nat :=
  cost (kindAt s x) (trk_hr x e) (kindAt s (trk_oth x e)) (trk_tr x e) e.half

/-- The child entry of an edge. -/
def trk_res (s : Skeleton) (x : Nat) : Nat := (s.nodes.getD x dfltNode).residual

/-- **The rooted tree below `x`, away from `p`.** -/
def trk_ext (s : Skeleton) : Nat → Nat → Nat → RT
  | 0, _, _ => default
  | f + 1, x, p => .node (kindAt s x) (trk_lab s x) (trk_res s x)
      ((trk_ch s x p).map fun e => (trk_hr x e, trk_tr x e, e.half, trk_ext s f (trk_oth x e) x))

theorem trk_ext_succ (s : Skeleton) (f x p : Nat) :
    trk_ext s (f + 1) x p = .node (kindAt s x) (trk_lab s x) (trk_res s x)
      ((trk_ch s x p).map fun e => (trk_hr x e, trk_tr x e, e.half, trk_ext s f (trk_oth x e) x)) :=
  rfl

theorem trk_inc_iff {x : Nat} {e : Edge} : trk_inc x e = true ↔ e.a = x ∨ e.b = x := by
  simp [trk_inc]

theorem trk_oth_oth {x : Nat} {e : Edge} (hab : e.a ≠ e.b) (hi : trk_inc x e = true) :
    trk_oth (trk_oth x e) e = x := by
  unfold trk_oth
  by_cases h : e.a = x
  · rw [if_pos h, if_neg hab]; exact h
  · rw [if_neg h, if_pos rfl]
    rcases trk_inc_iff.mp hi with h' | h'
    · exact absurd h' h
    · exact h'

theorem trk_inc_oth (x : Nat) (e : Edge) : trk_inc (trk_oth x e) e = true := by
  unfold trk_oth
  by_cases h : e.a = x
  · rw [if_pos h]; exact trk_inc_iff.mpr (.inr rfl)
  · rw [if_neg h]; exact trk_inc_iff.mpr (.inl rfl)

theorem trk_ends {x : Nat} {e : Edge} (hi : trk_inc x e = true) :
    (x = e.a ∧ trk_oth x e = e.b) ∨ (x = e.b ∧ trk_oth x e = e.a ∧ e.a ≠ x) := by
  simp only [trk_oth]
  rcases trk_inc_iff.mp hi with h | h
  · exact .inl ⟨h.symm, by rw [if_pos h]⟩
  · by_cases h' : e.a = x
    · exact .inl ⟨h'.symm, by rw [if_pos h']⟩
    · exact .inr ⟨h.symm, by rw [if_neg h'], h'⟩

theorem trk_oth_ne {x : Nat} {e : Edge} (hab : e.a ≠ e.b) (hi : trk_inc x e = true) :
    trk_oth x e ≠ x := by
  rcases trk_ends hi with ⟨h1, h2⟩ | ⟨h1, h2, -⟩ <;> rw [h2] <;> omega

theorem trk_hr_oth {x : Nat} {e : Edge} (hab : e.a ≠ e.b) (hi : trk_inc x e = true) :
    trk_hr (trk_oth x e) e = trk_tr x e ∧ trk_tr (trk_oth x e) e = trk_hr x e := by
  rcases trk_ends hi with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · subst h1; rw [h2]; simp [trk_hr, trk_tr, hab]
  · subst h1; rw [h2]; simp [trk_hr, trk_tr, h3]

theorem trk_lsum_sum : ∀ l : List Nat, lsum l = l.sum
  | [] => rfl
  | x :: l => by rw [Quiver.lsum_cons, trk_lsum_sum l, List.sum_cons]

theorem trk_load_aux (s : Skeleton) (x : Nat) : ∀ l : List Edge, (∀ e ∈ l, e.a ≠ e.b) →
    (l.map fun e => let m := if e.half then 1 else 2
      (if e.a = x then m * ell (kindAt s x) e.ra * dim (kindAt s e.b) e.rb else 0) +
      (if e.b = x then m * ell (kindAt s x) e.rb * dim (kindAt s e.a) e.ra else 0)).sum =
    lsum ((l.filter (trk_inc x)).map (trk_cost s x))
  | [], _ => rfl
  | e :: l, hl => by
    have hl' : ∀ e ∈ l, e.a ≠ e.b := fun e he => hl e (List.mem_cons_of_mem _ he)
    have he := hl e List.mem_cons_self
    rw [List.map_cons, List.sum_cons, trk_load_aux s x l hl', List.filter_cons]
    by_cases hi : trk_inc x e = true
    · rw [if_pos hi, List.map_cons, Quiver.lsum_cons]
      congr 1
      unfold trk_cost cost
      rcases trk_ends hi with ⟨h1, ho⟩ | ⟨h1, ho, hne⟩
      · subst h1; rw [ho]; simp [trk_hr, trk_tr, Ne.symm he]
      · subst h1; rw [ho]; simp [trk_hr, trk_tr, hne]
    · rw [if_neg hi]
      have h1 : e.a ≠ x := fun h => hi (trk_inc_iff.mpr (.inl h))
      have h2 : e.b ≠ x := fun h => hi (trk_inc_iff.mpr (.inr h))
      simp [h1, h2]

/-- The load of a node is the sum of the costs of its edges (no loops). -/
theorem trk_load (s : Skeleton) (hl : ∀ e ∈ s.edges, e.a ≠ e.b) (x : Nat) :
    load s x = lsum ((trk_incE s x).map (trk_cost s x)) := by
  unfold load trk_incE
  exact trk_load_aux s x s.edges hl

/-! ## The census relation on extracted subtrees -/

/-- `x` has exactly one edge `e₀` towards `p`, and its edges are `e₀` and the child edges. -/
def TrkOne (s : Skeleton) (x p : Nat) (e₀ : Edge) : Prop :=
  e₀ ∈ s.edges ∧ trk_inc x e₀ = true ∧ trk_oth x e₀ = p ∧ (trk_incE s x).Perm (e₀ :: trk_ch s x p)

/-- The state `st` is the one induced at `x` by the parent edge `e₀`. -/
def TrkSt (s : Skeleton) (x p : Nat) (st : St) : Prop :=
  st.k = kindAt s x ∧ ∃ e₀, TrkOne s x p e₀ ∧
    st.up = [(trk_hr x e₀, kindAt s p, trk_tr x e₀)] ∧
    st.pc = cost (kindAt s x) (trk_hr x e₀) (kindAt s p) (trk_tr x e₀) e₀.half ∧
    labOK st (trk_lab s x) = true

theorem trk_ext_k (s : Skeleton) {f x p : Nat} (hf : 0 < f) : (trk_ext s f x p).k = kindAt s x := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rfl

theorem trk_ext_y (s : Skeleton) {f x p : Nat} (hf : 0 < f) : (trk_ext s f x p).y = trk_lab s x := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rfl

/-- **`Br` on an extracted subtree.** `Q x p` describes the subtree: at each of its nodes the kind
is admissible, the residual fillable, the node has one parent edge, and every child edge is a
tree edge to a node of strictly smaller label, again in the subtree. -/
theorem trk_br (s : Skeleton) (hB : budgetOK s = true) (hl : ∀ e ∈ s.edges, e.a ≠ e.b)
    (hw : ∀ e ∈ s.edges, e.a < s.nodes.length ∧ e.b < s.nodes.length)
    (Q : Nat → Nat → Prop)
    (hQ : ∀ x p, Q x p → KAdm (kindAt s x) = true ∧ fillOK (kindAt s x) (trk_res s x) = true ∧
      ∀ e ∈ trk_ch s x p, Q (trk_oth x e) x ∧ trk_lab s (trk_oth x e) < trk_lab s x ∧
        (∃ e₀, TrkOne s (trk_oth x e) x e₀) ∧
        edgeOK (kindAt s x) (kindAt s (trk_oth x e)) (trk_hr x e) (trk_tr x e) e.half = true) :
    ∀ f x p st, trk_lab s x < f → Q x p → TrkSt s x p st → Br f st (trk_ext s f x p) := by
  intro f
  induction f with
  | zero => intro x p st h; omega
  | succ f ih =>
    intro x p st hf hq hst
    obtain ⟨hK, hF, hC⟩ := hQ x p hq
    obtain ⟨hk, e₀, ⟨he₀, hi₀, ho₀, hperm⟩, hup, hpc, hlab⟩ := hst
    subst ho₀
    have hxl : x < s.nodes.length := by
      rcases trk_inc_iff.mp hi₀ with h | h
      · rw [← h]; exact (hw e₀ he₀).1
      · rw [← h]; exact (hw e₀ he₀).2
    -- the children are non-default
    have hchk : ∀ e ∈ trk_ch s x (trk_oth x e₀), (trk_ext s f (trk_oth x e) x).k = kindAt s (trk_oth x e) ∧
        (trk_ext s f (trk_oth x e) x).y = trk_lab s (trk_oth x e) := by
      intro e he
      have := (hC e he).2.1
      exact ⟨trk_ext_k s (by omega), trk_ext_y s (by omega)⟩
    rw [trk_ext_succ]
    refine ⟨hk.symm, hK, ?_, hlab, ?_, hF, ?_, ?_⟩
    · -- the label
      unfold trk_lab
      apply labelOf_perm
      unfold trk_use
      rw [hup, List.map_map]
      refine (hperm.map _).trans ?_
      rw [List.map_cons]
      refine List.Perm.cons _ (List.Perm.of_eq ?_)
      refine List.map_congr_left fun e he => ?_
      simp only [Function.comp, use, (hchk e he).1]
    · -- the budget
      have hb := List.all_eq_true.mp hB x (List.mem_range.mpr hxl)
      simp only [beq_iff_eq] at hb
      rw [trk_load s hl, lsum_perm' (hperm.map _)] at hb
      rw [hpc, List.map_map]
      have e1 : (trk_ch s x (trk_oth x e₀)).map (pcost (kindAt s x) ∘ fun e =>
          (trk_hr x e, trk_tr x e, e.half, trk_ext s f (trk_oth x e) x)) =
          (trk_ch s x (trk_oth x e₀)).map (trk_cost s x) := by
        refine List.map_congr_left fun e he => ?_
        simp only [Function.comp, pcost, trk_cost, (hchk e he).1]
      rw [e1]
      simp only [List.map_cons, Quiver.lsum_cons] at hb
      unfold trk_res
      have : trk_cost s x e₀ = cost (kindAt s x) (trk_hr x e₀) (kindAt s (trk_oth x e₀))
          (trk_tr x e₀) e₀.half := rfl
      unfold dfltNode
      omega
    · -- no child of the same label
      have : eqCount (trk_lab s x) ((trk_ch s x (trk_oth x e₀)).map fun e =>
          (trk_hr x e, trk_tr x e, e.half, trk_ext s f (trk_oth x e) x)) = 0 := by
        unfold eqCount
        rw [List.filter_map, List.length_map, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro e he
        simp only [Function.comp, (hchk e he).2, beq_iff_eq]
        have := (hC e he).2.1; omega
      rw [this]; exact Nat.zero_le _
    · intro c hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hq', hlt, ⟨e₁, one⟩, hok⟩ := hC e he
      have hab := hl e (List.mem_filter.mp he).1
      have hie : trk_inc x e = true := by
        have := (List.mem_filter.mp he).2; simp only [Bool.and_eq_true] at this; exact this.1
      simp only [(hchk e he).1]
      refine ⟨hok, ih _ _ _ (by omega) hq' ⟨rfl, ?_⟩⟩
      -- the parent edge of the child is `e`
      obtain ⟨he₁, hi₁, ho₁, hp₁⟩ := one
      have hee : e = e₁ := by
        have hm : e ∈ trk_incE s (trk_oth x e) :=
          List.mem_filter.mpr ⟨(List.mem_filter.mp he).1, trk_inc_oth x e⟩
        rcases List.mem_cons.mp (hp₁.subset hm) with h | h
        · exact h
        · exfalso
          have := (List.mem_filter.mp h).2
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
          exact this.2 (trk_oth_oth hab hie)
      subst hee
      have hh := trk_hr_oth hab hie
      refine ⟨e, ⟨he₁, hi₁, ho₁, hp₁⟩, ?_, ?_, ?_⟩
      · simp only [cst, hh.1, hh.2]
      · simp only [cst, hh.1, hh.2]
      · dsimp only [labOK, cst]
        simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq,
          Bool.or_eq_true, Bool.not_eq_true']
        refine ⟨by omega, ?_⟩
        cases (st.root || trk_lab s x != st.yp) <;> simp <;> omega

/-! ## Fuel -/

/-- The fuel `f` reaches every leaf of `t`. -/
def FuelOK : Nat → RT → Prop
  | 0, _ => False
  | f + 1, .node _ _ _ ch => ∀ c ∈ ch, FuelOK f c.2.2.2

theorem fuelOK_mono : ∀ {f : Nat} {t : RT}, FuelOK f t → FuelOK (f + 1) t
  | 0, _, h => h.elim
  | f + 1, .node _ _ _ ch, h => fun c hc => fuelOK_mono (h c hc)

theorem rel2_refl {α : Type} {R : α → α → Prop} : ∀ {l : List α}, (∀ a ∈ l, R a a) → Rel2 R l l
  | [], _ => trivial
  | a :: l, h => ⟨h a List.mem_cons_self, rel2_refl fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

theorem rel2_mono {α β : Type} {R R' : α → β → Prop} (hR : ∀ a b, R a b → R' a b) :
    ∀ {l : List α} {m : List β}, Rel2 R l m → Rel2 R' l m
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨hR _ _ h.1, rel2_mono hR h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem simF_refl : ∀ {f : Nat} {t : RT}, FuelOK f t → SimF f t t
  | 0, _, h => h.elim
  | f + 1, .node k y r ch, h =>
    ⟨rfl, rfl, rfl, ch, List.Perm.refl _, rel2_refl fun c hc => ⟨rfl, rfl, rfl, simF_refl (h c hc)⟩⟩

theorem simF_mono : ∀ {f : Nat} {t t' : RT}, SimF f t t' → SimF (f + 1) t t'
  | 0, _, _, h => h.elim
  | f + 1, .node _ _ _ _, .node _ _ _ _, h => by
    obtain ⟨h1, h2, h3, m, hm, hr⟩ := h
    exact ⟨h1, h2, h3, m, hm, rel2_mono (fun c d h => ⟨h.1, h.2.1, h.2.2.1, simF_mono h.2.2.2⟩) hr⟩

theorem simF_le {f g : Nat} {t t' : RT} (h : SimF f t t') (hfg : f ≤ g) : SimF g t t' := by
  induction hfg with
  | refl => exact h
  | step _ ih => exact simF_mono ih

theorem br_fuelOK : ∀ {f : Nat} {st : St} {t : RT}, Br f st t → FuelOK f t
  | 0, _, _, h => h.elim
  | f + 1, _, .node _ _ _ _, h => fun c hc => br_fuelOK (h.2.2.2.2.2.2.2 c hc).2

/-! ## List helpers -/

/-- The position of `x` in `l`. -/
def trk_pos : List Nat → Nat → Nat
  | [], _ => 0
  | y :: l, x => if y = x then 0 else trk_pos l x + 1

theorem trk_pos_spec : ∀ {l : List Nat} {x : Nat}, x ∈ l →
    trk_pos l x < l.length ∧ l.getD (trk_pos l x) 0 = x
  | [], _, h => by simp at h
  | y :: l, x, h => by
    unfold trk_pos
    by_cases e : y = x
    · rw [if_pos e]; simp [e]
    · rw [if_neg e]
      have hx : x ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm e
        · exact h
      obtain ⟨h1, h2⟩ := trk_pos_spec hx
      exact ⟨by simp; omega, by simpa using h2⟩

theorem trk_pos_app : ∀ (L : List Nat) {x : Nat} (M : List Nat), x ∉ L →
    trk_pos (L ++ x :: M) x = L.length
  | [], x, M, _ => by simp [trk_pos]
  | y :: L, x, M, h => by
    simp only [List.cons_append, trk_pos, List.length_cons]
    have hy : y ≠ x := fun e => h (by rw [e]; exact List.mem_cons_self)
    rw [if_neg hy, trk_pos_app L M (fun hm => h (List.mem_cons_of_mem _ hm))]

theorem trk_pos_nodup (L : List Nat) {x : Nat} (M : List Nat) (h : (L ++ x :: M).Nodup) :
    trk_pos (L ++ x :: M) x = L.length :=
  trk_pos_app L M fun hm => (List.nodup_append.mp h).2.2 x hm x List.mem_cons_self rfl

theorem trk_getD_map {α β : Type} (f : α → β) (l : List α) (d : β) (d' : α) {i : Nat}
    (h : i < l.length) : (l.map f).getD i d = f (l.getD i d') := by
  simp [List.getD_eq_getElem?_getD, h]

theorem trk_getD_mem : ∀ {l : List Nat} {i : Nat}, i < l.length → l.getD i 0 ∈ l
  | [], _, h => by simp at h
  | y :: l, 0, _ => by simp
  | y :: l, i + 1, h => by
    simp only [List.getD_cons_succ]
    exact List.mem_cons_of_mem _ (trk_getD_mem (by simp at h; omega))

theorem trk_pos_getD : ∀ {l : List Nat}, l.Nodup → ∀ {i : Nat}, i < l.length →
    trk_pos l (l.getD i 0) = i
  | [], _, _, h => by simp at h
  | y :: l, hn, i, h => by
    have hn' := List.nodup_cons.mp hn
    match i with
    | 0 => simp [trk_pos]
    | i + 1 =>
      simp only [List.getD_cons_succ, trk_pos]
      have hm := trk_getD_mem (l := l) (i := i) (by simp at h; omega)
      have hy : y ≠ l.getD i 0 := fun e => hn'.1 (by rw [e]; exact hm)
      rw [if_neg hy, trk_pos_getD hn'.2 (by simp at h; omega)]

theorem trk_nodup_flatMap {α β : Type} (g : α → List β) : ∀ {l : List α},
    (∀ a ∈ l, (g a).Nodup) → l.Pairwise (fun a b => ∀ z ∈ g a, z ∉ g b) → (l.flatMap g).Nodup
  | [], _, _ => by simp
  | a :: l, h1, h2 => by
    rw [List.flatMap_cons, List.nodup_append]
    have hp := List.pairwise_cons.mp h2
    refine ⟨h1 a List.mem_cons_self, trk_nodup_flatMap g (fun b hb => h1 b (List.mem_cons_of_mem _ hb))
      hp.2, ?_⟩
    intro z hz w hw e
    subst e
    obtain ⟨b, hb, hzb⟩ := List.mem_flatMap.mp hw
    exact hp.1 b hb z hz hzb

theorem trk_perm_flatMap_cons {α : Type} (g : α → List α) : ∀ l : List α,
    (l.flatMap fun a => a :: g a).Perm (l ++ l.flatMap g)
  | [] => List.Perm.refl _
  | a :: l => by
    simp only [List.flatMap_cons, List.cons_append]
    refine List.Perm.cons _ ?_
    refine (List.Perm.append_left _ (trk_perm_flatMap_cons g l)).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

theorem trk_perm_flatMap_congr {α β : Type} {g g' : α → List β} : ∀ {l : List α},
    (∀ a ∈ l, (g a).Perm (g' a)) → (l.flatMap g).Perm (l.flatMap g')
  | [], _ => List.Perm.refl _
  | a :: l, h => by
    simp only [List.flatMap_cons]
    exact (h a List.mem_cons_self).append
      (trk_perm_flatMap_congr fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem trk_partition {α : Type} (l : List α) (g : α → Nat) : ∀ n,
    ((List.range n).flatMap fun y => l.filter fun e => g e == y).Perm
      (l.filter fun e => decide (g e < n))
  | 0 => by
    simp only [List.range_zero, List.flatMap_nil]
    rw [List.filter_eq_nil_iff.mpr (fun a _ => by simp)]
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ((trk_partition l g n).append (List.Perm.refl _)).trans ?_
    have := List.filter_append_perm (fun e => decide (g e < n))
      (l.filter fun e => decide (g e < n + 1))
    rw [List.filter_filter, List.filter_filter] at this
    refine List.Perm.trans (List.Perm.of_eq ?_) this
    congr 1
    · apply List.filter_congr; intro e _
      by_cases h : g e < n <;> simp [h] <;> omega
    · apply List.filter_congr; intro e _
      rw [Bool.eq_iff_iff]; simp; omega

/-! ## Trees -/

/-- The edges at `x` going down (to a smaller rank). -/
def trk_down (s : Skeleton) (rk : Nat → Nat) (x : Nat) : List Edge :=
  s.edges.filter fun e => trk_inc x e && decide (rk (trk_oth x e) < rk x)

/-- The edges at `x` going up. -/
def trk_upE (s : Skeleton) (rk : Nat → Nat) (x : Nat) : List Edge :=
  s.edges.filter fun e => trk_inc x e && decide (rk x < rk (trk_oth x e))

/-- The parent of `x`. -/
def trk_par (s : Skeleton) (rk : Nat → Nat) (x : Nat) : Nat :=
  ((trk_upE s rk x).head?.map (trk_oth x)).getD x

/-- **A tree with root `r`**: the rank `rk` is maximal at `r`, the ends of every edge have
different ranks, and every other node has exactly one edge going up. -/
structure TrkTree (s : Skeleton) (rk : Nat → Nat) (r : Nat) : Prop where
  root : r < s.nodes.length
  edge : ∀ e ∈ s.edges, e.a < s.nodes.length ∧ e.b < s.nodes.length ∧ rk e.a ≠ rk e.b
  bound : ∀ x < s.nodes.length, rk x ≤ rk r
  up : ∀ x < s.nodes.length, x ≠ r → (trk_upE s rk x).length = 1
  so4 : ∀ e ∈ s.edges, rk e.a < rk e.b → kindAt s e.a ≠ .so4 ∧ kindAt s e.b ≠ .so4

/-- The nodes below `x` in preorder. -/
def trk_pre (s : Skeleton) (rk : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, x => x :: (trk_down s rk x).flatMap fun e => trk_pre s rk f (trk_oth x e)

/-- The edges below `x`. -/
def trk_E (s : Skeleton) (rk : Nat → Nat) : Nat → Nat → List Edge
  | 0, _ => []
  | f + 1, x => (trk_down s rk x).flatMap fun e => e :: trk_E s rk f (trk_oth x e)

/-- The node of the extracted tree. -/
def trk_nd (s : Skeleton) (y : Nat) : Node := ⟨kindAt s y, trk_lab s y, trk_res s y⟩

/-- Reversed edges: written child → parent in `s`. -/
def trk_fl (rk : Nat → Nat) (e : Edge) : Bool := decide (rk e.a < rk e.b)

section Tree
variable {s : Skeleton} {rk : Nat → Nat} {r : Nat}

theorem TrkTree.loop (H : TrkTree s rk r) {e : Edge} (he : e ∈ s.edges) : e.a ≠ e.b :=
  fun h => (H.edge e he).2.2 (h ▸ rfl)

theorem TrkTree.inc (H : TrkTree s rk r) {x : Nat} {e : Edge} (he : e ∈ s.edges)
    (hi : trk_inc x e = true) :
    x < s.nodes.length ∧ trk_oth x e < s.nodes.length ∧ rk x ≠ rk (trk_oth x e) := by
  obtain ⟨h1, h2, h3⟩ := H.edge e he
  rcases trk_ends hi with ⟨rfl, ho⟩ | ⟨rfl, ho, -⟩ <;> rw [ho]
  · exact ⟨h1, h2, h3⟩
  · exact ⟨h2, h1, Ne.symm h3⟩

theorem trk_mem_down {x : Nat} {e : Edge} : e ∈ trk_down s rk x ↔
    e ∈ s.edges ∧ trk_inc x e = true ∧ rk (trk_oth x e) < rk x := by
  simp [trk_down, List.mem_filter]

theorem trk_mem_upE {x : Nat} {e : Edge} : e ∈ trk_upE s rk x ↔
    e ∈ s.edges ∧ trk_inc x e = true ∧ rk x < rk (trk_oth x e) := by
  simp [trk_upE, List.mem_filter]

theorem TrkTree.par_spec (H : TrkTree s rk r) {x : Nat} (hx : x < s.nodes.length) (hr : x ≠ r) :
    ∃ e, trk_upE s rk x = [e] ∧ e ∈ s.edges ∧ trk_inc x e = true ∧
      trk_par s rk x = trk_oth x e ∧ rk x < rk (trk_par s rk x) := by
  obtain ⟨e, he⟩ := List.length_eq_one_iff.mp (H.up x hx hr)
  have hm := trk_mem_upE.mp (he ▸ List.mem_singleton_self e)
  have hp : trk_par s rk x = trk_oth x e := by simp [trk_par, he]
  exact ⟨e, he, hm.1, hm.2.1, hp, hp ▸ hm.2.2⟩

theorem TrkTree.par_lt (H : TrkTree s rk r) {x : Nat} (hx : x < s.nodes.length) (hr : x ≠ r) :
    trk_par s rk x < s.nodes.length := by
  obtain ⟨e, -, he, hi, hp, -⟩ := H.par_spec hx hr
  rw [hp]; exact (H.inc he hi).2.1

/-- A child: its parent is `x`. -/
theorem TrkTree.child (H : TrkTree s rk r) {x : Nat} {e : Edge} (he : e ∈ trk_down s rk x) :
    trk_oth x e ≠ r ∧ trk_par s rk (trk_oth x e) = x ∧ rk (trk_oth x e) < rk x ∧
      trk_oth x e < s.nodes.length ∧ x < s.nodes.length := by
  obtain ⟨hes, hi, hlt⟩ := trk_mem_down.mp he
  have hab := H.loop hes
  obtain ⟨hx, hy, -⟩ := H.inc hes hi
  have hyr : trk_oth x e ≠ r := fun h => by have := H.bound x hx; rw [h] at hlt; omega
  have hu : e ∈ trk_upE s rk (trk_oth x e) :=
    trk_mem_upE.mpr ⟨hes, trk_inc_oth x e, by rw [trk_oth_oth hab hi]; exact hlt⟩
  obtain ⟨e', he', -, -, hp, -⟩ := H.par_spec hy hyr
  rw [he', List.mem_singleton] at hu
  subst hu
  exact ⟨hyr, by rw [hp, trk_oth_oth hab hi], hlt, hy, hx⟩

/-- The child edges at a node of the tree, seen from its parent, are the down edges. -/
theorem TrkTree.ch_down (H : TrkTree s rk r) {x p : Nat} (hx : x < s.nodes.length)
    (hp : (x = r ∧ p = s.nodes.length) ∨ (x ≠ r ∧ p = trk_par s rk x)) :
    trk_ch s x p = trk_down s rk x := by
  unfold trk_ch trk_down
  apply List.filter_congr
  intro e he
  by_cases hi : trk_inc x e = true
  · obtain ⟨-, hy, hne⟩ := H.inc he hi
    simp only [hi, Bool.true_and]
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
    rcases hp with ⟨rfl, rfl⟩ | ⟨hr, rfl⟩
    · have := H.bound _ hy
      constructor
      · intro _; omega
      · intro _; omega
    · obtain ⟨e', he', -, -, hpe, hlt⟩ := H.par_spec hx hr
      constructor
      · intro hne'
        refine Classical.byContradiction fun hl => hne' ?_
        have hu : e ∈ trk_upE s rk x := trk_mem_upE.mpr ⟨he, hi, by omega⟩
        rw [he', List.mem_singleton] at hu
        subst hu
        exact hpe.symm
      · intro hl h; rw [h] at hl; omega
  · simp [Bool.eq_false_iff.mpr hi]

theorem trk_pre_rk (H : TrkTree s rk r) : ∀ {f x y : Nat}, y ∈ trk_pre s rk f x →
    (y = x ∨ rk y < rk x) ∧ (x < s.nodes.length → y < s.nodes.length)
  | 0, _, _, h => by simp [trk_pre] at h
  | f + 1, x, y, h => by
    simp only [trk_pre, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨e, he, hy⟩
    · exact ⟨.inl rfl, id⟩
    · obtain ⟨-, -, hlt, hc, -⟩ := H.child he
      obtain ⟨h1, h2⟩ := trk_pre_rk H hy
      refine ⟨.inr ?_, fun _ => h2 hc⟩
      rcases h1 with rfl | h1 <;> omega

theorem trk_pre_head {f x : Nat} (hf : 0 < f) : x ∈ trk_pre s rk f x := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp [trk_pre]

theorem trk_pre_cons {f x : Nat} (hf : 0 < f) : ∃ T, trk_pre s rk f x = x :: T := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  exact ⟨_, rfl⟩

theorem trk_pre_par (H : TrkTree s rk r) : ∀ {f x y : Nat}, y ∈ trk_pre s rk f x → y ≠ x →
    trk_par s rk y ∈ trk_pre s rk f x
  | 0, _, _, h, _ => by simp [trk_pre] at h
  | f + 1, x, y, h, hne => by
    simp only [trk_pre, List.mem_cons, List.mem_flatMap] at h ⊢
    rcases h with rfl | ⟨e, he, hy⟩
    · exact absurd rfl hne
    · by_cases hc : y = trk_oth x e
      · subst hc; exact .inl (H.child he).2.1
      · exact .inr ⟨e, he, trk_pre_par H hy hc⟩

/-- Distinct children have disjoint subtrees. -/
theorem trk_disj (H : TrkTree s rk r) {x : Nat} {e₁ e₂ : Edge} (h₁ : e₁ ∈ trk_down s rk x)
    (h₂ : e₂ ∈ trk_down s rk x) (hne : trk_oth x e₁ ≠ trk_oth x e₂) {f g : Nat} :
    ∀ d y, rk x - rk y ≤ d → y ∈ trk_pre s rk f (trk_oth x e₁) →
      y ∈ trk_pre s rk g (trk_oth x e₂) → False := by
  obtain ⟨-, hp₁, hl₁, hc₁, hx⟩ := H.child h₁
  obtain ⟨-, hp₂, hl₂, hc₂, -⟩ := H.child h₂
  have below : ∀ {f c y}, rk c < rk x → y ∈ trk_pre s rk f c → rk y < rk x := by
    intro f c y hc hy
    rcases (trk_pre_rk H hy).1 with rfl | h <;> omega
  have notx : ∀ {f c}, rk c < rk x → x ∉ trk_pre s rk f c := fun hc hm => by
    have := below hc hm; omega
  intro d
  induction d with
  | zero => intro y hd hy _; have := below hl₁ hy; omega
  | succ d ih =>
    intro y hd hy₁ hy₂
    by_cases e1 : y = trk_oth x e₁
    · subst e1
      have := trk_pre_par H hy₂ hne
      rw [hp₁] at this; exact notx hl₂ this
    by_cases e2 : y = trk_oth x e₂
    · subst e2
      have := trk_pre_par H hy₁ (Ne.symm hne)
      rw [hp₂] at this; exact notx hl₁ this
    have hyl : y < s.nodes.length := (trk_pre_rk H hy₁).2 hc₁
    have hyr : y ≠ r := fun h => by
      have := below hl₁ hy₁; have := H.bound x hx; rw [h] at *; omega
    obtain ⟨-, -, -, -, -, hlt⟩ := H.par_spec hyl hyr
    have q₁ := trk_pre_par H hy₁ e1
    have q₂ := trk_pre_par H hy₂ e2
    exact ih _ (by have := below hl₁ q₁; omega) q₁ q₂

theorem trk_down_nodup (H : TrkTree s rk r) {x : Nat} (hx : x < s.nodes.length) :
    (trk_down s rk x).Pairwise fun a b => trk_oth x a ≠ trk_oth x b := by
  refine List.pairwise_iff_forall_sublist.mpr fun {a b} hab e => ?_
  have hsa := hab.subset (List.mem_cons_self)
  have hsb := hab.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have ha := trk_mem_down.mp hsa
  have hb := trk_mem_down.mp hsb
  obtain ⟨hyr, -, -, hy, -⟩ := H.child hsa
  have hsub : [a, b].Sublist (trk_upE s rk (trk_oth x a)) := by
    have h1 : [a, b].Sublist s.edges := hab.trans List.filter_sublist
    have h2 := h1.filter (fun e => trk_inc (trk_oth x a) e &&
      decide (rk (trk_oth x a) < rk (trk_oth (trk_oth x a) e)))
    rwa [List.filter_eq_self.mpr] at h2
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rcases hc with rfl | rfl
    · rw [trk_oth_oth (H.loop ha.1) ha.2.1]; exact ⟨trk_inc_oth x c, ha.2.2⟩
    · rw [e, trk_oth_oth (H.loop hb.1) hb.2.1]; exact ⟨trk_inc_oth x c, hb.2.2⟩
  have := hsub.length_le
  rw [H.up _ hy hyr] at this
  simp at this

theorem trk_pre_nodup (H : TrkTree s rk r) : ∀ {f x : Nat}, x < s.nodes.length →
    (trk_pre s rk f x).Nodup
  | 0, _, _ => by simp [trk_pre]
  | f + 1, x, hx => by
    simp only [trk_pre]
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ?_⟩
    · obtain ⟨e, he, hy⟩ := List.mem_flatMap.mp hm
      obtain ⟨-, -, hlt, -, -⟩ := H.child he
      rcases (trk_pre_rk H hy).1 with h | h
      · rw [← h] at hlt; omega
      · omega
    · refine trk_nodup_flatMap _ (fun e he => trk_pre_nodup H (H.child he).2.2.2.1) ?_
      refine (trk_down_nodup H hx).imp_of_mem ?_
      intro a b ha hb hne z hz hz'
      exact trk_disj H ha hb hne _ z (Nat.le_refl _) hz hz'

theorem trk_pre_reach (H : TrkTree s rk r) : ∀ {f x z : Nat}, rk x < f → x < s.nodes.length →
    z ∈ trk_pre s rk f x → ∀ e ∈ trk_down s rk z, trk_oth z e ∈ trk_pre s rk f x
  | 0, _, _, h, _, _, _, _ => by omega
  | f + 1, x, z, hf, hx, hz, e, he => by
    simp only [trk_pre, List.mem_cons, List.mem_flatMap] at hz ⊢
    rcases hz with rfl | ⟨e', he', hz⟩
    · obtain ⟨-, -, hlt, -, -⟩ := H.child he
      exact .inr ⟨e, he, trk_pre_head (by omega)⟩
    · obtain ⟨-, -, hlt, hc, -⟩ := H.child he'
      exact .inr ⟨e', he', trk_pre_reach H (by omega) hc hz e he⟩

theorem trk_pre_all (H : TrkTree s rk r) {F : Nat} (hF : rk r < F) :
    ∀ d y, rk r - rk y ≤ d → y < s.nodes.length → y ∈ trk_pre s rk F r := by
  intro d
  induction d with
  | zero =>
    intro y hd hy
    by_cases hyr : y = r
    · subst hyr; exact trk_pre_head (by omega)
    · obtain ⟨-, -, -, -, -, hlt⟩ := H.par_spec hy hyr
      have := H.bound _ (H.par_lt hy hyr); omega
  | succ d ih =>
    intro y hd hy
    by_cases hyr : y = r
    · subst hyr; exact trk_pre_head (by omega)
    · obtain ⟨e, -, hes, hi, hp, hlt⟩ := H.par_spec hy hyr
      have hzl := H.par_lt hy hyr
      have hz := ih _ (by have := H.bound _ hzl; omega) hzl
      have hab := H.loop hes
      have hd' : e ∈ trk_down s rk (trk_par s rk y) := by
        refine trk_mem_down.mpr ⟨hes, ?_, ?_⟩
        · rw [hp]; exact trk_inc_oth y e
        · rw [hp, trk_oth_oth hab hi]; rw [hp] at hlt; exact hlt
      have := trk_pre_reach H hF H.root hz e hd'
      rwa [hp, trk_oth_oth hab hi] at this

theorem trk_pre_perm (H : TrkTree s rk r) {F : Nat} (hF : rk r < F) :
    (trk_pre s rk F r).Perm (List.range s.nodes.length) := by
  refine perm_of_nodup_mem (trk_pre_nodup H H.root) List.nodup_range fun y => ?_
  rw [List.mem_range]
  constructor
  · intro hy; exact (trk_pre_rk H hy).2 H.root
  · intro hy; exact trk_pre_all H hF _ y (Nat.le_refl _) hy

theorem trk_E_perm (H : TrkTree s rk r) : ∀ {f x : Nat}, rk x < f → x < s.nodes.length →
    (trk_E s rk f x).Perm ((trk_pre s rk f x).flatMap (trk_down s rk))
  | 0, _, h, _ => by omega
  | f + 1, x, hf, hx => by
    simp only [trk_E, trk_pre, List.flatMap_cons]
    refine (trk_perm_flatMap_cons _ _).trans (List.Perm.append_left _ ?_)
    rw [List.flatMap_assoc]
    refine trk_perm_flatMap_congr fun e he => ?_
    obtain ⟨-, -, hlt, hc, -⟩ := H.child he
    exact trk_E_perm H (by omega) hc

theorem trk_down_hi (H : TrkTree s rk r) (y : Nat) :
    trk_down s rk y = s.edges.filter fun e => (if rk e.b < rk e.a then e.a else e.b) == y := by
  unfold trk_down
  apply List.filter_congr
  intro e he
  have hab := H.loop he
  have hne := (H.edge e he).2.2
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, trk_inc_iff]
  unfold trk_oth
  by_cases h1 : e.a = y
  · subst h1
    simp only [true_or, true_and]
    by_cases h : rk e.b < rk e.a
    · simp [h]
    · simp [h, Ne.symm hab]
  · by_cases h2 : e.b = y
    · subst h2
      simp only [if_neg h1, or_true, true_and]
      by_cases h : rk e.b < rk e.a <;> simp [h, h1] <;> omega
    · simp only [h1, h2, false_or, false_and, false_iff]
      split <;> assumption

theorem trk_E_edges (H : TrkTree s rk r) {F : Nat} (hF : rk r < F) :
    (trk_E s rk F r).Perm s.edges := by
  refine (trk_E_perm H hF H.root).trans ?_
  refine ((trk_pre_perm H hF).flatMap_right _).trans ?_
  have e1 : (List.range s.nodes.length).flatMap (trk_down s rk) =
      (List.range s.nodes.length).flatMap fun y =>
        s.edges.filter fun e => (if rk e.b < rk e.a then e.a else e.b) == y := by
    congr 1; funext y; exact trk_down_hi H y
  rw [e1]
  refine (trk_partition _ _ _).trans (List.Perm.of_eq (List.filter_eq_self.mpr fun e he => ?_))
  obtain ⟨h1, h2, -⟩ := H.edge e he
  simp only [decide_eq_true_eq]; split <;> assumption

/-! ## Flattening the extracted tree -/

theorem trk_imgE (H : TrkTree s rk r) {x : Nat} {e : Edge} (he : e ∈ trk_down s rk x)
    (σ : Nat → Nat) :
    imgE σ (trk_fl rk) e = ⟨σ x, σ (trk_oth x e), trk_hr x e, trk_tr x e, e.half⟩ := by
  obtain ⟨hes, hi, hlt⟩ := trk_mem_down.mp he
  unfold imgE trk_fl
  rcases trk_ends hi with ⟨rfl, ho⟩ | ⟨rfl, ho, hne⟩
  · rw [ho] at hlt ⊢
    rw [decide_eq_false (by omega)]
    simp [mapE, trk_hr, trk_tr]
  · rw [ho] at hlt ⊢
    rw [decide_eq_true hlt]
    simp [mapE, flipE, trk_hr, trk_tr, hne]

theorem trk_flat (H : TrkTree s rk r) {P : List Nat} (hP : P.Nodup) :
    ∀ f x p, x < s.nodes.length → trk_ch s x p = trk_down s rk x → rk x < f →
      ∀ L₁ L₂, P = L₁ ++ trk_pre s rk f x ++ L₂ →
      flatT (trk_ext s f x p) L₁.length =
        ((trk_pre s rk f x).map (trk_nd s), (trk_E s rk f x).map (imgE (trk_pos P) (trk_fl rk))) := by
  intro f
  induction f with
  | zero => intro x p _ _ h; omega
  | succ f ih =>
    intro x p hx hch hf L₁ L₂ hPe
    -- the children
    have inner : ∀ l : List Edge, (∀ e ∈ l, e ∈ trk_down s rk x) → ∀ L₁' L₂',
        P = L₁' ++ l.flatMap (fun e => trk_pre s rk f (trk_oth x e)) ++ L₂' →
        flatF (trk_pos P x) (l.map fun e => (trk_hr x e, trk_tr x e, e.half,
          trk_ext s f (trk_oth x e) x)) L₁'.length =
        ((l.flatMap fun e => trk_pre s rk f (trk_oth x e)).map (trk_nd s),
          (l.flatMap fun e => e :: trk_E s rk f (trk_oth x e)).map
            (imgE (trk_pos P) (trk_fl rk))) := by
      intro l
      induction l with
      | nil => intro _ _ _ _; rfl
      | cons e l ihl =>
        intro hl L₁' L₂' hPe'
        have he := hl e List.mem_cons_self
        obtain ⟨hcr, hcp, hlt, hc, -⟩ := H.child he
        simp only [List.map_cons, List.flatMap_cons] at hPe' ⊢
        rw [flatF_cons]
        have hP1 : P = L₁' ++ trk_pre s rk f (trk_oth x e) ++
            ((l.flatMap fun e => trk_pre s rk f (trk_oth x e)) ++ L₂') := by
          rw [hPe']; simp only [List.append_assoc]
        have hchc : trk_ch s (trk_oth x e) x = trk_down s rk (trk_oth x e) :=
          H.ch_down hc (.inr ⟨hcr, hcp.symm⟩)
        rw [ih _ _ hc hchc (by omega) L₁' _ hP1]
        have hP2 : P = (L₁' ++ trk_pre s rk f (trk_oth x e)) ++
            (l.flatMap fun e => trk_pre s rk f (trk_oth x e)) ++ L₂' := by
          rw [hPe']; simp only [List.append_assoc]
        have hlen : L₁'.length + ((trk_pre s rk f (trk_oth x e)).map (trk_nd s)).length =
            (L₁' ++ trk_pre s rk f (trk_oth x e)).length := by simp
        simp only
        rw [hlen, ihl (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) _ _ hP2]
        -- the edge
        have hpos : trk_pos P (trk_oth x e) = L₁'.length := by
          obtain ⟨T, hT⟩ := trk_pre_cons (s := s) (rk := rk) (x := trk_oth x e) (f := f) (by omega)
          have : P = L₁' ++ trk_oth x e :: (T ++
              ((l.flatMap fun e => trk_pre s rk f (trk_oth x e)) ++ L₂')) := by
            rw [hP1, hT]; simp
          rw [this] at hP ⊢
          exact trk_pos_nodup _ _ hP
        rw [List.cons_append, List.map_cons, trk_imgE H he, hpos]
        simp [List.map_append]
    rw [trk_ext_succ, hch, flatT_cons]
    have hpos : trk_pos P x = L₁.length := by
      have : P = L₁ ++ x :: (((trk_down s rk x).flatMap fun e => trk_pre s rk f (trk_oth x e)) ++
          L₂) := by rw [hPe]; simp [trk_pre]
      rw [this] at hP ⊢
      exact trk_pos_nodup _ _ hP
    have hP' : P = (L₁ ++ [x]) ++ ((trk_down s rk x).flatMap fun e => trk_pre s rk f (trk_oth x e))
        ++ L₂ := by rw [hPe]; simp [trk_pre]
    have := inner (trk_down s rk x) (fun e he => he) _ _ hP'
    rw [List.length_append, List.length_singleton, hpos] at this
    rw [this]
    simp [trk_pre, trk_E, trk_nd]

/-- **A tree-shaped skeleton is isomorphic to the skeleton of its extracted tree.** -/
theorem trk_skMap (H : TrkTree s rk r) {F : Nat} (hF : rk r < F) :
    SkMap s (toSkel (trk_ext s F r s.nodes.length)) (trk_pos (trk_pre s rk F r))
      (fun j => (trk_pre s rk F r).getD j 0) (trk_fl rk) := by
  have hP := trk_pre_nodup H (f := F) H.root
  have hperm := trk_pre_perm H hF
  have hlen : (trk_pre s rk F r).length = s.nodes.length := by
    rw [hperm.length_eq, List.length_range]
  have hmem : ∀ i < s.nodes.length, i ∈ trk_pre s rk F r := fun i hi =>
    hperm.symm.subset (List.mem_range.mpr hi)
  have hfl := trk_flat H hP F r s.nodes.length H.root (H.ch_down H.root (.inl ⟨rfl, rfl⟩)) hF [] []
    (by simp)
  simp only [List.length_nil] at hfl
  have hT : toSkel (trk_ext s F r s.nodes.length) =
      ⟨(trk_pre s rk F r).map (trk_nd s),
        (trk_E s rk F r).map (imgE (trk_pos (trk_pre s rk F r)) (trk_fl rk))⟩ := by
    unfold toSkel; rw [hfl]
  rw [hT]
  have node_at : ∀ i < s.nodes.length, ((trk_pre s rk F r).map (trk_nd s)).getD
      (trk_pos (trk_pre s rk F r) i) ⟨.so4, 0, 0⟩ = trk_nd s i := by
    intro i hi
    obtain ⟨h1, h2⟩ := trk_pos_spec (hmem i hi)
    rw [trk_getD_map _ _ _ 0 h1, h2]
  refine ⟨by simp [hlen], fun i hi => ?_, fun j hj => ?_, fun i hi => ?_, fun j hj => ?_,
    fun i hi => ?_, fun i hi => ?_, ?_, fun e he hf => ?_⟩
  · rw [← hlen]; exact (trk_pos_spec (hmem i hi)).1
  · have := trk_getD_mem (l := trk_pre s rk F r) (i := j) (by omega)
    exact (trk_pre_rk H this).2 H.root
  · exact (trk_pos_spec (hmem i hi)).2
  · exact trk_pos_getD hP (by omega)
  · unfold kindAt; dsimp only; rw [node_at i hi]; rfl
  · unfold dfltNode; dsimp only; rw [node_at i hi]; rfl
  · exact (trk_E_edges H hF).map _
  · exact H.so4 e he (by simpa [trk_fl] using hf)

/-- A non-root node has one edge to its parent; its edges are that one and the child edges. -/
theorem TrkTree.one (H : TrkTree s rk r) {x : Nat} (hx : x < s.nodes.length) (hr : x ≠ r) :
    ∃ e₀, trk_upE s rk x = [e₀] ∧ TrkOne s x (trk_par s rk x) e₀ := by
  obtain ⟨e, he, hes, hi, hp, hlt⟩ := H.par_spec hx hr
  refine ⟨e, he, hes, hi, hp.symm, ?_⟩
  rw [H.ch_down hx (.inr ⟨hr, rfl⟩)]
  have hp' := List.filter_append_perm (fun e => decide (rk (trk_oth x e) < rk x)) (trk_incE s x)
  have h1 : (trk_incE s x).filter (fun e => decide (rk (trk_oth x e) < rk x)) =
      trk_down s rk x := by
    unfold trk_incE trk_down; rw [List.filter_filter]
    apply List.filter_congr; intro e _; rw [Bool.and_comm]
  have h2 : (trk_incE s x).filter (fun e => !decide (rk (trk_oth x e) < rk x)) =
      trk_upE s rk x := by
    unfold trk_incE trk_upE; rw [List.filter_filter]
    apply List.filter_congr; intro e he'
    by_cases hi' : trk_inc x e = true
    · have := (H.inc he' hi').2.2
      simp only [hi', Bool.and_true, Bool.true_and]
      by_cases h : rk (trk_oth x e) < rk x
      · simp [h]; omega
      · simp [h]; omega
    · simp [Bool.eq_false_iff.mpr hi']
  rw [h1, h2, he] at hp'
  exact hp'.symm.trans List.perm_append_comm

/-- **Fuel** for the extracted tree below a node. -/
theorem trk_fuelOK (H : TrkTree s rk r) : ∀ f x p, x < s.nodes.length →
    trk_ch s x p = trk_down s rk x → rk x < f → FuelOK f (trk_ext s f x p) := by
  intro f
  induction f with
  | zero => intro x p _ _ h; omega
  | succ f ih =>
    intro x p hx hch hf
    rw [trk_ext_succ, hch]
    intro ce hce
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hce
    obtain ⟨hcr, hcp, hlt, hc, -⟩ := H.child he
    exact ih _ _ hc (H.ch_down hc (.inr ⟨hcr, hcp.symm⟩)) (by omega)

end Tree

end Search
end Catalogue
end N2
