import N2Classification.Quiver.SOUSpNonDynkin

/-!
# Q5 (b): explicit shape of non-Dynkin SO–USp quivers (trunks and ends)

A *plateau* is a vertex `x₁` with two distinct neighbours `x₀, x₂` of the same reduced label
(`y x₀ = y x₁ = y x₂`). We show:

* `Q.trunk_vertex`: a vertex with two distinct neighbours of its own label has no other
  neighbour and exact balance (`SO(c+2)` / `USp(c)`, no vectors, no fundamentals).
* `Q.desc_vertex`: a vertex `w` with a neighbour `p` of strictly larger label has at most
  one further neighbour (of label `< y w`), unless `w` is `SO` with exactly two further
  neighbours, both leaves.
* `Q.end_vertex`: a vertex `v` with a neighbour `u` of the same label `c`, all other
  neighbours having smaller labels, is one of: (a) a leaf; (b) one further neighbour;
  (c) `SO`, two further neighbours, both leaves; or one of the two **exotic ends**, both
  forcing `c = 6`, `v = SO(8)`:
  (E1) `SO(8)` with a leaf `USp(2)` and a `USp(4)` which carries one further leaf `SO(4)`;
  (E2) `SO(8)` with three leaves `USp(2)`.
  These are purely local statements (depth `≤ 3`).
* `Q.plateau_classification` (global): in a connected quiver with a plateau of label `c`,
  every label is `≤ c` and every vertex is a trunk vertex (label `c`), a descending vertex
  or an end vertex (label `c`) in the above sense.
* `Q.no_embed_of_forks`: if every vertex has at most three neighbours and every vertex with
  three neighbours has two leaves among them (and there are no multiple edges), then no
  `D̃`/`Ẽ` embeds except isomorphically.
* `sousp_nondynkin_explicit`: a non-Dynkin SO–USp quiver (an embedded `D̃`/`Ẽ` which is not
  an isomorphism) with a plateau has `c = 6` (an `SO(8)–USp(6)` trunk), all vertices are as
  above, and at least one exotic end (E1) or (E2) occurs.
* `sousp_nondynkin_sporadic`: without a plateau, every vertex lies within distance `43` of a
  vertex of maximal label and has degree `≤ 44` (labels `≤ 42`): finitely many quivers.
-/

namespace N2.Quiver
namespace SOUSpTrunk

open Shifted SOUSp SOUSpBound

variable {n : Nat} {A : Nat → Nat → Nat} {t : Nat → Bool} {d : Nat → Nat}

/-- All neighbours of `x` lie in `l`. -/
def NbIn (n : Nat) (A : Nat → Nat → Nat) (x : Nat) (l : List Nat) : Prop :=
  ∀ j < n, 0 < A x j → j ∈ l

/-- `l` is a leaf hanging at `w`: its only neighbour is `w`. -/
def Leaf (n : Nat) (A : Nat → Nat → Nat) (l w : Nat) : Prop :=
  ∀ j < n, 0 < A l j → j = w

/-! ## Balance over explicit neighbour lists -/

theorem bal_list (h : Q n A t d) {z : Nat} (hz : z < n) (l : List Nat) (hnd : l.Nodup)
    (hl : ∀ x ∈ l, x < n ∧ 0 < A z x) :
    lsum (l.map (y t d)) + (if t z then 0 else 2 * l.length) ≤
      2 * y t d z + (if t z then 0 else 4) := by
  have hlt : ∀ x ∈ l, x < n := fun x hx => (hl x hx).1
  have h1 := lsum_le_fsum l hnd hlt (fun j => A z j * y t d j)
  have h2 := lsum_le_fsum l hnd hlt (fun j => A z j)
  have e1 : lsum (l.map (y t d)) ≤ lsum (l.map (fun j => A z j * y t d j)) :=
    lsum_map_le l (fun x hx => Nat.le_mul_of_pos_left _ (hl x hx).2)
  have e2 : lsum (l.map (fun _ => 1)) ≤ lsum (l.map (fun j => A z j)) :=
    lsum_map_le l (fun x hx => (hl x hx).2)
  rw [lsum_length] at e2
  have hs := h.shifted_y z hz
  have hdeg : deg n A z = fsum n (fun j => A z j) := rfl
  unfold cpy cmd at hs
  cases ht : t z
  · simp only [ht, Bool.false_eq_true, if_false] at hs ⊢; omega
  · simp only [ht, if_true] at hs ⊢; omega

theorem bal1 (h : Q n A t d) {z a : Nat} (hz : z < n) (ha : a < n) (h1 : 0 < A z a) :
    y t d a + (if t z then 0 else 2) ≤ 2 * y t d z + (if t z then 0 else 4) := by
  have := bal_list h hz [a] (by simp) (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact ⟨ha, h1⟩)
  simp only [List.map_cons, List.map_nil, lsum_cons, lsum, List.length_cons,
    List.length_nil] at this
  cases ht : t z <;> simp only [ht, Bool.false_eq_true, if_false, if_true] at this ⊢ <;> omega

theorem bal2 (h : Q n A t d) {z a b : Nat} (hz : z < n) (ha : a < n) (hb : b < n)
    (hab : a ≠ b) (h1 : 0 < A z a) (h2 : 0 < A z b) :
    y t d a + y t d b + (if t z then 0 else 4) ≤ 2 * y t d z + (if t z then 0 else 4) := by
  have := bal_list h hz [a, b] (by simp [hab]) (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨ha, h1⟩
    · exact ⟨hb, h2⟩)
  simp only [List.map_cons, List.map_nil, lsum_cons, lsum, List.length_cons,
    List.length_nil] at this
  cases ht : t z <;> simp only [ht, Bool.false_eq_true, if_false, if_true] at this ⊢ <;> omega

theorem bal3 (h : Q n A t d) {z a b c : Nat} (hz : z < n) (ha : a < n) (hb : b < n)
    (hc : c < n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : 0 < A z a) (h2 : 0 < A z b) (h3 : 0 < A z c) :
    y t d a + y t d b + y t d c + (if t z then 0 else 6) ≤
      2 * y t d z + (if t z then 0 else 4) := by
  have := bal_list h hz [a, b, c] (by simp [hab, hac, hbc]) (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨ha, h1⟩
    · exact ⟨hb, h2⟩
    · exact ⟨hc, h3⟩)
  simp only [List.map_cons, List.map_nil, lsum_cons, lsum, List.length_cons,
    List.length_nil] at this
  cases ht : t z <;> simp only [ht, Bool.false_eq_true, if_false, if_true] at this ⊢ <;> omega

theorem bal4 (h : Q n A t d) {z a b c e : Nat} (hz : z < n) (ha : a < n) (hb : b < n)
    (hc : c < n) (he : e < n) (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c)
    (hbe : b ≠ e) (hce : c ≠ e)
    (h1 : 0 < A z a) (h2 : 0 < A z b) (h3 : 0 < A z c) (h4 : 0 < A z e) :
    y t d a + y t d b + y t d c + y t d e + (if t z then 0 else 8) ≤
      2 * y t d z + (if t z then 0 else 4) := by
  have := bal_list h hz [a, b, c, e] (by simp [hab, hac, hae, hbc, hbe, hce]) (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨ha, h1⟩
    · exact ⟨hb, h2⟩
    · exact ⟨hc, h3⟩
    · exact ⟨he, h4⟩)
  simp only [List.map_cons, List.map_nil, lsum_cons, lsum, List.length_cons,
    List.length_nil] at this
  cases ht : t z <;> simp only [ht, Bool.false_eq_true, if_false, if_true] at this ⊢ <;> omega

theorem bal5 (h : Q n A t d) {z a b c e f : Nat} (hz : z < n) (ha : a < n) (hb : b < n)
    (hc : c < n) (he : e < n) (hf : f < n) (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e)
    (haf : a ≠ f) (hbc : b ≠ c) (hbe : b ≠ e) (hbf : b ≠ f) (hce : c ≠ e) (hcf : c ≠ f)
    (hef : e ≠ f)
    (h1 : 0 < A z a) (h2 : 0 < A z b) (h3 : 0 < A z c) (h4 : 0 < A z e) (h5 : 0 < A z f) :
    y t d a + y t d b + y t d c + y t d e + y t d f + (if t z then 0 else 10) ≤
      2 * y t d z + (if t z then 0 else 4) := by
  have := bal_list h hz [a, b, c, e, f]
    (by simp [hab, hac, hae, haf, hbc, hbe, hbf, hce, hcf, hef]) (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨ha, h1⟩
    · exact ⟨hb, h2⟩
    · exact ⟨hc, h3⟩
    · exact ⟨he, h4⟩
    · exact ⟨hf, h5⟩)
  simp only [List.map_cons, List.map_nil, lsum_cons, lsum, List.length_cons,
    List.length_nil] at this
  cases ht : t z <;> simp only [ht, Bool.false_eq_true, if_false, if_true] at this ⊢ <;> omega

theorem y_usp (h : Q n A t d) {x : Nat} (hx : x < n) (ht : t x = false) : 2 ≤ y t d x := by
  unfold y; rw [ht]; simpa using h.usp_ge x hx ht

theorem typ (h : Q n A t d) {z x : Nat} (hA : 0 < A z x) : t x = !t z := by
  have := h.bip z x hA
  cases hz : t z <;> cases hx : t x <;> simp_all

/-- `nbr_le` with the colour of `w` resolved. -/
theorem nbr_so (h : Q n A t d) (hsymm : ∀ i j, A i j = A j i) {u w : Nat} (hu : u < n)
    (hw : w < n) (h1 : 0 < A u w) (ht : t w = true) : y t d u ≤ 2 * y t d w := by
  have := Q.nbr_le h hsymm hu hw h1; rw [ht] at this; simpa using this

theorem nbr_usp (h : Q n A t d) (hsymm : ∀ i j, A i j = A j i) {u w : Nat} (hu : u < n)
    (hw : w < n) (h1 : 0 < A u w) (ht : t w = false) : y t d u ≤ 2 * y t d w + 2 := by
  have := Q.nbr_le h hsymm hu hw h1; rw [ht] at this; simpa using this

theorem not_leaf {l w j : Nat} (hj : j < n) (hA : 0 < A l j) (hne : j ≠ w) : ¬ Leaf n A l w :=
  fun hl => hne (hl j hj hA)

theorem exists_of_not_leaf {l w : Nat} (hl : ¬ Leaf n A l w) :
    ∃ j, j < n ∧ 0 < A l j ∧ j ≠ w := by
  apply Classical.byContradiction; intro hc; apply hl
  intro j hj hA
  exact Classical.byContradiction (fun hne => hc ⟨j, hj, hA, hne⟩)

/-! ## Trunk vertices -/

/-- **Trunk vertices.** A vertex with two distinct neighbours of its own label has no other
neighbour, and its balance is exact (no vectors / fundamentals). -/
theorem Q.trunk_vertex (h : Q n A t d) {x u₁ u₂ : Nat} (hx : x < n) (hu₁ : u₁ < n)
    (hu₂ : u₂ < n) (hne : u₁ ≠ u₂) (h1 : 0 < A x u₁) (h2 : 0 < A x u₂)
    (e1 : y t d u₁ = y t d x) (e2 : y t d u₂ = y t d x) :
    NbIn n A x [u₁, u₂] ∧
      fsum n (fun j => A x j * d j) + cpd t x = 2 * d x + cmd t x := by
  refine ⟨fun j hj hA => ?_, ?_⟩
  · apply Classical.byContradiction; intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
    have b3 := bal3 h hx hu₁ hu₂ hj hne (Ne.symm hm.1) (Ne.symm hm.2) h1 h2 hA
    have := h.y_pos j hj
    cases ht : t x <;> simp only [ht, Bool.false_eq_true, if_false, if_true] at b3 <;> omega
  · apply h.exact_d hx
    have hs := h.shifted_y x hx
    have hnd : [u₁, u₂].Nodup := by simp [hne]
    have hlt : ∀ v ∈ [u₁, u₂], v < n := by
      intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
    have hl := lsum_le_fsum [u₁, u₂] hnd hlt (fun j => A x j * y t d j)
    have hd := lsum_le_fsum [u₁, u₂] hnd hlt (fun j => A x j)
    simp only [List.map_cons, List.map_nil, lsum_cons, lsum] at hl hd
    have f1 : y t d u₁ ≤ A x u₁ * y t d u₁ := Nat.le_mul_of_pos_left _ h1
    have f2 : y t d u₂ ≤ A x u₂ * y t d u₂ := Nat.le_mul_of_pos_left _ h2
    have hdeg : deg n A x = fsum n (fun j => A x j) := rfl
    unfold cpy cmd at hs ⊢
    cases ht : t x
    · simp only [ht, Bool.false_eq_true, if_false] at hs ⊢; omega
    · simp only [ht, if_true] at hs ⊢; omega

/-! ## Descending vertices -/

/-- **Descending vertices.** If `w` has a neighbour `p` of strictly larger label, two further
distinct neighbours force `w` to be `SO` with exactly these three neighbours, the two further
ones being leaves. -/
theorem Q.desc_vertex (h : Q n A t d) (hsymm : ∀ i j, A i j = A j i) {w p x₁ x₂ : Nat}
    (hw : w < n) (hp : p < n) (hx₁ : x₁ < n) (hx₂ : x₂ < n) (hAp : 0 < A w p)
    (hlt : y t d w < y t d p) (h12 : x₁ ≠ x₂) (h1p : x₁ ≠ p) (h2p : x₂ ≠ p)
    (hA1 : 0 < A w x₁) (hA2 : 0 < A w x₂) :
    t w = true ∧ Leaf n A x₁ w ∧ Leaf n A x₂ w ∧ NbIn n A w [p, x₁, x₂] := by
  have b3 := bal3 h hw hp hx₁ hx₂ (Ne.symm h1p) (Ne.symm h2p) h12 hAp hA1 hA2
  cases htw : t w
  · exfalso
    have t1 := typ h hA1; have t2 := typ h hA2
    rw [htw] at t1 t2
    have := nbr_so h hsymm hw hx₁ hA1 t1
    have := nbr_so h hsymm hw hx₂ hA2 t2
    simp only [htw, Bool.false_eq_true, if_false] at b3; omega
  · simp only [htw, if_true, Nat.add_zero] at b3
    have t1 := typ h hA1; have t2 := typ h hA2
    rw [htw] at t1 t2
    have n1 := nbr_usp h hsymm hw hx₁ hA1 t1
    have n2 := nbr_usp h hsymm hw hx₂ hA2 t2
    have u1 := y_usp h hx₁ t1; have u2 := y_usp h hx₂ t2
    have leaf : ∀ x, x < n → 0 < A w x → t x = false → (x = x₁ ∨ x = x₂) →
        Leaf n A x w := by
      intro x hx hAx htx hxx j hj hA
      apply Classical.byContradiction; intro hne
      have hAx' : 0 < A x w := by rw [hsymm]; exact hAx
      have b2 := bal2 h hx hw hj (Ne.symm hne) hAx' hA
      simp only [htx, Bool.false_eq_true, if_false] at b2
      have := h.y_pos j hj
      rcases hxx with rfl | rfl <;> omega
    refine ⟨rfl, leaf x₁ hx₁ hA1 t1 (Or.inl rfl),
      leaf x₂ hx₂ hA2 t2 (Or.inr rfl), fun j hj hA => ?_⟩
    apply Classical.byContradiction; intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
    have b4 := bal4 h hw hp hx₁ hx₂ hj (Ne.symm h1p) (Ne.symm h2p) (Ne.symm hm.1) h12
      (Ne.symm hm.2.1) (Ne.symm hm.2.2) hAp hA1 hA2 hA
    simp only [htw, if_true, Nat.add_zero] at b4
    have tj := typ h hA; rw [htw] at tj
    have := nbr_usp h hsymm hw hj hA tj
    have := y_usp h hj tj
    omega

/-- Along a descending edge the labels keep decreasing. -/
theorem Q.desc_next (h : Q n A t d) {w p x : Nat} (hw : w < n) (hp : p < n) (hx : x < n)
    (hAp : 0 < A w p) (hlt : y t d w < y t d p) (hxp : x ≠ p) (hA : 0 < A w x) :
    y t d x < y t d w := by
  have := Q.conc h hw hx hp hxp hA hAp; omega

/-! ## End vertices of a plateau -/

/-- Exotic end (E1): `SO(8)` (`v`) with a leaf `USp(2)` (`x₁`) and a `USp(4)` (`x₂`) carrying
one further leaf `SO(4)` (`g`); besides `u`, these are all the neighbours. -/
def ExoticA (n : Nat) (A : Nat → Nat → Nat) (t : Nat → Bool) (d : Nat → Nat) (v u : Nat) :
    Prop :=
  t v = true ∧ y t d v = 6 ∧ ∃ x₁ x₂ g, x₁ < n ∧ x₂ < n ∧ g < n ∧ 0 < A v x₁ ∧ 0 < A v x₂ ∧
    0 < A x₂ g ∧ x₁ ≠ x₂ ∧ x₁ ≠ u ∧ x₂ ≠ u ∧ g ≠ v ∧ NbIn n A v [u, x₁, x₂] ∧
    Leaf n A x₁ v ∧ NbIn n A x₂ [v, g] ∧ Leaf n A g x₂ ∧
    t x₁ = false ∧ t x₂ = false ∧ t g = true ∧ y t d x₁ = 2 ∧ y t d x₂ = 4 ∧ y t d g = 2

/-- Exotic end (E2): `SO(8)` (`v`) with three leaves `USp(2)`; besides `u`, these are all the
neighbours. -/
def ExoticB (n : Nat) (A : Nat → Nat → Nat) (t : Nat → Bool) (d : Nat → Nat) (v u : Nat) :
    Prop :=
  t v = true ∧ y t d v = 6 ∧ ∃ x₁ x₂ x₃, x₁ < n ∧ x₂ < n ∧ x₃ < n ∧ 0 < A v x₁ ∧
    0 < A v x₂ ∧ 0 < A v x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧ x₁ ≠ u ∧ x₂ ≠ u ∧ x₃ ≠ u ∧
    NbIn n A v [u, x₁, x₂, x₃] ∧ Leaf n A x₁ v ∧ Leaf n A x₂ v ∧ Leaf n A x₃ v ∧
    t x₁ = false ∧ t x₂ = false ∧ t x₃ = false ∧
    y t d x₁ = 2 ∧ y t d x₂ = 2 ∧ y t d x₃ = 2

/-- The possible neighbourhoods of the end vertex `v` of a plateau (`u` its plateau
neighbour): (a) `v` is a leaf; (b) one further neighbour; (c) `v` is `SO` with two further
leaves; (E1), (E2). -/
def EndShape (n : Nat) (A : Nat → Nat → Nat) (t : Nat → Bool) (d : Nat → Nat) (v u : Nat) :
    Prop :=
  NbIn n A v [u] ∨
  (∃ x, x < n ∧ 0 < A v x ∧ x ≠ u ∧ NbIn n A v [u, x]) ∨
  (t v = true ∧ ∃ x₁ x₂, x₁ < n ∧ x₂ < n ∧ 0 < A v x₁ ∧ 0 < A v x₂ ∧ x₁ ≠ x₂ ∧ x₁ ≠ u ∧
    x₂ ≠ u ∧ NbIn n A v [u, x₁, x₂] ∧ Leaf n A x₁ v ∧ Leaf n A x₂ v) ∨
  ExoticA n A t d v u ∨ ExoticB n A t d v u

/-- The (E1) analysis: an `SO` end vertex with a leaf `x_l` and a non-leaf `x_n`. -/
theorem Q.exoticA_of (h : Q n A t d) (hsymm : ∀ i j, A i j = A j i) {v u xl xn g : Nat}
    (hv : v < n) (hu : u < n) (hxl : xl < n) (hxn : xn < n) (hg : g < n)
    (hAu : 0 < A v u) (he : y t d u = y t d v) (htv : t v = true)
    (hAl : 0 < A v xl) (hAn : 0 < A v xn) (hln : xl ≠ xn) (hlu : xl ≠ u) (hnu : xn ≠ u)
    (hAg : 0 < A xn g) (hgv : g ≠ v) :
    t xl = false ∧ t xn = false ∧ t g = true ∧ y t d v = 6 ∧ y t d xl = 2 ∧
      y t d xn = 4 ∧ y t d g = 2 ∧ NbIn n A xn [v, g] ∧ Leaf n A g xn := by
  have b3 := bal3 h hv hu hxl hxn (Ne.symm hlu) (Ne.symm hnu) hln hAu hAl hAn
  simp only [htv, if_true, Nat.add_zero] at b3
  have tl := typ h hAl; have tn := typ h hAn; rw [htv] at tl tn
  simp only [Bool.not_true] at tl tn
  have nl := nbr_usp h hsymm hv hxl hAl tl
  have ul := y_usp h hxl tl; have un := y_usp h hxn tn
  have hAn' : 0 < A xn v := by rw [hsymm]; exact hAn
  have b2n := bal2 h hxn hv hg (Ne.symm hgv) hAn' hAg
  simp only [tn, Bool.false_eq_true, if_false] at b2n
  have tg := typ h hAg; rw [tn] at tg; simp only [Bool.not_false] at tg
  have yg := h.y_pos g hg
  have hNb : NbIn n A xn [v, g] := by
    intro j hj hA
    apply Classical.byContradiction; intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
    have b3n := bal3 h hxn hv hg hj (Ne.symm hgv) (Ne.symm hm.1) (Ne.symm hm.2) hAn' hAg hA
    simp only [tn, Bool.false_eq_true, if_false] at b3n
    have := h.y_pos j hj
    omega
  have hL : Leaf n A g xn := by
    intro j hj hA
    apply Classical.byContradiction; intro hne
    have hAg' : 0 < A g xn := by rw [hsymm]; exact hAg
    have b2g := bal2 h hg hxn hj (Ne.symm hne) hAg' hA
    simp only [tg, if_true, Nat.add_zero] at b2g
    have tj := typ h hA; rw [tg] at tj; simp only [Bool.not_true] at tj
    have := y_usp h hj tj
    omega
  have ng := nbr_so h hsymm hxn hg hAg tg
  refine ⟨tl, tn, tg, ?_, ?_, ?_, ?_, hNb, hL⟩ <;> omega

theorem nbIn_swap {v u a b : Nat} (hN : NbIn n A v [u, a, b]) : NbIn n A v [u, b, a] := by
  intro j hj hA
  have := hN j hj hA
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
  omega

/-- **End vertices.** If `v` has a neighbour `u` of the same label `c` and all its other
neighbours have smaller labels, `v` is of one of the shapes (a), (b), (c), (E1), (E2); the
exotic ones force `c = 6`. -/
theorem Q.end_vertex (h : Q n A t d) (hsymm : ∀ i j, A i j = A j i) {v u : Nat} (hv : v < n)
    (hu : u < n) (hAu : 0 < A v u) (he : y t d u = y t d v)
    (hlt : ∀ j < n, 0 < A v j → j ≠ u → y t d j < y t d v) : EndShape n A t d v u := by
  by_cases e1 : ∃ x₁, x₁ < n ∧ 0 < A v x₁ ∧ x₁ ≠ u
  · obtain ⟨x₁, hx₁, hA1, h1u⟩ := e1
    by_cases e2 : ∃ x₂, x₂ < n ∧ 0 < A v x₂ ∧ x₂ ≠ u ∧ x₂ ≠ x₁
    · obtain ⟨x₂, hx₂, hA2, h2u, h21⟩ := e2
      have l1 := hlt x₁ hx₁ hA1 h1u; have l2 := hlt x₂ hx₂ hA2 h2u
      have b3 := bal3 h hv hu hx₁ hx₂ (Ne.symm h1u) (Ne.symm h2u) (Ne.symm h21) hAu hA1 hA2
      have htv : t v = true := by
        cases htv : t v
        · exfalso
          have t1 := typ h hA1; have t2 := typ h hA2; rw [htv] at t1 t2
          have := nbr_so h hsymm hv hx₁ hA1 t1
          have := nbr_so h hsymm hv hx₂ hA2 t2
          simp only [htv, Bool.false_eq_true, if_false] at b3; omega
        · rfl
      simp only [htv, if_true, Nat.add_zero] at b3
      have t1 := typ h hA1; have t2 := typ h hA2; rw [htv] at t1 t2
      simp only [Bool.not_true] at t1 t2
      have n1 := nbr_usp h hsymm hv hx₁ hA1 t1; have n2 := nbr_usp h hsymm hv hx₂ hA2 t2
      have u1 := y_usp h hx₁ t1; have u2 := y_usp h hx₂ t2
      by_cases e3 : ∃ x₃, x₃ < n ∧ 0 < A v x₃ ∧ x₃ ≠ u ∧ x₃ ≠ x₁ ∧ x₃ ≠ x₂
      · obtain ⟨x₃, hx₃, hA3, h3u, h31, h32⟩ := e3
        have t3 := typ h hA3; rw [htv] at t3; simp only [Bool.not_true] at t3
        have n3 := nbr_usp h hsymm hv hx₃ hA3 t3
        have u3 := y_usp h hx₃ t3
        have hNb : NbIn n A v [u, x₁, x₂, x₃] := by
          intro j hj hA
          apply Classical.byContradiction; intro hm
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
          have b5 := bal5 h hv hu hx₁ hx₂ hx₃ hj (Ne.symm h1u) (Ne.symm h2u) (Ne.symm h3u)
            (Ne.symm hm.1) (Ne.symm h21) (Ne.symm h31) (Ne.symm hm.2.1) (Ne.symm h32)
            (Ne.symm hm.2.2.1) (Ne.symm hm.2.2.2) hAu hA1 hA2 hA3 hA
          simp only [htv, if_true, Nat.add_zero] at b5
          have tj := typ h hA; rw [htv] at tj; simp only [Bool.not_true] at tj
          have := nbr_usp h hsymm hv hj hA tj
          have := y_usp h hj tj
          omega
        have b4 := bal4 h hv hu hx₁ hx₂ hx₃ (Ne.symm h1u) (Ne.symm h2u) (Ne.symm h3u)
          (Ne.symm h21) (Ne.symm h31) (Ne.symm h32) hAu hA1 hA2 hA3
        simp only [htv, if_true, Nat.add_zero] at b4
        have leaf : ∀ x, x < n → 0 < A v x → t x = false → y t d x = 2 → Leaf n A x v := by
          intro x hx hAx htx hyx j hj hA
          apply Classical.byContradiction; intro hne
          have hAx' : 0 < A x v := by rw [hsymm]; exact hAx
          have b2 := bal2 h hx hv hj (Ne.symm hne) hAx' hA
          simp only [htx, Bool.false_eq_true, if_false] at b2
          have := h.y_pos j hj
          omega
        have hc : y t d v = 6 := by omega
        have y1 : y t d x₁ = 2 := by omega
        have y2 : y t d x₂ = 2 := by omega
        have y3 : y t d x₃ = 2 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨htv, hc, x₁, x₂, x₃, hx₁, hx₂, hx₃, hA1, hA2,
          hA3, Ne.symm h21, Ne.symm h31, Ne.symm h32, h1u, h2u, h3u, hNb,
          leaf x₁ hx₁ hA1 t1 y1, leaf x₂ hx₂ hA2 t2 y2, leaf x₃ hx₃ hA3 t3 y3, t1, t2, t3,
          y1, y2, y3⟩)))
      · have hNb : NbIn n A v [u, x₁, x₂] := by
          intro j hj hA
          apply Classical.byContradiction; intro hm
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
          exact e3 ⟨j, hj, hA, hm.1, hm.2.1, hm.2.2⟩
        by_cases L1 : Leaf n A x₁ v <;> by_cases L2 : Leaf n A x₂ v
        · exact Or.inr (Or.inr (Or.inl ⟨htv, x₁, x₂, hx₁, hx₂, hA1, hA2, Ne.symm h21, h1u,
            h2u, hNb, L1, L2⟩))
        · obtain ⟨g, hg, hAg, hgv⟩ := exists_of_not_leaf L2
          obtain ⟨_, _, tg, hc, y1, y2, yg, hN2, hLg⟩ := Q.exoticA_of h hsymm hv hu hx₁ hx₂ hg
            hAu he htv hA1 hA2 (Ne.symm h21) h1u h2u hAg hgv
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨htv, hc, x₁, x₂, g, hx₁, hx₂, hg, hA1, hA2,
            hAg, Ne.symm h21, h1u, h2u, hgv, hNb, L1, hN2, hLg, t1, t2, tg, y1, y2, yg⟩)))
        · obtain ⟨g, hg, hAg, hgv⟩ := exists_of_not_leaf L1
          obtain ⟨_, _, tg, hc, y2, y1, yg, hN1, hLg⟩ := Q.exoticA_of h hsymm hv hu hx₂ hx₁ hg
            hAu he htv hA2 hA1 h21 h2u h1u hAg hgv
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨htv, hc, x₂, x₁, g, hx₂, hx₁, hg, hA2, hA1,
            hAg, h21, h2u, h1u, hgv, nbIn_swap hNb, L2, hN1, hLg, t2, t1, tg, y2, y1, yg⟩)))
        · exfalso
          obtain ⟨g₁, hg₁, hAg₁, hg₁v⟩ := exists_of_not_leaf L1
          obtain ⟨g₂, hg₂, hAg₂, hg₂v⟩ := exists_of_not_leaf L2
          have hA1' : 0 < A x₁ v := by rw [hsymm]; exact hA1
          have hA2' : 0 < A x₂ v := by rw [hsymm]; exact hA2
          have c1 := bal2 h hx₁ hv hg₁ (Ne.symm hg₁v) hA1' hAg₁
          have c2 := bal2 h hx₂ hv hg₂ (Ne.symm hg₂v) hA2' hAg₂
          simp only [t1, t2, Bool.false_eq_true, if_false] at c1 c2
          have := h.y_pos g₁ hg₁; have := h.y_pos g₂ hg₂
          omega
    · refine Or.inr (Or.inl ⟨x₁, hx₁, hA1, h1u, fun j hj hA => ?_⟩)
      apply Classical.byContradiction; intro hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
      exact e2 ⟨j, hj, hA, hm.1, hm.2⟩
  · refine Or.inl (fun j hj hA => ?_)
    apply Classical.byContradiction; intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    exact e1 ⟨j, hj, hA, hm⟩

/-! ## Global: every vertex of a quiver with a plateau -/

/-- Layers with a plateau label: increments are `≤ 0`, and a zero increment only occurs at
label `c`. -/
theorem lay_mono {S : Nat → Prop} (hsymm : ∀ i j, A i j = A j i) (Y : Nat → Nat) (c : Nat)
    (hS : ∀ z, S z → Y z = c)
    (hexit : ∀ z x, z < n → x < n → S z → ¬ S x → 0 < A z x → Y x ≤ Y z)
    (hconc : ∀ z x x', z < n → x < n → x' < n → x ≠ x' → 0 < A z x → 0 < A z x' →
      Y x + Y x' ≤ 2 * Y z) :
    ∀ j x z, x < n → z < n → ¬ Lay n A S j x → Lay n A S j z → 0 < A z x →
      Y x ≤ Y z ∧ (Y x = Y z → Y z = c) := by
  intro j
  induction j with
  | zero =>
      intro x z hx hz hnx hz' hA
      exact ⟨hexit z x hz hx hz' hnx hA, fun _ => hS z hz'⟩
  | succ j ih =>
      intro x z hx hz hnx hz' hA
      have hnz : ¬ Lay n A S j z := fun h => hnx (Or.inr ⟨z, hz, h, hA⟩)
      rcases hz' with h0 | ⟨z', hz'n, hz'L, hA'⟩
      · exact absurd h0 hnz
      · obtain ⟨e1, e2⟩ := ih z z' hz hz'n hnz hz'L hA'
        have hne : x ≠ z' := fun he => hnx (Or.inl (he ▸ hz'L))
        have e3 := hconc z x z' hz hx hz'n hne hA (by rw [hsymm]; exact hA')
        refine ⟨by omega, fun heq => ?_⟩
        have : Y z = Y z' := by omega
        have := e2 this; omega

theorem lay_wit {S : Nat → Prop} (hsymm : ∀ i j, A i j = A j i) (Y : Nat → Nat) (c : Nat)
    (hS : ∀ z, S z → Y z = c)
    (hexit : ∀ z x, z < n → x < n → S z → ¬ S x → 0 < A z x → Y x ≤ Y z)
    (hconc : ∀ z x x', z < n → x < n → x' < n → x ≠ x' → 0 < A z x → 0 < A z x' →
      Y x + Y x' ≤ 2 * Y z) :
    ∀ j x, x < n → Lay n A S j x →
      S x ∨ ∃ z, z < n ∧ 0 < A z x ∧ Y x ≤ Y z ∧ (Y x = Y z → Y z = c) := by
  intro j
  induction j with
  | zero => intro x _ h; exact Or.inl h
  | succ j ih =>
      intro x hx h
      by_cases hj : Lay n A S j x
      · exact ih x hx hj
      · rcases h with h | ⟨z, hz, hzL, hA⟩
        · exact absurd h hj
        · exact Or.inr ⟨z, hz, hA, lay_mono hsymm Y c hS hexit hconc j x z hx hz hj hzL hA⟩

/-- The descending shape of a vertex `x` with a neighbour `p` of larger label. -/
def DescShape (n : Nat) (A : Nat → Nat → Nat) (t : Nat → Bool) (x p : Nat) : Prop :=
  NbIn n A x [p] ∨ (∃ x', x' < n ∧ 0 < A x x' ∧ x' ≠ p ∧ NbIn n A x [p, x']) ∨
  (t x = true ∧ ∃ l₁ l₂, l₁ < n ∧ l₂ < n ∧ 0 < A x l₁ ∧ 0 < A x l₂ ∧ l₁ ≠ l₂ ∧ l₁ ≠ p ∧
    l₂ ≠ p ∧ NbIn n A x [p, l₁, l₂] ∧ Leaf n A l₁ x ∧ Leaf n A l₂ x)

/-- The three kinds of vertices of a quiver with a plateau of label `c`: trunk vertices
(label `c`, exactly two neighbours of label `c`, exact balance), descending vertices, and end
vertices (label `c`). -/
def VType (n : Nat) (A : Nat → Nat → Nat) (t : Nat → Bool) (d : Nat → Nat) (c x : Nat) :
    Prop :=
  (y t d x = c ∧ ∃ u₁ u₂, u₁ < n ∧ u₂ < n ∧ u₁ ≠ u₂ ∧ 0 < A x u₁ ∧ 0 < A x u₂ ∧
    y t d u₁ = c ∧ y t d u₂ = c ∧ NbIn n A x [u₁, u₂] ∧
    fsum n (fun j => A x j * d j) + cpd t x = 2 * d x + cmd t x) ∨
  (∃ p, p < n ∧ 0 < A x p ∧ y t d x < y t d p ∧
    (∀ j < n, 0 < A x j → j ≠ p → y t d j < y t d x) ∧ DescShape n A t x p) ∨
  (y t d x = c ∧ ∃ u, u < n ∧ 0 < A x u ∧ y t d u = c ∧
    (∀ j < n, 0 < A x j → j ≠ u → y t d j < c) ∧ EndShape n A t d x u)

theorem Q.desc_shape (h : Q n A t d) (hsymm : ∀ i j, A i j = A j i) {x p : Nat}
    (hx : x < n) (hp : p < n) (hAp : 0 < A x p) (hlt : y t d x < y t d p) :
    DescShape n A t x p := by
  by_cases e1 : ∃ x', x' < n ∧ 0 < A x x' ∧ x' ≠ p
  · obtain ⟨x', hx', hA', hne'⟩ := e1
    by_cases e2 : ∃ x'', x'' < n ∧ 0 < A x x'' ∧ x'' ≠ p ∧ x'' ≠ x'
    · obtain ⟨x'', hx'', hA'', h1, h2⟩ := e2
      obtain ⟨ht, L1, L2, hN⟩ := Q.desc_vertex h hsymm hx hp hx' hx'' hAp hlt (Ne.symm h2)
        hne' h1 hA' hA''
      exact Or.inr (Or.inr ⟨ht, x', x'', hx', hx'', hA', hA'', Ne.symm h2, hne', h1, hN, L1,
        L2⟩)
    · refine Or.inr (Or.inl ⟨x', hx', hA', hne', fun j hj hA => ?_⟩)
      apply Classical.byContradiction; intro hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
      exact e2 ⟨j, hj, hA, hm.1, hm.2⟩
  · refine Or.inl (fun j hj hA => ?_)
    apply Classical.byContradiction; intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    exact e1 ⟨j, hj, hA, hm⟩

/-- A vertex of label `c = max` with a neighbour of label `c` is a trunk or an end vertex. -/
theorem Q.level_c (h : Q n A t d) (hsymm : ∀ i j, A i j = A j i) {c x u : Nat}
    (hall : ∀ j < n, y t d j ≤ c) (hx : x < n) (hu : u < n) (hA : 0 < A x u)
    (hxc : y t d x = c) (huc : y t d u = c) : VType n A t d c x := by
  by_cases e : ∃ u', u' < n ∧ 0 < A x u' ∧ u' ≠ u ∧ y t d u' = c
  · obtain ⟨u', hu', hA', hne, hc'⟩ := e
    obtain ⟨hN, hex⟩ := Q.trunk_vertex h hx hu hu' (Ne.symm hne) hA hA' (by omega) (by omega)
    exact Or.inl ⟨hxc, u, u', hu, hu', Ne.symm hne, hA, hA', huc, hc', hN, hex⟩
  · have hlt : ∀ j < n, 0 < A x j → j ≠ u → y t d j < c := by
      intro j hj hAj hne
      have := hall j hj
      rcases Nat.lt_or_ge (y t d j) c with h1 | h1
      · exact h1
      · exact absurd ⟨j, hj, hAj, hne, by omega⟩ e
    exact Or.inr (Or.inr ⟨hxc, u, hu, hA, huc, hlt,
      Q.end_vertex h hsymm hx hu hA (by omega) (by rw [hxc]; exact hlt)⟩)

/-- **Plateau classification.** In a connected SO–USp quiver with a plateau `x₀ – x₁ – x₂`
of label `c`, every label is `≤ c` and every vertex is a trunk, descending or end vertex. -/
theorem Q.plateau_classification (h : Q n A t d) (hsymm : ∀ i j, A i j = A j i)
    (hsupp : Supported n A) (hconn : Connected n A) {x₀ x₁ x₂ : Nat} (hx₀ : x₀ < n)
    (hx₁ : x₁ < n) (hx₂ : x₂ < n) (h02 : x₀ ≠ x₂) (hA0 : 0 < A x₁ x₀) (hA2 : 0 < A x₁ x₂)
    (e0 : y t d x₀ = y t d x₁) (e2 : y t d x₂ = y t d x₁) :
    (∀ x < n, y t d x ≤ y t d x₁) ∧ ∀ x < n, VType n A t d (y t d x₁) x := by
  let S : Nat → Prop := fun v => v = x₀ ∨ v = x₁ ∨ v = x₂
  have hS : ∀ z, S z → y t d z = y t d x₁ := by
    intro z hz; rcases hz with rfl | rfl | rfl <;> omega
  have hN1 := (Q.trunk_vertex h hx₁ hx₀ hx₂ h02 hA0 hA2 e0 e2).1
  have hexit : ∀ z x, z < n → x < n → S z → ¬ S x → 0 < A z x → y t d x ≤ y t d z := by
    intro z x hz hx hSz hSx hA
    have hx1 : x ≠ x₁ := fun he => hSx (Or.inr (Or.inl he))
    rcases hSz with rfl | rfl | rfl
    · have := Q.conc h hz hx hx₁ hx1 hA (by rw [hsymm]; exact hA0); omega
    · exfalso; have := hN1 x hx hA
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl
      · exact hSx (Or.inl rfl)
      · exact hSx (Or.inr (Or.inr rfl))
    · have := Q.conc h hz hx hx₁ hx1 hA (by rw [hsymm]; exact hA2); omega
  have hconc : ∀ z x x', z < n → x < n → x' < n → x ≠ x' → 0 < A z x → 0 < A z x' →
      y t d x + y t d x' ≤ 2 * y t d z :=
    fun z x x' hz hx hx' hne h1 h2 => Q.conc h hz hx hx' hne h1 h2
  have hall : ∀ x < n, y t d x ≤ y t d x₁ :=
    layer_bound (S := S) hsymm hsupp hconn hx₁ (Or.inr (Or.inl rfl)) (y t d) _ hexit hconc
      (fun z _ hz => Nat.le_of_eq (hS z hz))
  refine ⟨hall, fun x hx => ?_⟩
  by_cases hSx : S x
  · rcases hSx with rfl | rfl | rfl
    · exact Q.level_c h hsymm hall hx hx₁ (by rw [hsymm]; exact hA0) e0 rfl
    · exact Q.level_c h hsymm hall hx hx₀ hA0 rfl e0
    · exact Q.level_c h hsymm hall hx hx₁ (by rw [hsymm]; exact hA2) e2 rfl
  · obtain ⟨j, hj⟩ := lay_reach (S := S) hsupp (hconn x₁ x hx₁ hx) (Or.inr (Or.inl rfl))
    rcases lay_wit hsymm (y t d) _ hS hexit hconc j x hx hj with h0 | ⟨z, hz, hA, hle, heq⟩
    · exact absurd h0 hSx
    · have hA' : 0 < A x z := by rw [hsymm]; exact hA
      rcases Nat.lt_or_ge (y t d x) (y t d z) with hlt | hge
      · refine Or.inr (Or.inl ⟨z, hz, hA', hlt, fun j hj hAj hne => ?_,
          Q.desc_shape h hsymm hx hz hA' hlt⟩)
        exact Q.desc_next h hx hz hj hA' hlt hne hAj
      · have hzc := heq (by omega)
        exact Q.level_c h hsymm hall hx hz hA' (by omega) hzc

/-! ## Quivers made of paths and two-leaf forks contain no non-isomorphic `D̃`, `Ẽ` -/

/-- At most three neighbours, and two leaves among any three distinct neighbours. -/
def Forky (n : Nat) (A : Nat → Nat → Nat) (x : Nat) : Prop :=
  (∀ a b c e, a < n → b < n → c < n → e < n → a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e →
    c ≠ e → 0 < A x a → 0 < A x b → 0 < A x c → 0 < A x e → False) ∧
  (∀ a b c, a < n → b < n → c < n → a ≠ b → a ≠ c → b ≠ c → 0 < A x a → 0 < A x b →
    0 < A x c → (Leaf n A a x ∧ Leaf n A b x) ∨ (Leaf n A a x ∧ Leaf n A c x) ∨
      (Leaf n A b x ∧ Leaf n A c x))

theorem forky_two {x p q : Nat} (hN : NbIn n A x [p, q]) : Forky n A x := by
  have three : ∀ a b c, a < n → b < n → c < n → a ≠ b → a ≠ c → b ≠ c → 0 < A x a →
      0 < A x b → 0 < A x c → False := by
    intro a b c ha hb hc hab hac hbc h1 h2 h3
    have e1 := hN a ha h1; have e2 := hN b hb h2; have e3 := hN c hc h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at e1 e2 e3
    omega
  exact ⟨fun a b c _ ha hb hc _ hab hac _ hbc _ _ h1 h2 h3 _ =>
    three a b c ha hb hc hab hac hbc h1 h2 h3,
    fun a b c ha hb hc hab hac hbc h1 h2 h3 => absurd (three a b c ha hb hc hab hac hbc h1 h2 h3)
      id⟩

theorem forky_one {x p : Nat} (hN : NbIn n A x [p]) : Forky n A x :=
  forky_two (p := p) (q := p) (fun j hj hA => by
    have := hN j hj hA; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    exact Or.inl this)

theorem forky_fork {x p l₁ l₂ : Nat} (hN : NbIn n A x [p, l₁, l₂]) (L1 : Leaf n A l₁ x)
    (L2 : Leaf n A l₂ x) : Forky n A x := by
  have hl : ∀ z, (z = l₁ ∨ z = l₂) → Leaf n A z x := by
    rintro z (rfl | rfl) <;> assumption
  refine ⟨fun a b c e ha hb hc he hab hac hae hbc hbe hce h1 h2 h3 h4 => ?_,
    fun a b c ha hb hc hab hac hbc h1 h2 h3 => ?_⟩
  · have e1 := hN a ha h1; have e2 := hN b hb h2; have e3 := hN c hc h3
    have e4 := hN e he h4
    simp only [List.mem_cons, List.not_mem_nil, or_false] at e1 e2 e3 e4
    omega
  · have e1 := hN a ha h1; have e2 := hN b hb h2; have e3 := hN c hc h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at e1 e2 e3
    by_cases hap : a = p
    · exact Or.inr (Or.inr ⟨hl b (by omega), hl c (by omega)⟩)
    · by_cases hbp : b = p
      · exact Or.inr (Or.inl ⟨hl a (by omega), hl c (by omega)⟩)
      · exact Or.inl ⟨hl a (by omega), hl b (by omega)⟩

/-- Every vertex of a quiver with a plateau is `Forky`, or an end vertex with an exotic end. -/
theorem forky_or {c x : Nat} (hv : VType n A t d c x) :
    Forky n A x ∨ (y t d x = c ∧ ∃ u, u < n ∧ 0 < A x u ∧ y t d u = c ∧
      (ExoticA n A t d x u ∨ ExoticB n A t d x u)) := by
  rcases hv with ⟨_, u₁, u₂, -, -, -, -, -, -, -, hN, -⟩ | ⟨p, -, -, -, -, hD⟩ |
    ⟨hc, u, hu, hAu, huc, -, hE⟩
  · exact Or.inl (forky_two hN)
  · rcases hD with hN | ⟨x', -, -, -, hN⟩ | ⟨-, l₁, l₂, -, -, -, -, -, -, -, hN, L1, L2⟩
    · exact Or.inl (forky_one hN)
    · exact Or.inl (forky_two hN)
    · exact Or.inl (forky_fork hN L1 L2)
  · rcases hE with hN | ⟨x', -, -, -, hN⟩ | ⟨-, l₁, l₂, -, -, -, -, -, -, -, hN, L1, L2⟩ |
      hX | hX
    · exact Or.inl (forky_one hN)
    · exact Or.inl (forky_two hN)
    · exact Or.inl (forky_fork hN L1 L2)
    · exact Or.inr ⟨hc, u, hu, hAu, huc, Or.inl hX⟩
    · exact Or.inr ⟨hc, u, hu, hAu, huc, Or.inr hX⟩

/-- A simple graph has a neighbour outside any list shorter than the degree. -/
theorem extra_nbr (hs1 : ∀ i j, A i j ≤ 1) {x : Nat} (l : List Nat) (hnd : l.Nodup)
    (hlt : ∀ v ∈ l, v < n) (hdeg : l.length + 1 ≤ deg n A x) :
    ∃ w, w < n ∧ 0 < A x w ∧ w ∉ l := by
  apply Classical.byContradiction; intro hc
  have hz : ∀ j < n, (if j ∈ l then 0 else A x j) = 0 := by
    intro j hj
    by_cases hm : j ∈ l
    · rw [if_pos hm]
    · rw [if_neg hm]
      rcases Nat.eq_zero_or_pos (A x j) with h0 | h0
      · exact h0
      · exact absurd ⟨j, hj, h0, hm⟩ hc
  have hsplit := lsum_add_fsum_compl n l hnd hlt (fun j => A x j)
  rw [fsum_congr n hz, fsum_zero_fun] at hsplit
  have e : lsum (l.map (fun j => A x j)) ≤ lsum (l.map (fun _ => 1)) :=
    lsum_map_le l (fun v _ => hs1 x v)
  rw [lsum_length] at e
  have : deg n A x = fsum n (fun j => A x j) := rfl
  omega

theorem emb_ne (hemb : Embeds n A P vs) {a b : Nat} (ha : a < P.m) (hb : b < P.m)
    (hab : a ≠ b) : vs.getD a 0 ≠ vs.getD b 0 := fun he => hab (emb_inj hemb ha hb he)

theorem emb_adj (hemb : Embeds n A P vs) {a b : Nat} (ha : a < P.m) (hb : b < P.m)
    (hP : P.adj a b = 1) : 0 < A (vs.getD a 0) (vs.getD b 0) := by
  have := hemb.2.2.2 a b ha hb; omega

/-- The centre of an embedded `Ẽ₇`/`Ẽ₈`: three neighbours `φ c₁, φ c₂, φ c₃`, of which
`φ c₂` and `φ c₃` are adjacent to further pattern vertices. -/
theorem centre_contra {P : Pattern} {vs : List Nat} (hemb : Embeds n A P vs)
    (hfk : ∀ x < n, Forky n A x) {o c₁ c₂ c₃ e₂ e₃ : Nat}
    (hm : o < P.m ∧ c₁ < P.m ∧ c₂ < P.m ∧ c₃ < P.m ∧ e₂ < P.m ∧ e₃ < P.m)
    (hd : o ≠ c₁ ∧ o ≠ c₂ ∧ o ≠ c₃ ∧ c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧ e₂ ≠ o ∧ e₃ ≠ o)
    (ha : P.adj o c₁ = 1 ∧ P.adj o c₂ = 1 ∧ P.adj o c₃ = 1 ∧ P.adj c₂ e₂ = 1 ∧
      P.adj c₃ e₃ = 1) : False := by
  obtain ⟨ho, h1, h2, h3, he2, he3⟩ := hm
  obtain ⟨d1, d2, d3, d12, d13, d23, de2, de3⟩ := hd
  obtain ⟨a1, a2, a3, a4, a5⟩ := ha
  have hf := (hfk _ (emb_lt hemb ho)).2 _ _ _ (emb_lt hemb h1) (emb_lt hemb h2)
    (emb_lt hemb h3) (emb_ne hemb h1 h2 d12) (emb_ne hemb h1 h3 d13) (emb_ne hemb h2 h3 d23)
    (emb_adj hemb ho h1 a1) (emb_adj hemb ho h2 a2) (emb_adj hemb ho h3 a3)
  have n2 := not_leaf (emb_lt hemb he2) (emb_adj hemb h2 he2 a4) (emb_ne hemb he2 ho de2)
  have n3 := not_leaf (emb_lt hemb he3) (emb_adj hemb h3 he3 a5) (emb_ne hemb he3 ho de3)
  rcases hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
  · exact n2 h
  · exact n3 h
  · exact n2 h


/-- The `D̃_{L+4}` case (`L ≥ 2`) of `Q.iso_of_forks`. -/
theorem dtilde_contra (h : Q n A t d) (hsymm : ∀ i j, A i j = A j i)
    (hsupp : Supported n A) (hconn : Connected n A) (hs1 : ∀ i j, A i j ≤ 1)
    (hfk : ∀ x < n, Forky n A x) {L : Nat} (hL2 : 2 ≤ L) {vs : List Nat}
    (hemb : Embeds n A (dtilde L) vs) (hni : ¬ IsoTo n A (dtilde L) vs) : False := by
  have hm : (dtilde L).m = L + 5 := rfl
  let φ : Nat → Nat := fun a => vs.getD a 0
  have hl : ∀ a, a < L + 5 → φ a < n := fun a ha => emb_lt hemb (by rw [hm]; exact ha)
  have hne : ∀ a b, a < L + 5 → b < L + 5 → a ≠ b → φ a ≠ φ b :=
    fun a b ha hb hab => emb_ne hemb (by rw [hm]; exact ha) (by rw [hm]; exact hb) hab
  have hA : ∀ a b, a < L + 5 → b < L + 5 → Graph.DAdj L a b → 0 < A (φ a) (φ b) := by
    intro a b ha hb hD
    apply emb_adj hemb (by rw [hm]; exact ha) (by rw [hm]; exact hb)
    rw [Graph.dtilde_adj, if_pos hD]
  have nl : ∀ a b e, a < L + 5 → b < L + 5 → e < L + 5 → Graph.DAdj L a e → e ≠ b →
      ¬ Leaf n A (φ a) (φ b) := fun a b e ha hb he hD heb =>
    not_leaf (hl e he) (hA a e ha he hD) (hne e b he hb heb)
  -- the four leaves of the pattern are leaves of the quiver
  have br : ∀ o i c₁ c₂, o < L + 5 → i < L + 5 → c₁ < L + 5 → c₂ < L + 5 → o ≠ i →
      o ≠ c₁ → o ≠ c₂ → i ≠ c₁ → i ≠ c₂ → c₁ ≠ c₂ → Graph.DAdj L o i → Graph.DAdj L o c₁ →
      Graph.DAdj L o c₂ → ¬ Leaf n A (φ i) (φ o) →
      Leaf n A (φ c₁) (φ o) ∧ Leaf n A (φ c₂) (φ o) := by
    intro o i c₁ c₂ ho hi h1 h2 _ _ _ hi1 hi2 h12 hDi hD1 hD2 hnl
    rcases (hfk _ (hl o ho)).2 _ _ _ (hl i hi) (hl c₁ h1) (hl c₂ h2) (hne i c₁ hi h1 hi1)
      (hne i c₂ hi h2 hi2) (hne c₁ c₂ h1 h2 h12) (hA o i ho hi hDi) (hA o c₁ ho h1 hD1)
      (hA o c₂ ho h2 hD2) with ⟨h', _⟩ | ⟨h', _⟩ | hh
    · exact absurd h' hnl
    · exact absurd h' hnl
    · exact hh
  have B0 := br 0 1 (L + 1) (L + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold Graph.DAdj; omega)
    (by unfold Graph.DAdj; omega) (by unfold Graph.DAdj; omega)
    (nl 1 0 2 (by omega) (by omega) (by omega) (by unfold Graph.DAdj; omega) (by omega))
  have BL := br L (L - 1) (L + 3) (L + 4) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by unfold Graph.DAdj; omega) (by unfold Graph.DAdj; omega) (by unfold Graph.DAdj; omega)
    (nl (L - 1) L (L - 2) (by omega) (by omega) (by omega) (by unfold Graph.DAdj; omega)
      (by omega))
  -- the vertex with an extra neighbour
  obtain ⟨a, ha, -, hZ, -, -⟩ := core_data h hsymm hsupp hconn (nbD_ok hL2)
    (by rw [hm]; omega) hemb hni
  rw [hm] at ha
  unfold LZ at hZ
  obtain ⟨w, hw, hAw, hwl⟩ := extra_nbr hs1 (x := φ a) ((nbD L a).map φ)
    (nb_nodup hemb (nbD_ok hL2) (by rw [hm]; exact ha))
    (nb_lt hemb (nbD_ok hL2) (by rw [hm]; exact ha))
    (by rw [List.length_map]; show (nbD L a).length + 1 ≤ deg n A (vs.getD a 0); omega)
  have hwne : ∀ c, c ∈ nbD L a → w ≠ φ c := fun c hc he =>
    hwl (he ▸ List.mem_map_of_mem hc)
  have four : ∀ o c₁ c₂ c₃, o < L + 5 → c₁ < L + 5 → c₂ < L + 5 → c₃ < L + 5 →
      c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ → Graph.DAdj L o c₁ → Graph.DAdj L o c₂ →
      Graph.DAdj L o c₃ → 0 < A (φ o) w → w ≠ φ c₁ → w ≠ φ c₂ → w ≠ φ c₃ → False := by
    intro o c₁ c₂ c₃ ho h1 h2 h3 h12 h13 h23 hD1 hD2 hD3 hAw w1 w2 w3
    exact (hfk _ (hl o ho)).1 _ _ _ _ (hl c₁ h1) (hl c₂ h2) (hl c₃ h3) hw
      (hne c₁ c₂ h1 h2 h12) (hne c₁ c₃ h1 h3 h13) (Ne.symm w1) (hne c₂ c₃ h2 h3 h23)
      (Ne.symm w2) (Ne.symm w3) (hA o c₁ ho h1 hD1) (hA o c₂ ho h2 hD2) (hA o c₃ ho h3 hD3) hAw
  by_cases a0 : a = 0
  · subst a0
    have hnb : nbD L 0 = [1, L + 1, L + 2] := by unfold nbD; simp
    exact four 0 1 (L + 1) (L + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by unfold Graph.DAdj; omega) (by unfold Graph.DAdj; omega)
      (by unfold Graph.DAdj; omega) hAw (hwne 1 (by rw [hnb]; simp))
      (hwne (L + 1) (by rw [hnb]; simp)) (hwne (L + 2) (by rw [hnb]; simp))
  by_cases aL : a = L
  · subst aL
    have hnb : nbD a a = [a - 1, a + 3, a + 4] := by
      unfold nbD; rw [if_neg a0, if_neg (by omega), if_pos rfl]
    exact four a (a - 1) (a + 3) (a + 4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by unfold Graph.DAdj; omega)
      (by unfold Graph.DAdj; omega) (by unfold Graph.DAdj; omega) hAw
      (hwne (a - 1) (by rw [hnb]; simp)) (hwne (a + 3) (by rw [hnb]; simp))
      (hwne (a + 4) (by rw [hnb]; simp))
  by_cases aP : a < L
  · -- an interior path vertex: `φ (a ± 1)` are not leaves
    have hnb : nbD L a = [a - 1, a + 1] := by
      unfold nbD; rw [if_neg a0, if_pos aP]
    have w1 := hwne (a - 1) (by rw [hnb]; simp)
    have w2 := hwne (a + 1) (by rw [hnb]; simp)
    have hD1 : Graph.DAdj L a (a - 1) := by unfold Graph.DAdj; omega
    have hD2 : Graph.DAdj L a (a + 1) := by unfold Graph.DAdj; omega
    have n1 : ¬ Leaf n A (φ (a - 1)) (φ a) := by
      by_cases a1 : a = 1
      · exact nl (a - 1) a (L + 1) (by omega) (by omega) (by omega)
          (by unfold Graph.DAdj; omega) (by omega)
      · exact nl (a - 1) a (a - 2) (by omega) (by omega) (by omega)
          (by unfold Graph.DAdj; omega) (by omega)
    have n2 : ¬ Leaf n A (φ (a + 1)) (φ a) := by
      by_cases a1 : a + 1 = L
      · exact nl (a + 1) a (L + 3) (by omega) (by omega) (by omega)
          (by unfold Graph.DAdj; omega) (by omega)
      · exact nl (a + 1) a (a + 2) (by omega) (by omega) (by omega)
          (by unfold Graph.DAdj; omega) (by omega)
    rcases (hfk _ (hl a (by omega))).2 _ _ _ (hl (a - 1) (by omega)) (hl (a + 1) (by omega)) hw
      (hne _ _ (by omega) (by omega) (by omega)) (Ne.symm w1) (Ne.symm w2)
      (hA a (a - 1) (by omega) (by omega) hD1) (hA a (a + 1) (by omega) (by omega) hD2) hAw
      with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · exact n1 h'
    · exact n1 h'
    · exact n2 h'
  · -- a pattern leaf: its image is a quiver leaf
    by_cases aB : a ≤ L + 2
    · have hnb : nbD L a = [0] := by
        unfold nbD; rw [if_neg a0, if_neg aP, if_neg aL, if_pos aB]
      have hw0 := hwne 0 (by rw [hnb]; simp)
      rcases (show a = L + 1 ∨ a = L + 2 by omega) with rfl | rfl
      · exact hw0 (B0.1 w hw hAw)
      · exact hw0 (B0.2 w hw hAw)
    · have hnb : nbD L a = [L] := by
        unfold nbD; rw [if_neg a0, if_neg aP, if_neg aL, if_neg aB]
      have hwL := hwne L (by rw [hnb]; simp)
      rcases (show a = L + 3 ∨ a = L + 4 by omega) with rfl | rfl
      · exact hwL (BL.1 w hw hAw)
      · exact hwL (BL.2 w hw hAw)

/-- **No non-isomorphic `D̃`/`Ẽ` in a quiver of paths and two-leaf forks.** -/
theorem Q.iso_of_forks (h : Q n A t d) (hsymm : ∀ i j, A i j = A j i)
    (hsupp : Supported n A) (hconn : Connected n A) (hs1 : ∀ i j, A i j ≤ 1)
    (hfk : ∀ x < n, Forky n A x) {P : Pattern} {vs : List Nat}
    (hP : (∃ L, P = dtilde L) ∨ P = e6t ∨ P = e7t ∨ P = e8t) (hemb : Embeds n A P vs) :
    IsoTo n A P vs := by
  apply Classical.byContradiction; intro hni
  rcases hP with ⟨L, rfl⟩ | rfl | rfl | rfl
  · rcases Nat.mod_two_eq_zero_or_one L with hev | hodd
    · rcases (show L = 0 ∨ 2 ≤ L by omega) with rfl | hL2
      · have hm : (dtilde 0).m = 5 := rfl
        have hA : ∀ b, b < 5 → b ≠ 0 → 0 < A (vs.getD 0 0) (vs.getD b 0) := by
          intro b hb hb0
          apply emb_adj hemb (by rw [hm]; decide) (by rw [hm]; exact hb)
          rw [Graph.dtilde_adj, if_pos (by unfold Graph.DAdj; omega)]
        have hl : ∀ b, b < 5 → vs.getD b 0 < n := fun b hb => emb_lt hemb (by rw [hm]; exact hb)
        have hne : ∀ a b, a < 5 → b < 5 → a ≠ b → vs.getD a 0 ≠ vs.getD b 0 :=
          fun a b ha hb hab => emb_ne hemb (by rw [hm]; exact ha) (by rw [hm]; exact hb) hab
        exact (hfk _ (hl 0 (by decide))).1 _ _ _ _ (hl 1 (by decide)) (hl 2 (by decide))
          (hl 3 (by decide)) (hl 4 (by decide)) (hne 1 2 (by decide) (by decide) (by decide))
          (hne 1 3 (by decide) (by decide) (by decide)) (hne 1 4 (by decide) (by decide) (by decide))
          (hne 2 3 (by decide) (by decide) (by decide)) (hne 2 4 (by decide) (by decide) (by decide))
          (hne 3 4 (by decide) (by decide) (by decide)) (hA 1 (by decide) (by decide))
          (hA 2 (by decide) (by decide)) (hA 3 (by decide) (by decide))
          (hA 4 (by decide) (by decide))
      · exact dtilde_contra h hsymm hsupp hconn hs1 hfk hL2 hemb hni
    · exact hni (h.dtilde_odd_rigid hsupp hconn hodd hemb).1
  · exact hni (h.e6t_rigid hsupp hconn hemb).1
  · exact centre_contra hemb hfk (o := 0) (c₁ := 1) (c₂ := 2) (c₃ := 5) (e₂ := 3) (e₃ := 6)
      (by decide) (by decide) (by decide)
  · exact centre_contra hemb hfk (o := 0) (c₁ := 1) (c₂ := 2) (c₃ := 4) (e₂ := 3) (e₃ := 5)
      (by decide) (by decide) (by decide)

/-! ## Main theorems -/

/-- In the non-Dynkin case there are no multiple edges (a double edge is a rigid `Ã₁`). -/
theorem Q.simple_of_core (h : Q n A t d) (hsymm : ∀ i j, A i j = A j i)
    (hsupp : Supported n A) (hconn : Connected n A) {P : Pattern} {vs : List Nat}
    (hP3 : 3 ≤ P.m) (hemb : Embeds n A P vs) : ∀ i j, A i j ≤ 1 := by
  intro i j
  apply Classical.byContradiction; intro hc
  have hA : 0 < A i j := by omega
  have hij : i ≠ j := fun he => by subst he; have := h.loop0 i; omega
  have hi := (hsupp i j hA).1; have hj := (hsupp i j hA).2
  have hcyc : Embeds n A (cycle 2) [i, j] := by
    refine ⟨rfl, by simp [hij], by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption,
      fun a b ha hb => ?_⟩
    have ha' : a = 0 ∨ a = 1 := by show a = 0 ∨ a = 1; have : a < 2 := ha; omega
    have hb' : b = 0 ∨ b = 1 := by show b = 0 ∨ b = 1; have : b < 2 := hb; omega
    have e01 : (cycle 2).adj 0 1 = 2 := by decide
    have e10 : (cycle 2).adj 1 0 = 2 := by decide
    have e00 : (cycle 2).adj 0 0 = 0 := by decide
    have e11 : (cycle 2).adj 1 1 = 0 := by decide
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · rw [e00]; exact Nat.zero_le _
    · rw [e01]; show 2 ≤ A i j; omega
    · rw [e10]; show 2 ≤ A j i; rw [hsymm]; omega
    · rw [e11]; exact Nat.zero_le _
  have hiso := (h.cycle_rigid hsupp hconn (by decide) hcyc).1
  have hall := hiso.2.2.2.1
  have m0 := hall _ (emb_lt hemb (show 0 < P.m by omega))
  have m1 := hall _ (emb_lt hemb (show 1 < P.m by omega))
  have m2 := hall _ (emb_lt hemb (show 2 < P.m by omega))
  have d01 := emb_ne hemb (show 0 < P.m by omega) (show 1 < P.m by omega) (by decide)
  have d02 := emb_ne hemb (show 0 < P.m by omega) (show 2 < P.m by omega) (by decide)
  have d12 := emb_ne hemb (show 1 < P.m by omega) (show 2 < P.m by omega) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m0 m1 m2
  omega

theorem core_m {P : Pattern} (hP : (∃ L, P = dtilde L) ∨ P = e6t ∨ P = e7t ∨ P = e8t) :
    3 ≤ P.m := by
  rcases hP with ⟨L, rfl⟩ | rfl | rfl | rfl
  · show 3 ≤ L + 5; omega
  all_goals decide

/-- **Non-Dynkin SO–USp quivers with a plateau: `SO(8)–USp(6)` trunks with finitely many
ends.** Let a non-cycle affine diagram embed non-isomorphically in a connected SO–USp quiver
and let `x₁` have two distinct neighbours `x₀, x₂` of its own label. Then this label is `6`
(`SO(8)`, `USp(6)`), every label is `≤ 6`, every vertex is a trunk vertex (label `6`, exactly
two neighbours of label `6`, exact balance), a descending vertex (`DescShape`) or an end
vertex of label `6` (`EndShape`), and some end vertex carries an exotic end (E1) or (E2). -/
theorem sousp_nondynkin_trunk (h : Q n A t d) (hsymm : ∀ i j, A i j = A j i)
    (hsupp : Supported n A) (hconn : Connected n A) {P : Pattern} {vs : List Nat}
    (hP : (∃ L, P = dtilde L) ∨ P = e6t ∨ P = e7t ∨ P = e8t) (hemb : Embeds n A P vs)
    (hni : ¬ IsoTo n A P vs) {x₀ x₁ x₂ : Nat} (hx₀ : x₀ < n) (hx₁ : x₁ < n) (hx₂ : x₂ < n)
    (h02 : x₀ ≠ x₂) (hA0 : 0 < A x₁ x₀) (hA2 : 0 < A x₁ x₂) (e0 : y t d x₀ = y t d x₁)
    (e2 : y t d x₂ = y t d x₁) :
    y t d x₁ = 6 ∧ (∀ x < n, y t d x ≤ 6) ∧ (∀ x < n, VType n A t d 6 x) ∧
      ∃ v u, v < n ∧ u < n ∧ 0 < A v u ∧ y t d u = 6 ∧
        (ExoticA n A t d v u ∨ ExoticB n A t d v u) := by
  obtain ⟨hall, hvt⟩ := Q.plateau_classification h hsymm hsupp hconn hx₀ hx₁ hx₂ h02 hA0 hA2
    e0 e2
  have hs1 := Q.simple_of_core h hsymm hsupp hconn (core_m hP) hemb
  by_cases hf : ∀ x < n, Forky n A x
  · exact absurd (Q.iso_of_forks h hsymm hsupp hconn hs1 hf hP hemb) hni
  · obtain ⟨x, hx, hnf⟩ : ∃ x, x < n ∧ ¬ Forky n A x := by
      apply Classical.byContradiction; intro hc; apply hf
      intro x hx
      exact Classical.byContradiction (fun hn => hc ⟨x, hx, hn⟩)
    rcases forky_or (hvt x hx) with hF | ⟨hxc, u, hu, hAu, huc, hX⟩
    · exact absurd hF hnf
    · have h6 : y t d x = 6 := by rcases hX with hX | hX <;> exact hX.2.1
      have hc : y t d x₁ = 6 := by omega
      rw [hc] at hall hvt huc
      exact ⟨hc, hall, hvt, x, u, hx, hu, hAu, huc, hX⟩

/-! ## Without a plateau: bounded radius -/

theorem exists_max (f : Nat → Nat) : ∀ n, 0 < n → ∃ z, z < n ∧ ∀ x < n, f x ≤ f z := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
      intro _
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨0, by omega, fun x hx => by rw [show x = 0 by omega]; exact Nat.le_refl _⟩
      · obtain ⟨z, hz, hmax⟩ := ih hn
        by_cases hle : f n ≤ f z
        · exact ⟨z, by omega, fun x hx => by
            rcases (show x < n ∨ x = n by omega) with h | rfl
            · exact hmax x h
            · exact hle⟩
        · exact ⟨n, by omega, fun x hx => by
            rcases (show x < n ∨ x = n by omega) with h | rfl
            · have := hmax x h; omega
            · exact Nat.le_refl _⟩

theorem lay_le {S : Nat → Prop} {x : Nat} : ∀ {j k}, j ≤ k → Lay n A S j x → Lay n A S k x := by
  intro j k hjk hj
  induction k with
  | zero => rw [show j = 0 by omega] at hj; exact hj
  | succ k ih =>
      rcases (show j = k + 1 ∨ j ≤ k by omega) with rfl | h
      · exact hj
      · exact Or.inl (ih h)

theorem first_layer {S : Nat → Prop} {x m : Nat} :
    ∀ j, Lay n A S j x → ¬ Lay n A S m x → ∃ k, m ≤ k ∧ ¬ Lay n A S k x ∧ Lay n A S (k + 1) x := by
  intro j
  induction j with
  | zero => intro h hm; exact absurd (lay_le (Nat.zero_le m) h) hm
  | succ j ih =>
      intro h hm
      by_cases hj : Lay n A S j x
      · exact ih hj hm
      · refine ⟨j, ?_, hj, h⟩
        apply Classical.byContradiction; intro hlt
        exact hm (lay_le (show j + 1 ≤ m by omega) h)

/-- **No plateau ⇒ bounded radius.** In a connected SO–USp quiver without a plateau, every
vertex lies within distance `y z + 1` of a vertex `z` of maximal label (labels drop strictly
from the second layer on). -/
theorem Q.no_plateau_radius (h : Q n A t d) (hsymm : ∀ i j, A i j = A j i)
    (hsupp : Supported n A) (hconn : Connected n A) (hn : 0 < n)
    (hnp : ∀ x₀ x₁ x₂, x₀ < n → x₁ < n → x₂ < n → x₀ ≠ x₂ → 0 < A x₁ x₀ → 0 < A x₁ x₂ →
      y t d x₀ = y t d x₁ → y t d x₂ = y t d x₁ → False) :
    ∃ z, z < n ∧ (∀ x < n, y t d x ≤ y t d z) ∧
      ∀ x < n, Lay n A (fun v => v = z) (y t d z + 1) x := by
  obtain ⟨z, hz, hmax⟩ := exists_max (y t d) n hn
  let S : Nat → Prop := fun v => v = z
  have hexit : ∀ z' x, z' < n → x < n → S z' → ¬ S x → 0 < A z' x → y t d x ≤ y t d z' := by
    intro z' x _ hx hS _ _; rw [hS]; exact hmax x hx
  have hconc : ∀ z x x', z < n → x < n → x' < n → x ≠ x' → 0 < A z x → 0 < A z x' →
      y t d x + y t d x' ≤ 2 * y t d z :=
    fun z x x' hz hx hx' hne h1 h2 => Q.conc h hz hx hx' hne h1 h2
  have strict : ∀ j x w, x < n → w < n → ¬ Lay n A S (j + 1) x → Lay n A S (j + 1) w →
      0 < A w x → y t d x < y t d w := by
    intro j x w hx hw hnx hwL hA
    have hnw : ¬ Lay n A S j w := fun h' => hnx (Or.inr ⟨w, hw, h', hA⟩)
    rcases hwL with h0 | ⟨w', hw', hw'L, hA'⟩
    · exact absurd h0 hnw
    · have e1 := lay_step hsymm (y t d) hexit hconc j w w' hw hw' hnw hw'L hA'
      have hne : x ≠ w' := fun he => hnx (Or.inl (he ▸ hw'L))
      have hAw : 0 < A w w' := by rw [hsymm]; exact hA'
      have e2 := hconc w x w' hw hx hw' hne hA hAw
      apply Classical.byContradiction; intro hge
      exact hnp x w w' hx hw hw' hne hA hAw (by omega) (by omega)
  have bound : ∀ j x, x < n → ¬ Lay n A S j x → Lay n A S (j + 1) x →
      y t d x + j ≤ y t d z := by
    intro j
    induction j with
    | zero => intro x hx _ _; have := hmax x hx; omega
    | succ j ih =>
        intro x hx hnx hx'
        rcases hx' with h0 | ⟨w, hw, hwL, hA⟩
        · exact absurd h0 hnx
        · have hnw : ¬ Lay n A S j w := fun h' => hnx (Or.inr ⟨w, hw, h', hA⟩)
          have := ih w hw hnw hwL
          have := strict j x w hx hw hnx hwL hA
          omega
  refine ⟨z, hz, hmax, fun x hx => ?_⟩
  apply Classical.byContradiction; intro hnot
  obtain ⟨j, hj⟩ := lay_reach (S := S) hsupp (hconn z x hz hx) rfl
  obtain ⟨k, hk, hnk, hk1⟩ := first_layer j hj hnot
  have := bound k x hx hnk hk1
  have := h.y_pos x hx
  omega

/-- Degree bound: every vertex has at most `44` neighbours (with multiplicity) when all
labels are `≤ 42`. -/
theorem Q.deg_le (h : Q n A t d) {x : Nat} (hx : x < n)
    (hy : y t d x ≤ 42) : deg n A x ≤ 44 := by
  have hs := h.shifted_y x hx
  have hdeg : deg n A x = fsum n (fun j => A x j) := rfl
  have hle : fsum n (fun j => A x j) ≤ fsum n (fun j => A x j * y t d j) := by
    apply fsum_le; intro j hj
    rcases Nat.eq_zero_or_pos (A x j) with h0 | h0
    · rw [h0]; exact Nat.zero_le _
    · exact Nat.le_mul_of_pos_right _ (h.y_pos j hj)
  unfold cpy cmd at hs
  cases ht : t x
  · simp only [ht, Bool.false_eq_true, if_false] at hs; omega
  · simp only [ht, if_true] at hs
    have hle2 : fsum n (fun j => 2 * A x j) ≤ fsum n (fun j => A x j * y t d j) := by
      apply fsum_le; intro j hj
      rcases Nat.eq_zero_or_pos (A x j) with h0 | h0
      · rw [h0]; exact Nat.zero_le _
      · have tj := typ h h0; rw [ht] at tj
        have := y_usp h hj tj
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ this
    rw [fsum_mul_left] at hle2
    have : fsum n (A x) = fsum n (fun j => A x j) := rfl
    omega

/-- **Non-Dynkin SO–USp quivers without a plateau are sporadic**: every vertex lies within
distance `43` of a fixed vertex, has label `≤ 42` and degree `≤ 44` (so there are finitely
many such quivers). -/
theorem sousp_nondynkin_sporadic (h : Q n A t d) (hsymm : ∀ i j, A i j = A j i)
    (hsupp : Supported n A) (hconn : Connected n A) {P : Pattern} {vs : List Nat}
    (hP : (∃ L, P = dtilde L) ∨ P = e6t ∨ P = e7t ∨ P = e8t) (hemb : Embeds n A P vs)
    (hni : ¬ IsoTo n A P vs)
    (hnp : ∀ x₀ x₁ x₂, x₀ < n → x₁ < n → x₂ < n → x₀ ≠ x₂ → 0 < A x₁ x₀ → 0 < A x₁ x₂ →
      y t d x₀ = y t d x₁ → y t d x₂ = y t d x₁ → False) :
    ∃ z, z < n ∧ ∀ x < n, Lay n A (fun v => v = z) 43 x ∧ y t d x ≤ 42 ∧ deg n A x ≤ 44 := by
  have hb := Q.nondynkin_bound h hsymm hsupp hconn hP hemb hni
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _)
    (emb_lt hemb (show 0 < P.m by have := core_m hP; omega))
  obtain ⟨z, hz, -, hlay⟩ := Q.no_plateau_radius h hsymm hsupp hconn hn hnp
  refine ⟨z, hz, fun x hx => ⟨lay_le (by have := hb z hz; omega) (hlay x hx), hb x hx,
    Q.deg_le h hx (hb x hx)⟩⟩

/-- **Explicit description of non-Dynkin SO–USp quivers** ([BT] §4.4). Let a non-cycle affine
diagram `D̃`/`Ẽ` embed non-isomorphically in a connected SO–USp quiver. Then either
* (*trunk*) there is a plateau, its label is `6`, and the quiver is an `SO(8)–USp(6)` trunk
  (exactly balanced degree-2 vertices of label `6`) with descending branches (`DescShape`:
  paths of strictly decreasing labels, possibly ending in a two-leaf `SO` fork) and end
  vertices of the finitely many shapes `EndShape`, at least one of them an exotic end (E1)
  `SO(8)–{USp(2), USp(4)–SO(4)}` or (E2) `SO(8)–{USp(2), USp(2), USp(2)}`; or
* (*sporadic*) there is no plateau, and every vertex lies within distance `43` of a fixed
  vertex, with label `≤ 42` and degree `≤ 44`. -/
theorem sousp_nondynkin_explicit (h : Q n A t d) (hsymm : ∀ i j, A i j = A j i)
    (hsupp : Supported n A) (hconn : Connected n A) {P : Pattern} {vs : List Nat}
    (hP : (∃ L, P = dtilde L) ∨ P = e6t ∨ P = e7t ∨ P = e8t) (hemb : Embeds n A P vs)
    (hni : ¬ IsoTo n A P vs) :
    (∃ x₁, x₁ < n ∧ y t d x₁ = 6 ∧
      (∃ x₀ x₂, x₀ < n ∧ x₂ < n ∧ x₀ ≠ x₂ ∧ 0 < A x₁ x₀ ∧ 0 < A x₁ x₂ ∧
        y t d x₀ = 6 ∧ y t d x₂ = 6) ∧
      (∀ x < n, y t d x ≤ 6) ∧ (∀ x < n, VType n A t d 6 x) ∧
      ∃ v u, v < n ∧ u < n ∧ 0 < A v u ∧ y t d u = 6 ∧
        (ExoticA n A t d v u ∨ ExoticB n A t d v u)) ∨
    (∃ z, z < n ∧ ∀ x < n, Lay n A (fun v => v = z) 43 x ∧ y t d x ≤ 42 ∧
      deg n A x ≤ 44) := by
  by_cases hp : ∃ x₀ x₁ x₂, x₀ < n ∧ x₁ < n ∧ x₂ < n ∧ x₀ ≠ x₂ ∧ 0 < A x₁ x₀ ∧
      0 < A x₁ x₂ ∧ y t d x₀ = y t d x₁ ∧ y t d x₂ = y t d x₁
  · obtain ⟨x₀, x₁, x₂, hx₀, hx₁, hx₂, h02, hA0, hA2, e0, e2⟩ := hp
    obtain ⟨hc, hall, hvt, hX⟩ := sousp_nondynkin_trunk h hsymm hsupp hconn hP hemb hni hx₀
      hx₁ hx₂ h02 hA0 hA2 e0 e2
    exact Or.inl ⟨x₁, hx₁, hc, ⟨x₀, x₂, hx₀, hx₂, h02, hA0, hA2, by omega, by omega⟩, hall,
      hvt, hX⟩
  · exact Or.inr (sousp_nondynkin_sporadic h hsymm hsupp hconn hP hemb hni
      (fun x₀ x₁ x₂ hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2 =>
        hp ⟨x₀, x₁, x₂, hx₀, hx₁, hx₂, h02, hA0, hA2, e0, e2⟩))

end SOUSpTrunk
end N2.Quiver
