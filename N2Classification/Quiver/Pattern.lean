import N2Classification.Quiver.Sums

/-!
# Patterns, embeddings, and the catalogue of Dynkin / affine diagrams

**Interface file** for the quiver classification. Where each piece is proved:

* `Pattern.adj_symm`, `Pattern.null_of_isAffine`, `embedded_rigidity`  → `Quiver/Embedded.lean`
* `cycle_isAffine`, `dtilde_isAffine`, `e6t_isAffine`, `e7t_isAffine`, `e8t_isAffine`,
  label rigidity (`N = kδ`)                                             → `Quiver/Affine.lean`
* `classification_balanced`                                             → `Quiver/Graph.lean`

(All proved.)

A **pattern** is a multigraph on vertices `0, …, m-1`, given by an edge list (each
unordered edge listed once; a loop `(a,a)` contributes `2` to `adj a a`), together with a
vertex weight `δ` (the null vector, for affine patterns).
-/

namespace N2.Quiver

structure Pattern where
  m : Nat
  edges : List (Nat × Nat)
  δ : Nat → Nat

namespace Pattern

variable (P : Pattern)

/-- Adjacency multiplicity (loops count twice). -/
def adj (a b : Nat) : Nat :=
  lsum (P.edges.map fun e =>
    (if e.1 = a ∧ e.2 = b then 1 else 0) + (if e.2 = a ∧ e.1 = b then 1 else 0))

/-- `∑_b adj a b · δ b`, computed from the edge list. -/
def nbrSum (a : Nat) : Nat :=
  lsum (P.edges.map fun e => (if e.1 = a then P.δ e.2 else 0) + (if e.2 = a then P.δ e.1 else 0))

/-- An affine pattern: edges inside `[0,m)`, `δ > 0`, and `adj δ = 2δ`. -/
def IsAffine : Prop :=
  (∀ e ∈ P.edges, e.1 < P.m ∧ e.2 < P.m) ∧ (∀ a < P.m, 0 < P.δ a) ∧
    (∀ a < P.m, P.nbrSum a = 2 * P.δ a)

theorem adj_symm (a b : Nat) : P.adj a b = P.adj b a := by
  unfold adj
  apply lsum_map_congr
  intro e _
  exact ite_pair_symm _ _ _ _

theorem null_of_isAffine (h : P.IsAffine) :
    ∀ a < P.m, fsum P.m (fun b => P.adj a b * P.δ b) = 2 * P.δ a := by
  intro a ha
  rw [← h.2.2 a ha]
  unfold adj nbrSum
  -- contribution of a single edge
  have hedge : ∀ e ∈ P.edges,
      fsum P.m (fun b => ((if e.1 = a ∧ e.2 = b then 1 else 0) +
        (if e.2 = a ∧ e.1 = b then 1 else 0)) * P.δ b) =
      (if e.1 = a then P.δ e.2 else 0) + (if e.2 = a then P.δ e.1 else 0) := by
    intro e he
    have ⟨he1, he2⟩ := h.1 e he
    have hc : ∀ b < P.m, ((if e.1 = a ∧ e.2 = b then 1 else 0) +
        (if e.2 = a ∧ e.1 = b then 1 else 0)) * P.δ b =
        (if e.2 = b then (if e.1 = a then P.δ b else 0) else 0) +
        (if e.1 = b then (if e.2 = a then P.δ b else 0) else 0) := by
      intro b _
      exact ite_pair_mul _ _ _ _ _
    rw [fsum_congr _ hc, fsum_add,
      fsum_ite_eq P.m e.2 (fun b => if e.1 = a then P.δ b else 0) he2,
      fsum_ite_eq P.m e.1 (fun b => if e.2 = a then P.δ b else 0) he1]
  calc fsum P.m (fun b => lsum (P.edges.map fun e =>
          (if e.1 = a ∧ e.2 = b then 1 else 0) + (if e.2 = a ∧ e.1 = b then 1 else 0)) * P.δ b)
      = fsum P.m (fun b => lsum (P.edges.map fun e =>
          ((if e.1 = a ∧ e.2 = b then 1 else 0) +
            (if e.2 = a ∧ e.1 = b then 1 else 0)) * P.δ b)) := by
        apply fsum_congr; intro b _; rw [lsum_map_mul_right]
    _ = lsum (P.edges.map fun e => fsum P.m (fun b =>
          ((if e.1 = a ∧ e.2 = b then 1 else 0) +
            (if e.2 = a ∧ e.1 = b then 1 else 0)) * P.δ b)) := fsum_lsum _ _ _
    _ = _ := lsum_map_congr _ hedge

end Pattern

/-! ## Embeddings and isomorphisms

A pattern vertex `a` is sent to `vs.getD a 0`. -/

/-- `P` embeds into the quiver `A` on `n` vertices (as a not necessarily induced subgraph). -/
def Embeds (n : Nat) (A : Nat → Nat → Nat) (P : Pattern) (vs : List Nat) : Prop :=
  vs.length = P.m ∧ vs.Nodup ∧ (∀ v ∈ vs, v < n) ∧
    ∀ a b, a < P.m → b < P.m → P.adj a b ≤ A (vs.getD a 0) (vs.getD b 0)

/-- `vs` is an isomorphism from `P` onto the quiver `A` on `n` vertices. -/
def IsoTo (n : Nat) (A : Nat → Nat → Nat) (P : Pattern) (vs : List Nat) : Prop :=
  vs.length = P.m ∧ vs.Nodup ∧ (∀ v ∈ vs, v < n) ∧ (∀ j < n, j ∈ vs) ∧
    ∀ a b, a < P.m → b < P.m → A (vs.getD a 0) (vs.getD b 0) = P.adj a b

/-- Embedded rigidity for a non-empty pattern (see `embedded_rigidity`). -/
theorem embedded_rigidity_of_pos (n : Nat) (A : Nat → Nat → Nat) (N : Nat → Nat)
    (hsupp : Supported n A) (hconn : Connected n A)
    (hN : ∀ i < n, 0 < N i)
    (hbal : ∀ i < n, fsum n (fun j => A i j * N j) ≤ 2 * N i)
    (P : Pattern) (hP : P.IsAffine) (hm : 0 < P.m) (vs : List Nat)
    (hemb : Embeds n A P vs) :
    IsoTo n A P vs ∧ ∀ i < n, fsum n (fun j => A i j * N j) = 2 * N i := by
  obtain ⟨hlen, hnd, hlt, hle⟩ := hemb
  have hδ : ∀ a < P.m, 0 < P.δ a := hP.2.1
  have hnull := P.null_of_isAffine hP
  have hφ : ∀ a < P.m, vs.getD a 0 ∈ vs := fun a ha => getD_mem vs a (by omega)
  have hφn : ∀ a < P.m, vs.getD a 0 < n := fun a ha => hlt _ (hφ a ha)
  -- the pattern, cut off outside `[0, m)`
  have hBsymm : ∀ a b, (if a < P.m ∧ b < P.m then P.adj a b else 0) =
      (if b < P.m ∧ a < P.m then P.adj b a else 0) := by
    intro a b
    by_cases h1 : a < P.m <;> by_cases h2 : b < P.m <;> simp [h1, h2, P.adj_symm a b]
  have hBA : ∀ a b, (if a < P.m ∧ b < P.m then P.adj a b else 0) ≤
      A (vs.getD a 0) (vs.getD b 0) := by
    intro a b
    by_cases h : a < P.m ∧ b < P.m
    · rw [if_pos h]; exact hle a b h.1 h.2
    · rw [if_neg h]; exact Nat.zero_le _
  have hnullB : ∀ a < P.m,
      fsum P.m (fun b => (if a < P.m ∧ b < P.m then P.adj a b else 0) * P.δ b) =
        2 * P.δ a := by
    intro a ha
    rw [← hnull a ha]
    apply fsum_congr; intro b hb; rw [if_pos ⟨ha, hb⟩]
  have hN' : ∀ a < P.m, 0 < N (vs.getD a 0) := fun a ha => hN _ (hφn a ha)
  -- splitting a row sum into the part on `vs` and the complement
  have hdec : ∀ i, lsum (vs.map fun j => A i j * N j) +
      fsum n (fun j => if j ∈ vs then 0 else A i j * N j) = fsum n (fun j => A i j * N j) :=
    fun i => lsum_add_fsum_compl n vs hnd hlt _
  have hre : ∀ i, lsum (vs.map fun j => A i j * N j) =
      fsum P.m (fun b => A i (vs.getD b 0) * N (vs.getD b 0)) := by
    intro i; rw [lsum_map_eq_fsum, hlen]
  have hbal' : ∀ a < P.m,
      fsum P.m (fun b => A (vs.getD a 0) (vs.getD b 0) * N (vs.getD b 0)) ≤
        2 * N (vs.getD a 0) := by
    intro a ha
    have h1 := hdec (vs.getD a 0)
    rw [hre] at h1
    have h2 := hbal _ (hφn a ha)
    omega
  have hrig := rigidity P.m (fun a b => A (vs.getD a 0) (vs.getD b 0))
    (fun a b => if a < P.m ∧ b < P.m then P.adj a b else 0) P.δ (fun a => N (vs.getD a 0))
    hBsymm hBA hnullB hN' hbal'
  have hrow : ∀ a < P.m,
      fsum P.m (fun b => A (vs.getD a 0) (vs.getD b 0) * N (vs.getD b 0)) =
        2 * N (vs.getD a 0) ∧
      ∀ b < P.m, A (vs.getD a 0) (vs.getD b 0) = P.adj a b := by
    intro a ha
    have h := hrig a ha (hδ a ha)
    refine ⟨h.1, fun b hb => ?_⟩
    have h' : A (vs.getD a 0) (vs.getD b 0) =
        (if a < P.m ∧ b < P.m then P.adj a b else 0) := h.2 b hb
    rw [if_pos ⟨ha, hb⟩] at h'
    exact h'
  have hcompl : ∀ a < P.m,
      fsum n (fun j => if j ∈ vs then 0 else A (vs.getD a 0) j * N j) = 0 := by
    intro a ha
    have h1 := hdec (vs.getD a 0)
    rw [hre] at h1
    have h2 := hbal _ (hφn a ha)
    have h3 := (hrow a ha).1
    omega
  have hzero : ∀ a < P.m, ∀ j < n, j ∉ vs → A (vs.getD a 0) j = 0 := by
    intro a ha j hj hjv
    have h := fsum_eq_zero n (hcompl a ha) j hj
    rw [if_neg hjv] at h
    rcases Nat.mul_eq_zero.mp h with h | h
    · exact h
    · have := hN j hj; omega
  -- every vertex is hit
  have hreach : ∀ i k, Reach A i k → i ∈ vs → k ∈ vs := by
    intro i k hk
    induction hk with
    | refl => exact id
    | @step j k _ hA ih =>
        intro hi
        have hj := ih hi
        obtain ⟨a, ha, he⟩ := exists_getD_of_mem vs j hj
        by_cases hk : k ∈ vs
        · exact hk
        · have hkn := (hsupp j k hA).2
          have h := hzero a (by omega) k hkn hk
          rw [he] at h
          omega
  have hall : ∀ j < n, j ∈ vs := fun j hj =>
    hreach _ j (hconn _ j (hφn 0 hm) hj) (hφ 0 hm)
  refine ⟨⟨hlen, hnd, hlt, hall, fun a b ha hb => (hrow a ha).2 b hb⟩, ?_⟩
  intro i hi
  obtain ⟨a, ha, he⟩ := exists_getD_of_mem vs i (hall i hi)
  have ha' : a < P.m := by omega
  have h1 := hdec (vs.getD a 0)
  rw [hre] at h1
  have h2 := hcompl a ha'
  have h3 := (hrow a ha').1
  rw [← he]
  omega

/-- **Embedded rigidity.** A connected balanced quiver containing a non-empty affine
pattern is isomorphic to it, and is exactly balanced (no fundamentals).
(The hypothesis `0 < P.m` is necessary: see `embedded_rigidity_counterexample`.) -/
theorem embedded_rigidity (n : Nat) (A : Nat → Nat → Nat) (N : Nat → Nat)
    (hsupp : Supported n A) (hconn : Connected n A)
    (hN : ∀ i < n, 0 < N i)
    (hbal : ∀ i < n, fsum n (fun j => A i j * N j) ≤ 2 * N i)
    (P : Pattern) (hP : P.IsAffine) (hm : 0 < P.m) (vs : List Nat) (hemb : Embeds n A P vs) :
    IsoTo n A P vs ∧ ∀ i < n, fsum n (fun j => A i j * N j) = 2 * N i :=
  embedded_rigidity_of_pos n A N hsupp hconn hN hbal P hP hm vs hemb

/-- The empty pattern (`m = 0`) is vacuously affine and embeds via `vs = []` into the
one-vertex quiver with no edges, which is connected and balanced; but `[]` is not onto. So
`embedded_rigidity` needs `0 < P.m` (cf. `embedded_rigidity_of_pos`). -/
theorem embedded_rigidity_counterexample :
    ¬ ∀ (n : Nat) (A : Nat → Nat → Nat) (N : Nat → Nat),
      Supported n A → Connected n A → (∀ i < n, 0 < N i) →
      (∀ i < n, fsum n (fun j => A i j * N j) ≤ 2 * N i) →
      ∀ (P : Pattern), P.IsAffine → ∀ (vs : List Nat), Embeds n A P vs →
      IsoTo n A P vs ∧ ∀ i < n, fsum n (fun j => A i j * N j) = 2 * N i := by
  intro h
  have := h 1 (fun _ _ => 0) (fun _ => 1)
    (fun i j hij => absurd hij (Nat.lt_irrefl 0))
    (fun i j hi hj => by
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0; exact Reach.refl 0)
    (fun _ _ => Nat.one_pos) (fun i hi => by simp [fsum_succ])
    ⟨0, [], fun _ => 1⟩
    ⟨fun e he => absurd he List.not_mem_nil, fun a ha => absurd ha (Nat.not_lt_zero a),
      fun a ha => absurd ha (Nat.not_lt_zero a)⟩
    [] ⟨rfl, List.nodup_nil, fun v hv => absurd hv List.not_mem_nil,
      fun a b ha => absurd ha (Nat.not_lt_zero a)⟩
  exact List.not_mem_nil (this.1.2.2.2.1 0 (by decide))

/-! ## The catalogue -/

/-- Edges of a chain `s — s+1 — ⋯ — s+ℓ-1`. -/
def chainEdges (s ℓ : Nat) : List (Nat × Nat) :=
  (List.range (ℓ - 1)).map fun i => (s + i, s + i + 1)

/-- `A_k`: the path on `k` vertices. -/
def path (k : Nat) : Pattern := ⟨k, chainEdges 0 k, fun _ => 1⟩

/-- `T(p,q,r)`: centre `0`, arms `1…p`, `p+1…p+q`, `p+q+1…p+q+r`.
`D_k = T(1,1,k-3)`, `E_k = T(1,2,k-4)`; `Ẽ₆ = T(2,2,2)`, `Ẽ₇ = T(1,3,3)`, `Ẽ₈ = T(1,2,5)`. -/
def triEdges (p q r : Nat) : List (Nat × Nat) :=
  (if p = 0 then [] else (0, 1) :: chainEdges 1 p) ++
  (if q = 0 then [] else (0, p + 1) :: chainEdges (p + 1) q) ++
  (if r = 0 then [] else (0, p + q + 1) :: chainEdges (p + q + 1) r)

def tri (p q r : Nat) (δ : Nat → Nat := fun _ => 1) : Pattern :=
  ⟨1 + p + q + r, triEdges p q r, δ⟩

/-- `Ã_{m-1}`: the cycle on `m` vertices (`m = 1`: one loop; `m = 2`: a double edge). -/
def cycle (m : Nat) : Pattern :=
  ⟨m, (List.range m).map (fun i => (i, (i + 1) % m)), fun _ => 1⟩

/-- `D̃_{L+4}`: path `0 … L`, leaves `L+1, L+2` on `0` and `L+3, L+4` on `L`.
(`L = 0`: the star `D̃₄`.) -/
def dtilde (L : Nat) : Pattern :=
  ⟨L + 5, [(L + 1, 0), (L + 2, 0), (L + 3, L), (L + 4, L)] ++ chainEdges 0 (L + 1),
    fun i => if i ≤ L then 2 else 1⟩

/-- `Ẽ₆ = T(2,2,2)`, `δ`: centre 3, arms `(2,1)`. -/
def e6t : Pattern := tri 2 2 2 (fun i => [3, 2, 1, 2, 1, 2, 1].getD i 0)
/-- `Ẽ₇ = T(1,3,3)`, `δ`: centre 4, arms `(2)`, `(3,2,1)`, `(3,2,1)`. -/
def e7t : Pattern := tri 1 3 3 (fun i => [4, 2, 3, 2, 1, 3, 2, 1].getD i 0)
/-- `Ẽ₈ = T(1,2,5)`, `δ`: centre 6, arms `(3)`, `(4,2)`, `(5,4,3,2,1)`. -/
def e8t : Pattern := tri 1 2 5 (fun i => [6, 3, 4, 2, 5, 4, 3, 2, 1].getD i 0)

-- `cycle_isAffine`, `dtilde_isAffine`, `e6t_isAffine`, `e7t_isAffine`, `e8t_isAffine` and the
-- label theorems `labels_*` are proved in `Quiver/Affine.lean`.

/-- The affine simply-laced diagrams. -/
def IsAffineADE (P : Pattern) : Prop :=
  (∃ m, 0 < m ∧ P = cycle m) ∨ (∃ L, P = dtilde L) ∨ P = e6t ∨ P = e7t ∨ P = e8t

/-- The finite simply-laced Dynkin diagrams `A_k (k ≥ 1)`, `D_k (k ≥ 4)`, `E₆, E₇, E₈`. -/
def IsFiniteADE (P : Pattern) : Prop :=
  (∃ k, 0 < k ∧ P = path k) ∨ (∃ k, 4 ≤ k ∧ P = tri 1 1 (k - 3)) ∨
    P = tri 1 2 2 ∨ P = tri 1 2 3 ∨ P = tri 1 2 4

-- The main theorem `classification_balanced` is proved in `Quiver/Graph.lean`.

end N2.Quiver
