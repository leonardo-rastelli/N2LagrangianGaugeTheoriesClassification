import N2Classification.Quiver.Pattern

/-!
# Explicit evaluation of adjacency sums

Generic helpers for `Quiver/Affine.lean`:

* `fsum_ite_pred`: a sum of a single-point indicator;
* `nbr E N a`: the neighbour sum `∑_{edges at a} N(other end)`, computed along an edge list;
* `fsum_adj_mul`: `∑_{b<m} adj a b · N b = nbr E N a` when all edges lie in `[0,m)`;
* `nbr_chain`: closed form of `nbr` on a chain.
-/

namespace N2.Quiver

/-- A sum of a single-point indicator. -/
theorem fsum_ite_pred (n c : Nat) (p : Nat → Prop) [DecidablePred p] (f : Nat → Nat)
    (hp : ∀ i < n, (p i ↔ i = c)) :
    fsum n (fun i => if p i then f i else 0) = if c < n then f c else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [fsum_succ, ih (fun i hi => hp i (by omega))]
      have hn := hp n (by omega)
      by_cases hc : c < n
      · have : ¬ p n := fun h => by have := hn.1 h; omega
        rw [if_pos hc, if_neg this, if_pos (by omega)]; simp
      · by_cases hcn : c = n
        · subst hcn
          rw [if_neg hc, if_pos (hn.2 rfl), if_pos (by omega)]; simp
        · have : ¬ p n := fun h => by have := hn.1 h; omega
          rw [if_neg hc, if_neg this, if_neg (by omega)]

/-- `lsum` over `List.range` is `fsum`. -/
theorem lsum_map_range (n : Nat) (f : Nat → Nat) :
    lsum ((List.range n).map f) = fsum n f := rfl

/-- Neighbour sum along an edge list (loops count twice). -/
def nbr (E : List (Nat × Nat)) (N : Nat → Nat) (a : Nat) : Nat :=
  lsum (E.map fun e => (if e.1 = a then N e.2 else 0) + (if e.2 = a then N e.1 else 0))

theorem nbr_append (E F : List (Nat × Nat)) (N : Nat → Nat) (a : Nat) :
    nbr (E ++ F) N a = nbr E N a + nbr F N a := by
  simp only [nbr, List.map_append, lsum_append]

@[simp] theorem nbr_nil (N : Nat → Nat) (a : Nat) : nbr [] N a = 0 := rfl

theorem nbr_cons (e : Nat × Nat) (E : List (Nat × Nat)) (N : Nat → Nat) (a : Nat) :
    nbr (e :: E) N a =
      (if e.1 = a then N e.2 else 0) + (if e.2 = a then N e.1 else 0) + nbr E N a := rfl

theorem Pattern.nbrSum_eq (P : Pattern) (a : Nat) : P.nbrSum a = nbr P.edges P.δ a := rfl

/-- Adjacency multiplicity of an edge list. -/
def adjE (E : List (Nat × Nat)) (a b : Nat) : Nat :=
  lsum (E.map fun e =>
    (if e.1 = a ∧ e.2 = b then 1 else 0) + (if e.2 = a ∧ e.1 = b then 1 else 0))

theorem Pattern.adj_eq (P : Pattern) (a b : Nat) : P.adj a b = adjE P.edges a b := rfl

private theorem fsum_edge_half (m x y a : Nat) (hy : y < m) (N : Nat → Nat) :
    fsum m (fun b => (if x = a ∧ y = b then 1 else 0) * N b) = if x = a then N y else 0 := by
  have h1 : fsum m (fun b => (if x = a ∧ y = b then 1 else 0) * N b) =
      fsum m (fun b => if x = a ∧ y = b then N b else 0) := by
    apply fsum_congr; intro b _; split <;> simp
  rw [h1]
  by_cases hx : x = a
  · rw [fsum_ite_pred m y _ N (fun i _ => ⟨fun h => h.2.symm, fun h => ⟨hx, h.symm⟩⟩),
      if_pos hy, if_pos hx]
  · rw [fsum_ite_pred m m _ N (fun i hi => ⟨fun h => absurd h.1 hx, fun h => by omega⟩),
      if_neg (Nat.lt_irrefl m), if_neg hx]

theorem fsum_adjE_mul (m : Nat) (E : List (Nat × Nat)) (N : Nat → Nat) (a : Nat)
    (hE : ∀ e ∈ E, e.1 < m ∧ e.2 < m) :
    fsum m (fun b => adjE E a b * N b) = nbr E N a := by
  induction E with
  | nil => simp [adjE, lsum, fsum_zero_fun]
  | cons e E ih =>
      have he := hE e (List.mem_cons_self ..)
      have ih' := ih (fun e' h => hE e' (List.mem_cons_of_mem _ h))
      have hsplit : ∀ b, adjE (e :: E) a b * N b =
          (if e.1 = a ∧ e.2 = b then 1 else 0) * N b +
          (if e.2 = a ∧ e.1 = b then 1 else 0) * N b + adjE E a b * N b := by
        intro b; simp only [adjE, List.map_cons, lsum, Nat.add_mul]
      rw [fsum_congr m (fun b _ => hsplit b), fsum_add, fsum_add, ih',
        fsum_edge_half m e.1 e.2 a he.2, fsum_edge_half m e.2 e.1 a he.1, nbr_cons]

theorem Pattern.fsum_adj_mul (P : Pattern) (hE : ∀ e ∈ P.edges, e.1 < P.m ∧ e.2 < P.m)
    (N : Nat → Nat) (a : Nat) :
    fsum P.m (fun b => P.adj a b * N b) = nbr P.edges N a :=
  fsum_adjE_mul P.m P.edges N a hE

/-! ## Chains -/

theorem nbr_chain (s ℓ : Nat) (N : Nat → Nat) (a : Nat) :
    nbr (chainEdges s ℓ) N a =
      (if s ≤ a ∧ a + 1 < s + ℓ then N (a + 1) else 0) +
      (if s < a ∧ a < s + ℓ then N (a - 1) else 0) := by
  have h0 : nbr (chainEdges s ℓ) N a =
      fsum (ℓ - 1) (fun i => if s + i = a then N (s + i + 1) else 0) +
      fsum (ℓ - 1) (fun i => if s + i + 1 = a then N (s + i) else 0) := by
    rw [← fsum_add]
    simp only [nbr, chainEdges, List.map_map]
    rfl
  rw [h0]
  congr 1
  · by_cases h : s ≤ a ∧ a + 1 < s + ℓ
    · rw [fsum_ite_pred (ℓ - 1) (a - s) _ (fun i => N (s + i + 1))
        (fun i _ => ⟨fun h => by omega, fun h => by omega⟩), if_pos (by omega), if_pos h]
      congr 1; omega
    · rw [fsum_ite_pred (ℓ - 1) (ℓ - 1) _ (fun i => N (s + i + 1))
        (fun i _ => ⟨fun h => by omega, fun h => by omega⟩), if_neg (by omega), if_neg h]
  · by_cases h : s < a ∧ a < s + ℓ
    · rw [fsum_ite_pred (ℓ - 1) (a - s - 1) _ (fun i => N (s + i))
        (fun i _ => ⟨fun h => by omega, fun h => by omega⟩), if_pos (by omega), if_pos h]
      congr 1; omega
    · rw [fsum_ite_pred (ℓ - 1) (ℓ - 1) _ (fun i => N (s + i))
        (fun i _ => ⟨fun h => by omega, fun h => by omega⟩), if_neg (by omega), if_neg h]

theorem mem_chainEdges {s ℓ : Nat} {e : Nat × Nat} (h : e ∈ chainEdges s ℓ) :
    s ≤ e.1 ∧ e.2 = e.1 + 1 ∧ e.2 < s + ℓ := by
  simp only [chainEdges, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨Nat.le_add_right _ _, rfl, by show s + i + 1 < s + ℓ; omega⟩

end N2.Quiver
