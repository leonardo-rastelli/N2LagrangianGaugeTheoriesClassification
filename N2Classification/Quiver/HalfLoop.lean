import N2Classification.Quiver.Shifted

/-!
# Affine patterns with half-loops

A rank-two tensor decoration (`Λ²` or `S²`) on an SU node `i` contributes `Nᵢ ∓ 2` to the
balance at `i`. Writing `Nᵢ ∓ 2 = 1·Nᵢ ∓ 2`, it is a **half-loop** (a diagonal entry `1` of the
effective adjacency matrix) plus a constant shift. Two families of symmetric matrices with
half-loops have a null vector (`B δ = 2 δ`), and feed `Shifted.Setup`:

* `hpathB k` (`k ≥ 2`): the path `0 — 1 — ⋯ — k-1` with a half-loop at both ends; `δ = 1`.
  (The symmetrisation of the twisted affine `A_{2k-1}^{(2)}`-type diagram; physically an SU
  chain with a rank-two tensor at both ends.)
* `forkB L`: the path `0 — ⋯ — L` with a half-loop at `0` and two leaves `L+1, L+2` at `L`;
  `δ = 2` on the path, `1` on the leaves. (`L = 0`: a half-loop vertex with two neighbours.)

`hpath_pairing`, `fork_pairing`: for any injective map realising these patterns inside a
quiver with shifted balance, `∑ δ cp ≤ ∑ δ cm`.
-/

namespace N2.Quiver
namespace HalfLoop

open Shifted

theorem adjE_eq_eadj (E : List (Nat × Nat)) (a b : Nat) : adjE E a b = Graph.eadj E a b := rfl

/-- `∑_b [a = c ∧ b = c] · δ b = [a = c] · δ c`. -/
theorem fsum_diag (m c a : Nat) (hc : c < m) (δ : Nat → Nat) :
    fsum m (fun b => (if a = c ∧ b = c then 1 else 0) * δ b) = if a = c then δ c else 0 := by
  have h1 : fsum m (fun b => (if a = c ∧ b = c then 1 else 0) * δ b) =
      fsum m (fun b => if b = c then (if a = c then δ b else 0) else 0) := by
    apply fsum_congr; intro b _
    by_cases h1 : a = c <;> by_cases h2 : b = c <;> simp [h1, h2]
  rw [h1, fsum_ite_pred m c _ _ (fun i _ => Iff.rfl), if_pos hc]

/-! ## The fork `forkB L` -/

def forkE (L : Nat) : List (Nat × Nat) := [(L + 1, L), (L + 2, L)] ++ chainEdges 0 (L + 1)

def FAdj (L a b : Nat) : Prop :=
  (b = a + 1 ∧ b ≤ L) ∨ (a = b + 1 ∧ a ≤ L) ∨ ((a = L + 1 ∨ a = L + 2) ∧ b = L) ∨
    ((b = L + 1 ∨ b = L + 2) ∧ a = L)

instance (L a b : Nat) : Decidable (FAdj L a b) := by unfold FAdj; infer_instance

theorem forkE_adj (L a b : Nat) : adjE (forkE L) a b = if FAdj L a b then 1 else 0 := by
  rw [adjE_eq_eadj]
  simp only [forkE, List.cons_append, Graph.eadj_chain, Graph.eadj_cons, List.nil_append]
  unfold FAdj
  (repeat' split) <;> omega

def forkB (L : Nat) (a b : Nat) : Nat := adjE (forkE L) a b + (if a = 0 ∧ b = 0 then 1 else 0)

def forkδ (L : Nat) (a : Nat) : Nat := if a ≤ L then 2 else 1

theorem forkE_bound (L : Nat) : ∀ e ∈ forkE L, e.1 < L + 3 ∧ e.2 < L + 3 := by
  intro e he
  simp only [forkE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (rfl | rfl) | he
  · simp only; omega
  · simp only; omega
  · have := mem_chainEdges he; omega

theorem forkB_symm (L a b : Nat) : forkB L a b = forkB L b a := by
  unfold forkB; rw [forkE_adj, forkE_adj]; unfold FAdj; (repeat' split) <;> omega

theorem forkB_null (L : Nat) :
    ∀ a < L + 3, fsum (L + 3) (fun b => forkB L a b * forkδ L b) = 2 * forkδ L a := by
  intro a ha
  have hs : fsum (L + 3) (fun b => forkB L a b * forkδ L b) =
      fsum (L + 3) (fun b => adjE (forkE L) a b * forkδ L b) +
      fsum (L + 3) (fun b => (if a = 0 ∧ b = 0 then 1 else 0) * forkδ L b) := by
    rw [← fsum_add]; apply fsum_congr; intro b _; unfold forkB; rw [Nat.add_mul]
  rw [hs, fsum_adjE_mul _ _ _ _ (forkE_bound L), fsum_diag _ 0 a (by omega)]
  simp only [forkE, nbr_append, nbr_cons, nbr_nil, nbr_chain, Nat.add_zero, Nat.zero_add]
  rcases (by omega : (a = 0 ∧ L = 0) ∨ (a = 0 ∧ 0 < L) ∨ (0 < a ∧ a < L) ∨ (0 < a ∧ a = L) ∨
      a = L + 1 ∨ a = L + 2) with h | h | h | h | h | h <;>
    simp (disch := omega) only [forkδ, if_pos, if_neg] <;> omega

/-- **Fork pairing.** Let `g` be injective on `[0, L+3)`, with `g 0 — g 1 — ⋯ — g L` a walk,
`g (L+1)`, `g (L+2)` joined to `g L`, and a (half-)loop `A (g 0) (g 0) ≥ 1`. Then
`∑ₐ δₐ cp(g a) ≤ ∑ₐ δₐ cm(g a)` with `δ = (2,…,2,1,1)`. -/
theorem fork_pairing {n : Nat} {A : Nat → Nat → Nat} {N cp cm : Nat → Nat} (L : Nat)
    {g : Nat → Nat} (hg : FInj n (L + 3) g) (hsymm : ∀ i j, A i j = A j i)
    (hchain : ∀ i < L, 1 ≤ A (g i) (g (i + 1)))
    (hl1 : 1 ≤ A (g L) (g (L + 1))) (hl2 : 1 ≤ A (g L) (g (L + 2)))
    (hhalf : 1 ≤ A (g 0) (g 0))
    (hbal : ∀ i < n, fsum n (fun j => A i j * N j) + cp i ≤ 2 * N i + cm i) :
    fsum (L + 3) (fun a => forkδ L a * cp (g a)) ≤ fsum (L + 3) (fun a => forkδ L a * cm (g a)) := by
  have hle : ∀ a < L + 3, ∀ b < L + 3, forkB L a b ≤ A (g a) (g b) := by
    intro a ha b hb
    unfold forkB
    rw [forkE_adj]
    by_cases hab : a = b
    · subst hab
      have : ¬ FAdj L a a := by unfold FAdj; omega
      rw [if_neg this]
      by_cases h0 : a = 0
      · subst h0; simpa using hhalf
      · simp [h0]
    · have h0 : ¬ (a = 0 ∧ b = 0) := by omega
      rw [if_neg h0, Nat.add_zero]
      split
      · rename_i hF
        unfold FAdj at hF
        rcases hF with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩
        · exact hchain a (by omega)
        · rw [hsymm]; exact hchain b (by omega)
        · rw [hsymm]; exact hl1
        · rw [hsymm]; exact hl2
        · exact hl1
        · exact hl2
      · exact Nat.zero_le _
  exact (Setup.pairing_le (B := forkB L) (δ := forkδ L)
    ⟨hg, fun a _ b _ => forkB_symm L a b, hle, forkB_null L, hbal⟩)

/-! ## The path with two half-loops `hpathB k` -/

def hpathB (k : Nat) (a b : Nat) : Nat :=
  adjE (chainEdges 0 k) a b + (if a = 0 ∧ b = 0 then 1 else 0) +
    (if a = k - 1 ∧ b = k - 1 then 1 else 0)

theorem chain_adj (k a b : Nat) : adjE (chainEdges 0 k) a b =
    if (b = a + 1 ∧ b < k) ∨ (a = b + 1 ∧ a < k) then 1 else 0 := by
  rw [adjE_eq_eadj, Graph.eadj_chain]; apply Graph.ite_iff; omega

theorem hpathB_symm (k a b : Nat) : hpathB k a b = hpathB k b a := by
  unfold hpathB; rw [chain_adj, chain_adj]; (repeat' split) <;> omega

theorem hpathB_null (k : Nat) (hk : 2 ≤ k) :
    ∀ a < k, fsum k (fun b => hpathB k a b * 1) = 2 * 1 := by
  intro a ha
  have hs : fsum k (fun b => hpathB k a b * 1) =
      fsum k (fun b => adjE (chainEdges 0 k) a b * 1) +
      fsum k (fun b => (if a = 0 ∧ b = 0 then 1 else 0) * 1) +
      fsum k (fun b => (if a = k - 1 ∧ b = k - 1 then 1 else 0) * 1) := by
    rw [← fsum_add, ← fsum_add]; apply fsum_congr; intro b _; unfold hpathB
    rw [Nat.add_mul, Nat.add_mul]
  rw [hs, fsum_adjE_mul _ _ _ _ (fun e he => by have := mem_chainEdges he; omega),
    fsum_diag _ 0 a (by omega) (fun _ => 1), fsum_diag _ (k - 1) a (by omega) (fun _ => 1),
    nbr_chain]
  (repeat' split) <;> omega

/-- **Pairing for a path with half-loops at both ends.** `g` injective on `[0,k)`, `k ≥ 2`,
`g 0 — ⋯ — g (k-1)` a walk, half-loops at `g 0` and `g (k-1)`: `∑ cp(g a) ≤ ∑ cm(g a)`. -/
theorem hpath_pairing {n : Nat} {A : Nat → Nat → Nat} {N cp cm : Nat → Nat} (k : Nat)
    (hk : 2 ≤ k) {g : Nat → Nat} (hg : FInj n k g) (hsymm : ∀ i j, A i j = A j i)
    (hchain : ∀ i, i + 1 < k → 1 ≤ A (g i) (g (i + 1)))
    (hh0 : 1 ≤ A (g 0) (g 0)) (hh1 : 1 ≤ A (g (k - 1)) (g (k - 1)))
    (hbal : ∀ i < n, fsum n (fun j => A i j * N j) + cp i ≤ 2 * N i + cm i) :
    fsum k (fun a => 1 * cp (g a)) ≤ fsum k (fun a => 1 * cm (g a)) := by
  have hle : ∀ a < k, ∀ b < k, hpathB k a b ≤ A (g a) (g b) := by
    intro a ha b hb
    unfold hpathB
    rw [chain_adj]
    by_cases hab : a = b
    · subst hab
      rw [if_neg (by omega)]
      by_cases h0 : a = 0
      · subst h0
        rw [if_pos ⟨rfl, rfl⟩, if_neg (by omega)]; simpa using hh0
      · rw [if_neg (by omega)]
        by_cases h1 : a = k - 1
        · subst h1; rw [if_pos ⟨rfl, rfl⟩]; simpa using hh1
        · rw [if_neg (by omega)]; exact Nat.zero_le _
    · have e1 : ¬ (a = 0 ∧ b = 0) := by omega
      have e2 : ¬ (a = k - 1 ∧ b = k - 1) := by omega
      rw [if_neg e1, if_neg e2, Nat.add_zero, Nat.add_zero]
      split
      · rename_i h
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hchain a hb
        · rw [hsymm]; exact hchain b ha
      · exact Nat.zero_le _
  exact (Setup.pairing_le (B := hpathB k) (δ := fun _ => 1)
    ⟨hg, fun a _ b _ => hpathB_symm k a b, hle, hpathB_null k hk, hbal⟩)

end HalfLoop
end N2.Quiver
