import N2Classification.Quiver.HalfLoop

/-!
# Q5 (a): SU quivers with rank-two tensor decorations

Model. SU nodes `0, …, n-1` with ranks `N i`, symmetric bifundamental/adjoint multiplicities
`A` (loops counted twice, as in `classification_balanced`), and at each node `a i`
antisymmetric and `s i` symmetric tensors. The fundamentals fill the slack, so conformality
(`b = 0` at every node) is the **decorated balance**
  `(A N)ᵢ + aᵢ (Nᵢ − 2) + sᵢ (Nᵢ + 2) ≤ 2 Nᵢ`
(`ℓ(□) = 1`, `ℓ(Λ²) = N−2`, `ℓ(S²) = N+2`, `ℓ(adj) = 2N`).

Effective form. With `x = a + s` half-loops on the diagonal (`effA`):
  `(A' N)ᵢ + 2 sᵢ ≤ 2 Nᵢ + 2 aᵢ`,
a shifted balance with `cp = 2s`, `cm = 2a` (`decorated_shifted`).

Main result here: `classification_sym` (symmetric tensors only). A connected SU quiver with
at least one `S²` and no `Λ²` is a **path** `A_k` with exactly one `S²`, sitting at an end
node (and fundamentals anywhere). Proof: the undecorated quiver is finite ADE by
`classification_shifted_nonneg` (an affine shape would force `s = 0`); then a half-loop
vertex of degree ≥ 2, a half-loop at a leaf of a `D`/`E` tree, or two half-loops, give an
embedded `forkB`/`hpathB` with `∑ δ cp > 0 = ∑ δ cm`.

The general case (with `Λ²`, `cm ≠ 0`) is stated in `Targets/Quiver.lean`; the same lemmas
give its budget inequalities (`fork_budget`, `hpath_budget` below).
-/

namespace N2.Quiver
namespace Decorated

open Shifted HalfLoop

/-- Effective adjacency: `x i` half-loops added on the diagonal. -/
def effA (A : Nat → Nat → Nat) (x : Nat → Nat) (i j : Nat) : Nat :=
  A i j + if i = j then x i else 0

theorem effA_symm {A : Nat → Nat → Nat} (hsymm : ∀ i j, A i j = A j i) (x : Nat → Nat) :
    ∀ i j, effA A x i j = effA A x j i := by
  intro i j; unfold effA; rw [hsymm]; by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem fsum_effA (n : Nat) (A : Nat → Nat → Nat) (x N : Nat → Nat) {i : Nat} (hi : i < n) :
    fsum n (fun j => effA A x i j * N j) = fsum n (fun j => A i j * N j) + x i * N i := by
  have : fsum n (fun j => effA A x i j * N j) =
      fsum n (fun j => A i j * N j) + fsum n (fun j => if j = i then x i * N j else 0) := by
    rw [← fsum_add]; apply fsum_congr; intro j _; unfold effA
    rw [Nat.add_mul]; by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]; simp
  rw [this, fsum_ite_pred n i _ _ (fun _ _ => Iff.rfl), if_pos hi]

/-- Decorated balance: bifundamentals, adjoints, `a i` copies of `Λ²` and `s i` copies of `S²`
at node `i`, fundamentals filling the slack. -/
def DecBal (n : Nat) (A : Nat → Nat → Nat) (N a s : Nat → Nat) : Prop :=
  ∀ i < n, fsum n (fun j => A i j * N j) + a i * (N i - 2) + s i * (N i + 2) ≤ 2 * N i

/-- The decorated balance as a shifted balance for the effective adjacency. -/
theorem decorated_shifted {n : Nat} {A : Nat → Nat → Nat} {N a s : Nat → Nat}
    (h : DecBal n A N a s) (ha : ∀ i < n, 0 < a i → 2 ≤ N i) :
    ∀ i < n, fsum n (fun j => effA A (fun i => a i + s i) i j * N j) + 2 * s i ≤
      2 * N i + 2 * a i := by
  intro i hi
  rw [fsum_effA n A _ N hi]
  have h1 := h i hi
  have h2 : a i * (N i - 2) + 2 * a i = a i * N i := by
    rcases Nat.eq_zero_or_pos (a i) with h0 | h0
    · rw [h0]; simp
    · have := ha i hi h0
      rw [Nat.mul_comm 2 (a i), ← Nat.mul_add, Nat.sub_add_cancel this]
  simp only [Nat.add_mul, Nat.mul_add] at h1 ⊢
  omega

/-! ## Budget lemmas -/

theorem fsum_zero_of (m : Nat) {g : Nat → Nat} (h : ∀ a < m, g a = 0) : fsum m g = 0 :=
  (fsum_congr m h).trans (fsum_zero_fun m)

/-- A half-loop vertex at the end of a fork (`forkB`) inside a shifted-balanced quiver without
negative shifts on the fork: impossible as soon as the half-loop vertex has a positive shift. -/
theorem fork_contra {n : Nat} {A : Nat → Nat → Nat} {N cp cm : Nat → Nat} (L : Nat)
    {g : Nat → Nat} (hg : FInj n (L + 3) g) (hsymm : ∀ i j, A i j = A j i)
    (hchain : ∀ i < L, 1 ≤ A (g i) (g (i + 1)))
    (hl1 : 1 ≤ A (g L) (g (L + 1))) (hl2 : 1 ≤ A (g L) (g (L + 2)))
    (hhalf : 1 ≤ A (g 0) (g 0))
    (hbal : ∀ i < n, fsum n (fun j => A i j * N j) + cp i ≤ 2 * N i + cm i)
    (hcm : ∀ a < L + 3, cm (g a) = 0) (hcp : 0 < cp (g 0)) : False := by
  have h := fork_pairing L hg hsymm hchain hl1 hl2 hhalf hbal
  have hz : fsum (L + 3) (fun a => forkδ L a * cm (g a)) = 0 :=
    fsum_zero_of _ (fun a ha => by rw [hcm a ha, Nat.mul_zero])
  have := single_le_fsum (L + 3) (fun a => forkδ L a * cp (g a)) (show 0 < L + 3 by omega)
  have h2 : forkδ L 0 = 2 := by simp [forkδ]
  simp only [h2] at this
  omega

theorem hpath_contra {n : Nat} {A : Nat → Nat → Nat} {N cp cm : Nat → Nat} (k : Nat)
    (hk : 2 ≤ k) {g : Nat → Nat} (hg : FInj n k g) (hsymm : ∀ i j, A i j = A j i)
    (hchain : ∀ i, i + 1 < k → 1 ≤ A (g i) (g (i + 1)))
    (hh0 : 1 ≤ A (g 0) (g 0)) (hh1 : 1 ≤ A (g (k - 1)) (g (k - 1)))
    (hbal : ∀ i < n, fsum n (fun j => A i j * N j) + cp i ≤ 2 * N i + cm i)
    (hcm : ∀ a < k, cm (g a) = 0) (hcp : 0 < cp (g 0)) : False := by
  have h := hpath_pairing k hk hg hsymm hchain hh0 hh1 hbal
  have hz : fsum k (fun a => 1 * cm (g a)) = 0 :=
    fsum_zero_of _ (fun a ha => by rw [hcm a ha, Nat.mul_zero])
  have := single_le_fsum k (fun a => 1 * cp (g a)) (show 0 < k by omega)
  try simp only at this
  omega

/-! ## Symmetric tensors only -/

section
variable {n : Nat} {A : Nat → Nat → Nat} {N s : Nat → Nat}

/-- Data extracted from an isomorphism onto a pattern. -/
theorem iso_data {P : Pattern} {vs : List Nat} (hiso : IsoTo n A P vs) :
    FInj n P.m (fun a => vs.getD a 0) ∧ (∀ i < n, ∃ a < P.m, vs.getD a 0 = i) ∧
      ∀ a < P.m, ∀ b < P.m, A (vs.getD a 0) (vs.getD b 0) = P.adj a b := by
  obtain ⟨hlen, hnd, hlt, hall, hadj⟩ := hiso
  refine ⟨⟨fun a ha => hlt _ (getD_mem vs a (by omega)),
    fun a ha b hb he => getD_inj_of_nodup vs hnd (by omega) (by omega) he⟩, fun i hi => ?_,
    fun a ha b hb => hadj a b ha hb⟩
  obtain ⟨a, ha, he⟩ := exists_getD_of_mem vs i (hall i hi)
  exact ⟨a, by omega, he⟩

/-- Composition of an injective index map with an injective vertex map. -/
theorem finj_comp {m k : Nat} {f h : Nat → Nat} (hf : FInj n m f) (hlt : ∀ i < k, h i < m)
    (hinj : ∀ i < k, ∀ j < k, h i = h j → i = j) : FInj n k (fun i => f (h i)) :=
  ⟨fun i hi => hf.lt _ (hlt i hi),
    fun i hi j hj he => hinj i hi j hj (hf.inj _ (hlt i hi) _ (hlt j hj) he)⟩

variable (hsymm : ∀ i j, A i j = A j i)
  (hbal' : ∀ i < n, fsum n (fun j => effA A s i j * N j) + 2 * s i ≤ 2 * N i + 0)

include hsymm hbal'

/-- In the `S²`-only effective quiver, a vertex with an `S²` has no two distinct neighbours. -/
theorem no_fork0 {v u w : Nat} (hv : v < n) (hu : u < n) (hw : w < n) (huv : u ≠ v)
    (hwv : w ≠ v) (huw : u ≠ w) (hAu : 1 ≤ A v u) (hAw : 1 ≤ A v w) (hs : 0 < s v) : False := by
  let g : Nat → Nat := fun i => if i = 0 then v else if i = 1 then u else w
  have hg : FInj n 3 g := ⟨fun i hi => by simp only [g]; split <;> (try split) <;> omega,
    fun i hi j hj he => by simp only [g] at he; (repeat' split at he) <;> omega⟩
  refine fork_contra (cp := fun i => 2 * s i) (cm := fun _ => 0) 0 hg (effA_symm hsymm s)
    (fun i hi => absurd hi (Nat.not_lt_zero _)) ?_ ?_ ?_ hbal' (fun _ _ => rfl) ?_
  · show 1 ≤ effA A s v u; unfold effA; omega
  · show 1 ≤ effA A s v w; unfold effA; omega
  · show 1 ≤ effA A s v v; unfold effA; simp; omega
  · show 0 < 2 * s v; omega

variable {P : Pattern} {vs : List Nat} (hiso : IsoTo n A P vs)
include hiso

/-- A fork inside the pattern (given by an index map `h`) whose half-loop vertex carries an
`S²` is impossible. -/
theorem fork_idx (L : Nat) (h : Nat → Nat) (hlt : ∀ i < L + 3, h i < P.m)
    (hinj : ∀ i < L + 3, ∀ j < L + 3, h i = h j → i = j)
    (hch : ∀ i < L, 1 ≤ P.adj (h i) (h (i + 1)))
    (hl1 : 1 ≤ P.adj (h L) (h (L + 1))) (hl2 : 1 ≤ P.adj (h L) (h (L + 2)))
    (hs : 0 < s (vs.getD (h 0) 0)) : False := by
  obtain ⟨hf, _, hadj⟩ := iso_data hiso
  have hA : ∀ a < P.m, ∀ b < P.m, 1 ≤ P.adj a b →
      1 ≤ effA A s (vs.getD a 0) (vs.getD b 0) := by
    intro a ha b hb h1; unfold effA; rw [hadj a ha b hb]; omega
  refine fork_contra (cp := fun i => 2 * s i) (cm := fun _ => 0) L
    (g := fun i => vs.getD (h i) 0) (finj_comp hf hlt hinj) (effA_symm hsymm s)
    (fun i hi => hA _ (hlt i (by omega)) _ (hlt (i + 1) (by omega)) (hch i hi))
    (hA _ (hlt L (by omega)) _ (hlt _ (by omega)) hl1)
    (hA _ (hlt L (by omega)) _ (hlt _ (by omega)) hl2) ?_ hbal' (fun _ _ => rfl) ?_
  · show 1 ≤ effA A s (vs.getD (h 0) 0) (vs.getD (h 0) 0); unfold effA; rw [if_pos rfl]; omega
  · show 0 < 2 * s (vs.getD (h 0) 0); omega

/-- Two `S²` vertices joined by a path inside the pattern are impossible. -/
theorem hpath_idx (k : Nat) (hk : 2 ≤ k) (h : Nat → Nat) (hlt : ∀ i < k, h i < P.m)
    (hinj : ∀ i < k, ∀ j < k, h i = h j → i = j)
    (hch : ∀ i, i + 1 < k → 1 ≤ P.adj (h i) (h (i + 1)))
    (hs0 : 0 < s (vs.getD (h 0) 0)) (hs1 : 0 < s (vs.getD (h (k - 1)) 0)) : False := by
  obtain ⟨hf, _, hadj⟩ := iso_data hiso
  have hA : ∀ a < P.m, ∀ b < P.m, 1 ≤ P.adj a b →
      1 ≤ effA A s (vs.getD a 0) (vs.getD b 0) := by
    intro a ha b hb h1; unfold effA; rw [hadj a ha b hb]; omega
  refine hpath_contra (cp := fun i => 2 * s i) (cm := fun _ => 0) k hk
    (g := fun i => vs.getD (h i) 0) (finj_comp hf hlt hinj) (effA_symm hsymm s)
    (fun i hi => hA _ (hlt i (by omega)) _ (hlt (i + 1) (by omega)) (hch i hi)) ?_ ?_ hbal'
    (fun _ _ => rfl) ?_
  · show 1 ≤ effA A s (vs.getD (h 0) 0) (vs.getD (h 0) 0); unfold effA; rw [if_pos rfl]; omega
  · show 1 ≤ effA A s (vs.getD (h (k - 1)) 0) (vs.getD (h (k - 1)) 0)
    unfold effA; rw [if_pos rfl]; omega
  · show 0 < 2 * s (vs.getD (h 0) 0); omega

end

/-! ### The path case -/

section
variable {n : Nat} {A : Nat → Nat → Nat} {N s : Nat → Nat}
  (hsymm : ∀ i j, A i j = A j i)
  (hbal' : ∀ i < n, fsum n (fun j => effA A s i j * N j) + 2 * s i ≤ 2 * N i + 0)
  {k : Nat} {vs : List Nat} (hiso : IsoTo n A (path k) vs)
include hsymm hbal' hiso

theorem path_end {p : Nat} (hp : p < k) (hs : 0 < s (vs.getD p 0)) : p = 0 ∨ p + 1 = k := by
  apply Classical.byContradiction; intro hne
  refine fork_idx hsymm hbal' hiso 0 (fun i => if i = 0 then p else if i = 1 then p - 1 else p + 1)
    (fun i hi => by show _ < k; (try dsimp only); (repeat' split) <;> omega)
    (fun i hi j hj he => by (try simp only at he); (repeat' split at he) <;> omega)
    (fun i hi => absurd hi (Nat.not_lt_zero _)) ?_ ?_ (by simpa using hs)
  · show 1 ≤ (path k).adj p (p - 1); rw [Graph.path_adj, if_pos (by omega)]; exact Nat.le_refl 1
  · show 1 ≤ (path k).adj p (p + 1); rw [Graph.path_adj, if_pos (by omega)]; exact Nat.le_refl 1

theorem path_unique {p q : Nat} (_hp : p < k) (hq : q < k) (hpq : p < q)
    (hs0 : 0 < s (vs.getD p 0)) (hs1 : 0 < s (vs.getD q 0)) : False := by
  refine hpath_idx hsymm hbal' hiso (q - p + 1) (by omega) (fun i => p + i)
    (fun i hi => by show _ < k; (try dsimp only); omega) (fun i _ j _ he => by (try simp only at he); omega)
    (fun i hi => by simp only [Graph.path_adj]; (repeat' split) <;> omega) (by simpa using hs0) ?_
  show 0 < s (vs.getD (p + (q - p + 1 - 1)) 0)
  rw [show p + (q - p + 1 - 1) = q by omega]; exact hs1

end

/-! ### The `D`/`E` case -/

macro "tri_omega" : tactic => `(tactic| first | omega | (unfold Graph.TriAdj Graph.ArmE; omega))

section
variable {n : Nat} {A : Nat → Nat → Nat} {N s : Nat → Nat}
  (hsymm : ∀ i j, A i j = A j i)
  (hbal' : ∀ i < n, fsum n (fun j => effA A s i j * N j) + 2 * s i ≤ 2 * N i + 0)
  {p q r : Nat} {vs : List Nat} (hiso : IsoTo n A (tri p q r) vs)
include hsymm hbal' hiso

omit hsymm hbal' hiso in
theorem tri_adj1 {a b : Nat} (h : Graph.TriAdj p q r a b) : 1 ≤ (tri p q r).adj a b := by
  rw [Graph.tri_adj, if_pos h]; exact Nat.le_refl 1

/-- In a `T(p,q,r)` tree with three non-empty arms, no vertex carries an `S²`. -/
theorem tri_no_sym (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) {x : Nat} (hx : x < 1 + p + q + r)
    (hs : 0 < s (vs.getD x 0)) : False := by
  have hm : (tri p q r).m = 1 + p + q + r := rfl
  -- a vertex with two neighbours `y`, `z`
  have two : ∀ y z, y < 1 + p + q + r → z < 1 + p + q + r → y ≠ x → z ≠ x → y ≠ z →
      Graph.TriAdj p q r x y → Graph.TriAdj p q r x z → False := by
    intro y z hy hz hyx hzx hyz h1 h2
    exact fork_idx hsymm hbal' hiso 0 (fun i => if i = 0 then x else if i = 1 then y else z)
      (fun i hi => by rw [hm]; (try dsimp only); (repeat' split) <;> omega)
      (fun i hi j hj he => by (try simp only at he); (repeat' split at he) <;> omega)
      (fun i hi => absurd hi (Nat.not_lt_zero _)) (tri_adj1 (by simpa using h1))
      (tri_adj1 (by simpa using h2)) (by simpa using hs)
  -- a leaf at the end of an arm `[st, st + ℓ)`, the other arms starting at `u`, `w`
  have leaf : ∀ st ℓ u w, 1 ≤ ℓ → x = st + ℓ - 1 → 1 ≤ st →
      (∀ i < ℓ, i + 1 < ℓ → Graph.TriAdj p q r (x - i) (x - i - 1)) →
      Graph.TriAdj p q r st 0 → Graph.TriAdj p q r 0 u → Graph.TriAdj p q r 0 w →
      u < 1 + p + q + r → w < 1 + p + q + r → 1 ≤ u → 1 ≤ w → u ≠ w →
      (u < st ∨ st + ℓ ≤ u) → (w < st ∨ st + ℓ ≤ w) → False := by
    intro st ℓ u w hℓ hxe hst hch h0 hu hw hu' hw' hu1 hw1 huw hus hws
    let h : Nat → Nat :=
      fun i => if i < ℓ then x - i else if i = ℓ then 0 else if i = ℓ + 1 then u else w
    have e0 : h ℓ = 0 := by
      show (if _ < ℓ then _ else _) = _
      (repeat' split) <;> omega
    have e1 : h (ℓ + 1) = u := by
      show (if _ < ℓ then _ else _) = _
      (repeat' split) <;> omega
    have e2 : h (ℓ + 2) = w := by
      show (if _ < ℓ then _ else _) = _
      (repeat' split) <;> omega
    have eh0 : h 0 = x := by
      show (if _ < ℓ then _ else _) = _
      (repeat' split) <;> omega
    exact fork_idx hsymm hbal' hiso ℓ h
      (fun i hi => by rw [hm]; simp only [h]; (repeat' split) <;> omega)
      (fun i hi j hj he => by simp only [h] at he; (repeat' split at he) <;> omega)
      (fun i hi => by
        apply tri_adj1
        by_cases h' : i + 1 < ℓ
        · have a1 : h i = x - i := by simp only [h]; rw [if_pos hi]
          have a2 : h (i + 1) = x - i - 1 := by
            simp only [h]; rw [if_pos h']; omega
          rw [a1, a2]; exact hch i hi h'
        · have a1 : h i = st := by simp only [h]; rw [if_pos hi]; omega
          have a2 : h (i + 1) = 0 := by simp only [h]; (repeat' split) <;> omega
          rw [a1, a2]; exact h0)
      (by rw [e0, e1]; exact tri_adj1 hu)
      (by rw [e0, e2]; exact tri_adj1 hw)
      (by rw [eh0]; exact hs)
  rcases (by tri_omega : x = 0 ∨ (1 ≤ x ∧ x < p) ∨ x = p ∨ (p + 1 ≤ x ∧ x < p + q) ∨ x = p + q ∨
      (p + q + 1 ≤ x ∧ x < p + q + r) ∨ x = p + q + r) with h | h | h | h | h | h | h
  · exact two 1 (p + 1) (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega)
  · exact two (x - 1) (x + 1) (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega)
      (by tri_omega)
  · exact leaf 1 p (p + 1) (p + q + 1) hp (by tri_omega) (by tri_omega) (fun i _ _ => by tri_omega)
      (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega)
      (by tri_omega) (by tri_omega)
  · exact two (if x = p + 1 then 0 else x - 1) (x + 1) (by split <;> tri_omega) (by tri_omega)
      (by split <;> tri_omega) (by tri_omega) (by split <;> tri_omega) (by split <;> tri_omega) (by tri_omega)
  · exact leaf (p + 1) q 1 (p + q + 1) hq (by tri_omega) (by tri_omega) (fun i _ _ => by tri_omega)
      (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega)
      (by tri_omega) (by tri_omega)
  · exact two (if x = p + q + 1 then 0 else x - 1) (x + 1) (by split <;> tri_omega) (by tri_omega)
      (by split <;> tri_omega) (by tri_omega) (by split <;> tri_omega) (by split <;> tri_omega) (by tri_omega)
  · exact leaf (p + q + 1) r 1 (p + 1) hr (by tri_omega) (by tri_omega) (fun i _ _ => by tri_omega)
      (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega) (by tri_omega)
      (by tri_omega) (by tri_omega)

end

/-! ### Main theorem: symmetric tensors only -/

/-- **Classification of `S²`-decorated SU quivers** (rank-free, size-free). A connected SU
quiver with bifundamentals, adjoints, fundamentals and symmetric tensors (no antisymmetric
ones), with at least one `S²`, is conformal only if its bifundamental graph is a path `A_k`
and it carries exactly one `S²`, at an end node. (Conversely every such configuration with
`(A N)ᵢ + sᵢ(Nᵢ+2) ≤ 2Nᵢ` is conformal after adding fundamentals; these are the finite
`A`-type chains ending on an orientifold.) -/
theorem classification_sym (n : Nat) (A : Nat → Nat → Nat) (N s : Nat → Nat)
    (hn : 0 < n) (hsymm : ∀ i j, A i j = A j i)
    (hsupp : Supported n A) (hconn : Connected n A)
    (hloop : ∀ i < n, A i i % 2 = 0) (hN : ∀ i < n, 0 < N i)
    (hbal : DecBal n A N (fun _ => 0) s) (hs : ∃ i < n, 0 < s i) :
    ∃ k vs e, IsoTo n A (path k) vs ∧ (e = vs.getD 0 0 ∨ e = vs.getD (k - 1) 0) ∧
      ∀ i < n, s i = if i = e then 1 else 0 := by
  have hb : ∀ i < n, fsum n (fun j => A i j * N j) + s i * (N i + 2) ≤ 2 * N i := by
    intro i hi; have := hbal i hi; simp only [Nat.zero_mul, Nat.add_zero] at this; exact this
  have hle1 : ∀ i < n, s i ≤ 1 := by
    intro i hi
    have h1 := hb i hi
    apply Classical.byContradiction; intro h2
    have : 2 * (N i + 2) ≤ s i * (N i + 2) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hbal' : ∀ i < n, fsum n (fun j => effA A s i j * N j) + 2 * s i ≤ 2 * N i + 0 := by
    intro i hi
    rw [fsum_effA n A s N hi]
    have := hb i hi
    rw [Nat.mul_add] at this
    omega
  obtain ⟨i₀, hi₀, hs₀⟩ := hs
  rcases classification_shifted_nonneg n A N (fun i => s i * (N i + 2)) hn hsymm hsupp hconn
      hloop hN hb with ⟨P, vs, hP, hiso⟩ | ⟨P, vs, _, _, _, hc0, _⟩
  · obtain ⟨hf, hcov, _⟩ := iso_data hiso
    obtain ⟨x, hx, hx₀⟩ := hcov i₀ hi₀
    rcases hP with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | rfl | rfl | rfl
    · -- the path
      have hxk : x < k := hx
      have hsx : 0 < s (vs.getD x 0) := by rw [hx₀]; exact hs₀
      refine ⟨k, vs, vs.getD x 0, hiso, ?_, fun i hi => ?_⟩
      · rcases path_end hsymm hbal' hiso hxk hsx with h | h
        · left; rw [h]
        · right; rw [show k - 1 = x by omega]
      · obtain ⟨y, hy, rfl⟩ := hcov i hi
        have hyk : y < k := hy
        by_cases hyx : vs.getD y 0 = vs.getD x 0
        · rw [if_pos hyx, hyx]
          have := hle1 _ (hf.lt x hxk); omega
        · rw [if_neg hyx]
          apply Classical.byContradiction; intro hsy
          have hsy' : 0 < s (vs.getD y 0) := by omega
          have hne : y ≠ x := fun h => hyx (by rw [h])
          rcases Nat.lt_or_gt_of_ne hne with h | h
          · exact path_unique hsymm hbal' hiso hyk hxk h hsy' hsx
          · exact path_unique hsymm hbal' hiso hxk hyk h hsx hsy'
    · exact (tri_no_sym hsymm hbal' hiso (by omega) (by omega) (by omega) hx
        (by rw [hx₀]; exact hs₀)).elim
    · exact (tri_no_sym hsymm hbal' hiso (by omega) (by omega) (by omega) hx
        (by rw [hx₀]; exact hs₀)).elim
    · exact (tri_no_sym hsymm hbal' hiso (by omega) (by omega) (by omega) hx
        (by rw [hx₀]; exact hs₀)).elim
    · exact (tri_no_sym hsymm hbal' hiso (by omega) (by omega) (by omega) hx
        (by rw [hx₀]; exact hs₀)).elim
  · exfalso
    have := hc0 i₀ hi₀
    try simp only at this
    rcases Nat.mul_eq_zero.mp this with h | h <;> omega

end Decorated
end N2.Quiver
