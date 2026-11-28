import N2Classification.Quiver.Graph

/-!
# Q5: shifted rigidity (rank-free, size-free)

Node-local matter (antisymmetric / symmetric tensors on SU nodes) and SO–USp
half-bifundamentals turn the balance inequality `(A N)ᵢ ≤ 2 Nᵢ` into a **shifted** one
  `(A N)ᵢ + cpᵢ ≤ 2 Nᵢ + cmᵢ`,
with an integer shift `cᵢ = cpᵢ - cmᵢ`, split into its positive part `cp` and its negative
part `cm` (both in `ℕ`, so that everything stays in `ℕ`).

**Shifted pairing.** Let `B` be a symmetric matrix on `[0, m)` with a null vector `δ`
(`B δ = 2 δ`), and `f : [0, m) → [0, n)` an injective vertex map with `B a b ≤ A (f a) (f b)`
(an embedded, not necessarily induced, subgraph). Then
  `∑ₐ δₐ cp(f a) + ∑ₐ δₐ ((A N)_{f a} − (B N∘f)ₐ) ≤ ∑ₐ δₐ cm(f a)`.
The middle term counts the edges of `A` at `f a` not in `B` (inside the image or towards
the outside), weighted by the labels at their far ends. Consequences:

* `shifted_pairing_le`: `∑ δ cp ≤ ∑ δ cm` (the pairing `δᵀ c ≤ 0`);
* `shifted_outer_le`, `shifted_inner_le`: **label bounds** for every vertex adjacent to the
  embedded pattern by an edge not in `B`: `δₐ · A_{f a, j} · N_j + ∑ δ cp ≤ ∑ δ cm`;
* `shifted_eq_local`, `shifted_eq_connected`: **equality case.** If `∑ δ cp ≥ ∑ δ cm`, then on
  the support of `δ` the rows of `A` are those of `B` and the shifted balance is exact; with
  `δ > 0` and `A` connected, `f` is onto, `A = B` and the shifted balance is exact everywhere.

Unlike `Pattern`, `B` is an arbitrary symmetric matrix: odd diagonal entries (half-loops,
used for `Λ²`/`S²` decorations in `Quiver/Decorated.lean`) are allowed.

The pattern versions (`Pattern`, `Embeds`) are `embedded_shifted_le`, `embedded_shifted_eq`.
The corollary for non-negative shifts is `classification_shifted_nonneg`:
`classification_balanced` persists, and `c = 0` in the affine case.
-/

namespace N2.Quiver
namespace Shifted

/-- The image list of `f` on `[0, m)`. -/
def img (m : Nat) (f : Nat → Nat) : List Nat := (List.range m).map f

/-- `f` is an injective map `[0, m) → [0, n)`. -/
structure FInj (n m : Nat) (f : Nat → Nat) : Prop where
  lt : ∀ a < m, f a < n
  inj : ∀ a < m, ∀ b < m, f a = f b → a = b

theorem mem_img {m : Nat} {f : Nat → Nat} {j : Nat} : j ∈ img m f ↔ ∃ a < m, f a = j := by
  simp [img]

theorem FInj.nodup {n m : Nat} {f : Nat → Nat} (h : FInj n m f) : (img m f).Nodup :=
  Graph.nodup_range_map m f h.inj

theorem FInj.img_lt {n m : Nat} {f : Nat → Nat} (h : FInj n m f) : ∀ v ∈ img m f, v < n := by
  intro v hv
  obtain ⟨a, ha, rfl⟩ := mem_img.mp hv
  exact h.lt a ha

/-- **Row splitting.** A row sum is the part on the image of `f` plus the part outside. -/
theorem row_split {n m : Nat} {f : Nat → Nat} (hf : FInj n m f) (g : Nat → Nat) :
    fsum n g = fsum m (fun b => g (f b)) + fsum n (fun j => if j ∈ img m f then 0 else g j) := by
  have h := lsum_add_fsum_compl n (img m f) hf.nodup hf.img_lt g
  rw [← h]
  simp only [img, List.map_map]
  rfl

/-- **Pairing with a null vector.** For `B` symmetric on `[0,m)` with `B δ = 2 δ`:
`∑ₐ δₐ (B M)ₐ = ∑ₐ δₐ · 2 Mₐ`. -/
theorem pairing_null (m : Nat) (B : Nat → Nat → Nat) (δ M : Nat → Nat)
    (hBsymm : ∀ a < m, ∀ b < m, B a b = B b a)
    (hnull : ∀ a < m, fsum m (fun b => B a b * δ b) = 2 * δ a) :
    fsum m (fun a => δ a * fsum m (fun b => B a b * M b)) =
      fsum m (fun a => δ a * (2 * M a)) := by
  calc fsum m (fun a => δ a * fsum m (fun b => B a b * M b))
      = fsum m (fun a => fsum m (fun b => δ a * (B a b * M b))) := by
        apply fsum_congr; intro a _; rw [fsum_mul_left]
    _ = fsum m (fun b => fsum m (fun a => δ a * (B a b * M b))) := fsum_comm _ _ _
    _ = fsum m (fun b => M b * fsum m (fun a => B b a * δ a)) := by
        apply fsum_congr; intro b hb
        rw [← fsum_mul_left]; apply fsum_congr; intro a ha
        rw [hBsymm a ha b hb]; ac_rfl
    _ = fsum m (fun b => M b * (2 * δ b)) := by
        apply fsum_congr; intro b hb; rw [hnull b hb]
    _ = fsum m (fun a => δ a * (2 * M a)) := by
        apply fsum_congr; intro a _; ac_rfl

section
variable (n m : Nat) (A B : Nat → Nat → Nat) (f : Nat → Nat) (δ N cp cm : Nat → Nat)

/-- `∑_{b<m} B a b · N (f b)`: the pattern part of the row of `f a`. -/
def bsum (a : Nat) : Nat := fsum m (fun b => B a b * N (f b))
/-- `∑_{b<m} A (f a) (f b) · N (f b)`: the row of `f a` restricted to the image. -/
def isum (a : Nat) : Nat := fsum m (fun b => A (f a) (f b) * N (f b))
/-- The row of `f a` outside the image. -/
def osum (a : Nat) : Nat := fsum n (fun j => if j ∈ img m f then 0 else A (f a) j * N j)

/-- Hypotheses of the shifted pairing: an embedded symmetric `B` with null vector `δ`, in a
quiver `(A, N)` satisfying the shifted balance `(A N)ᵢ + cpᵢ ≤ 2 Nᵢ + cmᵢ`. -/
structure Setup : Prop where
  finj : FInj n m f
  symm : ∀ a < m, ∀ b < m, B a b = B b a
  le : ∀ a < m, ∀ b < m, B a b ≤ A (f a) (f b)
  null : ∀ a < m, fsum m (fun b => B a b * δ b) = 2 * δ a
  bal : ∀ i < n, fsum n (fun j => A i j * N j) + cp i ≤ 2 * N i + cm i

variable {n m A B f δ N cp cm}

theorem Setup.row (h : Setup n m A B f δ N cp cm) (a : Nat) :
    fsum n (fun j => A (f a) j * N j) = isum m A f N a + osum n m A f N a :=
  row_split h.finj _

theorem Setup.bsum_le (h : Setup n m A B f δ N cp cm) {a : Nat} (ha : a < m) :
    bsum m B f N a ≤ isum m A f N a :=
  fsum_le m (fun b hb => Nat.mul_le_mul_right _ (h.le a ha b hb))

/-- **Shifted pairing (main inequality).**
`∑ δ cp + ∑ δ (extra edges inside the image) + ∑ δ (edges leaving the image) ≤ ∑ δ cm`. -/
theorem Setup.pairing (h : Setup n m A B f δ N cp cm) :
    fsum m (fun a => δ a * cp (f a)) +
      fsum m (fun a => δ a * (isum m A f N a - bsum m B f N a)) +
      fsum m (fun a => δ a * osum n m A f N a) ≤
    fsum m (fun a => δ a * cm (f a)) := by
  have hp := pairing_null m B δ (fun b => N (f b)) h.symm h.null
  have hterm : ∀ a < m,
      δ a * bsum m B f N a + δ a * (isum m A f N a - bsum m B f N a) +
        δ a * osum n m A f N a + δ a * cp (f a) ≤
      δ a * (2 * N (f a)) + δ a * cm (f a) := by
    intro a ha
    have h1 := h.bal (f a) (h.finj.lt a ha)
    rw [h.row a] at h1
    have h2 := h.bsum_le ha
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    apply Nat.mul_le_mul_left
    omega
  have hs := fsum_le m hterm
  simp only [fsum_add] at hs
  have : fsum m (fun a => δ a * bsum m B f N a) = fsum m (fun a => δ a * (2 * N (f a))) := hp
  omega

/-- `δᵀ c ≤ 0`: the positive part of the shift, paired with `δ`, is at most the negative
part. -/
theorem Setup.pairing_le (h : Setup n m A B f δ N cp cm) :
    fsum m (fun a => δ a * cp (f a)) ≤ fsum m (fun a => δ a * cm (f a)) := by
  have := h.pairing; omega

theorem single_le_fsum (m : Nat) (g : Nat → Nat) {a : Nat} (ha : a < m) : g a ≤ fsum m g := by
  induction m with
  | zero => omega
  | succ m ih =>
      rw [fsum_succ]
      by_cases h : a = m
      · subst h; omega
      · have := ih (by omega); omega

/-- **Label bound at an outside neighbour.** If `j` is not in the image and is joined to
`f a`, then `δₐ · A_{f a, j} · N_j + ∑ δ cp ≤ ∑ δ cm`. -/
theorem Setup.outer_le (h : Setup n m A B f δ N cp cm) {a j : Nat} (ha : a < m) (hj : j < n)
    (hjo : j ∉ img m f) :
    δ a * (A (f a) j * N j) + fsum m (fun a => δ a * cp (f a)) ≤
      fsum m (fun a => δ a * cm (f a)) := by
  have hp := h.pairing
  have h1 : A (f a) j * N j ≤ osum n m A f N a := by
    have := single_le_fsum n (fun j => if j ∈ img m f then 0 else A (f a) j * N j) hj
    simp only [hjo, if_false] at this
    exact this
  have h2 : δ a * osum n m A f N a ≤ fsum m (fun a => δ a * osum n m A f N a) :=
    single_le_fsum m (fun a => δ a * osum n m A f N a) ha
  have h3 := Nat.mul_le_mul_left (δ a) h1
  omega

/-- **Label bound at an extra edge inside the image.** -/
theorem Setup.inner_le (h : Setup n m A B f δ N cp cm) {a b : Nat} (ha : a < m) (hb : b < m) :
    δ a * ((A (f a) (f b) - B a b) * N (f b)) + fsum m (fun a => δ a * cp (f a)) ≤
      fsum m (fun a => δ a * cm (f a)) := by
  have hp := h.pairing
  have h1 : (A (f a) (f b) - B a b) * N (f b) ≤ isum m A f N a - bsum m B f N a := by
    have hd : bsum m B f N a + fsum m (fun b => (A (f a) (f b) - B a b) * N (f b)) =
        isum m A f N a := by
      unfold bsum isum
      rw [← fsum_add]
      apply fsum_congr; intro c hc
      rw [← Nat.add_mul]; congr 1
      have := h.le a ha c hc; omega
    have := single_le_fsum m (fun b => (A (f a) (f b) - B a b) * N (f b)) hb
    try simp only at this
    omega
  have h2 := single_le_fsum m (fun a => δ a * (isum m A f N a - bsum m B f N a)) ha
  have h3 := Nat.mul_le_mul_left (δ a) h1
  try simp only at h2
  omega

/-- **Equality case, local form.** If `∑ δ cp ≥ ∑ δ cm`, then wherever `δₐ > 0`: the shifted
balance at `f a` is exact, row `f a` of `A` vanishes outside the image, and agrees with `B`
on the image (at vertices with positive label). -/
theorem Setup.eq_local (h : Setup n m A B f δ N cp cm)
    (hN : ∀ i < n, 0 < N i)
    (heq : fsum m (fun a => δ a * cm (f a)) ≤ fsum m (fun a => δ a * cp (f a))) :
    ∀ a < m, 0 < δ a →
      fsum n (fun j => A (f a) j * N j) + cp (f a) = 2 * N (f a) + cm (f a) ∧
      (∀ b < m, A (f a) (f b) = B a b) ∧
      (∀ j < n, j ∉ img m f → A (f a) j = 0) := by
  have hp := pairing_null m B δ (fun b => N (f b)) h.symm h.null
  -- slack at each vertex of the image
  have hterm : ∀ a < m,
      δ a * bsum m B f N a + δ a * (isum m A f N a - bsum m B f N a) +
        δ a * osum n m A f N a + δ a * cp (f a) ≤
      δ a * (2 * N (f a)) + δ a * cm (f a) := by
    intro a ha
    have h1 := h.bal (f a) (h.finj.lt a ha)
    rw [h.row a] at h1
    have h2 := h.bsum_le ha
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    apply Nat.mul_le_mul_left
    omega
  have hsum : fsum m (fun a => δ a * bsum m B f N a + δ a * (isum m A f N a - bsum m B f N a) +
        δ a * osum n m A f N a + δ a * cp (f a)) =
      fsum m (fun a => δ a * (2 * N (f a)) + δ a * cm (f a)) := by
    apply Nat.le_antisymm (fsum_le m hterm)
    simp only [fsum_add]
    have : fsum m (fun a => δ a * bsum m B f N a) = fsum m (fun a => δ a * (2 * N (f a))) := hp
    omega
  have hpt := fsum_eq_of_le m hterm hsum
  intro a ha hδ
  have e := hpt a ha
  rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add] at e
  have e' := Nat.eq_of_mul_eq_mul_left hδ e
  have h2 := h.bsum_le ha
  have hrow := h.row a
  -- e' : bsum + (isum - bsum) + osum + cp = 2N + cm, and the balance gives `≤` with `isum`
  have hbal := h.bal (f a) (h.finj.lt a ha)
  -- the pairing forces both extra-edge sums to vanish
  have hpr := h.pairing
  have hB : bsum m B f N a = isum m A f N a := by
    have hall : fsum m (fun a => δ a * (isum m A f N a - bsum m B f N a)) = 0 := by omega
    have := fsum_eq_zero m hall a ha
    rcases Nat.mul_eq_zero.mp this with h0 | h0 <;> omega
  have hO : osum n m A f N a = 0 := by
    have hall : fsum m (fun a => δ a * osum n m A f N a) = 0 := by omega
    have := fsum_eq_zero m hall a ha
    rcases Nat.mul_eq_zero.mp this with h0 | h0
    · omega
    · exact h0
  refine ⟨by omega, ?_, ?_⟩
  · -- rows agree on the image
    have hrow' := fsum_eq_of_le m (f := fun b => B a b * N (f b))
      (g := fun b => A (f a) (f b) * N (f b))
      (fun b hb => Nat.mul_le_mul_right _ (h.le a ha b hb)) hB
    intro b hb
    exact (Nat.eq_of_mul_eq_mul_right (hN _ (h.finj.lt b hb)) (hrow' b hb)).symm
  · intro j hj hjo
    have := fsum_eq_zero n hO j hj
    simp only [hjo, if_false] at this
    rcases Nat.mul_eq_zero.mp this with h0 | h0
    · exact h0
    · have := hN j hj; omega

/-- **Equality case, global form.** In a connected quiver, if `δ > 0` on `[0, m)`, `m > 0` and
`∑ δ cp ≥ ∑ δ cm`, then `f` is onto `[0, n)`, `A ∘ (f × f) = B`, and the shifted balance is
exact at every vertex. -/
theorem Setup.eq_connected (h : Setup n m A B f δ N cp cm)
    (hsupp : Supported n A) (hconn : Connected n A)
    (hN : ∀ i < n, 0 < N i) (hδ : ∀ a < m, 0 < δ a) (hm : 0 < m)
    (heq : fsum m (fun a => δ a * cm (f a)) ≤ fsum m (fun a => δ a * cp (f a))) :
    (∀ j < n, ∃ a < m, f a = j) ∧ (∀ a < m, ∀ b < m, A (f a) (f b) = B a b) ∧
      (∀ i < n, fsum n (fun j => A i j * N j) + cp i = 2 * N i + cm i) := by
  have hl := h.eq_local hN heq
  have hreach : ∀ i k, Reach A i k → i ∈ img m f → k ∈ img m f := by
    intro i k hk
    induction hk with
    | refl => exact id
    | @step j k _ hA ih =>
        intro hi
        have hj := ih hi
        obtain ⟨a, ha, rfl⟩ := mem_img.mp hj
        by_cases hk : k ∈ img m f
        · exact hk
        · have := (hl a ha (hδ a ha)).2.2 k (hsupp _ _ hA).2 hk
          omega
  have h0 : f 0 ∈ img m f := mem_img.mpr ⟨0, hm, rfl⟩
  have hall : ∀ j < n, ∃ a < m, f a = j := fun j hj =>
    mem_img.mp (hreach _ j (hconn _ j (h.finj.lt 0 hm) hj) h0)
  refine ⟨hall, fun a ha b hb => (hl a ha (hδ a ha)).2.1 b hb, fun i hi => ?_⟩
  obtain ⟨a, ha, rfl⟩ := hall i hi
  exact (hl a ha (hδ a ha)).1

end

/-! ## Pattern versions -/

theorem getD_inj_of_nodup (vs : List Nat) (hnd : vs.Nodup) {a b : Nat} (ha : a < vs.length)
    (hb : b < vs.length) (he : vs.getD a 0 = vs.getD b 0) : a = b := by
  induction vs generalizing a b with
  | nil => simp at ha
  | cons x xs ih =>
      have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hxs : xs.Nodup := (List.nodup_cons.mp hnd).2
      cases a with
      | zero =>
          cases b with
          | zero => rfl
          | succ b =>
              simp only [List.getD_cons_zero, List.getD_cons_succ] at he
              exact absurd (he ▸ getD_mem xs b (by simp at hb; omega)) hx
      | succ a =>
          cases b with
          | zero =>
              simp only [List.getD_cons_zero, List.getD_cons_succ] at he
              exact absurd (he.symm ▸ getD_mem xs a (by simp at ha; omega)) hx
          | succ b =>
              simp only [List.getD_cons_succ] at he
              have := ih hxs (by simp at ha; omega) (by simp at hb; omega) he
              omega

/-- Transfer of an `Embeds` of an affine pattern to a `Setup`. -/
theorem setup_of_embeds {n : Nat} {A : Nat → Nat → Nat} {N cp cm : Nat → Nat} {P : Pattern}
    {vs : List Nat} (hP : P.IsAffine) (hemb : Embeds n A P vs)
    (hbal : ∀ i < n, fsum n (fun j => A i j * N j) + cp i ≤ 2 * N i + cm i) :
    Setup n P.m A P.adj (fun a => vs.getD a 0) P.δ N cp cm := by
  obtain ⟨hlen, hnd, hlt, hle⟩ := hemb
  refine ⟨⟨fun a ha => hlt _ (getD_mem vs a (by omega)), fun a ha b hb he => ?_⟩,
    fun a _ b _ => P.adj_symm a b, fun a ha b hb => hle a b ha hb, P.null_of_isAffine hP, hbal⟩
  exact getD_inj_of_nodup vs hnd (by omega) (by omega) he

/-- **Embedded shifted rigidity, inequality.** For an affine pattern `P` embedded in a quiver
with shifted balance `(A N)ᵢ + cpᵢ ≤ 2 Nᵢ + cmᵢ`: `∑ₐ δₐ cp(φ a) ≤ ∑ₐ δₐ cm(φ a)`. -/
theorem embedded_shifted_le {n : Nat} {A : Nat → Nat → Nat} {N cp cm : Nat → Nat}
    {P : Pattern} {vs : List Nat} (hP : P.IsAffine) (hemb : Embeds n A P vs)
    (hbal : ∀ i < n, fsum n (fun j => A i j * N j) + cp i ≤ 2 * N i + cm i) :
    fsum P.m (fun a => P.δ a * cp (vs.getD a 0)) ≤ fsum P.m (fun a => P.δ a * cm (vs.getD a 0)) :=
  (setup_of_embeds hP hemb hbal).pairing_le

/-- **Embedded shifted rigidity, equality case.** In a connected quiver, if a non-empty
affine pattern embeds and `∑ δ cp ≥ ∑ δ cm`, then the embedding is an isomorphism and the
shifted balance is exact at every vertex. -/
theorem embedded_shifted_eq {n : Nat} {A : Nat → Nat → Nat} {N cp cm : Nat → Nat}
    {P : Pattern} {vs : List Nat} (hP : P.IsAffine) (hm : 0 < P.m) (hemb : Embeds n A P vs)
    (hsupp : Supported n A) (hconn : Connected n A) (hN : ∀ i < n, 0 < N i)
    (hbal : ∀ i < n, fsum n (fun j => A i j * N j) + cp i ≤ 2 * N i + cm i)
    (heq : fsum P.m (fun a => P.δ a * cm (vs.getD a 0)) ≤
      fsum P.m (fun a => P.δ a * cp (vs.getD a 0))) :
    IsoTo n A P vs ∧ ∀ i < n, fsum n (fun j => A i j * N j) + cp i = 2 * N i + cm i := by
  have hS := setup_of_embeds hP hemb hbal
  obtain ⟨hall, hadj, hex⟩ := hS.eq_connected hsupp hconn hN hP.2.1 hm heq
  obtain ⟨hlen, hnd, hlt, _⟩ := hemb
  refine ⟨⟨hlen, hnd, hlt, fun j hj => ?_, fun a b ha hb => hadj a ha b hb⟩, hex⟩
  obtain ⟨a, ha, rfl⟩ := hall j hj
  exact getD_mem vs a (by omega)

/-- **Label bound next to an embedded affine pattern.** -/
theorem embedded_shifted_outer {n : Nat} {A : Nat → Nat → Nat} {N cp cm : Nat → Nat}
    {P : Pattern} {vs : List Nat} (hP : P.IsAffine) (hemb : Embeds n A P vs)
    (hbal : ∀ i < n, fsum n (fun j => A i j * N j) + cp i ≤ 2 * N i + cm i)
    {a j : Nat} (ha : a < P.m) (hj : j < n) (hjo : j ∉ vs) :
    P.δ a * (A (vs.getD a 0) j * N j) + fsum P.m (fun a => P.δ a * cp (vs.getD a 0)) ≤
      fsum P.m (fun a => P.δ a * cm (vs.getD a 0)) := by
  have hS := setup_of_embeds hP hemb hbal
  refine hS.outer_le ha hj (fun hm => hjo ?_)
  obtain ⟨b, hb, rfl⟩ := mem_img.mp hm
  exact getD_mem vs b (by rw [hemb.1]; exact hb)

end Shifted

open Shifted in
/-- **Non-negative shifts.** If the shift `c = cp ≥ 0` (no negative part), the conclusions of
`classification_balanced` persist, and in the affine case the shift vanishes identically
(`c = 0`) and the balance `(A N)ᵢ + cᵢ = 2 Nᵢ` is exact. -/
theorem classification_shifted_nonneg (n : Nat) (A : Nat → Nat → Nat) (N c : Nat → Nat)
    (hn : 0 < n) (hsymm : ∀ i j, A i j = A j i)
    (hsupp : Supported n A) (hconn : Connected n A)
    (hloop : ∀ i < n, A i i % 2 = 0)
    (hN : ∀ i < n, 0 < N i)
    (hbal : ∀ i < n, fsum n (fun j => A i j * N j) + c i ≤ 2 * N i) :
    (∃ P vs, IsFiniteADE P ∧ IsoTo n A P vs) ∨
    (∃ P vs, IsAffineADE P ∧ IsoTo n A P vs ∧
      (∃ k, 0 < k ∧ ∀ a < P.m, N (vs.getD a 0) = k * P.δ a) ∧
      (∀ i < n, c i = 0) ∧ ∀ i < n, fsum n (fun j => A i j * N j) = 2 * N i) := by
  rcases classification_balanced n A N hn hsymm hsupp hconn hloop hN
      (fun i hi => by have := hbal i hi; omega) with h | ⟨P, vs, hP, hiso, hk, hex⟩
  · exact Or.inl h
  · refine Or.inr ⟨P, vs, hP, hiso, hk, fun i hi => ?_, hex⟩
    have := hbal i hi; have := hex i hi; omega

end N2.Quiver
