import N2Classification.Quiver.Shifted

/-!
# Q5 (b): SO–USp quivers with half-bifundamentals

Model. Vertices `0, …, n-1` of two types, `t i = true` for `SO(d i)` and `t i = false` for
`USp(d i)` (`d` is the dimension of the vector/fundamental: `d = n` for `SO(n)`, `d = 2m` for
`USp(2m)`). `A i j` counts half-hypermultiplets in the bifundamental `(d i, d j)`; they only
join an `SO` to a `USp` node (`bip`). With `ℓ_SO(vect) = 2`, `ℓ_USp(fund) = 1`,
`2h^∨(SO(n)) = 2(n−2)`, `2h^∨(USp(2m)) = 2m+2`, a half-hyper in `(d_i, d_j)` contributes
`d_j` to the balance at either end (`½ · d_j · ℓ` with `ℓ = 2` resp. `ℓ = 1` and the overall
factor 2 at USp), so conformality with vectors / fundamentals filling the slack is
* at `SO(dᵢ)`:  `∑ⱼ A i j d j ≤ 2 (dᵢ − 2)`,
* at `USp(dᵢ)`: `∑ⱼ A i j d j ≤ 2 (dᵢ + 2)`.
These are shifted balances with `cp = 4·[SO]`, `cm = 4·[USp]` (`SOUSp.shifted_d`).

**Reduced labels.** With `yᵢ = dᵢ − 2` at SO nodes and `yᵢ = dᵢ` at USp nodes the shift
becomes local: `cp = 2·deg·[USp]`, `cm = 4·[USp]` (`SOUSp.shifted_y`), i.e.
`(A y)ᵢ ≤ 2 yᵢ` at SO nodes and `(A y)ᵢ ≤ 2 yᵢ + 4 − 2 deg i` at USp nodes. So a USp node of
degree `2` is exactly balanced, a USp leaf has an allowance `+2` and a USp branch point a
penalty `2(deg − 2)`. This is the combinatorial content of [BT]'s "current `(m+2) − n`".

Results:
* `SOUSp.cycle_rigid`: if a cycle (including the double edge `Ã₁`, a full bifundamental)
  embeds, the quiver *is* that cycle, and the balance is exact everywhere.
* `SOUSp.affine_pairing`: for any embedded affine pattern, in reduced labels,
  `∑_{USp a} δₐ · 2 deg(φ a) ≤ ∑_{USp a} 4 δₐ`; with equality the embedding is an isomorphism
  and the balance is exact; every vertex `j` outside the pattern joined to `φ a` has
  `δₐ · y_j + ∑ δ cp ≤ ∑ δ cm`.
* `classification_sousp`: the trichotomy (finite ADE shape / a cycle, exactly balanced /
  an embedded `D̃`, `Ẽ` with the pairing constraints and no cycles at all).
-/

namespace N2.Quiver
namespace SOUSp

open Shifted

theorem fsum_zero_of_lt (m : Nat) {g : Nat → Nat} (h : ∀ a < m, g a = 0) : fsum m g = 0 :=
  (fsum_congr m h).trans (fsum_zero_fun m)

/-- An SO–USp quiver with half-bifundamentals satisfying conformality (`b = 0`), the slack being
filled by vectors (SO) and fundamentals (USp). -/
structure Q (n : Nat) (A : Nat → Nat → Nat) (t : Nat → Bool) (d : Nat → Nat) : Prop where
  bip : ∀ i j, 0 < A i j → t i ≠ t j
  so_ge : ∀ i < n, t i = true → 3 ≤ d i
  usp_ge : ∀ i < n, t i = false → 2 ≤ d i
  bal_so : ∀ i < n, t i = true → fsum n (fun j => A i j * d j) + 4 ≤ 2 * d i
  bal_usp : ∀ i < n, t i = false → fsum n (fun j => A i j * d j) ≤ 2 * d i + 4

/-- Positive part of the shift (in the dimension vector `d`). -/
def cpd (t : Nat → Bool) (i : Nat) : Nat := if t i then 4 else 0
/-- Negative part of the shift (in the dimension vector `d`). -/
def cmd (t : Nat → Bool) (i : Nat) : Nat := if t i then 0 else 4
/-- Reduced labels: `SO(n) ↦ n − 2`, `USp(2m) ↦ 2m`. -/
def y (t : Nat → Bool) (d : Nat → Nat) (i : Nat) : Nat := if t i then d i - 2 else d i
/-- Degree (with multiplicity). -/
def deg (n : Nat) (A : Nat → Nat → Nat) (i : Nat) : Nat := fsum n (fun j => A i j)
/-- Positive part of the shift in reduced labels. -/
def cpy (n : Nat) (A : Nat → Nat → Nat) (t : Nat → Bool) (i : Nat) : Nat :=
  if t i then 0 else 2 * deg n A i

variable {n : Nat} {A : Nat → Nat → Nat} {t : Nat → Bool} {d : Nat → Nat}

theorem Q.loop0 (h : Q n A t d) (i : Nat) : A i i = 0 := by
  rcases Nat.eq_zero_or_pos (A i i) with h0 | h0
  · exact h0
  · exact absurd rfl (h.bip i i h0)

theorem Q.shifted_d (h : Q n A t d) :
    ∀ i < n, fsum n (fun j => A i j * d j) + cpd t i ≤ 2 * d i + cmd t i := by
  intro i hi
  unfold cpd cmd
  cases ht : t i
  · have := h.bal_usp i hi ht; simp; omega
  · have := h.bal_so i hi ht; simp; omega

theorem Q.y_pos (h : Q n A t d) : ∀ i < n, 0 < y t d i := by
  intro i hi; unfold y; cases ht : t i
  · have := h.usp_ge i hi ht; simp; omega
  · have := h.so_ge i hi ht; simp; omega

/-- `∑ⱼ A i j d j = ∑ⱼ A i j y j + (USp i ? 2 deg i : 0)`. -/
theorem Q.row_y (h : Q n A t d) {i : Nat} (_hi : i < n) :
    fsum n (fun j => A i j * d j) =
      fsum n (fun j => A i j * y t d j) + (if t i then 0 else 2 * deg n A i) := by
  have hterm : ∀ j < n, A i j * d j =
      A i j * y t d j + (if t i then 0 else 2 * A i j) := by
    intro j hj
    rcases Nat.eq_zero_or_pos (A i j) with h0 | h0
    · rw [h0]; simp
    · have hb := h.bip i j h0
      unfold y
      cases hti : t i <;> cases htj : t j <;> rw [hti, htj] at hb <;> simp at hb ⊢
      · have := h.so_ge j hj htj
        rw [Nat.mul_comm 2 (A i j), ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  rw [fsum_congr n hterm, fsum_add]
  congr 1
  unfold deg
  cases t i
  · simp only [Bool.false_eq_true, if_false]; rw [fsum_mul_left]
  · simp only [if_true]; exact fsum_zero_fun n

theorem Q.shifted_y (h : Q n A t d) :
    ∀ i < n, fsum n (fun j => A i j * y t d j) + cpy n A t i ≤ 2 * y t d i + cmd t i := by
  intro i hi
  have hr := h.row_y hi
  have hs := h.shifted_d i hi
  unfold cpy cmd
  unfold cpd cmd at hs
  have hyi : y t d i = if t i then d i - 2 else d i := rfl
  rw [hyi]
  cases ht : t i
  · simp only [ht, Bool.false_eq_true, if_false] at hr hs ⊢; omega
  · have := h.so_ge i hi ht
    simp only [ht, if_true] at hr hs ⊢; omega

/-- Exactness in reduced labels is exactness in `d`. -/
theorem Q.exact_d (h : Q n A t d) {i : Nat} (hi : i < n)
    (hex : fsum n (fun j => A i j * y t d j) + cpy n A t i = 2 * y t d i + cmd t i) :
    fsum n (fun j => A i j * d j) + cpd t i = 2 * d i + cmd t i := by
  have hr := h.row_y hi
  unfold cpy cmd at hex
  have hyi : y t d i = if t i then d i - 2 else d i := rfl
  rw [hyi] at hex
  unfold cpd cmd
  cases ht : t i
  · simp only [ht, Bool.false_eq_true, if_false] at hr hex ⊢; omega
  · have := h.so_ge i hi ht
    simp only [ht, if_true] at hr hex ⊢; omega

/-- The degree at an embedded vertex is at least the pattern degree, weighted by `N ≡ 1`. -/
theorem deg_ge {m : Nat} {f : Nat → Nat} (hf : FInj n m f) {B : Nat → Nat → Nat}
    (hle : ∀ a < m, ∀ b < m, B a b ≤ A (f a) (f b)) {a : Nat} (ha : a < m) :
    fsum m (fun b => B a b) ≤ deg n A (f a) := by
  unfold deg
  rw [row_split hf (fun j => A (f a) j)]
  exact Nat.le_trans (fsum_le m (fun b hb => hle a ha b hb)) (Nat.le_add_right _ _)

/-- **Affine pairing in reduced labels.** -/
theorem Q.affine_pairing (h : Q n A t d) {P : Pattern} {vs : List Nat} (hP : P.IsAffine)
    (hemb : Embeds n A P vs) :
    Setup n P.m A P.adj (fun a => vs.getD a 0) P.δ (y t d) (cpy n A t) (cmd t) :=
  setup_of_embeds hP hemb h.shifted_y

/-- **Cycles are rigid.** If a cycle `Ãₘ₋₁` (`m ≥ 1`; `m = 2` is a full bifundamental)
embeds in a connected SO–USp quiver, the quiver is that cycle and the balance is exact at
every node (no vectors, no fundamentals). -/
theorem Q.cycle_rigid (h : Q n A t d) (hsupp : Supported n A) (hconn : Connected n A)
    {m : Nat} (hm : 0 < m) {vs : List Nat} (hemb : Embeds n A (cycle m) vs) :
    IsoTo n A (cycle m) vs ∧
      ∀ i < n, fsum n (fun j => A i j * d j) + cpd t i = 2 * d i + cmd t i := by
  have hP := cycle_isAffine m hm
  have hS := h.affine_pairing hP hemb
  have hnull := (cycle m).null_of_isAffine hP
  have heq : fsum (cycle m).m (fun a => (cycle m).δ a * cmd t (vs.getD a 0)) ≤
      fsum (cycle m).m (fun a => (cycle m).δ a * cpy n A t (vs.getD a 0)) := by
    apply fsum_le; intro a ha
    show 1 * _ ≤ 1 * _
    unfold cmd cpy
    cases t (vs.getD a 0)
    · simp only [Bool.false_eq_true, if_false, Nat.one_mul]
      have h1 := deg_ge hS.finj hS.le ha
      have h2 := hnull a ha
      have h3 : fsum (cycle m).m (fun b => (cycle m).adj a b * (cycle m).δ b) =
          fsum (cycle m).m (fun b => (cycle m).adj a b) := by
        apply fsum_congr; intro b _; show _ * 1 = _; rw [Nat.mul_one]
      have h4 : (cycle m).δ a = 1 := rfl
      omega
    · simp
  obtain ⟨hall, hadj, hex⟩ := hS.eq_connected hsupp hconn h.y_pos hP.2.1 hm heq
  obtain ⟨hlen, hnd, hlt, _⟩ := hemb
  refine ⟨⟨hlen, hnd, hlt, fun j hj => ?_, fun a b ha hb => hadj a ha b hb⟩,
    fun i hi => h.exact_d hi (hex i hi)⟩
  obtain ⟨a, ha, rfl⟩ := hall j hj
  exact getD_mem vs a (by omega)

/-! ## A uniform bound next to an embedded affine core -/

/-- `δ`-weight of the vertices of pattern degree `< 2` (the leaves). -/
def leafW (P : Pattern) : Nat :=
  fsum P.m (fun b => if 2 ≤ fsum P.m (fun c => P.adj b c) then 0 else P.δ b)

theorem fsum_two (m : Nat) (g : Nat → Nat) {x z : Nat} (hx : x < m) (hz : z < m) (hxz : x ≠ z) :
    g x + g z ≤ fsum m g := by
  induction m with
  | zero => omega
  | succ m ih =>
      rw [fsum_succ]
      by_cases h1 : x = m
      · subst h1; have := single_le_fsum x g (show z < x by omega); omega
      · by_cases h2 : z = m
        · subst h2; have := single_le_fsum z g (show x < z by omega); omega
        · have := ih (by omega) (by omega); omega

/-- In reduced labels, `∑ δ cm ≤ ∑ δ cp + 4 · leafW P` for an embedded pattern. -/
theorem Q.cm_le_leaf (h : Q n A t d) {P : Pattern} {vs : List Nat} (hP : P.IsAffine)
    (hemb : Embeds n A P vs) :
    fsum P.m (fun a => P.δ a * cmd t (vs.getD a 0)) ≤
      fsum P.m (fun a => P.δ a * cpy n A t (vs.getD a 0)) + 4 * leafW P := by
  have hS := h.affine_pairing hP hemb
  unfold leafW
  rw [← fsum_mul_left, ← fsum_add]
  apply fsum_le; intro b hb
  have hdeg := deg_ge hS.finj hS.le hb
  unfold cmd cpy
  cases t (vs.getD b 0)
  · simp only [Bool.false_eq_true, if_false]
    split
    · have : 4 ≤ 2 * deg n A (vs.getD b 0) := by omega
      have := Nat.mul_le_mul_left (P.δ b) this
      omega
    · rw [Nat.mul_comm 4 (P.δ b)]; omega
  · simp

/-- **Label bound.** If an affine pattern embeds in an SO–USp quiver and `j` is a vertex
outside it joined to the vertex `φ a`, then `δₐ · A_{φ a, j} · yⱼ ≤ 4 · leafW P`. -/
theorem Q.outer_bound (h : Q n A t d) {P : Pattern} {vs : List Nat} (hP : P.IsAffine)
    (hemb : Embeds n A P vs) {a j : Nat} (ha : a < P.m) (hj : j < n) (hjo : j ∉ vs) :
    P.δ a * (A (vs.getD a 0) j * y t d j) ≤ 4 * leafW P := by
  have h1 := embedded_shifted_outer hP hemb h.shifted_y ha hj hjo
  have h2 := h.cm_le_leaf hP hemb
  omega

theorem leafW_dtilde (L : Nat) : leafW (dtilde L) = 4 := by
  unfold leafW
  have hm : (dtilde L).m = L + 5 := rfl
  have hz : ∀ b < L + 5, (if 2 ≤ fsum (L + 5) (fun c => (dtilde L).adj b c) then 0
      else (dtilde L).δ b) = if b ≤ L then 0 else 1 := by
    intro b hb
    by_cases hbL : b ≤ L
    · rw [if_pos hbL, if_pos]
      have hadj : ∀ c, (dtilde L).adj b c = if Graph.DAdj L b c then 1 else 0 :=
        fun c => Graph.dtilde_adj L b c
      by_cases hb0 : b = 0
      · subst hb0
        have := fsum_two (L + 5) (fun c => (dtilde L).adj 0 c) (x := L + 1) (z := L + 2)
          (by omega) (by omega) (by omega)
        simp only [hadj] at this
        rw [if_pos (by unfold Graph.DAdj; omega), if_pos (by unfold Graph.DAdj; omega)] at this
        simp only [hadj]; omega
      · have := fsum_two (L + 5) (fun c => (dtilde L).adj b c) (x := b - 1)
          (z := if b = L then L + 3 else b + 1) (by omega) (by split <;> omega)
          (by split <;> omega)
        simp only [hadj] at this
        rw [if_pos (by unfold Graph.DAdj; omega), if_pos (by unfold Graph.DAdj; split <;> omega)]
          at this
        simp only [hadj]; omega
    · rw [if_neg hbL]
      have hδ : (dtilde L).δ b = 1 := by show (if b ≤ L then 2 else 1) = 1; rw [if_neg hbL]
      rw [hδ]
      -- a leaf has a single neighbour
      have hadj : ∀ c, (dtilde L).adj b c = if c = (if b ≤ L + 2 then 0 else L) then 1 else 0 := by
        intro c; rw [Graph.dtilde_adj]; apply Graph.ite_iff; unfold Graph.DAdj
        constructor
        · intro h; split <;> omega
        · intro h; split at h <;> omega
      rw [if_neg]
      rw [fsum_congr _ (fun c _ => hadj c), fsum_ite_pred _ _ _ _ (fun _ _ => Iff.rfl)]
      (repeat' split) <;> omega
  rw [hm, fsum_congr _ hz]
  simp only [fsum_succ]
  have : fsum L (fun b => if b ≤ L then 0 else 1) = 0 :=
    fsum_zero_of_lt L (fun b hb => by rw [if_pos (by omega)])
  rw [this]
  (repeat' split) <;> omega

theorem leafW_e6t : leafW e6t = 3 := by decide
theorem leafW_e7t : leafW e7t = 4 := by decide
theorem leafW_e8t : leafW e8t = 6 := by decide

/-- **Uniform label bound.** Next to an embedded non-cycle affine diagram, every outside
neighbour `j` of the pattern has reduced label `yⱼ ≤ 24` (so `SO(dⱼ)` with `dⱼ ≤ 26`,
`USp(dⱼ)` with `dⱼ ≤ 24`), independently of the size of the quiver and of the pattern. -/
theorem Q.outer_bound_uniform (h : Q n A t d) {P : Pattern} {vs : List Nat}
    (hP : (∃ L, P = dtilde L) ∨ P = e6t ∨ P = e7t ∨ P = e8t)
    (hemb : Embeds n A P vs) {a j : Nat} (ha : a < P.m) (hj : j < n) (hjo : j ∉ vs)
    (hA : 0 < A (vs.getD a 0) j) : y t d j ≤ 24 := by
  have hPa : P.IsAffine := by
    rcases hP with ⟨L, rfl⟩ | rfl | rfl | rfl
    · exact dtilde_isAffine L
    · exact e6t_isAffine
    · exact e7t_isAffine
    · exact e8t_isAffine
  have h1 := h.outer_bound hPa hemb ha hj hjo
  have hl : leafW P ≤ 6 := by
    rcases hP with ⟨L, rfl⟩ | rfl | rfl | rfl
    · rw [leafW_dtilde]; omega
    · rw [leafW_e6t]; omega
    · rw [leafW_e7t]; omega
    · rw [leafW_e8t]; exact Nat.le_refl 6
  have hδ : 0 < P.δ a := hPa.2.1 a ha
  have h2 : y t d j ≤ P.δ a * (A (vs.getD a 0) j * y t d j) := by
    have : y t d j ≤ A (vs.getD a 0) j * y t d j := Nat.le_mul_of_pos_left _ hA
    exact Nat.le_trans this (Nat.le_mul_of_pos_left _ hδ)
  omega

/-! ## `Ẽ₆` is rigid -/

theorem Q.type_ne (h : Q n A t d) {P : Pattern} {vs : List Nat} (hemb : Embeds n A P vs)
    {a b : Nat} (ha : a < P.m) (hb : b < P.m) (hab : 1 ≤ P.adj a b) :
    t (vs.getD a 0) ≠ t (vs.getD b 0) :=
  h.bip _ _ (Nat.lt_of_lt_of_le hab (hemb.2.2.2 a b ha hb))

/-- **`Ẽ₆` is rigid** for every SO/USp colouring: if it embeds in a connected SO–USp quiver,
the quiver is `Ẽ₆` and the balance is exact. -/
theorem Q.e6t_rigid (h : Q n A t d) (hsupp : Supported n A) (hconn : Connected n A)
    {vs : List Nat} (hemb : Embeds n A e6t vs) :
    IsoTo n A e6t vs ∧
      ∀ i < n, fsum n (fun j => A i j * d j) + cpd t i = 2 * d i + cmd t i := by
  have hP := e6t_isAffine
  have hS := h.affine_pairing hP hemb
  have hm : e6t.m = 7 := rfl
  let f : Nat → Nat := fun a => vs.getD a 0
  have hdeg : ∀ a < 7, fsum 7 (fun b => e6t.adj a b) ≤ deg n A (f a) :=
    fun a ha => deg_ge hS.finj hS.le (by rw [hm]; exact ha)
  have d0 := hdeg 0 (by decide); have d1 := hdeg 1 (by decide); have d2 := hdeg 2 (by decide)
  have d3 := hdeg 3 (by decide); have d4 := hdeg 4 (by decide); have d5 := hdeg 5 (by decide)
  have d6 := hdeg 6 (by decide)
  have e : ∀ a b, a < 7 → b < 7 → 1 ≤ e6t.adj a b → t (f a) ≠ t (f b) :=
    fun a b ha hb hab => h.type_ne hemb (by rw [hm]; exact ha) (by rw [hm]; exact hb) hab
  have t01 := e 0 1 (by decide) (by decide) (by decide)
  have t12 := e 1 2 (by decide) (by decide) (by decide)
  have t03 := e 0 3 (by decide) (by decide) (by decide)
  have t34 := e 3 4 (by decide) (by decide) (by decide)
  have t05 := e 0 5 (by decide) (by decide) (by decide)
  have t56 := e 5 6 (by decide) (by decide) (by decide)
  have heq : fsum e6t.m (fun a => e6t.δ a * cmd t (vs.getD a 0)) ≤
      fsum e6t.m (fun a => e6t.δ a * cpy n A t (vs.getD a 0)) := by
    rw [hm]
    have g0 : fsum 7 (fun b => e6t.adj 0 b) = 3 := by decide
    have g1 : fsum 7 (fun b => e6t.adj 1 b) = 2 := by decide
    have g2 : fsum 7 (fun b => e6t.adj 2 b) = 1 := by decide
    have g3 : fsum 7 (fun b => e6t.adj 3 b) = 2 := by decide
    have g4 : fsum 7 (fun b => e6t.adj 4 b) = 1 := by decide
    have g5 : fsum 7 (fun b => e6t.adj 5 b) = 2 := by decide
    have g6 : fsum 7 (fun b => e6t.adj 6 b) = 1 := by decide
    rw [g0] at d0; rw [g1] at d1; rw [g2] at d2; rw [g3] at d3; rw [g4] at d4; rw [g5] at d5
    rw [g6] at d6
    simp only [fsum_succ, fsum_zero, cmd, cpy]
    have δv : ∀ a, e6t.δ a = [3, 2, 1, 2, 1, 2, 1].getD a 0 := fun _ => rfl
    simp only [δv]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    revert t01 t12 t03 t34 t05 t56 d0 d1 d2 d3 d4 d5 d6
    simp only [f]
    cases t (vs.getD 0 0) <;> cases t (vs.getD 1 0) <;> cases t (vs.getD 2 0) <;>
      cases t (vs.getD 3 0) <;> cases t (vs.getD 4 0) <;> cases t (vs.getD 5 0) <;>
      cases t (vs.getD 6 0) <;> simp <;> omega
  obtain ⟨hall, hadj, hex⟩ := hS.eq_connected hsupp hconn h.y_pos hP.2.1 (by decide) heq
  obtain ⟨hlen, hnd, hlt, _⟩ := hemb
  refine ⟨⟨hlen, hnd, hlt, fun j hj => ?_, fun a b ha hb => hadj a ha b hb⟩,
    fun i hi => h.exact_d hi (hex i hi)⟩
  obtain ⟨a, ha, rfl⟩ := hall j hj
  exact getD_mem vs a (by omega)

/-- In an SO–USp quiver, an embedded `e7t` has an **SO centre** (a USp centre violates the
pairing `∑ δ cp ≤ ∑ δ cm`). -/
theorem Q.e7t_centre (h : Q n A t d) {vs : List Nat} (hemb : Embeds n A e7t vs) :
    t (vs.getD 0 0) = true := by
  have hS := h.affine_pairing e7t_isAffine hemb
  have hm : e7t.m = 8 := rfl
  have hdeg : ∀ a < 8, fsum 8 (fun b => e7t.adj a b) ≤ deg n A (vs.getD a 0) :=
    fun a ha => deg_ge hS.finj hS.le (by rw [hm]; exact ha)
  have d0 := hdeg 0 (by decide)
  have g0 : fsum 8 (fun b => e7t.adj 0 b) = 3 := by decide
  rw [g0] at d0
  have d1 := hdeg 1 (by decide)
  have g1 : fsum 8 (fun b => e7t.adj 1 b) = 1 := by decide
  rw [g1] at d1
  have d2 := hdeg 2 (by decide)
  have g2 : fsum 8 (fun b => e7t.adj 2 b) = 2 := by decide
  rw [g2] at d2
  have d3 := hdeg 3 (by decide)
  have g3 : fsum 8 (fun b => e7t.adj 3 b) = 2 := by decide
  rw [g3] at d3
  have d4 := hdeg 4 (by decide)
  have g4 : fsum 8 (fun b => e7t.adj 4 b) = 1 := by decide
  rw [g4] at d4
  have d5 := hdeg 5 (by decide)
  have g5 : fsum 8 (fun b => e7t.adj 5 b) = 2 := by decide
  rw [g5] at d5
  have d6 := hdeg 6 (by decide)
  have g6 : fsum 8 (fun b => e7t.adj 6 b) = 2 := by decide
  rw [g6] at d6
  have d7 := hdeg 7 (by decide)
  have g7 : fsum 8 (fun b => e7t.adj 7 b) = 1 := by decide
  rw [g7] at d7
  have e : ∀ a b, a < 8 → b < 8 → 1 ≤ e7t.adj a b → t (vs.getD a 0) ≠ t (vs.getD b 0) :=
    fun a b ha hb hab => h.type_ne hemb (by rw [hm]; exact ha) (by rw [hm]; exact hb) hab
  have t0_1 := e 0 1 (by decide) (by decide) (by decide)
  have t0_2 := e 0 2 (by decide) (by decide) (by decide)
  have t2_3 := e 2 3 (by decide) (by decide) (by decide)
  have t3_4 := e 3 4 (by decide) (by decide) (by decide)
  have t0_5 := e 0 5 (by decide) (by decide) (by decide)
  have t5_6 := e 5 6 (by decide) (by decide) (by decide)
  have t6_7 := e 6 7 (by decide) (by decide) (by decide)
  have hp := hS.pairing_le
  rw [hm] at hp
  simp only [fsum_succ, fsum_zero, cmd, cpy] at hp
  have δv : ∀ a, e7t.δ a = e7t.δ a := fun _ => rfl
  simp only [e7t, tri, List.getD_cons_zero, List.getD_cons_succ] at hp
  revert hp t0_1 t0_2 t2_3 t3_4 t0_5 t5_6 t6_7 d0 d1 d2 d3 d4 d5 d6 d7
  cases t (vs.getD 0 0) <;> cases t (vs.getD 1 0) <;> cases t (vs.getD 2 0) <;> cases t (vs.getD 3 0) <;> cases t (vs.getD 4 0) <;> cases t (vs.getD 5 0) <;> cases t (vs.getD 6 0) <;> cases t (vs.getD 7 0) <;> simp <;> omega

set_option maxHeartbeats 2000000 in
/-- In an SO–USp quiver, an embedded `e8t` has an **SO centre** (a USp centre violates the
pairing `∑ δ cp ≤ ∑ δ cm`). -/
theorem Q.e8t_centre (h : Q n A t d) {vs : List Nat} (hemb : Embeds n A e8t vs) :
    t (vs.getD 0 0) = true := by
  have hS := h.affine_pairing e8t_isAffine hemb
  have hm : e8t.m = 9 := rfl
  have hdeg : ∀ a < 9, fsum 9 (fun b => e8t.adj a b) ≤ deg n A (vs.getD a 0) :=
    fun a ha => deg_ge hS.finj hS.le (by rw [hm]; exact ha)
  have d0 := hdeg 0 (by decide)
  have g0 : fsum 9 (fun b => e8t.adj 0 b) = 3 := by decide
  rw [g0] at d0
  have d1 := hdeg 1 (by decide)
  have g1 : fsum 9 (fun b => e8t.adj 1 b) = 1 := by decide
  rw [g1] at d1
  have d2 := hdeg 2 (by decide)
  have g2 : fsum 9 (fun b => e8t.adj 2 b) = 2 := by decide
  rw [g2] at d2
  have d3 := hdeg 3 (by decide)
  have g3 : fsum 9 (fun b => e8t.adj 3 b) = 1 := by decide
  rw [g3] at d3
  have d4 := hdeg 4 (by decide)
  have g4 : fsum 9 (fun b => e8t.adj 4 b) = 2 := by decide
  rw [g4] at d4
  have d5 := hdeg 5 (by decide)
  have g5 : fsum 9 (fun b => e8t.adj 5 b) = 2 := by decide
  rw [g5] at d5
  have d6 := hdeg 6 (by decide)
  have g6 : fsum 9 (fun b => e8t.adj 6 b) = 2 := by decide
  rw [g6] at d6
  have d7 := hdeg 7 (by decide)
  have g7 : fsum 9 (fun b => e8t.adj 7 b) = 2 := by decide
  rw [g7] at d7
  have d8 := hdeg 8 (by decide)
  have g8 : fsum 9 (fun b => e8t.adj 8 b) = 1 := by decide
  rw [g8] at d8
  have e : ∀ a b, a < 9 → b < 9 → 1 ≤ e8t.adj a b → t (vs.getD a 0) ≠ t (vs.getD b 0) :=
    fun a b ha hb hab => h.type_ne hemb (by rw [hm]; exact ha) (by rw [hm]; exact hb) hab
  have t0_1 := e 0 1 (by decide) (by decide) (by decide)
  have t0_2 := e 0 2 (by decide) (by decide) (by decide)
  have t2_3 := e 2 3 (by decide) (by decide) (by decide)
  have t0_4 := e 0 4 (by decide) (by decide) (by decide)
  have t4_5 := e 4 5 (by decide) (by decide) (by decide)
  have t5_6 := e 5 6 (by decide) (by decide) (by decide)
  have t6_7 := e 6 7 (by decide) (by decide) (by decide)
  have t7_8 := e 7 8 (by decide) (by decide) (by decide)
  have hp := hS.pairing_le
  rw [hm] at hp
  simp only [fsum_succ, fsum_zero, cmd, cpy] at hp
  have δv : ∀ a, e8t.δ a = e8t.δ a := fun _ => rfl
  simp only [e8t, tri, List.getD_cons_zero, List.getD_cons_succ] at hp
  revert hp t0_1 t0_2 t2_3 t0_4 t4_5 t5_6 t6_7 t7_8 d0 d1 d2 d3 d4 d5 d6 d7 d8
  cases t (vs.getD 0 0) <;> cases t (vs.getD 1 0) <;> cases t (vs.getD 2 0) <;> cases t (vs.getD 3 0) <;> cases t (vs.getD 4 0) <;> cases t (vs.getD 5 0) <;> cases t (vs.getD 6 0) <;> cases t (vs.getD 7 0) <;> cases t (vs.getD 8 0) <;> simp <;> omega

/-! ## `D̃_{L+4}` with `L` odd is rigid -/

theorem fsum_three (m : Nat) (g : Nat → Nat) {x y z : Nat} (hx : x < m) (hy : y < m) (hz : z < m)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : g x + g y + g z ≤ fsum m g := by
  induction m with
  | zero => omega
  | succ m ih =>
      rw [fsum_succ]
      by_cases h1 : x = m
      · subst h1; have := fsum_two x g (show y < x by omega) (show z < x by omega) hyz; omega
      · by_cases h2 : y = m
        · subst h2; have := fsum_two y g (show x < y by omega) (show z < y by omega) hxz; omega
        · by_cases h3 : z = m
          · subst h3; have := fsum_two z g (show x < z by omega) (show y < z by omega) hxy; omega
          · have := ih (by omega) (by omega) (by omega); omega

theorem Q.dtilde_odd_rigid (h : Q n A t d) (hsupp : Supported n A) (hconn : Connected n A)
    {L : Nat} (hL : L % 2 = 1) {vs : List Nat} (hemb : Embeds n A (dtilde L) vs) :
    IsoTo n A (dtilde L) vs ∧
      ∀ i < n, fsum n (fun j => A i j * d j) + cpd t i = 2 * d i + cmd t i := by
  have hP := dtilde_isAffine L
  have hS := h.affine_pairing hP hemb
  have hm : (dtilde L).m = L + 5 := rfl
  have hadj : ∀ a b, (dtilde L).adj a b = if Graph.DAdj L a b then 1 else 0 :=
    fun a b => Graph.dtilde_adj L a b
  have hδ : ∀ a, (dtilde L).δ a = if a ≤ L then 2 else 1 := fun _ => rfl
  let f : Nat → Nat := fun a => vs.getD a 0
  have hdeg : ∀ a < L + 5, fsum (L + 5) (fun b => (dtilde L).adj a b) ≤ deg n A (f a) :=
    fun a ha => deg_ge hS.finj hS.le (by rw [hm]; exact ha)
  have one : ∀ a b, Graph.DAdj L a b → (dtilde L).adj a b = 1 := by
    intro a b hab; simp only [hadj, if_pos hab]
  have tne : ∀ a b, a < L + 5 → b < L + 5 → Graph.DAdj L a b → t (f a) ≠ t (f b) := by
    intro a b ha hb hab
    exact h.type_ne hemb (by rw [hm]; exact ha) (by rw [hm]; exact hb)
      (by rw [hadj, if_pos hab]; exact Nat.le_refl 1)
  -- colours along the chain
  have chain : ∀ a, a ≤ L → t (f a) = if a % 2 = 0 then t (f 0) else !t (f 0) := by
    intro a
    induction a with
    | zero => intro _; simp
    | succ a ih =>
        intro ha
        have h1 := ih (by omega)
        have h2 := tne a (a + 1) (by omega) (by omega) (by unfold Graph.DAdj; omega)
        rw [h1] at h2
        by_cases hp : a % 2 = 0
        · rw [if_pos hp] at h2; rw [if_neg (by omega)]
          revert h2; cases t (f 0) <;> cases t (f (a + 1)) <;> simp
        · rw [if_neg hp] at h2; rw [if_pos (by omega)]
          revert h2; cases t (f 0) <;> cases t (f (a + 1)) <;> simp
  have tL : t (f L) = !t (f 0) := by
    rw [chain L (Nat.le_refl L), if_neg (by omega)]
  have tl1 := tne (L + 1) 0 (by omega) (by omega) (by unfold Graph.DAdj; omega)
  have tl2 := tne (L + 2) 0 (by omega) (by omega) (by unfold Graph.DAdj; omega)
  have tl3 := tne (L + 3) L (by omega) (by omega) (by unfold Graph.DAdj; omega)
  have tl4 := tne (L + 4) L (by omega) (by omega) (by unfold Graph.DAdj; omega)
  -- degrees
  have dg0 : 3 ≤ deg n A (f 0) := by
    have := fsum_three (L + 5) (fun c => (dtilde L).adj 0 c) (x := 1) (y := L + 1) (z := L + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [one 0 1 (by unfold Graph.DAdj; omega), one 0 (L + 1) (by unfold Graph.DAdj; omega),
      one 0 (L + 2) (by unfold Graph.DAdj; omega)] at this
    have := hdeg 0 (by omega); omega
  have dgL : 3 ≤ deg n A (f L) := by
    have := fsum_three (L + 5) (fun c => (dtilde L).adj L c) (x := L - 1) (y := L + 3)
      (z := L + 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [one L (L - 1) (by unfold Graph.DAdj; omega), one L (L + 3) (by unfold Graph.DAdj; omega),
      one L (L + 4) (by unfold Graph.DAdj; omega)] at this
    have := hdeg L (by omega); omega
  have dgi : ∀ a, 0 < a → a < L → 2 ≤ deg n A (f a) := by
    intro a h0 h1
    have := fsum_two (L + 5) (fun c => (dtilde L).adj a c) (x := a - 1) (z := a + 1)
      (by omega) (by omega) (by omega)
    rw [one a (a - 1) (by unfold Graph.DAdj; omega), one a (a + 1) (by unfold Graph.DAdj; omega)]
      at this
    have := hdeg a (by omega); omega
  have dgl : ∀ a, L < a → a < L + 5 → 1 ≤ deg n A (f a) := by
    intro a h0 h1
    have hb : (if a ≤ L + 2 then 0 else L) < L + 5 := by split <;> omega
    have := single_le_fsum (L + 5) (fun c => (dtilde L).adj a c) hb
    rw [one a _ (by unfold Graph.DAdj; split <;> omega)] at this
    have := hdeg a h1; omega
  -- the pairing is an equality
  have heq : fsum (dtilde L).m (fun a => (dtilde L).δ a * cmd t (vs.getD a 0)) ≤
      fsum (dtilde L).m (fun a => (dtilde L).δ a * cpy n A t (vs.getD a 0)) := by
    rw [hm]
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have hsplit : ∀ g : Nat → Nat, fsum (L' + 1 + 5) g =
        g 0 + fsum L' (fun i => g (i + 1)) + g (L' + 1) + g (L' + 1 + 1) + g (L' + 1 + 1 + 1) +
          g (L' + 1 + 1 + 1 + 1) + g (L' + 1 + 1 + 1 + 1 + 1) := by
      intro g
      rw [show L' + 1 + 5 = L' + 1 + 1 + 1 + 1 + 1 + 1 by omega]
      rw [fsum_succ, fsum_succ, fsum_succ, fsum_succ, fsum_succ, fsum_shift]
    rw [hsplit, hsplit]
    have hmid : fsum L' (fun i => (dtilde (L' + 1)).δ (i + 1) * cmd t (vs.getD (i + 1) 0)) ≤
        fsum L' (fun i => (dtilde (L' + 1)).δ (i + 1) * cpy n A t (vs.getD (i + 1) 0)) := by
      apply fsum_le; intro i hi
      apply Nat.mul_le_mul_left
      unfold cmd cpy
      have := dgi (i + 1) (by omega) (by omega)
      simp only [f] at this
      cases ht : t (vs.getD (i + 1) 0) <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
        omega
    simp only [hδ, cmd, cpy] at hmid ⊢
    simp only [show ¬ (L' + 1 + 1 ≤ L' + 1) by omega, show ¬ (L' + 1 + 2 ≤ L' + 1) by omega,
      show ¬ (L' + 1 + 3 ≤ L' + 1) by omega, show ¬ (L' + 1 + 4 ≤ L' + 1) by omega,
      show (0 ≤ L' + 1) by omega, show L' + 1 ≤ L' + 1 from Nat.le_refl _, if_true, if_false]
    have e1 := dgl (L' + 1 + 1) (by omega) (by omega)
    have e2 := dgl (L' + 1 + 2) (by omega) (by omega)
    have e3 := dgl (L' + 1 + 3) (by omega) (by omega)
    have e4 := dgl (L' + 1 + 4) (by omega) (by omega)
    simp only [f] at tL tl1 tl2 tl3 tl4 dg0 dgL e1 e2 e3 e4
    simp only [Nat.add_assoc] at tL tl1 tl2 tl3 tl4 dg0 dgL e1 e2 e3 e4 hmid ⊢
    revert tL tl1 tl2 tl3 tl4 dg0 dgL e1 e2 e3 e4 hmid
    cases t (vs.getD 0 0) <;> cases t (vs.getD (L' + 1) 0) <;> cases t (vs.getD (L' + 2) 0) <;>
      cases t (vs.getD (L' + 3) 0) <;> cases t (vs.getD (L' + 4) 0) <;>
      cases t (vs.getD (L' + 5) 0) <;> simp <;> omega
  obtain ⟨hall, hadj', hex⟩ := hS.eq_connected hsupp hconn h.y_pos hP.2.1 (by rw [hm]; omega) heq
  obtain ⟨hlen, hnd, hlt, _⟩ := hemb
  refine ⟨⟨hlen, hnd, hlt, fun j hj => ?_, fun a b ha hb => hadj' a ha b hb⟩,
    fun i hi => h.exact_d hi (hex i hi)⟩
  obtain ⟨a, ha, rfl⟩ := hall j hj
  exact getD_mem vs a (by omega)

end SOUSp

open SOUSp Shifted in
/-- **SO–USp trichotomy** (rank-free, size-free). A connected SO–USp quiver is
1. of finite ADE shape; or
2. a cycle (`m ≥ 1`), exactly balanced; or
3. contains (as a subgraph) a non-cycle affine diagram `D̃`, `Ẽ₆`, `Ẽ₇`, `Ẽ₈` (and no cycle
   at all), with the reduced-label pairing `∑ δ cp ≤ ∑ δ cm` (in particular
   `∑_{USp a} δₐ (2 deg − 4) ≤ 0`), which is an isomorphism with exact balance as soon as
   equality holds, and with the label bound `δₐ yⱼ + ∑ δ cp ≤ ∑ δ cm` at every outside
   neighbour `j` of the pattern. -/
theorem classification_sousp (n : Nat) (A : Nat → Nat → Nat) (t : Nat → Bool) (d : Nat → Nat)
    (hn : 0 < n) (hsymm : ∀ i j, A i j = A j i) (hsupp : Supported n A)
    (hconn : Connected n A) (h : Q n A t d) :
    (∃ P vs, IsFiniteADE P ∧ IsoTo n A P vs) ∨
    (∃ m vs, 0 < m ∧ IsoTo n A (cycle m) vs ∧
      ∀ i < n, fsum n (fun j => A i j * d j) + cpd t i = 2 * d i + cmd t i) ∨
    ((∀ m vs, 0 < m → ¬ Embeds n A (cycle m) vs) ∧
      ∃ P vs, ((∃ L, P = dtilde L) ∨ P = e6t ∨ P = e7t ∨ P = e8t) ∧ Embeds n A P vs ∧
        Setup n P.m A P.adj (fun a => vs.getD a 0) P.δ (y t d) (cpy n A t) (cmd t) ∧
        fsum P.m (fun a => P.δ a * cpy n A t (vs.getD a 0)) ≤
          fsum P.m (fun a => P.δ a * cmd t (vs.getD a 0)) ∧
        (fsum P.m (fun a => P.δ a * cmd t (vs.getD a 0)) ≤
            fsum P.m (fun a => P.δ a * cpy n A t (vs.getD a 0)) →
          IsoTo n A P vs ∧
            ∀ i < n, fsum n (fun j => A i j * d j) + cpd t i = 2 * d i + cmd t i)) := by
  by_cases hcyc : ∃ m vs, 0 < m ∧ Embeds n A (cycle m) vs
  · obtain ⟨m, vs, hm, hemb⟩ := hcyc
    exact Or.inr (Or.inl ⟨m, vs, hm, h.cycle_rigid hsupp hconn hm hemb⟩)
  by_cases hex : ∃ P vs, ((∃ L, P = dtilde L) ∨ P = e6t ∨ P = e7t ∨ P = e8t) ∧ Embeds n A P vs
  · obtain ⟨P, vs, hP, hemb⟩ := hex
    have hPa : P.IsAffine ∧ 0 < P.m := by
      rcases hP with ⟨L, rfl⟩ | rfl | rfl | rfl
      · exact ⟨dtilde_isAffine L, by simp [dtilde]⟩
      · exact ⟨e6t_isAffine, by decide⟩
      · exact ⟨e7t_isAffine, by decide⟩
      · exact ⟨e8t_isAffine, by decide⟩
    have hS := h.affine_pairing hPa.1 hemb
    refine Or.inr (Or.inr ⟨fun m vs hm he => hcyc ⟨m, vs, hm, he⟩, P, vs, hP, hemb, hS,
      hS.pairing_le, fun heq => ?_⟩)
    obtain ⟨hall, hadj, hex⟩ := hS.eq_connected hsupp hconn h.y_pos hPa.1.2.1 hPa.2 heq
    obtain ⟨hlen, hnd, hlt, _⟩ := hemb
    refine ⟨⟨hlen, hnd, hlt, fun j hj => ?_, fun a b ha hb => hadj a ha b hb⟩,
      fun i hi => h.exact_d hi (hex i hi)⟩
    obtain ⟨a, ha, rfl⟩ := hall j hj
    exact getD_mem vs a (by omega)
  · left
    have hna : Graph.NoAff n A := by
      intro P vs hP he
      rcases hP with ⟨m, hm, rfl⟩ | hP'
      · exact hcyc ⟨m, vs, hm, he⟩
      · exact hex ⟨P, vs, hP', he⟩
    obtain ⟨l, G, hT, hcov⟩ := Graph.grow hsymm (fun i _ => by rw [h.loop0 i]; decide) hsupp
      hconn hna _ _ _ (Graph.trep_base hn (h.loop0 0)) rfl
    exact Graph.classify_tree hna hT hcov

end N2.Quiver
