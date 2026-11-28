import N2Classification.Higgsless.Mixed.Core
import N2Classification.Higgsless.Upper.Checks.C31

/-!
# Frame conversion at a triality-mixed `SO(8)` node (`sp3_`)

At an `SO(8)` factor acting on different half-hypers through different `8`s (labels `l = 0, 1, 2`
for `8_v, 8₊, 8₋`, generators `ρ_l(T_A) = ml_so8Gen l A`, `A = 8 i + j`), a closed walk cannot
cross the node from an edge in one `8` to an edge in another.  We convert a block `Y` living at a
copy with label `l` (an `8 × 8` matrix transforming as `Y ↦ g Y gᵀ`) to the **vector frame**:

  `K_l(Y)_{pq} = tr(ρ_l(T_{pq}) Y)`   (`sp3K`).

`K_l` only sees the `so(8)` component of `Y` (its pairing with the generators), and it is
equivariant (`sp3K_equiv`):

  `K_l([ρ_l(T_A), Y]) = [ρ_v(T_A), K_l(Y)]`.

This uses only the `so(8)` relations of the three models in the common spanning set `T_{ij}`
(kernel-checked in `Upper/Checks`: `chk_D4v/D4p/D4m_rel_*`, `chk_D4*_anti`), extended to all
index quadruples by antisymmetry (`sp3_rel`).  Hence products of converted blocks are invariant
under the diagonal `so(8)`, whatever the labels: `tr(K_{l₁}(Y₁) ⋯ K_{lₙ}(Yₙ))` (`Spo3/AdjCert.lean`).
-/

namespace N2.HU
open N2.HW Semisimple

/-! ## The relations of the three models -/

theorem sp3_vec_eq : ml_so8Gen 0 = (vecM 8).gen := by
  funext A r s; rfl

theorem sp3_d4p_eq : ml_so8Gen 1 = (d4M d4p).gen := by
  funext A r s
  show ex_tget ex_d4pRaw A r s = tget d4p A r s
  rw [mx_d4p]; rfl

theorem sp3_d4m_eq : ml_so8Gen 2 = (d4M d4m).gen := by
  funext A r s
  show ex_tget ex_d4mRaw A r s = tget d4m A r s
  rw [mx_d4m]; rfl

theorem sp3_anti : ∀ l < 3, SoAntiP 8 8 (ml_so8Gen l) := by
  intro l hl
  match l, hl with
  | 0, _ => rw [sp3_vec_eq]; exact chk_D4v_anti
  | 1, _ => rw [sp3_d4p_eq]; exact chk_D4p_anti
  | 2, _ => rw [sp3_d4m_eq]; exact chk_D4m_anti

theorem sp3_relv : ∀ i < 8, ∀ j < 8, i < j → SoRelP 8 8 (vecM 8).gen i j := by
  intro i hi j hj hij
  match i, j, hi, hj, hij with
  | 0, 0, _, _, h => exact absurd h (by decide)
  | 0, 1, _, _, _ => exact chk_D4v_rel_0_1
  | 0, 2, _, _, _ => exact chk_D4v_rel_0_2
  | 0, 3, _, _, _ => exact chk_D4v_rel_0_3
  | 0, 4, _, _, _ => exact chk_D4v_rel_0_4
  | 0, 5, _, _, _ => exact chk_D4v_rel_0_5
  | 0, 6, _, _, _ => exact chk_D4v_rel_0_6
  | 0, 7, _, _, _ => exact chk_D4v_rel_0_7
  | 0, _ + 8, _, h, _ => exact absurd h (by omega)
  | 1, 0, _, _, h => exact absurd h (by decide)
  | 1, 1, _, _, h => exact absurd h (by decide)
  | 1, 2, _, _, _ => exact chk_D4v_rel_1_2
  | 1, 3, _, _, _ => exact chk_D4v_rel_1_3
  | 1, 4, _, _, _ => exact chk_D4v_rel_1_4
  | 1, 5, _, _, _ => exact chk_D4v_rel_1_5
  | 1, 6, _, _, _ => exact chk_D4v_rel_1_6
  | 1, 7, _, _, _ => exact chk_D4v_rel_1_7
  | 1, _ + 8, _, h, _ => exact absurd h (by omega)
  | 2, 0, _, _, h => exact absurd h (by decide)
  | 2, 1, _, _, h => exact absurd h (by decide)
  | 2, 2, _, _, h => exact absurd h (by decide)
  | 2, 3, _, _, _ => exact chk_D4v_rel_2_3
  | 2, 4, _, _, _ => exact chk_D4v_rel_2_4
  | 2, 5, _, _, _ => exact chk_D4v_rel_2_5
  | 2, 6, _, _, _ => exact chk_D4v_rel_2_6
  | 2, 7, _, _, _ => exact chk_D4v_rel_2_7
  | 2, _ + 8, _, h, _ => exact absurd h (by omega)
  | 3, 0, _, _, h => exact absurd h (by decide)
  | 3, 1, _, _, h => exact absurd h (by decide)
  | 3, 2, _, _, h => exact absurd h (by decide)
  | 3, 3, _, _, h => exact absurd h (by decide)
  | 3, 4, _, _, _ => exact chk_D4v_rel_3_4
  | 3, 5, _, _, _ => exact chk_D4v_rel_3_5
  | 3, 6, _, _, _ => exact chk_D4v_rel_3_6
  | 3, 7, _, _, _ => exact chk_D4v_rel_3_7
  | 3, _ + 8, _, h, _ => exact absurd h (by omega)
  | 4, 0, _, _, h => exact absurd h (by decide)
  | 4, 1, _, _, h => exact absurd h (by decide)
  | 4, 2, _, _, h => exact absurd h (by decide)
  | 4, 3, _, _, h => exact absurd h (by decide)
  | 4, 4, _, _, h => exact absurd h (by decide)
  | 4, 5, _, _, _ => exact chk_D4v_rel_4_5
  | 4, 6, _, _, _ => exact chk_D4v_rel_4_6
  | 4, 7, _, _, _ => exact chk_D4v_rel_4_7
  | 4, _ + 8, _, h, _ => exact absurd h (by omega)
  | 5, 0, _, _, h => exact absurd h (by decide)
  | 5, 1, _, _, h => exact absurd h (by decide)
  | 5, 2, _, _, h => exact absurd h (by decide)
  | 5, 3, _, _, h => exact absurd h (by decide)
  | 5, 4, _, _, h => exact absurd h (by decide)
  | 5, 5, _, _, h => exact absurd h (by decide)
  | 5, 6, _, _, _ => exact chk_D4v_rel_5_6
  | 5, 7, _, _, _ => exact chk_D4v_rel_5_7
  | 5, _ + 8, _, h, _ => exact absurd h (by omega)
  | 6, 0, _, _, h => exact absurd h (by decide)
  | 6, 1, _, _, h => exact absurd h (by decide)
  | 6, 2, _, _, h => exact absurd h (by decide)
  | 6, 3, _, _, h => exact absurd h (by decide)
  | 6, 4, _, _, h => exact absurd h (by decide)
  | 6, 5, _, _, h => exact absurd h (by decide)
  | 6, 6, _, _, h => exact absurd h (by decide)
  | 6, 7, _, _, _ => exact chk_D4v_rel_6_7
  | 6, _ + 8, _, h, _ => exact absurd h (by omega)
  | 7, 0, _, _, h => exact absurd h (by decide)
  | 7, 1, _, _, h => exact absurd h (by decide)
  | 7, 2, _, _, h => exact absurd h (by decide)
  | 7, 3, _, _, h => exact absurd h (by decide)
  | 7, 4, _, _, h => exact absurd h (by decide)
  | 7, 5, _, _, h => exact absurd h (by decide)
  | 7, 6, _, _, h => exact absurd h (by decide)
  | 7, 7, _, _, h => exact absurd h (by decide)
  | 7, _ + 8, _, h, _ => exact absurd h (by omega)
  | _ + 8, _, h, _, _ => exact absurd h (by omega)

theorem sp3_relp : ∀ i < 8, ∀ j < 8, i < j → SoRelP 8 8 (d4M d4p).gen i j := by
  intro i hi j hj hij
  match i, j, hi, hj, hij with
  | 0, 0, _, _, h => exact absurd h (by decide)
  | 0, 1, _, _, _ => exact chk_D4p_rel_0_1
  | 0, 2, _, _, _ => exact chk_D4p_rel_0_2
  | 0, 3, _, _, _ => exact chk_D4p_rel_0_3
  | 0, 4, _, _, _ => exact chk_D4p_rel_0_4
  | 0, 5, _, _, _ => exact chk_D4p_rel_0_5
  | 0, 6, _, _, _ => exact chk_D4p_rel_0_6
  | 0, 7, _, _, _ => exact chk_D4p_rel_0_7
  | 0, _ + 8, _, h, _ => exact absurd h (by omega)
  | 1, 0, _, _, h => exact absurd h (by decide)
  | 1, 1, _, _, h => exact absurd h (by decide)
  | 1, 2, _, _, _ => exact chk_D4p_rel_1_2
  | 1, 3, _, _, _ => exact chk_D4p_rel_1_3
  | 1, 4, _, _, _ => exact chk_D4p_rel_1_4
  | 1, 5, _, _, _ => exact chk_D4p_rel_1_5
  | 1, 6, _, _, _ => exact chk_D4p_rel_1_6
  | 1, 7, _, _, _ => exact chk_D4p_rel_1_7
  | 1, _ + 8, _, h, _ => exact absurd h (by omega)
  | 2, 0, _, _, h => exact absurd h (by decide)
  | 2, 1, _, _, h => exact absurd h (by decide)
  | 2, 2, _, _, h => exact absurd h (by decide)
  | 2, 3, _, _, _ => exact chk_D4p_rel_2_3
  | 2, 4, _, _, _ => exact chk_D4p_rel_2_4
  | 2, 5, _, _, _ => exact chk_D4p_rel_2_5
  | 2, 6, _, _, _ => exact chk_D4p_rel_2_6
  | 2, 7, _, _, _ => exact chk_D4p_rel_2_7
  | 2, _ + 8, _, h, _ => exact absurd h (by omega)
  | 3, 0, _, _, h => exact absurd h (by decide)
  | 3, 1, _, _, h => exact absurd h (by decide)
  | 3, 2, _, _, h => exact absurd h (by decide)
  | 3, 3, _, _, h => exact absurd h (by decide)
  | 3, 4, _, _, _ => exact chk_D4p_rel_3_4
  | 3, 5, _, _, _ => exact chk_D4p_rel_3_5
  | 3, 6, _, _, _ => exact chk_D4p_rel_3_6
  | 3, 7, _, _, _ => exact chk_D4p_rel_3_7
  | 3, _ + 8, _, h, _ => exact absurd h (by omega)
  | 4, 0, _, _, h => exact absurd h (by decide)
  | 4, 1, _, _, h => exact absurd h (by decide)
  | 4, 2, _, _, h => exact absurd h (by decide)
  | 4, 3, _, _, h => exact absurd h (by decide)
  | 4, 4, _, _, h => exact absurd h (by decide)
  | 4, 5, _, _, _ => exact chk_D4p_rel_4_5
  | 4, 6, _, _, _ => exact chk_D4p_rel_4_6
  | 4, 7, _, _, _ => exact chk_D4p_rel_4_7
  | 4, _ + 8, _, h, _ => exact absurd h (by omega)
  | 5, 0, _, _, h => exact absurd h (by decide)
  | 5, 1, _, _, h => exact absurd h (by decide)
  | 5, 2, _, _, h => exact absurd h (by decide)
  | 5, 3, _, _, h => exact absurd h (by decide)
  | 5, 4, _, _, h => exact absurd h (by decide)
  | 5, 5, _, _, h => exact absurd h (by decide)
  | 5, 6, _, _, _ => exact chk_D4p_rel_5_6
  | 5, 7, _, _, _ => exact chk_D4p_rel_5_7
  | 5, _ + 8, _, h, _ => exact absurd h (by omega)
  | 6, 0, _, _, h => exact absurd h (by decide)
  | 6, 1, _, _, h => exact absurd h (by decide)
  | 6, 2, _, _, h => exact absurd h (by decide)
  | 6, 3, _, _, h => exact absurd h (by decide)
  | 6, 4, _, _, h => exact absurd h (by decide)
  | 6, 5, _, _, h => exact absurd h (by decide)
  | 6, 6, _, _, h => exact absurd h (by decide)
  | 6, 7, _, _, _ => exact chk_D4p_rel_6_7
  | 6, _ + 8, _, h, _ => exact absurd h (by omega)
  | 7, 0, _, _, h => exact absurd h (by decide)
  | 7, 1, _, _, h => exact absurd h (by decide)
  | 7, 2, _, _, h => exact absurd h (by decide)
  | 7, 3, _, _, h => exact absurd h (by decide)
  | 7, 4, _, _, h => exact absurd h (by decide)
  | 7, 5, _, _, h => exact absurd h (by decide)
  | 7, 6, _, _, h => exact absurd h (by decide)
  | 7, 7, _, _, h => exact absurd h (by decide)
  | 7, _ + 8, _, h, _ => exact absurd h (by omega)
  | _ + 8, _, h, _, _ => exact absurd h (by omega)

theorem sp3_relm : ∀ i < 8, ∀ j < 8, i < j → SoRelP 8 8 (d4M d4m).gen i j := by
  intro i hi j hj hij
  match i, j, hi, hj, hij with
  | 0, 0, _, _, h => exact absurd h (by decide)
  | 0, 1, _, _, _ => exact chk_D4m_rel_0_1
  | 0, 2, _, _, _ => exact chk_D4m_rel_0_2
  | 0, 3, _, _, _ => exact chk_D4m_rel_0_3
  | 0, 4, _, _, _ => exact chk_D4m_rel_0_4
  | 0, 5, _, _, _ => exact chk_D4m_rel_0_5
  | 0, 6, _, _, _ => exact chk_D4m_rel_0_6
  | 0, 7, _, _, _ => exact chk_D4m_rel_0_7
  | 0, _ + 8, _, h, _ => exact absurd h (by omega)
  | 1, 0, _, _, h => exact absurd h (by decide)
  | 1, 1, _, _, h => exact absurd h (by decide)
  | 1, 2, _, _, _ => exact chk_D4m_rel_1_2
  | 1, 3, _, _, _ => exact chk_D4m_rel_1_3
  | 1, 4, _, _, _ => exact chk_D4m_rel_1_4
  | 1, 5, _, _, _ => exact chk_D4m_rel_1_5
  | 1, 6, _, _, _ => exact chk_D4m_rel_1_6
  | 1, 7, _, _, _ => exact chk_D4m_rel_1_7
  | 1, _ + 8, _, h, _ => exact absurd h (by omega)
  | 2, 0, _, _, h => exact absurd h (by decide)
  | 2, 1, _, _, h => exact absurd h (by decide)
  | 2, 2, _, _, h => exact absurd h (by decide)
  | 2, 3, _, _, _ => exact chk_D4m_rel_2_3
  | 2, 4, _, _, _ => exact chk_D4m_rel_2_4
  | 2, 5, _, _, _ => exact chk_D4m_rel_2_5
  | 2, 6, _, _, _ => exact chk_D4m_rel_2_6
  | 2, 7, _, _, _ => exact chk_D4m_rel_2_7
  | 2, _ + 8, _, h, _ => exact absurd h (by omega)
  | 3, 0, _, _, h => exact absurd h (by decide)
  | 3, 1, _, _, h => exact absurd h (by decide)
  | 3, 2, _, _, h => exact absurd h (by decide)
  | 3, 3, _, _, h => exact absurd h (by decide)
  | 3, 4, _, _, _ => exact chk_D4m_rel_3_4
  | 3, 5, _, _, _ => exact chk_D4m_rel_3_5
  | 3, 6, _, _, _ => exact chk_D4m_rel_3_6
  | 3, 7, _, _, _ => exact chk_D4m_rel_3_7
  | 3, _ + 8, _, h, _ => exact absurd h (by omega)
  | 4, 0, _, _, h => exact absurd h (by decide)
  | 4, 1, _, _, h => exact absurd h (by decide)
  | 4, 2, _, _, h => exact absurd h (by decide)
  | 4, 3, _, _, h => exact absurd h (by decide)
  | 4, 4, _, _, h => exact absurd h (by decide)
  | 4, 5, _, _, _ => exact chk_D4m_rel_4_5
  | 4, 6, _, _, _ => exact chk_D4m_rel_4_6
  | 4, 7, _, _, _ => exact chk_D4m_rel_4_7
  | 4, _ + 8, _, h, _ => exact absurd h (by omega)
  | 5, 0, _, _, h => exact absurd h (by decide)
  | 5, 1, _, _, h => exact absurd h (by decide)
  | 5, 2, _, _, h => exact absurd h (by decide)
  | 5, 3, _, _, h => exact absurd h (by decide)
  | 5, 4, _, _, h => exact absurd h (by decide)
  | 5, 5, _, _, h => exact absurd h (by decide)
  | 5, 6, _, _, _ => exact chk_D4m_rel_5_6
  | 5, 7, _, _, _ => exact chk_D4m_rel_5_7
  | 5, _ + 8, _, h, _ => exact absurd h (by omega)
  | 6, 0, _, _, h => exact absurd h (by decide)
  | 6, 1, _, _, h => exact absurd h (by decide)
  | 6, 2, _, _, h => exact absurd h (by decide)
  | 6, 3, _, _, h => exact absurd h (by decide)
  | 6, 4, _, _, h => exact absurd h (by decide)
  | 6, 5, _, _, h => exact absurd h (by decide)
  | 6, 6, _, _, h => exact absurd h (by decide)
  | 6, 7, _, _, _ => exact chk_D4m_rel_6_7
  | 6, _ + 8, _, h, _ => exact absurd h (by omega)
  | 7, 0, _, _, h => exact absurd h (by decide)
  | 7, 1, _, _, h => exact absurd h (by decide)
  | 7, 2, _, _, h => exact absurd h (by decide)
  | 7, 3, _, _, h => exact absurd h (by decide)
  | 7, 4, _, _, h => exact absurd h (by decide)
  | 7, 5, _, _, h => exact absurd h (by decide)
  | 7, 6, _, _, h => exact absurd h (by decide)
  | 7, 7, _, _, h => exact absurd h (by decide)
  | 7, _ + 8, _, h, _ => exact absurd h (by omega)
  | _ + 8, _, h, _, _ => exact absurd h (by omega)

theorem sp3_relP : ∀ l < 3, ∀ i < 8, ∀ j < 8, i < j → SoRelP 8 8 (ml_so8Gen l) i j := by
  intro l hl
  match l, hl with
  | 0, _ => rw [sp3_vec_eq]; exact sp3_relv
  | 1, _ => rw [sp3_d4p_eq]; exact sp3_relp
  | 2, _ => rw [sp3_d4m_eq]; exact sp3_relm

/-- The right-hand side of the `so(8)` relations. -/
def sp3RHS (G : Nat → Mat GI) (i j k m r s : Nat) : GI :=
  2 * ((if j = k then G (8 * i + m) r s else 0) - (if i = k then G (8 * j + m) r s else 0) -
    (if j = m then G (8 * i + k) r s else 0) + (if i = m then G (8 * j + k) r s else 0))

/-- The commutator. -/
def sp3LHS (G : Nat → Mat GI) (i j k m r s : Nat) : GI :=
  mmul 8 (G (8 * i + j)) (G (8 * k + m)) r s - mmul 8 (G (8 * k + m)) (G (8 * i + j)) r s

theorem sp3_gi_two (x : GI) (h : x = -x) : x = 0 := by
  have h1 := congrArg GI.re h
  have h2 := congrArg GI.im h
  simp only [show (-x).re = -x.re from rfl, show (-x).im = -x.im from rfl] at h1 h2
  ext <;> simp <;> omega

section Rel
variable {G : Nat → Mat GI} (hA : SoAntiP 8 8 G)
include hA

theorem sp3_diag {i : Nat} (hi : i < 8) {r s : Nat} (hr : r < 8) (hs : s < 8) :
    G (8 * i + i) r s = 0 :=
  sp3_gi_two _ (hA i hi i hi r hr s hs)

theorem sp3_mmul_neg_left {i j : Nat} (hi : i < 8) (hj : j < 8) (B : Mat GI) {r s : Nat}
    (hr : r < 8) : mmul 8 (G (8 * j + i)) B r s = - mmul 8 (G (8 * i + j)) B r s := by
  unfold mmul; rw [← fsum_neg]
  exact fsum_congr _ fun t ht => by rw [hA i hi j hj r hr t ht]; grind

theorem sp3_mmul_neg_right {i j : Nat} (hi : i < 8) (hj : j < 8) (B : Mat GI) {r s : Nat}
    (hs : s < 8) : mmul 8 B (G (8 * j + i)) r s = - mmul 8 B (G (8 * i + j)) r s := by
  unfold mmul; rw [← fsum_neg]
  exact fsum_congr _ fun t ht => by rw [hA i hi j hj t ht s hs]; grind

theorem sp3_swap1 {i j k m r s : Nat} (hi : i < 8) (hj : j < 8) (hr : r < 8) (hs : s < 8)
    (h : sp3LHS G i j k m r s = sp3RHS G i j k m r s) :
    sp3LHS G j i k m r s = sp3RHS G j i k m r s := by
  unfold sp3LHS at *
  rw [sp3_mmul_neg_left hA hi hj _ hr, sp3_mmul_neg_right hA hi hj _ hs]
  have : sp3RHS G j i k m r s = - sp3RHS G i j k m r s := by unfold sp3RHS; grind
  rw [this, ← h]; grind

theorem sp3_swap2 {i j k m r s : Nat} (hk : k < 8) (hm : m < 8) (hr : r < 8) (hs : s < 8)
    (h : sp3LHS G i j k m r s = sp3RHS G i j k m r s) :
    sp3LHS G i j m k r s = sp3RHS G i j m k r s := by
  unfold sp3LHS at *
  rw [sp3_mmul_neg_left hA hk hm _ hr, sp3_mmul_neg_right hA hk hm _ hs]
  have : sp3RHS G i j m k r s = - sp3RHS G i j k m r s := by unfold sp3RHS; grind
  rw [this, ← h]; grind

theorem sp3_diag1 {i k m r s : Nat} (hi : i < 8) (hr : r < 8) (hs : s < 8) :
    sp3LHS G i i k m r s = sp3RHS G i i k m r s := by
  unfold sp3LHS sp3RHS mmul
  rw [fsum_eq_zero _ fun t ht => by rw [sp3_diag hA hi hr ht]; grind,
    fsum_eq_zero _ fun t ht => by rw [sp3_diag hA hi ht hs]; grind]
  grind

theorem sp3_diag2 {i j k r s : Nat} (hk : k < 8) (hr : r < 8) (hs : s < 8) :
    sp3LHS G i j k k r s = sp3RHS G i j k k r s := by
  unfold sp3LHS sp3RHS mmul
  rw [fsum_eq_zero _ fun t ht => by rw [sp3_diag hA hk ht hs]; grind,
    fsum_eq_zero _ fun t ht => by rw [sp3_diag hA hk hr ht]; grind]
  grind

end Rel

/-- **The `so(8)` relations for all index quadruples.** -/
theorem sp3_rel {l : Nat} (hl : l < 3) {i j k m r s : Nat} (hi : i < 8) (hj : j < 8)
    (hk : k < 8) (hm : m < 8) (hr : r < 8) (hs : s < 8) :
    sp3LHS (ml_so8Gen l) i j k m r s = sp3RHS (ml_so8Gen l) i j k m r s := by
  have hA := sp3_anti l hl
  have base : ∀ i j k m, i < 8 → j < 8 → k < 8 → m < 8 → i < j → k < m →
      sp3LHS (ml_so8Gen l) i j k m r s = sp3RHS (ml_so8Gen l) i j k m r s := by
    intro i j k m hi hj hk hm hij hkm
    exact sp3_relP l hl i hi j hj hij k hk m hm hkm r hr s hs
  have stepk : ∀ i j, i < 8 → j < 8 → i < j →
      sp3LHS (ml_so8Gen l) i j k m r s = sp3RHS (ml_so8Gen l) i j k m r s := by
    intro i j hi hj hij
    rcases Nat.lt_trichotomy k m with h | h | h
    · exact base i j k m hi hj hk hm hij h
    · subst h; exact sp3_diag2 hA hk hr hs
    · exact sp3_swap2 hA hm hk hr hs (base i j m k hi hj hm hk hij h)
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact stepk i j hi hj h
  · subst h; exact sp3_diag1 hA hi hr hs
  · exact sp3_swap1 hA hj hi hr hs (stepk j i hj hi h)

/-! ## The frame conversion -/

section
variable {S : Type} [Lean.Grind.CommRing S]

/-- `K_l(Y)_{pq} = tr(ρ_l(T_{pq}) Y)`. -/
def sp3K (ι : RHom GI S) (l : Nat) (Y : Mat S) : Mat S :=
  fun p q => tr 8 (mmul 8 (mmap ι (ml_so8Gen l (8 * p + q))) Y)

theorem sp3K_congr (ι : RHom GI S) (l : Nat) {Y Y' : Mat S} (h : MEq 8 8 Y Y') :
    sp3K ι l Y = sp3K ι l Y' := by
  funext p q; unfold sp3K; exact tr_congr (mmul_congr (MEq.refl _ _ _) h)

/-- `K_l` is antisymmetric. -/
theorem sp3K_anti (ι : RHom GI S) {l : Nat} (hl : l < 3) (Y : Mat S) {p q : Nat} (hp : p < 8)
    (hq : q < 8) : sp3K ι l Y q p = - sp3K ι l Y p q := by
  unfold sp3K tr mmul mmap; rw [← fsum_neg]
  refine fsum_congr _ fun r hr => ?_
  rw [← fsum_neg]
  refine fsum_congr _ fun t ht => ?_
  rw [sp3_anti l hl p hp q hq r hr t ht, ι.map_neg]; grind

theorem sp3_ι2 (ι : RHom GI S) : ι.f 2 = 2 := by
  rw [show (2 : GI) = 1 + 1 from by decide, ι.map_add, ι.map_one]; grind

theorem sp3_fsum_sub (n : Nat) (f g : Nat → S) :
    fsum n (fun k => f k - g k) = fsum n f - fsum n g := by
  rw [Lean.Grind.Ring.sub_eq_add_neg (fsum n f), ← fsum_neg, ← fsum_add]
  exact fsum_congr _ fun k _ => Lean.Grind.Ring.sub_eq_add_neg _ _

theorem sp3_trL_sub (A B Y : Mat S) :
    tr 8 (mmul 8 (fun r s => A r s - B r s) Y) = tr 8 (mmul 8 A Y) - tr 8 (mmul 8 B Y) := by
  unfold tr mmul; rw [← sp3_fsum_sub]
  refine fsum_congr _ fun i _ => ?_
  rw [← sp3_fsum_sub]; exact fsum_congr _ fun l _ => by grind

theorem sp3_trL_add (A B Y : Mat S) :
    tr 8 (mmul 8 (fun r s => A r s + B r s) Y) = tr 8 (mmul 8 A Y) + tr 8 (mmul 8 B Y) := by
  unfold tr mmul; rw [← fsum_add]
  refine fsum_congr _ fun i _ => ?_
  rw [← fsum_add]; exact fsum_congr _ fun l _ => by grind

theorem sp3_trL_smul (c : S) (A Y : Mat S) :
    tr 8 (mmul 8 (fun r s => c * A r s) Y) = c * tr 8 (mmul 8 A Y) := by
  unfold tr mmul; rw [← fsum_mul_left]
  refine fsum_congr _ fun i _ => ?_
  rw [← fsum_mul_left]; exact fsum_congr _ fun l _ => by grind

theorem sp3_trR_sub (P A B : Mat S) :
    tr 8 (mmul 8 P (fun r s => A r s - B r s)) = tr 8 (mmul 8 P A) - tr 8 (mmul 8 P B) := by
  unfold tr mmul; rw [← sp3_fsum_sub]
  refine fsum_congr _ fun i _ => ?_
  rw [← sp3_fsum_sub]; exact fsum_congr _ fun l _ => by grind

/-- `tr(P (XY − YX)) = tr((PX − XP) Y)`. -/
theorem sp3_tr_comm (P X Y : Mat S) :
    tr 8 (mmul 8 P (fun r t => mmul 8 X Y r t - mmul 8 Y X r t)) =
      tr 8 (mmul 8 (fun r t => mmul 8 P X r t - mmul 8 X P r t) Y) := by
  rw [sp3_trR_sub, sp3_trL_sub]
  have h3 : tr 8 (mmul 8 P (mmul 8 Y X)) = tr 8 (mmul 8 (mmul 8 X P) Y) := by
    rw [← mmul_assoc, tr_mmul_comm, ← mmul_assoc]
  rw [h3, mmul_assoc 8 8 P X Y]

theorem add_mul_S (a b c : S) : (a + b) * c = a * c + b * c := by grind
theorem mul_add_S (a b c : S) : c * (a + b) = c * a + c * b := by grind

theorem sp3_map_sub (ι : RHom GI S) (x y : GI) : ι.f (x - y) = ι.f x - ι.f y := by
  rw [Lean.Grind.Ring.sub_eq_add_neg, ι.map_add, ι.map_neg, ← Lean.Grind.Ring.sub_eq_add_neg]

theorem sp3_tr_ite (ι : RHom GI S) (Y : Mat S) (b : Prop) [Decidable b] (Z : Mat GI) :
    tr 8 (mmul 8 (fun r s => ι.f (if b then Z r s else 0)) Y) =
      if b then tr 8 (mmul 8 (mmap ι Z) Y) else 0 := by
  by_cases hb : b
  · simp only [hb, if_true]; rfl
  · simp only [hb, if_false]
    unfold tr mmul
    exact fsum_eq_zero _ fun _ _ => fsum_eq_zero _ fun _ _ => by rw [ι.map_zero]; grind

theorem sp3_tr_lin (ι : RHom GI S) (Y : Mat S) (F1 F2 F3 F4 : Mat GI) :
    tr 8 (mmul 8 (fun r s => ι.f (2 * (F1 r s - F2 r s - F3 r s + F4 r s))) Y) =
      2 * (tr 8 (mmul 8 (fun r s => ι.f (F1 r s)) Y) - tr 8 (mmul 8 (fun r s => ι.f (F2 r s)) Y) -
        tr 8 (mmul 8 (fun r s => ι.f (F3 r s)) Y) + tr 8 (mmul 8 (fun r s => ι.f (F4 r s)) Y)) := by
  have e : (fun r s => ι.f (2 * (F1 r s - F2 r s - F3 r s + F4 r s))) =
      fun r s => 2 * ((fun r s => (fun r s => ι.f (F1 r s) - ι.f (F2 r s)) r s - ι.f (F3 r s)) r s +
        ι.f (F4 r s)) := by
    funext r s; simp only [ι.map_mul, ι.map_add, sp3_map_sub, sp3_ι2]
  rw [e, sp3_trL_smul, sp3_trL_add, sp3_trL_sub, sp3_trL_sub]

/-- A sum with a single non-zero term, the condition given up to equivalence. -/
theorem sp3_fsum_iteP {n j : Nat} (hj : j < n) (P : Nat → Prop) [DecidablePred P] (c : Prop)
    [Decidable c] (hP : ∀ r, P r ↔ c ∧ r = j) (a : S) (g : Nat → S) :
    fsum n (fun r => (if P r then a else 0) * g r) = if c then a * g j else 0 := by
  rw [fsum_single hj (fun r _ hr => by rw [if_neg (fun h => hr ((hP r).1 h).2)]; grind)]
  by_cases hc : c
  · rw [if_pos ((hP j).2 ⟨hc, rfl⟩), if_pos hc]
  · rw [if_neg (fun h => hc ((hP j).1 h).1), if_neg hc]; grind

theorem sp3_fsum_iteP' {n j : Nat} (hj : j < n) (P : Nat → Prop) [DecidablePred P] (c : Prop)
    [Decidable c] (hP : ∀ r, P r ↔ c ∧ r = j) (a : S) (g : Nat → S) :
    fsum n (fun r => g r * (if P r then a else 0)) = if c then g j * a else 0 := by
  rw [fsum_single hj (fun r _ hr => by rw [if_neg (fun h => hr ((hP r).1 h).2)]; grind)]
  by_cases hc : c
  · rw [if_pos ((hP j).2 ⟨hc, rfl⟩), if_pos hc]
  · rw [if_neg (fun h => hc ((hP j).1 h).1), if_neg hc]; grind

/-- A sum with a single (conditional) non-zero term. -/
theorem sp3_fsum_ite {n j : Nat} (hj : j < n) (c : Prop) [Decidable c] (a : S) (g : Nat → S) :
    fsum n (fun r => (if c ∧ r = j then a else 0) * g r) = if c then a * g j else 0 := by
  rw [fsum_single hj (fun r _ hr => by rw [if_neg (fun h => hr h.2)]; grind)]
  by_cases hc : c
  · rw [if_pos ⟨hc, rfl⟩, if_pos hc]
  · rw [if_neg (fun h => hc h.1), if_neg hc]; grind

theorem sp3_fsum_ite' {n j : Nat} (hj : j < n) (c : Prop) [Decidable c] (a : S) (g : Nat → S) :
    fsum n (fun r => g r * (if c ∧ r = j then a else 0)) = if c then g j * a else 0 := by
  rw [fsum_single hj (fun r _ hr => by rw [if_neg (fun h => hr h.2)]; grind)]
  by_cases hc : c
  · rw [if_pos ⟨hc, rfl⟩, if_pos hc]
  · rw [if_neg (fun h => hc h.1), if_neg hc]; grind

theorem sp3_vec_entry (ι : RHom GI S) {A : Nat} (hA : A < 64) (r s : Nat) :
    ι.f (ml_so8Gen 0 A r s) =
      (if A / 8 ≠ A % 8 ∧ r = A / 8 ∧ s = A % 8 then 2 else 0) +
      (if A / 8 ≠ A % 8 ∧ r = A % 8 ∧ s = A / 8 then -2 else 0) := by
  show ι.f (ex_vecGen 8 A r s) = _
  unfold ex_vecGen
  by_cases h1 : A / 8 ≠ A % 8 ∧ r = A / 8 ∧ s = A % 8
  · rw [if_pos h1, if_pos h1, if_neg (fun h => by omega), sp3_ι2]; grind
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : A / 8 ≠ A % 8 ∧ r = A % 8 ∧ s = A / 8
    · rw [if_pos h2, if_pos h2, ι.map_neg, sp3_ι2]; grind
    · rw [if_neg h2, if_neg h2, ι.map_zero]; grind

/-- **Equivariance of the frame conversion**: `K_l([ρ_l(T_A), Y]) = [ρ_v(T_A), K_l(Y)]`. -/
theorem sp3K_equiv (ι : RHom GI S) {l : Nat} (hl : l < 3) {A : Nat} (hA : A < 64) (Y : Mat S)
    {p q : Nat} (hp : p < 8) (hq : q < 8) :
    sp3K ι l (fun r t => mmul 8 (mmap ι (ml_so8Gen l A)) Y r t -
        mmul 8 Y (mmap ι (ml_so8Gen l A)) r t) p q =
      mmul 8 (mmap ι (ml_so8Gen 0 A)) (sp3K ι l Y) p q -
        mmul 8 (sp3K ι l Y) (mmap ι (ml_so8Gen 0 A)) p q := by
  obtain ⟨k, m, hk, hm, rfl⟩ : ∃ k m, k < 8 ∧ m < 8 ∧ A = 8 * k + m :=
    ⟨A / 8, A % 8, by omega, by omega, by omega⟩
  have hk8 : (8 * k + m) / 8 = k := by omega
  have hm8 : (8 * k + m) % 8 = m := by omega
  -- the left-hand side through the relations
  have hL : sp3K ι l (fun r t => mmul 8 (mmap ι (ml_so8Gen l (8 * k + m))) Y r t -
        mmul 8 Y (mmap ι (ml_so8Gen l (8 * k + m))) r t) p q =
      2 * ((if q = k then sp3K ι l Y p m else 0) - (if p = k then sp3K ι l Y q m else 0) -
        (if q = m then sp3K ι l Y p k else 0) + (if p = m then sp3K ι l Y q k else 0)) := by
    unfold sp3K
    rw [sp3_tr_comm]
    have hc : MEq 8 8
        (fun r t => mmul 8 (mmap ι (ml_so8Gen l (8 * p + q))) (mmap ι (ml_so8Gen l (8 * k + m))) r t -
          mmul 8 (mmap ι (ml_so8Gen l (8 * k + m))) (mmap ι (ml_so8Gen l (8 * p + q))) r t)
        (fun r t => ι.f (sp3RHS (ml_so8Gen l) p q k m r t)) := by
      intro r hr t ht
      show mmul 8 (mmap ι (ml_so8Gen l (8 * p + q))) (mmap ι (ml_so8Gen l (8 * k + m))) r t -
          mmul 8 (mmap ι (ml_so8Gen l (8 * k + m))) (mmap ι (ml_so8Gen l (8 * p + q))) r t =
        ι.f (sp3RHS (ml_so8Gen l) p q k m r t)
      rw [← sp3_rel hl hp hq hk hm hr ht]
      unfold sp3LHS
      rw [sp3_map_sub, ← mmap_mmul, ← mmap_mmul]; rfl
    rw [tr_congr (mmul_congr hc (MEq.refl _ _ _))]
    unfold sp3RHS
    rw [sp3_tr_lin, sp3_tr_ite, sp3_tr_ite, sp3_tr_ite, sp3_tr_ite]
  rw [hL]
  -- the right-hand side through the vector generators
  have hR1 : mmul 8 (mmap ι (ml_so8Gen 0 (8 * k + m))) (sp3K ι l Y) p q =
      (if k ≠ m ∧ p = k then 2 * sp3K ι l Y m q else 0) +
      (if k ≠ m ∧ p = m then -2 * sp3K ι l Y k q else 0) := by
    unfold mmul mmap
    simp only [sp3_vec_entry ι (show 8 * k + m < 64 by omega), hk8, hm8]
    rw [fsum_congr _ (fun r _ => add_mul_S _ _ _), fsum_add,
      sp3_fsum_iteP hm (fun r => k ≠ m ∧ p = k ∧ r = m) (k ≠ m ∧ p = k)
        (fun r => ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩),
      sp3_fsum_iteP hk (fun r => k ≠ m ∧ p = m ∧ r = k) (k ≠ m ∧ p = m)
        (fun r => ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩)]
  have hR2 : mmul 8 (sp3K ι l Y) (mmap ι (ml_so8Gen 0 (8 * k + m))) p q =
      (if k ≠ m ∧ q = m then sp3K ι l Y p k * 2 else 0) +
      (if k ≠ m ∧ q = k then sp3K ι l Y p m * (-2) else 0) := by
    unfold mmul mmap
    simp only [sp3_vec_entry ι (show 8 * k + m < 64 by omega), hk8, hm8]
    rw [fsum_congr _ (fun r _ => mul_add_S _ _ _), fsum_add,
      sp3_fsum_iteP' hk (fun r => k ≠ m ∧ r = k ∧ q = m) (k ≠ m ∧ q = m)
        (fun r => ⟨fun ⟨a, b, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨a, b, c⟩⟩),
      sp3_fsum_iteP' hm (fun r => k ≠ m ∧ r = m ∧ q = k) (k ≠ m ∧ q = k)
        (fun r => ⟨fun ⟨a, b, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨a, b, c⟩⟩)]
  rw [hR1, hR2]
  have a1 := sp3K_anti ι hl Y hq hm
  have a2 := sp3K_anti ι hl Y hq hk
  rw [a1, a2]
  by_cases hkm : k = m
  · subst hkm; grind
  · by_cases h1 : p = k <;> by_cases h2 : p = m <;> by_cases h3 : q = k <;> by_cases h4 : q = m <;>
      simp only [h1, h2, h3, h4, hkm, ne_eq, not_false_eq_true, true_and, and_true, and_self,
        if_true, if_false, false_and, and_false] <;> grind

end

end N2.HU
