import N2Classification.Higgsless.Mixed.SplitGen

/-!
# Isometric triality transports of the `D̃` chain blocks (`mxd_`)

The `2δ` `D̃` chain witnesses (`wDtoo3`, `wDtuo2` and their trunk insertions; `Mixed/DtWit.lean`
adds a `2δ` chain with both ends `USp`) have, at every `SO`-type node, blocks `B` supported on
the rows `0 … 3` whose `SO` moments `B J Bᵀ` are, up to sign, one of five matrices (`mxdTab`):
the path block `Y` and the four `USp(2)` leaf blocks `A, B, C, D` of an `SO` end; the `SO`-type
leaves have moment `0`.

For each of them an `8 × 8` Gaussian-integer matrix `G` with `GᵀG = 4` on the first four
coordinates and `φ_l(G K Gᵀ) = 4 φ_v(K)` for `l = 1, 2` (`mxdTab_tr`).  Then `T = G·B` is a
transport of `2B` in the sense of `TrkPat.mxd_split`:
* `soC(G B) = G·soC(B)·Gᵀ` (`mxd_soC_G`), so `φ_l(soC(G B)) = φ_v(soC(2B))` (`mxd_htr`);
* `spC(G B) = BᵀGᵀG B = 4 BᵀB = spC(2B)` (`mxd_hsp`), for any `B` supported on rows `0 … 3`.
The transports are chosen by the moment (`mxdG`), so no edge needs to be identified.
Numerics: `scripts/higgsless_mixd/leafG.py` (search), `genlean.py` (this data).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- A matrix from its rows. -/
def mxdM (rows : List (List GI)) : Mat GI := fun r c => (rows.getD r []).getD c 0

/-- Block `Y` (rows `0 … 3`). -/
def mxdBY : Mat GI := mxdM [[2, 0, 0, 0], [0, 0, 0, 1], [0, 1, 0, 0], [0, 0, 2, 0]]

/-- Block `A` (rows `0 … 3`). -/
def mxdBA : Mat GI := mxdM [[⟨0, 1⟩, 0], [(-1), 0], [0, ⟨0, 1⟩], [0, (-1)]]

/-- Block `B` (rows `0 … 3`). -/
def mxdBB : Mat GI := mxdM [[⟨0, 1⟩, 0], [1, 0], [0, ⟨0, 1⟩], [0, 1]]

/-- Block `C` (rows `0 … 3`). -/
def mxdBC : Mat GI := mxdM [[1, 0], [⟨0, 1⟩, 0], [0, 1], [0, ⟨0, 1⟩]]

/-- Block `D` (rows `0 … 3`). -/
def mxdBD : Mat GI := mxdM [[1, 0], [⟨0, -1⟩, 0], [0, 1], [0, ⟨0, -1⟩]]

/-- Transport of `Y` (both labels): `e₀ ↦ u+v, e₁ ↦ x−w, e₂ ↦ v−u, e₃ ↦ w+x`. -/
def mxdGY : Mat GI := mxdM [[(-1), 0, 1, 0, 0, 0, 0, 0], [0, (-1), 0, 1, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 0], [1, 0, (-1), 0, 0, 0, 0, 0], [0, (-1), 0, 1, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 0]]

/-- Transport of leaf `A` (both labels). -/
def mxdGA : Mat GI := mxdM [[(-1), 0, 1, ⟨0, 1⟩, 0, 0, 0, 0], [1, ⟨0, 1⟩, 0, (-2), 0, 0, 0, 0], [1, ⟨0, 1⟩, 1, ⟨0, -1⟩, 0, 0, 0, 0], [⟨0, 1⟩, (-2), 0, 0, 0, 0, 0, 0], [1, 0, 1, ⟨0, 1⟩, 0, 0, 0, 0], [(-1), ⟨0, -1⟩, 0, (-2), 0, 0, 0, 0], [(-1), ⟨0, -1⟩, 1, ⟨0, -1⟩, 0, 0, 0, 0], [⟨0, 1⟩, (-2), 0, 0, 0, 0, 0, 0]]

/-- Transport of leaf `B` (both labels). -/
def mxdGB : Mat GI := mxdM [[1, 0, 1, ⟨0, -1⟩, 0, 0, 0, 0], [1, ⟨0, -1⟩, 0, 2, 0, 0, 0, 0], [1, ⟨0, -1⟩, (-1), ⟨0, -1⟩, 0, 0, 0, 0], [⟨0, 1⟩, 2, 0, 0, 0, 0, 0, 0], [(-1), 0, 1, ⟨0, -1⟩, 0, 0, 0, 0], [(-1), ⟨0, 1⟩, 0, 2, 0, 0, 0, 0], [(-1), ⟨0, 1⟩, (-1), ⟨0, -1⟩, 0, 0, 0, 0], [⟨0, 1⟩, 2, 0, 0, 0, 0, 0, 0]]

/-- Transport of leaf `C` (both labels). -/
def mxdGC : Mat GI := mxdM [[⟨0, -1⟩, 2, 1, ⟨0, 1⟩, 0, 0, 0, 0], [1, ⟨0, 1⟩, 1, ⟨0, -1⟩, 0, 0, 0, 0], [1, ⟨0, 1⟩, 0, 2, 0, 0, 0, 0], [(-1), 0, 0, 0, 0, 0, 0, 0], [⟨0, 1⟩, (-2), 1, ⟨0, 1⟩, 0, 0, 0, 0], [(-1), ⟨0, -1⟩, 1, ⟨0, -1⟩, 0, 0, 0, 0], [(-1), ⟨0, -1⟩, 0, 2, 0, 0, 0, 0], [(-1), 0, 0, 0, 0, 0, 0, 0]]

/-- Transport of leaf `D` (both labels). -/
def mxdGD : Mat GI := mxdM [[⟨0, 1⟩, 2, 1, ⟨0, -1⟩, 0, 0, 0, 0], [1, ⟨0, -1⟩, 1, ⟨0, 1⟩, 0, 0, 0, 0], [1, ⟨0, -1⟩, 0, 2, 0, 0, 0, 0], [(-1), 0, 0, 0, 0, 0, 0, 0], [⟨0, -1⟩, (-2), 1, ⟨0, -1⟩, 0, 0, 0, 0], [(-1), ⟨0, 1⟩, 1, ⟨0, 1⟩, 0, 0, 0, 0], [(-1), ⟨0, 1⟩, 0, 2, 0, 0, 0, 0], [(-1), 0, 0, 0, 0, 0, 0, 0]]

/-- The moments and their transports. -/
def mxdTab : List (Mat GI × Mat GI) :=
  [(soC 4 mxdBY, mxdGY), (soC 2 mxdBA, mxdGA), (soC 2 mxdBB, mxdGB), (soC 2 mxdBC, mxdGC),
    (soC 2 mxdBD, mxdGD)]

/-- The transport identity for a moment `K` and a matrix `G`. -/
def mxdTrOK (K G : Mat GI) (l : Nat) : Prop :=
  ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen l A) (mmul 8 (mmul 8 G K) (tp G))) =
    tr 8 (mmul 8 (ml_so8Gen 0 A) (msmul 4 K))

instance (K G : Mat GI) (l : Nat) : Decidable (mxdTrOK K G l) := by
  unfold mxdTrOK; infer_instance

/-- `G` is `2×` an isometry on the first four coordinates. -/
def mxdIso (G : Mat GI) : Prop :=
  ∀ i < 4, ∀ j < 4, mmul 8 (tp G) G i j = if i = j then 4 else 0

instance (G : Mat GI) : Decidable (mxdIso G) := by unfold mxdIso; infer_instance

set_option maxHeartbeats 4000000 in
theorem mxd_trY1 : mxdTrOK (soC 4 mxdBY) mxdGY 1 := by decide +kernel
theorem mxd_trY2 : mxdTrOK (soC 4 mxdBY) mxdGY 2 := by decide +kernel
theorem mxd_trA1 : mxdTrOK (soC 2 mxdBA) mxdGA 1 := by decide +kernel
theorem mxd_trA2 : mxdTrOK (soC 2 mxdBA) mxdGA 2 := by decide +kernel
theorem mxd_trB1 : mxdTrOK (soC 2 mxdBB) mxdGB 1 := by decide +kernel
theorem mxd_trB2 : mxdTrOK (soC 2 mxdBB) mxdGB 2 := by decide +kernel
theorem mxd_trC1 : mxdTrOK (soC 2 mxdBC) mxdGC 1 := by decide +kernel
theorem mxd_trC2 : mxdTrOK (soC 2 mxdBC) mxdGC 2 := by decide +kernel
theorem mxd_trD1 : mxdTrOK (soC 2 mxdBD) mxdGD 1 := by decide +kernel
theorem mxd_trD2 : mxdTrOK (soC 2 mxdBD) mxdGD 2 := by decide +kernel

/-- The `Spin(7)` transport identity `7 → 8_s` for a moment `K` (rows `< 7`) and `G`. -/
def mxdTrOK7 (K G : Mat GI) : Prop :=
  ∀ A < 49, tr 8 (mmul 8 (spin7M.gen A) (mmul 8 (mmul 8 G K) (tp G))) =
    tr 7 (mmul 7 ((vecM 7).gen A) (msmul 4 K))

instance (K G : Mat GI) : Decidable (mxdTrOK7 K G) := by unfold mxdTrOK7; infer_instance

/-! The same `G`s are `Spin(7)` transports `7 → 8_s` (the `8_s` of `Spin(7)` is the restriction of
a half-spinor of `Spin(8)` in these bases; `scripts/higgsless_mixd/spin7G.py`). -/
theorem mxd_tr7Y : mxdTrOK7 (soC 4 mxdBY) mxdGY := by decide +kernel
theorem mxd_tr7A : mxdTrOK7 (soC 2 mxdBA) mxdGA := by decide +kernel
theorem mxd_tr7B : mxdTrOK7 (soC 2 mxdBB) mxdGB := by decide +kernel
theorem mxd_tr7C : mxdTrOK7 (soC 2 mxdBC) mxdGC := by decide +kernel
theorem mxd_tr7D : mxdTrOK7 (soC 2 mxdBD) mxdGD := by decide +kernel

theorem mxd_isoY : mxdIso mxdGY := by decide +kernel
theorem mxd_isoA : mxdIso mxdGA := by decide +kernel
theorem mxd_isoB : mxdIso mxdGB := by decide +kernel
theorem mxd_isoC : mxdIso mxdGC := by decide +kernel
theorem mxd_isoD : mxdIso mxdGD := by decide +kernel

theorem mxd_tab_ok : ∀ p ∈ mxdTab, mxdIso p.2 ∧ mxdTrOK p.1 p.2 1 ∧ mxdTrOK p.1 p.2 2 := by
  intro p hp
  simp only [mxdTab, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨mxd_isoY, mxd_trY1, mxd_trY2⟩
  · exact ⟨mxd_isoA, mxd_trA1, mxd_trA2⟩
  · exact ⟨mxd_isoB, mxd_trB1, mxd_trB2⟩
  · exact ⟨mxd_isoC, mxd_trC1, mxd_trC2⟩
  · exact ⟨mxd_isoD, mxd_trD1, mxd_trD2⟩

/-! ## Choosing the transport by the moment -/

/-- `2 · 1`. -/
def mxdTwo : Mat GI := msmul 2 one

theorem mxd_isoTwo : mxdIso mxdTwo := by decide +kernel

open Classical in
/-- The first table entry whose moment is `±M`. -/
noncomputable def mxdFind : List (Mat GI × Mat GI) → Mat GI → Option (Mat GI × Mat GI)
  | [], _ => none
  | p :: r, M => if MEq 8 8 M p.1 ∨ MEq 8 8 M (msmul (-1) p.1) then some p else mxdFind r M

theorem mxdFind_spec : ∀ (L : List (Mat GI × Mat GI)) (M : Mat GI) (p : Mat GI × Mat GI),
    mxdFind L M = some p → p ∈ L ∧ (MEq 8 8 M p.1 ∨ MEq 8 8 M (msmul (-1) p.1))
  | [], _, _, h => by simp [mxdFind] at h
  | q :: r, M, p, h => by
    unfold mxdFind at h
    split at h
    · cases h; exact ⟨List.mem_cons_self .., by assumption⟩
    · obtain ⟨h1, h2⟩ := mxdFind_spec r M p h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem mxdFind_none : ∀ (L : List (Mat GI × Mat GI)) (M : Mat GI), mxdFind L M = none →
    ∀ p ∈ L, ¬ (MEq 8 8 M p.1 ∨ MEq 8 8 M (msmul (-1) p.1))
  | [], _, _, _, h => by simp at h
  | q :: r, M, h, p, hp => by
    unfold mxdFind at h
    split at h
    · cases h
    · rename_i hq
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hq
      · exact mxdFind_none r M h p hp

/-- The transport for label `l` of a block with `SO` moment `M` (`2 · 1` for `l = 0`, and when
no table entry matches). -/
noncomputable def mxdG (M : Mat GI) (l : Nat) : Mat GI :=
  if l = 0 then mxdTwo else
  match mxdFind mxdTab M with
  | some p => p.2
  | none => mxdTwo

theorem mxdG_iso (M : Mat GI) (l : Nat) : mxdIso (mxdG M l) := by
  unfold mxdG
  split
  · exact mxd_isoTwo
  · split
    · rename_i p hp
      exact (mxd_tab_ok p (mxdFind_spec _ _ _ hp).1).1
    · exact mxd_isoTwo

/-- The moments met: `0` or `±` a table moment (on `8 × 8`). -/
def MomCls (M : Mat GI) : Prop :=
  MEq 8 8 M (fun _ _ => 0) ∨ ∃ p ∈ mxdTab, MEq 8 8 M p.1 ∨ MEq 8 8 M (msmul (-1) p.1)

theorem mxd_tr_congr {M K : Mat GI} (h : MEq 8 8 M K) (R G : Mat GI) (c : GI) :
    tr 8 (mmul 8 R (mmul 8 (mmul 8 G M) (tp G))) = tr 8 (mmul 8 R (mmul 8 (mmul 8 G K) (tp G))) ∧
    tr 8 (mmul 8 R (msmul c M)) = tr 8 (mmul 8 R (msmul c K)) :=
  ⟨tr_congr (mmul_congr (MEq.refl _ _ _) (mmul_congr (mmul_congr (MEq.refl _ _ _) h)
    (MEq.refl _ _ _))),
   tr_congr (mmul_congr (MEq.refl _ _ _) (fun i hi j hj => by
    show c * M i j = c * K i j; rw [h i hi j hj]))⟩

theorem mxdTrOK_neg {K G : Mat GI} {l : Nat} (h : mxdTrOK K G l) : mxdTrOK (msmul (-1) K) G l := by
  intro A hA
  rw [mmul_smul_right, mmul_smul_left, mmul_smul_right, QModel.tr_msmul, msmul_msmul,
    show (4 : GI) * (-1) = (-1) * 4 by grind, ← msmul_msmul, mmul_smul_right, QModel.tr_msmul, h A hA]

theorem mxdTrOK_label {K G : Mat GI} {l : Nat} (h1 : mxdTrOK K G 1) (h2 : mxdTrOK K G 2)
    (hl : l ≠ 0) : mxdTrOK K G l := by
  by_cases hl1 : l = 1
  · subst hl1; exact h1
  · intro A hA; rw [ml_so8Gen_ge2 hl hl1]; exact h2 A hA

/-- **The transport identity** for every moment of the class. -/
theorem mxd_G_tr {M : Mat GI} (hM : MomCls M) (l : Nat) : mxdTrOK M (mxdG M l) l := by
  have two : ∀ (N : Mat GI) (m : Nat), mxdTrOK N mxdTwo 0 ∧
      (MEq 8 8 N (fun _ _ => 0) → mxdTrOK N mxdTwo m) := by
    intro N m
    have hG : ∀ R : Mat GI, tr 8 (mmul 8 R (mmul 8 (mmul 8 mxdTwo N) (tp mxdTwo))) =
        tr 8 (mmul 8 R (msmul 4 N)) := by
      intro R
      refine tr_congr (mmul_congr (MEq.refl _ _ _) ?_)
      intro i hi j hj
      unfold mxdTwo
      rw [show tp (msmul (2 : GI) one) = msmul 2 one from by funext a b; simp [tp, msmul, one]; grind,
        mmul_smul_left, mmul_smul_left, mmul_smul_right]
      simp only [msmul]
      rw [mmul_one 8 8 _ i hi j hj, one_mmul 8 8 _ i hi j hj]; grind
    refine ⟨fun A _ => hG _, fun h0 A _ => ?_⟩
    rw [hG, (mxd_tr_congr h0 _ mxdTwo 4).2, (mxd_tr_congr h0 _ mxdTwo 4).2]
    have : msmul (4 : GI) (fun _ _ => 0) = fun _ _ => 0 := by
      funext a b; show (4 : GI) * 0 = 0; grind
    rw [this, mx_tr_zero _ _ _ (fun _ _ _ _ => rfl), mx_tr_zero _ _ _ (fun _ _ _ _ => rfl)]
  unfold mxdG
  by_cases hl : l = 0
  · rw [if_pos hl]; subst hl; exact (two M 0).1
  rw [if_neg hl]
  split
  · rename_i p hp
    obtain ⟨hmem, hK⟩ := mxdFind_spec _ _ _ hp
    obtain ⟨-, t1, t2⟩ := mxd_tab_ok p hmem
    have ht := mxdTrOK_label t1 t2 hl
    rcases hK with hK | hK
    · intro A hA
      rw [(mxd_tr_congr hK _ p.2 4).1, (mxd_tr_congr hK _ p.2 4).2]; exact ht A hA
    · intro A hA
      rw [(mxd_tr_congr hK _ p.2 4).1, (mxd_tr_congr hK _ p.2 4).2]
      exact mxdTrOK_neg ht A hA
  · rename_i hn
    rcases hM with h0 | ⟨p, hp, hK⟩
    · exact (two M l).2 h0
    · exact absurd hK (mxdFind_none _ _ hn p hp)

/-! ## `G·B` transports `2B` -/

theorem mxd_soC_G (m : Nat) (G B : Mat GI) :
    soC m (mmul 8 G B) = mmul 8 (mmul 8 G (soC m B)) (tp G) := by
  unfold soC
  rw [tp_mmul, mmul_assoc 8 m G B Jm, mmul_assoc 8 m G, ← mmul_assoc m 8 _ (tp B) (tp G),
    ← mmul_assoc 8 8 G _ (tp G)]

/-- **`SO` side.** -/
theorem mxd_htr {m : Nat} {B : Mat GI} (hM : MomCls (soC m B)) (l : Nat) {A : Nat} (hA : A < 64) :
    tr 8 (mmul 8 (ml_so8Gen l A) (soC m (mmul 8 (mxdG (soC m B) l) B))) =
      tr 8 (mmul 8 (ml_so8Gen 0 A) (soC m (msmul 2 B))) := by
  rw [mxd_soC_G, soC_smul, show (2 : GI) * 2 = 4 by decide]
  exact mxd_G_tr hM l A hA

/-- **`USp` side**: for `B` supported on the rows `0 … 3`. -/
theorem mxd_hsp {G B : Mat GI} (hG : mxdIso G) (hB : ∀ i, 4 ≤ i → ∀ j, B i j = 0) (a b : Nat) :
    spC 8 (mmul 8 G B) a b = spC 8 (msmul 2 B) a b := by
  have e1 : spC 8 (mmul 8 G B) = mmul 8 (tp B) (mmul 8 (mmul 8 (tp G) G) B) := by
    unfold spC; rw [tp_mmul, mmul_assoc 8 8 (tp B) (tp G) (mmul 8 G B), ← mmul_assoc 8 8 (tp G) G B]
  rw [e1]
  have h2 : ∀ k < 4, mmul 8 (mmul 8 (tp G) G) B k b = 4 * B k b := by
    intro k hk
    show fsum 8 (fun i => mmul 8 (tp G) G k i * B i b) = _
    rw [fsum_extend (m := 4) (f := fun i => mmul 8 (tp G) G k i * B i b) (by omega)
      (fun i hi _ => by show mmul 8 (tp G) G k i * B i b = 0; rw [hB i hi]; grind)]
    rw [fsum_single hk (fun i hi hik => by
      show mmul 8 (tp G) G k i * B i b = 0; rw [hG k hk i hi, if_neg (Ne.symm hik)]; grind)]
    show mmul 8 (tp G) G k k * B k b = 4 * B k b
    rw [hG k hk k hk, if_pos rfl]
  show fsum 8 (fun k => tp B a k * mmul 8 (mmul 8 (tp G) G) B k b) =
    fsum 8 (fun k => tp (msmul 2 B) a k * msmul 2 B k b)
  rw [fsum_extend (m := 4) (f := fun k => tp B a k * mmul 8 (mmul 8 (tp G) G) B k b) (by omega)
      (fun k hk _ => by simp only [tp]; rw [hB k hk]; grind),
    fsum_extend (m := 4) (f := fun k => tp (msmul 2 B) a k * msmul 2 B k b) (by omega)
      (fun k hk _ => by simp only [tp, msmul]; rw [hB k hk]; grind)]
  refine fsum_congr _ fun k hk => ?_
  simp only [tp, msmul]; rw [h2 k hk]; grind

end N2.HU
