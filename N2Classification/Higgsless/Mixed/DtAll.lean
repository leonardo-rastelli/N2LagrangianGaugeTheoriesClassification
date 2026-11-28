import N2Classification.Higgsless.Mixed.SplitU
import N2Classification.Higgsless.Mixed.DtMix

/-!
# Every `D̃_{M+4}` member, any `8`s, any mixed `SO(7)` (`mxu_`)

`mxu_dtilde_witness`: every flavor-free realisation of a `D̃_{M+4}` skeleton (`M ≥ 1`, every
rank, every length) has a Higgs witness.  No `D4Uniform`, no `ade_NoMixB3`.

The `SO(8)` and `SO(7)` vertices are split edge by edge (`TreeCtx.mxu_split`); the reference is
the `2δ` witness `mxd_dtW` (scaled by `2`), padded to the vector ranks (`8` at an `SO(8)`, `7` at an
`SO(7)`, the role dimension elsewhere).  The transports are `G · W e` with `G = mxdG (soC (W e)) l`:
`l` is the triality label at an `SO(8)`, `l = 1` for an `8_s` edge of an `SO(7)` (the same
matrices are `Spin(7)` transports `7 → 8_s`, `mxd_tr7*`) and `l = 0` (`G = 2`) for a `7` edge.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxHeartbeats 1000000

/-! ## `Spin(7)` transports chosen by the moment -/

theorem mxd_tab_ok7 : ∀ p ∈ mxdTab, mxdTrOK7 p.1 p.2 := by
  intro p hp
  simp only [mxdTab, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact mxd_tr7Y
  · exact mxd_tr7A
  · exact mxd_tr7B
  · exact mxd_tr7C
  · exact mxd_tr7D

theorem mxd_tr7_congr {M K : Mat GI} (h : MEq 8 8 M K) (R V G : Mat GI) :
    tr 8 (mmul 8 R (mmul 8 (mmul 8 G M) (tp G))) = tr 8 (mmul 8 R (mmul 8 (mmul 8 G K) (tp G))) ∧
    tr 7 (mmul 7 V (msmul 4 M)) = tr 7 (mmul 7 V (msmul 4 K)) :=
  ⟨tr_congr (mmul_congr (MEq.refl _ _ _) (mmul_congr (mmul_congr (MEq.refl _ _ _) h)
    (MEq.refl _ _ _))),
   tr_congr (mmul_congr (MEq.refl _ _ _) (fun i hi j hj => by
    show 4 * M i j = 4 * K i j; rw [h i (by omega) j (by omega)]))⟩

theorem mxdTrOK7_neg {K G : Mat GI} (h : mxdTrOK7 K G) : mxdTrOK7 (msmul (-1) K) G := by
  intro A hA
  rw [mmul_smul_right, mmul_smul_left, mmul_smul_right, QModel.tr_msmul, msmul_msmul,
    show (4 : GI) * (-1) = (-1) * 4 by grind, ← msmul_msmul, mmul_smul_right, QModel.tr_msmul, h A hA]

/-- **`Spin(7)` transport identity** for every moment of the class. -/
theorem mxd_G_tr7 {M : Mat GI} (hM : MomCls M) : mxdTrOK7 M (mxdG M 1) := by
  unfold mxdG
  rw [if_neg (by decide)]
  split
  · rename_i p hp
    obtain ⟨hmem, hK⟩ := mxdFind_spec _ _ _ hp
    have ht := mxd_tab_ok7 p hmem
    rcases hK with hK | hK
    · intro A hA
      rw [(mxd_tr7_congr hK (spin7M.gen A) ((vecM 7).gen A) p.2).1,
        (mxd_tr7_congr hK (spin7M.gen A) ((vecM 7).gen A) p.2).2]; exact ht A hA
    · intro A hA
      rw [(mxd_tr7_congr hK (spin7M.gen A) ((vecM 7).gen A) p.2).1,
        (mxd_tr7_congr hK (spin7M.gen A) ((vecM 7).gen A) p.2).2]
      exact mxdTrOK7_neg ht A hA
  · rename_i hn
    rcases hM with h0 | ⟨p, hp, hK⟩
    · intro A _
      rw [(mxd_tr7_congr h0 (spin7M.gen A) ((vecM 7).gen A) mxdTwo).1,
        (mxd_tr7_congr h0 (spin7M.gen A) ((vecM 7).gen A) mxdTwo).2]
      have z1 : mmul 8 (mmul 8 mxdTwo (fun _ _ => (0 : GI))) (tp mxdTwo) = fun _ _ => 0 := by
        funext i j; unfold mmul; exact fsum_eq_zero _ fun k _ => by
          rw [fsum_eq_zero _ fun l _ => by grind]; grind
      have z2 : msmul (4 : GI) (fun _ _ => 0) = fun _ _ => 0 := by
        funext a b; show (4 : GI) * 0 = 0; grind
      rw [z1, z2, mx_tr_zero _ _ _ (fun _ _ _ _ => rfl), mx_tr_zero _ _ _ (fun _ _ _ _ => rfl)]
    · exact absurd hK (mxdFind_none _ _ hn p hp)

/-! ## `G = 2` and rows -/

theorem mxd_two_MEq (m : Nat) (B : Mat GI) :
    MEq 8 8 (soC m (mmul 8 mxdTwo B)) (soC m (msmul 2 B)) := by
  rw [mxd_soC_G, soC_smul]
  intro i hi j hj
  unfold mxdTwo
  rw [show tp (msmul (2 : GI) one) = msmul 2 one from by funext a b; simp [tp, msmul, one]; grind,
    mmul_smul_left, mmul_smul_left, mmul_smul_right]
  simp only [msmul]
  rw [mmul_one 8 8 _ i hi j hj, one_mmul 8 8 _ i hi j hj]; grind

theorem mxd_two_rows {B : Mat GI} (hB : ∀ i, 4 ≤ i → ∀ j, B i j = 0) :
    ∀ i, 4 ≤ i → ∀ j, mmul 8 mxdTwo B i j = 0 := by
  intro i hi j
  unfold mmul mxdTwo msmul one
  exact fsum_eq_zero _ fun k hk => by
    by_cases h : i = k
    · subst h; rw [hB i hi]; grind
    · rw [if_neg h]; grind

theorem mxd_spC_rows {X : Mat GI} (hX : ∀ i, 4 ≤ i → ∀ j, X i j = 0) {d : Nat} (hd : 4 ≤ d)
    (a b : Nat) : spC d X a b = spC 4 X a b := by
  unfold spC mmul tp
  exact fsum_extend hd (fun k hk _ => by rw [hX k hk]; grind)

/-! ## Roles at the vertices -/

theorem mxu_roleB3 {r : Rep} {ρ : Role} (h : roleOf (.fac (.B 3)) r = some ρ) :
    ρ = .soV 7 ∨ ρ = .so7S := by
  rcases ade_roleOf_inv h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨n, h1, -⟩ | ⟨h1, -⟩ | ⟨n, h1, -⟩ |
    ⟨-, -, rfl⟩ | ⟨n, h1, -, rfl⟩ | ⟨n, h1, -⟩ | ⟨h1, -⟩
  all_goals (try cases h1)
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem mxu_roleD4 {r : Rep} {ρ : Role} (h : roleOf (.fac (.D 4)) r = some ρ) : ρ = .soV 8 := by
  rcases ade_roleOf_inv h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨n, h1, -⟩ | ⟨h1, -⟩ | ⟨n, h1, -⟩ |
    ⟨h1, -, -⟩ | ⟨n, h1, -, -⟩ | ⟨n, h1, -, rfl⟩ | ⟨h1, -⟩
  all_goals (try cases h1)
  rfl

theorem mxu_soV8_kind {k : Kind} {r : Rep} (h : roleOf k r = some (.soV 8)) : k = .fac (.D 4) := by
  rcases ade_roleOf_inv h with ⟨-, -, h1⟩ | ⟨-, -, h1⟩ | ⟨n, -, -, h1⟩ | ⟨-, -, h1⟩ | ⟨n, -, -, h1⟩ |
    ⟨-, -, h1⟩ | ⟨n, -, -, h1⟩ | ⟨n, rfl, -, h1⟩ | ⟨-, -, h1⟩
  all_goals (try cases h1)
  all_goals (try (simp at h1; omega))
  simp only [Role.soV.injEq] at h1
  rw [show n = 4 by omega]

theorem mxu_soV7_w {w : List Nat} (h : Role.soV 7 ∈ roles (.B 3) w) : w = [1, 0, 0] := by
  simp only [roles] at h
  by_cases h1 : w = ω 3 0
  · rw [h1]; rfl
  · simp [h1] at h

theorem mxu_cov_SD {ρ : Role} (h : (ade_SD ρ).isSome) (hso : roleSO ρ = true) :
    cov_roleSD ρ = some (true, roleDim ρ) := by
  have : ade_SD ρ = cov_roleSD ρ := by
    unfold ade_SD; split
    · simp [roleSO, ade_SD] at hso
    · rfl
  rw [← this, ade_SD_eq h, hso]

theorem mxu_soC_rows {X : Mat GI} (hX : ∀ i, 4 ≤ i → ∀ j, X i j = 0) (m : Nat) {i j : Nat}
    (h : 4 ≤ i ∨ 4 ≤ j) : soC m X i j = 0 := by
  unfold soC mmul tp
  rcases h with h | h
  · exact fsum_eq_zero _ fun l _ => by
      rw [fsum_eq_zero _ fun k _ => by rw [hX i h]; grind]; grind
  · exact fsum_eq_zero _ fun l _ => by rw [hX j h]; grind

/-- Identity embedding between two rank assignments of the same pattern. -/
def mxu_idEmb (P : Quiver.Pattern) (t : Nat → Bool) {d d' : Nat → Nat} (h : ∀ a, d a ≤ d' a) :
    Emb (patQ P t d) (patQ P t d') where
  φ := id
  ψ := id
  ψ_lt e he := by rw [patQ_ne] at he ⊢; exact he
  ψ_inj _ _ _ _ h := h
  h_so _ _ := rfl
  h_sp _ _ := rfl
  φ_inj_so _ _ _ _ h := h
  φ_inj_sp _ _ _ _ h := h
  dim_le := h

section
open Quiver

/-- Roles at a non-`SO(7)` vertex do not depend on the edge. -/
theorem mxu_single {s : Skeleton} {M : Nat} (C : TreeCtx s (dtilde M)) {fs : List Factor}
    {c : List SHyper} (D : RealData s fs c) (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hb : budgetOK s = true) (hM : 1 ≤ M) {e a b e' b' : Nat} (he : e < (dtilde M).edges.length)
    (h : C.Ends e a b) (he' : e' < (dtilde M).edges.length) (h' : C.Ends e' a b')
    (hB : C.K a ≠ .fac (.B 3)) :
    roleOf (C.K a) (C.Rp e a) = roleOf (C.K a) (C.Rp e' a) := by
  obtain ⟨ρ, r, s1, -⟩ := dt_role C D hfs hff hb hM he h
  obtain ⟨ρ', r', s1', -⟩ := dt_role C D hfs hff hb hM he' h'
  by_cases hA : C.K a = .fac (.A 1)
  · have f1 : C.Rp e a = .F := by
      have := r; rw [hA] at this
      rcases ade_A1_roles this with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · exact absurd h1 (dt_no_adj C D hfs hff hb hM he h hA)
    have f2 : C.Rp e' a = .F := by
      have := r'; rw [hA] at this
      rcases ade_A1_roles this with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · exact absurd h1 (dt_no_adj C D hfs hff hb hM he' h' hA)
    rw [f1, f2]
  by_cases hC : C.K a = .fac (.C 2)
  · rw [dt_C2_single C D hfs hff hb hM he h he' h' hC]
  · rw [r, r', ade_role_det r s1 hA hC hB, ade_role_det r' s1' hA hC hB]

end

end N2.HU
