import N2Classification.Higgsless.Arms.DCap

/-!
# Targets with the regular cap of (v) (`armD_`)

* `CapTgt T j tlN tlE`: the skeleton `T`, numbered in pattern order, consists of the cap
  `USp(2j + 22)[SO(j + 13)², SO(2j + 22) – USp(2j + 18) – ⋯]` down to arm position `j`, the
  junction edge, and a tail with nodes `tlN` (kinds, residuals) and edges `tlE` shifted by `j`;
* `capChk w tlN tlE` (decidable): the tail agrees with the walk `w`;
* **`armD_cap_skmap`**: a member with `DCap j` whose tail is the walk `w` (`DTailData`) is
  isomorphic (`SkMap`) to such a `T`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- **A target with the cap `j` and an explicit tail.** -/
structure CapTgt (T : Skeleton) (j : Nat) (tlN : List Node) (tlE : List Edge) : Prop where
  nlen : T.nodes.length = j + 3 + tlN.length
  elen : T.edges.length = j + 3 + tlE.length
  k0 : kindAt T 0 = .fac (.C (j + 11)) ∧ (T.nodes.getD 0 dfltNode).residual = 0
  kl : ∀ l, l = 1 ∨ l = 2 → kindAt T l = faSoK (j + 13) ∧ (T.nodes.getD l dfltNode).residual = 0
  kc : ∀ i, 1 ≤ i → i ≤ j → kindAt T (i + 2) =
      (if i % 2 = 0 then .fac (.C (j + 11 - i)) else faSoK (2 * j + 24 - 2 * i)) ∧
    (T.nodes.getD (i + 2) dfltNode).residual = 0
  el : ∀ l, l = 1 ∨ l = 2 → T.edges.getD (l - 1) dE = ⟨l, 0, .V, .F, true⟩
  ec : ∀ i, i ≤ j → T.edges.getD (i + 2) dE =
    (if i % 2 = 0 then ⟨i + 3, dV i, .V, .F, true⟩ else ⟨dV i, i + 3, .V, .F, true⟩)
  tn : ∀ q, q < tlN.length → kindAt T (j + 3 + q) = (tlN.getD q dfltNode).k ∧
    (T.nodes.getD (j + 3 + q) dfltNode).residual = (tlN.getD q dfltNode).residual
  te : ∀ q, q < tlE.length → T.edges.getD (j + 3 + q) dE = faShE j (tlE.getD q dE)

/-- **The tail of a target agrees with a walk.** -/
def capChk (w : List ArmL × ArmSt) (tlN : List Node) (tlE : List Edge) : Bool :=
  tlN.length == w.1.length + 1 && tlE.length == w.1.length &&
  (List.range w.1.length).all (fun q =>
    (tlN.getD q dfltNode).k == (w.1.getD q armLd).1.K &&
    (tlN.getD q dfltNode).residual == (w.1.getD q armLd).1.R -
      ell (w.1.getD q armLd).1.K (w.1.getD q armLd).2.1 *
        dim (w.1.getD q armLd).2.2.1 (w.1.getD q armLd).2.2.2 &&
    ((tlE.getD q dE == ⟨q + 3, q + 4, (w.1.getD q armLd).2.1, (w.1.getD q armLd).2.2.2, true⟩ &&
        (w.1.getD q armLd).1.K != .so4) ||
     (tlE.getD q dE == ⟨q + 4, q + 3, (w.1.getD q armLd).2.2.2, (w.1.getD q armLd).2.1, true⟩ &&
        (w.1.getD q armLd).2.2.1 != .so4))) &&
  (tlN.getD w.1.length dfltNode).k == w.2.K && (tlN.getD w.1.length dfltNode).residual == w.2.R

namespace TreeCtx
variable {s : Skeleton} {r : Nat} (C : TreeCtx s (tri 1 1 r))
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
include D hfs hff

/-- **A member with the cap `j` and the tail `w` is the target.** -/
theorem armD_cap_skmap (hr : 1 ≤ r)
    (hsurj : ∀ j < s.edges.length, ∃ e < (tri 1 1 r).edges.length, C.ks e = j)
    {j : Nat} (hcap : C.DCap j) {w : List ArmL × ArmSt} (hw : C.DTailData j w)
    {T : Skeleton} {tlN : List Node} {tlE : List Edge} (hT : CapTgt T j tlN tlE)
    (hchk : capChk w tlN tlE = true) : ∃ σ τ fl, N2.Catalogue.SkMap s T σ τ fl := by
  obtain ⟨hkc, hkl, hjn⟩ := C.armD_cap_start hcap
  obtain ⟨hjr, hK0, hr0, hleaf, hchain, htl, -⟩ := hcap
  obtain ⟨hwl, hwq, hwK, hwR⟩ := hw
  unfold capChk at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at hchk
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hchk
  -- the junction
  have hjK : C.K (j + 3) ≠ .so4 ∧ C.Rp (j + 2) (j + 3) = (if j % 2 = 0 then .V else .F) := by
    rw [dV_pos (by omega)] at hjn
    rcases hjn with ⟨h0, hk, hrp⟩ | ⟨h1, hk, hrp⟩
    · rw [hk, hrp, if_pos h0]; exact ⟨by simp, rfl⟩
    · rw [hk, hrp, if_neg (by omega)]; exact ⟨by simp, rfl⟩
  have hcapK : ∀ i, i ≤ j → C.K (dV i) ≠ .so4 := fun i hi h4 => by
    have := (hchain i hi).1
    rw [h4] at this; simp [aff_lab] at this; omega
  have hKall : ∀ a < r + 3, kindAt T a = C.K a := by
    intro a ha
    by_cases h0 : a = 0
    · subst h0; rw [hT.k0.1, hK0]
    by_cases h12 : a = 1 ∨ a = 2
    · rw [(hT.kl a h12).1, hkl a h12]
    by_cases hc : a ≤ j + 2
    · have := (hT.kc (a - 2) (by omega) (by omega)).1
      rw [show a - 2 + 2 = a by omega] at this
      have h2 := hkc (a - 2) (by omega)
      rw [dV_pos (by omega), show a - 2 + 2 = a by omega] at h2
      rw [this, h2]
    · have h1 := (hT.tn (a - (j + 3)) (by omega)).1
      rw [show j + 3 + (a - (j + 3)) = a by omega] at h1
      rw [h1]
      by_cases hq : a - (j + 3) < w.1.length
      · have := (hwq _ hq).1
        rw [show j + 3 + (a - (j + 3)) = a by omega] at this
        rw [this]; exact (c3 _ hq).1.1
      · rw [show a - (j + 3) = w.1.length by omega, c4, show a = r + 2 by omega, hwK]
  refine C.armD_skmap_to D hfs hff hr hsurj T (by rw [hT.nlen, c1]; omega) hKall ?_
    (by rw [hT.elen, c2]; omega) ?_ ?_
  · -- residuals
    intro a ha
    by_cases h0 : a = 0
    · subst h0; rw [hT.k0.2, hr0]
    by_cases h12 : a = 1 ∨ a = 2
    · rw [(hT.kl a h12).2, (hleaf a h12).1]
    by_cases hc : a ≤ j + 2
    · have := (hT.kc (a - 2) (by omega) (by omega)).2
      rw [show a - 2 + 2 = a by omega] at this
      have h2 := ((hchain (a - 2) (by omega)).2.2.2.2 (by omega)).1
      rw [dV_pos (by omega), show a - 2 + 2 = a by omega] at h2
      rw [this, h2]
    · have h1 := (hT.tn (a - (j + 3)) (by omega)).2
      rw [show j + 3 + (a - (j + 3)) = a by omega] at h1
      rw [h1]
      by_cases hq : a - (j + 3) < w.1.length
      · have := (hwq _ hq).2.1
        rw [show j + 3 + (a - (j + 3)) = a by omega] at this
        rw [this]; exact (c3 _ hq).1.2
      · rw [show a - (j + 3) = w.1.length by omega, c5, show a = r + 2 by omega, hwR]
  · -- edges
    intro e he
    by_cases h01 : e = 0 ∨ e = 1
    · right
      have h := hT.el (e + 1) (by omega)
      have hl := hleaf (e + 1) (by omega)
      rw [show e + 1 - 1 = e by omega] at h hl
      have hd : dLo e = 0 := by unfold dLo; rw [if_pos (by omega)]
      rw [h, hd, hl.2.1, hl.2.2.1]
    by_cases hc : e ≤ j + 2
    · have h := hT.ec (e - 2) (by omega)
      have hd := dLo_dV (e - 2)
      rw [show e - 2 + 2 = e by omega] at h hd
      have hr1 := (hchain (e - 2) (by omega)).2.2.2.1
      rw [show e - 2 + 2 = e by omega] at hr1
      have hr2 : C.Rp e (e + 1) = (if (e - 2) % 2 = 0 then .V else .F) := by
        by_cases hej : e - 2 < j
        · have := ((hchain (e - 2 + 1) (by omega)).2.2.2.2 (by omega)).2
          rw [dV_pos (by omega), show e - 2 + 1 + 1 = e by omega,
            show e - 2 + 1 + 2 = e + 1 by omega] at this
          rw [this]
          by_cases h2 : (e - 2) % 2 = 0
          · rw [if_pos h2, if_neg (by omega)]
          · rw [if_neg h2, if_pos (by omega)]
        · have := hjK.2
          rw [show j + 2 = e by omega, show j + 3 = e + 1 by omega] at this
          rw [this, show j = e - 2 by omega]
      rw [h, hd, hr1, hr2]
      by_cases h2 : (e - 2) % 2 = 0
      · right; rw [if_pos h2, if_pos h2, if_pos h2, show e - 2 + 3 = e + 1 by omega]
      · left; rw [if_neg h2, if_neg h2, if_neg h2, show e - 2 + 3 = e + 1 by omega]
    · have hq : e - (j + 3) < w.1.length := by omega
      have h := hT.te (e - (j + 3)) (by omega)
      rw [show j + 3 + (e - (j + 3)) = e by omega] at h
      have hd : dLo e = e := by unfold dLo; rw [if_neg (by omega)]
      obtain ⟨-, -, d3, -, d5⟩ := hwq _ hq
      rw [show j + 3 + (e - (j + 3)) = e by omega] at d3 d5
      rw [show j + 4 + (e - (j + 3)) = e + 1 by omega] at d5
      rw [h, hd, d3, d5]
      rcases (c3 _ hq).2 with ⟨f1, -⟩ | ⟨f1, -⟩
      · left; rw [f1]; simp only [faShE]; congr 1 <;> omega
      · right; rw [f1]; simp only [faShE]; congr 1 <;> omega
  · -- no edge starts at an `so4`
    intro e he
    by_cases h01 : e = 0 ∨ e = 1
    · have h := hT.el (e + 1) (by omega)
      rw [show e + 1 - 1 = e by omega] at h
      rw [h]
      show kindAt T (e + 1) ≠ .so4
      rw [hKall _ (by omega), hkl (e + 1) (by omega)]
      exact faSoK_ne_so4 (by omega)
    by_cases hc : e ≤ j + 2
    · have h := hT.ec (e - 2) (by omega)
      rw [show e - 2 + 2 = e by omega] at h
      rw [h]
      by_cases h2 : (e - 2) % 2 = 0
      · rw [if_pos h2]
        show kindAt T (e - 2 + 3) ≠ .so4
        rw [hKall _ (by omega)]
        by_cases hej : e - 2 < j
        · have := hcapK (e - 2 + 1) (by omega)
          rwa [dV_pos (by omega)] at this
        · rw [show e - 2 + 3 = j + 3 by omega]; exact hjK.1
      · rw [if_neg h2]
        show kindAt T (dV (e - 2)) ≠ .so4
        rw [hKall _ (by unfold dV; split <;> omega)]
        exact hcapK _ (by omega)
    · have hq : e - (j + 3) < w.1.length := by omega
      have h := hT.te (e - (j + 3)) (by omega)
      rw [show j + 3 + (e - (j + 3)) = e by omega] at h
      obtain ⟨d1, -, -, d4, -⟩ := hwq _ hq
      rw [show j + 3 + (e - (j + 3)) = e by omega] at d1
      rw [show j + 4 + (e - (j + 3)) = e + 1 by omega] at d4
      rw [h]
      rcases (c3 _ hq).2 with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rw [f1]
        show kindAt T (e - (j + 3) + 3 + j) ≠ .so4
        rw [show e - (j + 3) + 3 + j = e by omega, hKall _ (by omega), d1]; exact f2
      · rw [f1]
        show kindAt T (e - (j + 3) + 4 + j) ≠ .so4
        rw [show e - (j + 3) + 4 + j = e + 1 by omega, hKall _ (by omega), d4]; exact f2

end TreeCtx

end N2.HU
