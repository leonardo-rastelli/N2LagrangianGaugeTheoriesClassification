import Targets.HiggslessClassify
import N2Classification.Higgsless.Arms.DCapTgt
import N2Classification.Higgsless.Arms.DSmall
import N2Classification.Higgsless.Arms.DPlatMain

/-!
# The `D_k` shapes (`armD_`)

**`armD_classify`**: `cl_classifyShape` for `D_k = tri 1 1 (k − 3)`, `k ≥ 4`, from the single
hypothesis `armD_hSmall`: the members all of whose clean labels are `≤ 21`.
**`armD_hSmall_of`**: `armD_hSmall` from the plateau hypothesis `armD_hPlat` (the run from the
centre enters the `USp(6) – SO(8)` plateau), by `armD_small` (`Arms/DSmall.lean`): 50 centre
configurations, 145 reachable states, 138 finite walks, each with `n_h > n_v` or isomorphic to a
target of `armD_tgt` (kernel checks `armD_closed_ok`, `armD_start_ok`, `armD_dfs_ok`).

Proof for a member with a label `≥ 22` (`N2Classification/Higgsless/Arms/`):
1. `armD_large` (`DLarge.lean`): a Higgs witness (a placed `D̃`: two interior `½□` on the arm, a
   `½□` at a large `USp` centre, or a `½□` on the arm together with the two leaves of the
   centre), or the member starts with the regular cap of (v), `DCap j`:
   `USp(2j + 22)[SO(j + 13)², SO(2j + 22) – USp(2j + 18) – ⋯]` down to label `22`, and all later
   labels are `≤ 21`.
2. `armD_cap_run` (`DCap.lean`): below the cap the arm is a run of the path automaton from
   `SO(22)` (`j` even) or `USp(20)` (`j` odd) with the `D̃` flag set; a detected `D̃` is placed
   (`ArmSeg.run_dt`), otherwise the run is an accepting walk of length `< 12`.
3. Kernel checks `capAll0`, `capAll1` (`DCapData.lean`): the accepting walks are the tails of
   `fa_skW` (`j` even), and of `fa_skV1`, `fa_skV2`, `fa_skV4` (both), `skDn`, `skDnDual` (`j` odd).
4. `armD_cap_skmap`, `capTgt_*` (`DCapSk.lean`, `DCapTgt.lean`): the member is isomorphic to that
   skeleton, so it is in a family, on the paper's list (`skDn`), or a dual frame (excluded).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- **Small-label hypothesis**: a `D`-shaped member with all clean labels `≤ 21` is covered. -/
def armD_hSmall : Prop :=
  ∀ (fs : List Factor) (c : List SHyper) (s : Skeleton) (r : Nat) (C : TreeCtx s (tri 1 1 r)),
    (∀ f ∈ fs, f.Adm) → FlavorFree fs c → NoMoreHypers fs c →
    budgetOK s = true → ffB s = true → Realizes s fs c →
    (∀ j < s.edges.length, ∃ e < (tri 1 1 r).edges.length, C.ks e = j) → 1 ≤ r →
    (∀ a < r + 3, aff_lab (C.K a) ≤ 21) →
    ¬ fin_Reg s → ¬ IsDualFrameV fs c → ¬ fir_DtPlaced fs c → ¬ fa_EtPlaced fs c →
    cl_Out fs c

/-- **The `D_k` shapes**, from the members with all labels `≤ 21`. -/
theorem armD_classify (hS : armD_hSmall) :
    cl_classifyShape (fun P => ∃ k, 4 ≤ k ∧ P = tri 1 1 (k - 3)) := by
  intro fs c s P hfs hconn hpos hv hc hff hn hb hf hQ hSh hR hreg hdual hdt het
  obtain ⟨k, hk, rfl⟩ := hQ
  obtain ⟨D, hD⟩ := tk_realData hR
  obtain ⟨C, hsurj, -⟩ := fa_nodeEqs hb hf (Or.inr (Or.inl ⟨k, hk, rfl⟩)) hSh hR
  have hr : 1 ≤ k - 3 := by omega
  rcases C.armD_large D hfs hff hb hR hsurj hr hD with hlab | hw | ⟨j, hcap⟩
  · exact hS fs c s (k - 3) C hfs hff hn hb hf hR hsurj hr hlab hreg hdual hdt het
  · exact Or.inr (Or.inr hw)
  rcases C.armD_cap_run D hfs hff hb hR hsurj hr hf hD hcap with hw | ⟨st0, w, hst, hwm, hdata⟩
  · exact Or.inr (Or.inr hw)
  rcases hst with ⟨hj0, rfl⟩ | ⟨hj1, rfl⟩
  · have hchk := List.all_eq_true.mp capAll0 w hwm
    obtain ⟨q, rfl⟩ : ∃ q, j = 2 * q := ⟨j / 2, by omega⟩
    obtain ⟨σ, τ, fl, hmap⟩ :=
      C.armD_cap_skmap D hfs hff hr hsurj hcap hdata (capTgt_W q) hchk
    have hRe := N2.Catalogue.realizes_map hmap hR
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q + 5, by omega, hRe⟩)))))
  · have hchk := List.all_eq_true.mp capAll1 w hwm
    obtain ⟨t, ht, hct⟩ := List.any_eq_true.mp hchk
    obtain ⟨q, rfl⟩ : ∃ q, j = 2 * q + 1 := ⟨j / 2, by omega⟩
    simp only [capTl1, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨σ, τ, fl, hmap⟩ :=
        C.armD_cap_skmap D hfs hff hr hsurj hcap hdata (capTgt_V1 q) hct
      exact Or.inl (Or.inl ⟨q + 6, by omega, N2.Catalogue.realizes_map hmap hR⟩)
    · obtain ⟨σ, τ, fl, hmap⟩ :=
        C.armD_cap_skmap D hfs hff hr hsurj hcap hdata (capTgt_V2 q) hct
      exact Or.inl (Or.inr (Or.inl ⟨q + 6, by omega, N2.Catalogue.realizes_map hmap hR⟩))
    · obtain ⟨σ, τ, fl, hmap⟩ :=
        C.armD_cap_skmap D hfs hff hr hsurj hcap hdata (capTgt_V4 q true) hct
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨q + 6, true, by omega, N2.Catalogue.realizes_map hmap hR⟩))))
    · obtain ⟨σ, τ, fl, hmap⟩ :=
        C.armD_cap_skmap D hfs hff hr hsurj hcap hdata (capTgt_V4 q false) hct
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨q + 6, false, by omega, N2.Catalogue.realizes_map hmap hR⟩))))
    · obtain ⟨σ, τ, fl, hmap⟩ :=
        C.armD_cap_skmap D hfs hff hr hsurj hcap hdata (capTgt_Dn q) hct
      exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Or.inr (Or.inr ⟨q + 6, by omega, N2.Catalogue.realizes_map hmap hR⟩))))))))
    · obtain ⟨σ, τ, fl, hmap⟩ :=
        C.armD_cap_skmap D hfs hff hr hsurj hcap hdata (capTgt_Dual q) hct
      exact absurd (Or.inr ⟨q + 6, by omega, N2.Catalogue.realizes_map hmap hR⟩) hdual

/-- A realised target of the finite walks is covered. -/
theorem armD_tgt_out {t : Skeleton} (ht : t ∈ armD_tgt) {fs : List Factor} {c : List SHyper}
    (hdual : ¬ IsDualFrameV fs c) (hRt : Realizes t fs c) : cl_Out fs c := by
  unfold armD_tgt at ht
  rcases List.mem_append.mp ht with h | h
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, h, hRt⟩))))))
  simp only [armD_fam, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl ⟨3, by decide, hRt⟩)
  · exact Or.inl (Or.inl ⟨4, by decide, hRt⟩)
  · exact Or.inl (Or.inl ⟨5, by decide, hRt⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨3, by decide, hRt⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨4, by decide, hRt⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨5, by decide, hRt⟩))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨3, true, by decide, hRt⟩))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨4, true, by decide, hRt⟩))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨5, true, by decide, hRt⟩))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨3, false, by decide, hRt⟩))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨4, false, by decide, hRt⟩))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨5, false, by decide, hRt⟩))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, by decide, hRt⟩)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨3, by decide, hRt⟩)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨4, by decide, hRt⟩)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨1, by decide, hRt⟩))))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨2, by decide, hRt⟩))))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨3, by decide, hRt⟩))))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨4, by decide, hRt⟩))))))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨5, by decide, hRt⟩))))))))
  · exact absurd (Or.inr ⟨2, by decide, hRt⟩) hdual
  · exact absurd (Or.inr ⟨3, by decide, hRt⟩) hdual
  · exact absurd (Or.inr ⟨4, by decide, hRt⟩) hdual
  · exact absurd (Or.inr ⟨5, by decide, hRt⟩) hdual
  · exact absurd (Or.inl ⟨1, by decide, by decide, hRt⟩) hdual

/-- **Plateau hypothesis**: a `D`-shaped member with labels `≤ 21` and no detected `D̃` whose run
from the centre enters the `USp(6) – SO(8)` plateau through a listed prefix (an `SO(7)` centre with
two `SU(2)` leaves, entering through the spinor or the vector) is covered (expected: the
`c = 6` chains `fa_skC L a b` with a branching end gadget `a ∈ {0, 1, 2, 9, 10, 11}`). -/
def armD_hPlat : Prop :=
  ∀ (fs : List Factor) (c : List SHyper) (s : Skeleton) (r : Nat) (C : TreeCtx s (tri 1 1 r))
    (hb : budgetOK s = true)
    (hsurj : ∀ j < s.edges.length, ∃ e < (tri 1 1 r).edges.length, C.ks e = j) (hr : 1 ≤ r),
    (∀ f ∈ fs, f.Adm) → FlavorFree fs c → ffB s = true → Realizes s fs c →
    (∀ a < r + 3, aff_lab (C.K a) ≤ 21) →
    (∀ t, t < r → (C.armD_seg hb hsurj hr).nxt 0 (forkSt C.fork) t ≠ none) →
    (∃ t, t ≤ r ∧ armIsPlat ((C.armD_seg hb hsurj hr).run 0 (forkSt C.fork) t) = true ∧
      armD_pref.contains ((C.armD_seg hb hsurj hr).pre 0 (forkSt C.fork) t) = true) →
    cl_Out fs c

/-- **The members with all labels `≤ 21`**, from the plateau hypothesis. -/
theorem armD_hSmall_of (hP : armD_hPlat) : armD_hSmall := by
  intro fs c s r C hfs hff hn hb hf hR hsurj hr hlab hreg hdual hdt het
  obtain ⟨D, hD⟩ := tk_realData hR
  rcases C.armD_small D hfs hff hb hR hsurj hr hf hD hlab with hw | ⟨hno, hpl⟩ |
    ⟨T, hT, hgt⟩ | ⟨t, ht, hRt⟩
  · exact Or.inr (Or.inr hw)
  · exact hP fs c s r C hb hsurj hr hfs hff hf hR hlab hno hpl
  · exact absurd hn (cl_not_nmh_of hgt hfs hff hT)
  · exact armD_tgt_out ht hdual hRt

/-- **The `D_k` shapes**, from the plateau hypothesis. -/
theorem armD_classify' (hP : armD_hPlat) :
    cl_classifyShape (fun P => ∃ k, 4 ≤ k ∧ P = tri 1 1 (k - 3)) :=
  armD_classify (armD_hSmall_of hP)

/-- **The plateau hypothesis holds** (`armD_plat`, `Arms/DPlatMain.lean`): the member is the
`c = 6` chain `fa_skC L a b`, `a` the gadget of the fork `SO(7)[SU(2), SU(2)]`. -/
theorem armD_hPlat_ok : armD_hPlat := by
  intro fs c s r C hb hsurj hr hfs hff hf hR hlab hno hpl
  obtain ⟨D, -⟩ := tk_realData hR
  exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    (C.armD_plat D hfs hff hb hR hsurj hr hf hlab hno hpl)))))))

/-- **The `D_k` shapes.** -/
theorem armD_classify_ok :
    cl_classifyShape (fun P => ∃ k, 4 ≤ k ∧ P = tri 1 1 (k - 3)) :=
  armD_classify' armD_hPlat_ok

end N2.HU
