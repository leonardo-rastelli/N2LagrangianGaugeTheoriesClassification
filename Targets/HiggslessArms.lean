import Targets.HiggslessClassify
import N2Classification.Higgsless.Arms.ArmA
import N2Classification.Higgsless.Arms.ArmA1
import N2Classification.Higgsless.Arms.PlatMain

/-!
# The path shapes `A_k` (branch `ub-arms`, `arm_`)

**`arm_classifyA`**: `cl_classifyShape` for the paths `A_k`, all `k`, from two hypotheses:
* `arm_hA1`: the single-node case `k = 1` (`cl_classifyShape (· = path 1)`), now **proved**
  (`arm_hA1`, from `arm_single`: one factor is `FFSingle`; a lone `so4` node is disconnected);
* `arm_hPlat`: path members whose automaton run enters the `USp(6) – SO(8)` plateau through one of
  the 15 listed prefixes `armPref` (the `c = 6` chains `fa_skC L a b`, `L` unbounded), now
  **proved** (`arm_hPlat_ok`, from `plr_main`, `Arms/PlatMain.lean`).

So **`arm_classifyA'`** is unconditional: every path member is in a family, in the paper list, or
has a Higgs witness.

Proof for `k ≥ 2` (`N2Classification/Higgsless/Arms/`):
1. `arm_large`: every clean label is `≤ 21`, or two interior large `USp` vertices with a `½□`
   joined by a regular stretch give a placed `D̃` (`ArmDt`, Higgs witness).  Concavity of the
   label-scale values along a path (`arm_conc`), slopes `≥ 1` into / `≤ −1` out of a maximal
   interval of large labels.
2. The path automaton (`Auto.lean`, states `(kind, budget left, left irrep, so4 flag, D̃ flag)`,
   residual tests `clResOK` and the complete certificate-based test `armFF`, `Fill.lean`) runs
   along the path (`armRun`).  A detected `D̃` (two interior `½□` leaf vertices with a single-role
   stretch between them) is a placed `D̃` (`armRun_dt`).
3. Otherwise the run stays in the 80 good states (kernel: `armClosed_ok`) and is a walk of the
   check `armDfs` (kernel: `armDfs_all`): the only cycles are the `USp(6) – SO(8)` plateau, every
   walk avoiding it has `≤ 19` steps and its canonical skeleton (`arm_skmap`) has `n_h > n_v`
   (`clGT`) or is isomorphic to a target (`fa_spSk`, `fa_skC 0 a b`); walks entering the plateau
   start with a listed prefix (→ `arm_hPlat`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- **Plateau hypothesis**: a path member (labels `≤ 21`, no detected `D̃`) whose automaton run
enters the `USp(6) – SO(8)` plateau through one of the listed prefixes is covered. -/
def arm_hPlat : Prop :=
  ∀ (fs : List Factor) (c : List SHyper) (s : Skeleton) (k : Nat) (C : TreeCtx s (path k)),
    (∀ f ∈ fs, f.Adm) → FlavorFree fs c → budgetOK s = true → ffB s = true →
    Realizes s fs c → (∀ j < s.edges.length, ∃ e < (path k).edges.length, C.ks e = j) →
    2 ≤ k → (∀ a < k, aff_lab (C.K a) ≤ 21) →
    (∀ a, a + 1 < k → arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1)) ≠ none) →
    (∃ a, a < k ∧ armIsPlat (C.armRun a) = true ∧ armPref.contains (C.armPre a) = true) →
    cl_Out fs c

/-- **The paths `A_k`.** -/
theorem arm_classifyA (hA1 : cl_classifyShape (fun P => P = path 1)) (hPl : arm_hPlat) :
    cl_classifyShape (fun P => ∃ k, 0 < k ∧ P = path k) := by
  intro fs c s P hfs hconn hpos hv hc hff hn hb hf hQ hS hR hreg hdual hdt het
  obtain ⟨k, hk, rfl⟩ := hQ
  by_cases hk1 : k = 1
  · subst hk1
    exact hA1 fs c s _ hfs hconn hpos hv hc hff hn hb hf rfl hS hR hreg hdual hdt het
  have hk2 : 2 ≤ k := by omega
  obtain ⟨D, hD⟩ := tk_realData hR
  obtain ⟨C, hsurj, -⟩ := fa_nodeEqs hb hf (Or.inl ⟨k, hk, rfl⟩) hS hR
  rcases C.arm_large D hfs hff hb hR hsurj hD hk2 with hlab | hw
  rotate_left
  · exact Or.inr (Or.inr hw)
  by_cases hdt' : ∃ a, a + 1 < k ∧
      arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1)) = none
  · obtain ⟨a0, ha0, h0⟩ := hdt'
    obtain ⟨a, -, ⟨ha, hdta⟩, hmin⟩ := arm_first (P := fun a => a + 1 < k ∧
      arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1)) = none) a0 ⟨ha0, h0⟩
    refine Or.inr (Or.inr (C.armRun_dt D hfs hff hb hsurj hf hR hlab hD ha (fun b hb => ?_) hdta))
    exact fun hb' => hmin b (by omega) ⟨by omega, hb'⟩
  have hnodt : ∀ a, a + 1 < k →
      arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1)) ≠ none :=
    fun a ha h => hdt' ⟨a, ha, h⟩
  have h0 := C.armRun_start D hfs hff hb hsurj hf hR hlab hk2
  have hgood := C.armRun_good D hfs hff hb hsurj hf hR hlab hk2 armClosed_ok
    (armStart_reach _ h0) hnodt
  have hdfs : armDfs (armGood.contains ·) armIsPlat armPref (arm_cov armCt) armFuel []
      (C.armRun 0) = true := armDfs_start _ h0 (hgood 0 (by omega))
  rcases C.armDfs_run D hfs hff hb hsurj hf hR hlab hk2 hdfs hnodt hgood with hpl | hcov
  · exact hPl fs c s k C hfs hff hb hf hR hsurj hk2 hlab hnodt hpl
  · obtain ⟨σ, τ, fl, hmap⟩ := C.arm_skmap D hfs hff hsurj
    rcases arm_cov_sound hcov (N2.Catalogue.realizes_map hmap hR) with ⟨T, hT, hgt⟩ | ⟨t, ht, hRt⟩
    · exact absurd hn (cl_not_nmh_of hgt hfs hff hT)
    · exact Or.inl (arm_tgt_fam ht hRt)

/-- **`adeH_finIrrOpen`** with the path shapes reduced to `arm_hA1`, `arm_hPlat`. -/
theorem arm_finIrrOpen (hM : MixedSO8ADE) (hA1 : cl_classifyShape (fun P => P = path 1))
    (hPl : arm_hPlat) (hD : cl_classifyShape (fun P => ∃ k, 4 ≤ k ∧ P = tri 1 1 (k - 3)))
    (h1 : fa_hV1) (h2 : fa_hV2) (h3 : fa_hV3) (h4 : fa_hV4) (hW : fa_hW)
    (hC : fa_hC) (hS : fa_hSp) : adeH_finIrrOpen :=
  cl_finIrrOpen hM (arm_classifyA hA1 hPl) hD h1 h2 h3 h4 hW hC hS

/-- **The single node `A_1`** (no hypothesis): the content is `FFSingle`. -/
theorem arm_hA1 : cl_classifyShape (fun P => P = path 1) := by
  intro fs c s P hfs hconn _ hv hc hff _ _ _ hQ hS hR _ _ _ _
  subst hQ
  exact Or.inr (Or.inl (arm_single hfs hconn hv hc hff hS hR))

/-- **The plateau hypothesis holds** (`plr_main`): such a member is a `c = 6` chain
`fa_skC L a b`. -/
theorem arm_hPlat_ok : arm_hPlat := by
  intro fs c s k C hfs hff hb hf hR hsurj hk2 hlab hnodt hpl
  obtain ⟨D, -⟩ := tk_realData hR
  have h0 := C.armRun_start D hfs hff hb hsurj hf hR hlab hk2
  have hgood := C.armRun_good D hfs hff hb hsurj hf hR hlab hk2 armClosed_ok
    (armStart_reach _ h0) hnodt
  obtain ⟨L, a, b, hok, hRe⟩ := C.plr_main D hfs hff hb hsurj hf hR hlab hk2 hnodt hgood hpl
  exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨L, a, b, hok, hRe⟩))))))

/-- **The paths `A_k`, all `k`** (no hypothesis). -/
theorem arm_classifyA' : cl_classifyShape (fun P => ∃ k, 0 < k ∧ P = path k) :=
  arm_classifyA arm_hA1 arm_hPlat_ok

/-- `arm_finIrrOpen` with the path shapes discharged. -/
theorem arm_finIrrOpen' (hM : MixedSO8ADE)
    (hD : cl_classifyShape (fun P => ∃ k, 4 ≤ k ∧ P = tri 1 1 (k - 3)))
    (h1 : fa_hV1) (h2 : fa_hV2) (h3 : fa_hV3) (h4 : fa_hV4) (hW : fa_hW)
    (hC : fa_hC) (hS : fa_hSp) : adeH_finIrrOpen :=
  arm_finIrrOpen hM arm_hA1 arm_hPlat_ok hD h1 h2 h3 h4 hW hC hS

end N2.HU
